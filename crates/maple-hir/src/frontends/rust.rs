//! Rust CST -> HIR frontend.

use ironoak::{NodeRef, Tree};

use super::{
    Ctx, MAX_DEPTH, assign_or_expr, call_e, class_new, collect_matching, collect_pos_args,
    expr_stmt, field_new, find_first, flatten_kinds, fld_e, fn_new, id_e, idx_e,
    is_test_annotation, lit_e, loop_new, lower_common_expr, param_new, parse_literal, pos_arg,
    raw_e, split_top_level,
};
use crate::ir::{
    HirClass, HirExpr, HirFile, HirFn, HirImport, HirLiteral, HirStmt, HirSwitchArm, HirTarget,
};
use crate::unescape::unescape_string;

const TOP_SPINE: &[&str] = &[
    "document",
    "source_file",
    "module_items",
    "items",
    "statements",
    "block_items",
    "block",
];
const BLK_SPINE: &[&str] = &[
    "block",
    "statements",
    "block_items",
    "block_tail",
    "block_continuation",
    "bare_match_continuation",
];
const FN_KINDS: &[&str] = &[
    "function_item",
    "block_function_item",
    "trait_method",
    "const_function",
];
const TYPE_KINDS: &[&str] = &[
    "struct_item",
    "tuple_struct_item",
    "unit_struct_item",
    "enum_item",
    "trait_item",
];

pub fn lower(tree: &Tree<'_>, source: &str) -> HirFile {
    let mut file = HirFile::new("rust");
    walk_top(
        Ctx::new("rust", source),
        tree.root(),
        &mut file,
        Vec::new(),
        None,
    );
    file
}

fn walk_top(
    cx: Ctx<'_>,
    n: NodeRef<'_, '_>,
    file: &mut HirFile,
    attrs: Vec<String>,
    impl_ty: Option<&str>,
) {
    let k = n.kind();
    if TOP_SPINE.contains(&k) {
        for c in flatten_kinds(n, TOP_SPINE) {
            walk_top(cx, c, file, Vec::new(), impl_ty);
        }
        return;
    }
    if FN_KINDS.contains(&k) {
        file.functions.push(lower_fn(cx, n, impl_ty, attrs, 0));
        return;
    }
    if TYPE_KINDS.contains(&k) {
        file.classes.push(lower_struct(cx, n, attrs));
        return;
    }
    match k {
        "item" => {
            let a = extract_attrs(cx, n);
            for c in n.children().filter(|c| c.kind() != "outer_attributes") {
                walk_top(cx, c, file, a.clone(), impl_ty);
            }
        }
        "use_item" => {
            if let Some(imp) = lower_use(cx, n) {
                file.imports.push(imp);
            }
        }
        "impl_item" => {
            let t = n
                .children()
                .filter(|c| {
                    ["type", "unqualified_type", "type_no_bounds", "type_path"].contains(&c.kind())
                })
                .last()
                .map(|c| {
                    cx.trim(c)
                        .split('<')
                        .next()
                        .unwrap_or("")
                        .trim()
                        .to_string()
                });
            for c in n.children() {
                walk_top(cx, c, file, Vec::new(), t.as_deref());
            }
        }
        "mod_item" | "module_item" => {
            for c in n.children() {
                walk_top(cx, c, file, Vec::new(), None);
            }
        }
        "const_item" | "static_item" => {
            if let Some(name) = find_ident(cx, n)
                && let Some((_, rhs)) = cx.text(n).split_once('=')
                && let Some(lit) = parse_literal("rust", rhs.trim().trim_end_matches(';'))
            {
                file.consts.push((name, lit));
            }
        }
        _ => {}
    }
}

fn extract_attrs(cx: Ctx<'_>, item: NodeRef<'_, '_>) -> Vec<String> {
    let mut attrs = Vec::new();
    let Some(outer) = cx.child(item, "outer_attributes") else {
        return attrs;
    };
    let text = cx.trim(outer);
    let (mut d, mut st) = (0usize, None);
    for (i, ch) in text.char_indices() {
        match ch {
            '#' if d == 0 && text.get(i..).is_some_and(|s| s.starts_with("#[")) => st = Some(i),
            '[' if st.is_some() => d += 1,
            ']' if d > 0 => {
                d -= 1;
                if d == 0
                    && let Some(s) = st.take()
                    && let Some(sl) = text.get(s..=i)
                {
                    attrs.push(sl.into());
                }
            }
            _ => {}
        }
    }
    attrs
}

fn find_ident(cx: Ctx<'_>, n: NodeRef<'_, '_>) -> Option<String> {
    for c in n.children() {
        if ["ident_name", "member_ident", "identifier"].contains(&c.kind()) {
            return Some(
                cx.trim(find_first(c, |x| x.kind() == "identifier").unwrap_or(c))
                    .into(),
            );
        }
        if c.kind() == "fn_sig_tail"
            && let Some(f) = find_ident(cx, c)
        {
            return Some(f);
        }
    }
    None
}

fn lower_use(cx: Ctx<'_>, n: NodeRef<'_, '_>) -> Option<HirImport> {
    let c = cx
        .trim(n)
        .trim_start_matches("pub(crate)")
        .trim_start_matches("pub(super)")
        .trim_start_matches("pub")
        .trim()
        .trim_start_matches("use")
        .trim()
        .trim_end_matches(';')
        .trim();
    (!c.is_empty()).then(|| HirImport {
        module: c.into(),
        names: vec![(c.rsplit("::").next().unwrap_or(c).trim().into(), None)],
        span: cx.span(n),
    })
}

fn lower_struct(cx: Ctx<'_>, n: NodeRef<'_, '_>, anns: Vec<String>) -> HirClass {
    let name = find_ident(cx, n).unwrap_or_default();
    let fields = collect_matching(n, |c| c.kind() == "field")
        .into_iter()
        .filter_map(|c| {
            let ty = cx
                .text(c)
                .split_once(':')
                .map(|(_, t)| t.trim().trim_end_matches(',').trim().into());
            Some(field_new(find_ident(cx, c)?, ty, None, false, cx.span(c)))
        })
        .collect();
    class_new(name, Vec::new(), anns, fields, Vec::new(), cx.span(n))
}

fn lower_fn(
    cx: Ctx<'_>,
    n: NodeRef<'_, '_>,
    cls: Option<&str>,
    anns: Vec<String>,
    d: usize,
) -> HirFn {
    let mut f = fn_new(find_ident(cx, n).unwrap_or_default(), cls, cx.span(n));
    f.annotations = anns;
    f.is_constructor = f.is_method && f.name == "new";
    f.is_test = f.annotations.iter().any(|a| is_test_annotation(a));
    f.is_async = cx
        .text(n)
        .split('(')
        .next()
        .unwrap_or("")
        .contains("async ");
    if let Some(pn) = find_first(n, |c| c.kind() == "parameters") {
        f.params = collect_matching(pn, |c| ["self_parameter", "parameter"].contains(&c.kind()))
            .into_iter()
            .filter_map(|c| {
                if c.kind() == "self_parameter" {
                    return Some(param_new("self".into(), None, None, cx.span(c)));
                }
                let t = cx.trim(c);
                let (p, ty): (String, Option<String>) = match t.split_once(':') {
                    Some((l, r)) => (
                        l.trim().trim_start_matches("mut ").trim().into(),
                        Some(r.trim().into()),
                    ),
                    None => (t.into(), None),
                };
                (!p.is_empty()).then(|| param_new(p, ty, None, cx.span(c)))
            })
            .collect();
    }
    f.return_ty = find_first(n, |c| c.kind() == "optional_return_type")
        .map(|r| cx.trim(r).trim_start_matches("->").trim().into())
        .filter(|t: &String| !t.is_empty());
    if let Some(b) = find_first(n, |c| c.kind() == "block") {
        f.body = lower_block(cx, b, d + 1);
    }
    f
}

fn lower_block(cx: Ctx<'_>, n: NodeRef<'_, '_>, d: usize) -> Vec<HirStmt> {
    if d >= MAX_DEPTH {
        return Vec::new();
    }
    flatten_kinds(n, BLK_SPINE)
        .into_iter()
        .filter(|c| !["{", "}", ";", "empty_statement"].contains(&c.kind()))
        .flat_map(|c| lower_stmt(cx, c, d + 1))
        .collect()
}

fn lower_stmt(cx: Ctx<'_>, n: NodeRef<'_, '_>, d: usize) -> Vec<HirStmt> {
    if d >= MAX_DEPTH || ["", ";"].contains(&cx.trim(n)) {
        return Vec::new();
    }
    let span = cx.span(n);
    match n.kind() {
        "statement" => {
            let kids = cx.kids(n);
            match kids.first().map(|c| c.kind()).unwrap_or("") {
                "keyword_return" => vec![HirStmt::Return {
                    value: kids
                        .iter()
                        .skip(1)
                        .find(|c| cx.trim(**c) != ";")
                        .map(|c| lower_expr(cx, *c, d + 1)),
                    span,
                }],
                "keyword_break" => vec![HirStmt::Break { label: None, span }],
                "keyword_continue" => vec![HirStmt::Continue { label: None, span }],
                _ => {
                    let ns: Vec<_> = kids.into_iter().filter(|c| cx.trim(*c) != ";").collect();
                    if ns.len() == 1 {
                        lower_stmt(cx, ns[0], d + 1)
                    } else {
                        vec![assign_or_expr(lower_expr(cx, n, d + 1))]
                    }
                }
            }
        }
        "item" => find_first(n, |c| {
            ["function_item", "block_function_item"].contains(&c.kind())
        })
        .map(|f| {
            vec![HirStmt::LocalFn(lower_fn(
                cx,
                f,
                None,
                extract_attrs(cx, n),
                d + 1,
            ))]
        })
        .unwrap_or_default(),
        "let_statement" => vec![lower_let(cx, n, d + 1)],
        "if_expression" | "if_statement" | "else_if_statement" => vec![lower_if(cx, n, d + 1)],
        "match_expression" => vec![lower_match(cx, n, d + 1)],
        "bare_match_expression" => find_first(n, |c| c.kind() == "match_expression")
            .map(|m| vec![lower_match(cx, m, d + 1)])
            .unwrap_or_else(|| vec![expr_stmt(lower_expr(cx, n, d + 1))]),
        "while_expression" | "loop_expression" => {
            let cond = (n.kind() == "while_expression")
                .then(|| {
                    n.children()
                        .find(|c| c.kind().contains("condition") || c.kind() == "expression")
                        .map(|c| lower_expr(cx, c, d + 1))
                })
                .flatten();
            vec![loop_new(
                cond,
                None,
                None,
                cx.child(n, "block")
                    .map(|b| lower_block(cx, b, d + 1))
                    .unwrap_or_default(),
                false,
                span,
            )]
        }
        "for_expression" => {
            let kids = cx.kids(n);
            let i = kids.iter().position(|c| cx.trim(*c) == "in");
            let iv = i
                .and_then(|x| kids.get(x.saturating_sub(1)))
                .map(|p| HirTarget::Ident(cx.trim(*p).into()));
            let ie = i
                .and_then(|x| kids.get(x + 1))
                .map(|e| lower_expr(cx, *e, d + 1));
            vec![loop_new(
                None,
                iv,
                ie,
                cx.child(n, "block")
                    .map(|b| lower_block(cx, b, d + 1))
                    .unwrap_or_default(),
                false,
                span,
            )]
        }
        "return_expression" | "block_tail_return_expression" => vec![HirStmt::Return {
            value: n
                .children()
                .find(|c| !["return", ";"].contains(&cx.trim(*c)))
                .map(|c| lower_expr(cx, c, d + 1)),
            span,
        }],
        "break_expression" | "block_tail_break_expression" => {
            vec![HirStmt::Break { label: None, span }]
        }
        "continue_expression" => vec![HirStmt::Continue { label: None, span }],
        "block"
        | "unsafe_block_expression"
        | "async_block_expression"
        | "const_block_expression" => vec![HirStmt::Block {
            stmts: lower_block(cx, n, d + 1),
            span,
        }],
        _ => vec![assign_or_expr(lower_expr(cx, n, d + 1))],
    }
}

fn lower_let(cx: Ctx<'_>, n: NodeRef<'_, '_>, d: usize) -> HirStmt {
    let pt = cx
        .child(n, "let_pattern")
        .or_else(|| cx.child(n, "pattern"))
        .map(|p| cx.trim(p))
        .unwrap_or("_");
    let clean = pt
        .trim_start_matches("mut ")
        .trim_start_matches("ref ")
        .trim();
    let target = if clean == "_" {
        HirTarget::Wildcard
    } else if clean.starts_with('(') && clean.ends_with(')') {
        HirTarget::Destructure(
            split_top_level(&clean[1..clean.len() - 1], ',')
                .into_iter()
                .map(|p| match p.trim_start_matches("mut ").trim() {
                    "_" => HirTarget::Wildcard,
                    c => HirTarget::Ident(c.into()),
                })
                .collect(),
        )
    } else {
        HirTarget::Ident(clean.into())
    };
    let init = cx
        .child(n, "local_initializer")
        .and_then(|i| find_first(i, |c| c.kind() == "expression").or(Some(i)))
        .map(|e| lower_expr(cx, e, d + 1));
    HirStmt::VarDecl {
        target,
        ty: None,
        init,
        is_const: !pt.starts_with("mut "),
        span: cx.span(n),
    }
}

fn lower_if(cx: Ctx<'_>, n: NodeRef<'_, '_>, d: usize) -> HirStmt {
    let (span, kids) = (cx.span(n), cx.kids(n));
    let cond = kids
        .iter()
        .find(|c| c.kind().contains("condition") || c.kind() == "expression")
        .map(|c| lower_expr(cx, *c, d + 1))
        .unwrap_or(lit_e(HirLiteral::Bool(true), span));
    let blks: Vec<_> = kids
        .iter()
        .copied()
        .filter(|c| c.kind() == "block")
        .collect();
    let then_body = blks
        .first()
        .map(|b| lower_block(cx, *b, d + 1))
        .unwrap_or_default();
    let else_body = kids
        .iter()
        .find(|c| ["if_expression", "if_statement", "else_if_statement"].contains(&c.kind()))
        .map(|e| vec![lower_if(cx, *e, d + 1)])
        .unwrap_or_else(|| {
            blks.get(1)
                .map(|b| lower_block(cx, *b, d + 1))
                .unwrap_or_default()
        });
    HirStmt::If {
        cond,
        then_body,
        else_body,
        span,
    }
}

fn lower_match(cx: Ctx<'_>, n: NodeRef<'_, '_>, d: usize) -> HirStmt {
    let span = cx.span(n);
    let scrutinee = n
        .children()
        .find(|c| c.kind().contains("expression"))
        .map(|e| lower_expr(cx, e, d + 1))
        .unwrap_or(lit_e(HirLiteral::Null, span));
    let (mut arms, mut default) = (Vec::new(), Vec::new());
    for c in collect_matching(n, |x| x.kind().contains("match_arm")) {
        let ck = cx.kids(c);
        let Some(arr) = ck.iter().position(|x| cx.trim(*x) == "=>") else {
            continue;
        };
        let body = ck
            .get(arr + 1)
            .map(|b| {
                if b.kind() == "block" {
                    lower_block(cx, *b, d + 1)
                } else {
                    vec![expr_stmt(lower_expr(cx, *b, d + 1))]
                }
            })
            .unwrap_or_default();
        if cx.trim(ck[0]) == "_" {
            default = body;
        } else {
            arms.push(HirSwitchArm {
                patterns: vec![cx.lit_or_id(ck[0])],
                body,
                falls_through: false,
                span: cx.span(c),
            });
        }
    }
    HirStmt::Switch {
        scrutinee,
        arms,
        default,
        span,
    }
}

fn lower_expr(cx: Ctx<'_>, n: NodeRef<'_, '_>, d: usize) -> HirExpr {
    let (span, text) = (cx.span(n), cx.trim(n));
    if d >= MAX_DEPTH || text.is_empty() {
        return raw_e(text, span);
    }
    let (kind, kids) = (n.kind(), cx.kids(n));
    let ap = |c: NodeRef<'_, '_>| c.kind() == "expression";
    match kind {
        "string" | "raw_string" | "byte_string" | "char" => {
            if let Some(s) = unescape_string("rust", text) {
                return lit_e(HirLiteral::Str(s), span);
            }
        }
        "identifier" => return cx.lit_or_id(n),
        "macro_invocation" => return lower_macro(cx, n),
        "closure_expression" | "borrowed_closure_expression" | "condition_closure_expression" => {
            return lower_closure(cx, n, d + 1);
        }
        "cast_expression" | "condition_cast_expression" | "bare_match_cast_expression"
            if kids.len() >= 3 =>
        {
            return HirExpr::Cast {
                expr: Box::new(lower_expr(cx, kids[0], d + 1)),
                ty: cx.trim(*kids.last().unwrap()).into(),
                span,
            };
        }
        "postfix_expression" | "statement_postfix_expression" | "condition_postfix_expression" => {
            if kids.len() == 2 && kids[1].kind() == "arguments" {
                let callee = match lower_expr(cx, kids[0], d + 1) {
                    HirExpr::Raw { text, span } => {
                        id_e(text.split("::<").next().unwrap_or(&text).trim(), span)
                    }
                    o => o,
                };
                return call_e(
                    callee,
                    collect_pos_args(cx, kids[1], ap, |e| lower_expr(cx, e, d + 1)),
                    false,
                    false,
                    span,
                );
            }
            if kids.len() >= 4
                && cx.trim(kids[1]) == "."
                && kids.last().is_some_and(|k| k.kind() == "arguments")
            {
                let fld = fld_e(
                    lower_expr(cx, kids[0], d + 1),
                    cx.trim(kids[2]).into(),
                    false,
                    span,
                );
                return call_e(
                    fld,
                    collect_pos_args(cx, *kids.last().unwrap(), ap, |e| lower_expr(cx, e, d + 1)),
                    false,
                    false,
                    span,
                );
            }
            if kids.len() >= 3 && cx.trim(kids[1]) == "." {
                return fld_e(
                    lower_expr(cx, kids[0], d + 1),
                    cx.trim(kids[2]).into(),
                    false,
                    span,
                );
            }
            if kids.len() >= 3 && cx.trim(kids[1]) == "[" {
                return idx_e(
                    lower_expr(cx, kids[0], d + 1),
                    lower_expr(cx, kids[2], d + 1),
                    false,
                    span,
                );
            }
        }
        _ => {}
    }
    if kids.len() == 3 && cx.trim(kids[1]) == "!" {
        return lower_macro(cx, n);
    }
    if kids.len() >= 2 && cx.trim(kids[0]) == "&" {
        return HirExpr::AddressOf {
            expr: Box::new(lower_expr(cx, *kids.last().unwrap(), d + 1)),
            span,
        };
    }
    if kids.len() == 2 && cx.trim(kids[0]) == "*" {
        return HirExpr::Deref {
            expr: Box::new(lower_expr(cx, kids[1], d + 1)),
            span,
        };
    }
    lower_common_expr(cx, &kids, text, span, |c| lower_expr(cx, c, d + 1))
}

fn lower_macro(cx: Ctx<'_>, n: NodeRef<'_, '_>) -> HirExpr {
    let (span, text) = (cx.span(n), cx.trim(n));
    let Some((head, tail)) = text.split_once('!') else {
        return raw_e(text, span);
    };
    let r = tail.trim();
    let inner = r
        .strip_prefix('(')
        .and_then(|s| s.strip_suffix(')'))
        .or_else(|| r.strip_prefix('[').and_then(|s| s.strip_suffix(']')))
        .or_else(|| r.strip_prefix('{').and_then(|s| s.strip_suffix('}')))
        .unwrap_or(r);
    let args = split_top_level(inner, ',')
        .into_iter()
        .map(|p| {
            pos_arg(
                parse_literal("rust", p)
                    .map(|v| lit_e(v, span))
                    .unwrap_or_else(|| id_e(p, span)),
            )
        })
        .collect();
    call_e(
        id_e(format!("{}!", head.trim()), span),
        args,
        false,
        false,
        span,
    )
}

fn lower_closure(cx: Ctx<'_>, n: NodeRef<'_, '_>, d: usize) -> HirExpr {
    let params = find_first(n, |c| c.kind() == "closure_parameters")
        .map(|p| {
            collect_matching(p, |c| c.kind() == "identifier")
                .into_iter()
                .map(|c| param_new(cx.trim(c).into(), None, None, cx.span(c)))
                .collect()
        })
        .unwrap_or_default();
    let body = if let Some(b) = find_first(n, |c| c.kind() == "block") {
        lower_block(cx, b, d + 1)
    } else if let Some(last) = n.children().last() {
        vec![HirStmt::Return {
            value: Some(lower_expr(cx, last, d + 1)),
            span: cx.span(last),
        }]
    } else {
        Vec::new()
    };
    HirExpr::Closure {
        params,
        body,
        is_async: cx.trim(n).starts_with("async"),
        span: cx.span(n),
    }
}
