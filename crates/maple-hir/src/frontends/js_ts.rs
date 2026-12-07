//! JavaScript and TypeScript CST -> HIR frontend.

use ironoak::{NodeRef, Tree};

use super::{
    Ctx, MAX_DEPTH, assign_or_expr, call_e, class_new, collect_const_from_decl, collect_matching,
    expr_stmt, field_new, find_first, flatten_kinds, fld_e, fn_new, id_e, idx_e,
    is_test_annotation, lit_e, loop_new, lower_c_switch, lower_common_expr, lower_paren_if,
    lower_paren_while, param_new, pos_arg, raw_e,
};
use crate::ir::{
    HirArg, HirCatch, HirClass, HirExpr, HirFile, HirFn, HirImport, HirLiteral, HirParam, HirStmt,
    HirTarget, HirTemplatePart,
};
use crate::unescape::{parse_regex_literal, unescape_string};

const SPINE: &[&str] = &[
    "document",
    "program",
    "source_file",
    "statements",
    "statements_body",
    "statement",
    "matched_statement",
    "unmatched_statement",
    "open_statement",
    "control_statement",
    "control_matched_statement",
    "non_if_statement",
    "declaration",
    "statement_block",
];

pub fn lower(language: &'static str, tree: &Tree<'_>, source: &str) -> HirFile {
    let cx = Ctx::new(language, source);
    let mut file = HirFile::new(language);
    for n in collect_stmts(tree.root()) {
        lower_top(cx, n, &mut file);
    }
    file
}

fn collect_stmts<'t, 'g>(root: NodeRef<'t, 'g>) -> Vec<NodeRef<'t, 'g>> {
    flatten_kinds(root, SPINE)
        .into_iter()
        .filter(|n| !["{", "}", ";", "statement_end"].contains(&n.kind()))
        .collect()
}

fn lower_top(cx: Ctx<'_>, n: NodeRef<'_, '_>, file: &mut HirFile) {
    match n.kind() {
        "export_declaration" | "decorated_declaration" | "declaration" => {
            for c in n
                .children()
                .filter(|c| !["export", "default", ";"].contains(&c.kind()))
            {
                lower_top(cx, c, file);
            }
        }
        "import_declaration" => file.imports.push(lower_import(cx, n)),
        "function_declaration" => file.functions.push(lower_fn(cx, n, None, 0)),
        "class_declaration" => file.classes.push(lower_class(cx, n, 0)),
        "namespace_declaration" => {
            if let Some(b) = find_first(n, |c| c.kind() == "statement_block") {
                for s in collect_stmts(b) {
                    lower_top(cx, s, file);
                }
            }
        }
        _ => {
            for s in lower_stmt(cx, n, 0) {
                if let HirStmt::VarDecl {
                    ref target,
                    ref init,
                    is_const,
                    ..
                } = s
                {
                    collect_const_from_decl(target, init.as_ref(), is_const, &mut file.consts);
                }
                file.top_stmts.push(s);
            }
        }
    }
}

fn lower_import(cx: Ctx<'_>, n: NodeRef<'_, '_>) -> HirImport {
    let module = find_first(n, |c| c.kind() == "string")
        .and_then(|s| unescape_string(cx.lang, cx.text(s)))
        .unwrap_or_else(|| cx.trim(n).into());
    let names = collect_matching(n, |c| c.kind() == "import_name")
        .into_iter()
        .map(|c| {
            let t = cx.trim(c);
            match t.split_once(" as ") {
                Some((a, b)) => (a.trim().into(), Some(b.trim().into())),
                None => (t.into(), None),
            }
        })
        .collect();
    HirImport {
        module,
        names,
        span: cx.span(n),
    }
}

fn lower_class(cx: Ctx<'_>, n: NodeRef<'_, '_>, d: usize) -> HirClass {
    let name = cx
        .child(n, "identifier")
        .map(|c| cx.trim(c).into())
        .or_else(|| cx.find_id(n, "identifier_token"))
        .unwrap_or_default();
    let bases = find_first(n, |c| {
        ["class_extends", "class_expression_extends"].contains(&c.kind())
    })
    .map(|e| cx.trim(e).trim_start_matches("extends").trim().to_string())
    .filter(|b| !b.is_empty())
    .into_iter()
    .collect();
    let (mut fields, mut methods) = (Vec::new(), Vec::new());
    if let Some(ms) = find_first(n, |c| {
        ["class_members", "class_members_body"].contains(&c.kind())
    }) {
        for m in flatten_kinds(ms, &["class_members", "class_members_body"])
            .into_iter()
            .filter(|c| ["class_member", "open_class_member"].contains(&c.kind()))
        {
            if find_first(m, |c| c.kind() == "runtime_parameters").is_some()
                && find_first(m, |c| c.kind() == "statement_block").is_some()
            {
                methods.push(lower_fn(cx, m, Some(&name), d + 1));
            } else if let Some(id) = cx.find_id(m, "identifier_token") {
                let init = find_first(m, |c| c.kind() == "optional_initializer")
                    .and_then(|o| find_first(o, |c| c.kind() == "expression"))
                    .map(|e| lower_expr(cx, e, d + 1));
                fields.push(field_new(
                    id,
                    None,
                    init,
                    cx.text(m).contains("readonly "),
                    cx.span(m),
                ));
            }
        }
    }
    class_new(name, bases, Vec::new(), fields, methods, cx.span(n))
}

fn lower_fn(cx: Ctx<'_>, n: NodeRef<'_, '_>, cls: Option<&str>, d: usize) -> HirFn {
    let mut f = fn_new(
        cx.find_id(n, "identifier_token").unwrap_or_default(),
        cls,
        cx.span(n),
    );
    let raw = cx.trim(n);
    f.is_async = raw.starts_with("async ") || raw.contains(" async ");
    f.is_constructor = f.is_method && f.name == "constructor";
    f.is_test = f.name.starts_with("test_") || is_test_annotation(&f.name);
    if let Some(p) = find_first(n, |c| c.kind() == "runtime_parameters") {
        f.params = collect_params(cx, p, d + 1);
    }
    f.return_ty = find_first(n, |c| c.kind() == "optional_return_type")
        .map(|r| cx.trim(r).trim_start_matches(':').trim().to_string())
        .filter(|t| !t.is_empty());
    if let Some(b) = find_first(n, |c| c.kind() == "statement_block") {
        f.body = lower_block(cx, b, d + 1);
    }
    f
}

fn collect_params(cx: Ctx<'_>, pn: NodeRef<'_, '_>, d: usize) -> Vec<HirParam> {
    const PK: &[&str] = &[
        "parameter",
        "typed_arrow_parameter",
        "untyped_arrow_parameter",
        "arrow_only_parameter",
    ];
    collect_matching(pn, |c| PK.contains(&c.kind()))
        .into_iter()
        .filter_map(|c| {
            let id = cx.find_id(c, "identifier_token")?;
            let ty = cx
                .text(c)
                .split_once(':')
                .map(|(_, t)| t.split('=').next().unwrap_or(t).trim().to_string())
                .filter(|s| !s.is_empty());
            let def = cx
                .child(c, "optional_initializer")
                .and_then(|o| find_first(o, |x| x.kind() == "expression"))
                .map(|e| lower_expr(cx, e, d + 1));
            Some(param_new(id, ty, def, cx.span(c)))
        })
        .collect()
}

fn lower_block(cx: Ctx<'_>, n: NodeRef<'_, '_>, d: usize) -> Vec<HirStmt> {
    if d >= MAX_DEPTH {
        return Vec::new();
    }
    collect_stmts(n)
        .into_iter()
        .flat_map(|s| lower_stmt(cx, s, d + 1))
        .collect()
}

fn lower_stmt_vec(cx: Ctx<'_>, n: NodeRef<'_, '_>, d: usize) -> Vec<HirStmt> {
    if n.kind() == "statement_block" {
        lower_block(cx, n, d)
    } else {
        lower_stmt(cx, n, d)
    }
}

fn lower_stmt(cx: Ctx<'_>, n: NodeRef<'_, '_>, d: usize) -> Vec<HirStmt> {
    if d >= MAX_DEPTH {
        return Vec::new();
    }
    let span = cx.span(n);
    match n.kind() {
        "function_declaration" => vec![HirStmt::LocalFn(lower_fn(cx, n, None, d + 1))],
        "var_statement" | "variable_declaration" => lower_var_decl(cx, n, d + 1),
        "if_statement" | "unmatched_if_statement" => vec![lower_paren_if(
            cx,
            n,
            |c| lower_expr(cx, c, d + 1),
            |c| lower_stmt_vec(cx, c, d + 1),
        )],
        "switch_statement" => vec![lower_c_switch(
            cx,
            n,
            |c| c.kind() == "switch_clause",
            true,
            |c| lower_expr(cx, c, d + 1),
            |c| lower_stmt(cx, c, d + 1),
        )],
        "for_statement" | "unmatched_for_statement" => vec![lower_for(cx, n, d + 1)],
        "while_statement" | "unmatched_while_statement" => vec![lower_paren_while(
            cx,
            n,
            false,
            "statement_block",
            |c| lower_expr(cx, c, d + 1),
            |c| lower_stmt_vec(cx, c, d + 1),
        )],
        "do_statement" => vec![lower_paren_while(
            cx,
            n,
            true,
            "statement_block",
            |c| lower_expr(cx, c, d + 1),
            |c| lower_stmt_vec(cx, c, d + 1),
        )],
        "try_statement" => vec![lower_try(cx, n, d + 1)],
        "return_statement" => vec![HirStmt::Return {
            value: n
                .children()
                .find(|c| !["return", ";", "statement_end"].contains(&c.kind()))
                .map(|c| lower_expr(cx, c, d + 1)),
            span,
        }],
        "break_statement" => vec![HirStmt::Break { label: None, span }],
        "continue_statement" => vec![HirStmt::Continue { label: None, span }],
        "statement_block" => vec![HirStmt::Block {
            stmts: lower_block(cx, n, d + 1),
            span,
        }],
        "interface_declaration"
        | "type_alias_declaration"
        | "enum_declaration"
        | "debugger_statement" => Vec::new(),
        _ => {
            let t = cx.trim(n);
            if t.starts_with("throw ") {
                return vec![HirStmt::Throw {
                    value: n
                        .children()
                        .find(|c| !["throw", ";"].contains(&cx.trim(*c)))
                        .map(|c| lower_expr(cx, c, d + 1)),
                    span,
                }];
            }
            if SPINE.contains(&n.kind()) {
                return lower_block(cx, n, d + 1);
            }
            if t.is_empty() || t == ";" {
                Vec::new()
            } else {
                vec![assign_or_expr(lower_expr(cx, n, d + 1))]
            }
        }
    }
}

fn lower_var_decl(cx: Ctx<'_>, n: NodeRef<'_, '_>, d: usize) -> Vec<HirStmt> {
    let is_const = cx.trim(n).starts_with("const ");
    collect_matching(n, |c| c.kind() == "variable_declarator")
        .into_iter()
        .map(|c| {
            let target = c
                .children()
                .next()
                .map(|k| lower_binding(cx, k))
                .unwrap_or(HirTarget::Wildcard);
            let ty = find_first(c, |x| x.kind() == "type_annotation")
                .map(|t| cx.trim(t).trim_start_matches(':').trim().into());
            let init = cx
                .child(c, "optional_initializer")
                .and_then(|o| find_first(o, |x| x.kind() == "expression"))
                .map(|e| lower_expr(cx, e, d + 1));
            HirStmt::VarDecl {
                target,
                ty,
                init,
                is_const,
                span: cx.span(c),
            }
        })
        .collect()
}

fn lower_binding(cx: Ctx<'_>, n: NodeRef<'_, '_>) -> HirTarget {
    let t = cx.trim(n);
    if t.starts_with('{') || t.starts_with('[') {
        return HirTarget::Destructure(
            collect_matching(n, |c| c.kind() == "identifier_token")
                .into_iter()
                .map(|c| HirTarget::Ident(cx.trim(c).into()))
                .collect(),
        );
    }
    let name = cx
        .find_id(n, "identifier_token")
        .unwrap_or_else(|| t.into());
    if name == "_" {
        HirTarget::Wildcard
    } else {
        HirTarget::Ident(name)
    }
}

fn lower_for(cx: Ctx<'_>, n: NodeRef<'_, '_>, d: usize) -> HirStmt {
    let (span, kids) = (cx.span(n), cx.kids(n));
    let body = kids
        .last()
        .map(|b| lower_stmt_vec(cx, *b, d + 1))
        .unwrap_or_default();
    if let Some(i) = kids
        .iter()
        .position(|c| ["of", "in"].contains(&cx.trim(*c)))
    {
        return loop_new(
            None,
            kids.get(i.saturating_sub(1)).map(|c| lower_binding(cx, *c)),
            kids.get(i + 1).map(|c| lower_expr(cx, *c, d + 1)),
            body,
            false,
            span,
        );
    }
    let semis: Vec<usize> = kids
        .iter()
        .enumerate()
        .filter_map(|(i, c)| (cx.trim(*c) == ";").then_some(i))
        .collect();
    let init = semis
        .first()
        .and_then(|&s| kids.get(s.saturating_sub(1)))
        .filter(|c| cx.trim(**c) != "(")
        .and_then(|c| lower_stmt(cx, *c, d + 1).into_iter().next())
        .map(Box::new);
    let cond = semis
        .first()
        .and_then(|&s| kids.get(s + 1))
        .filter(|c| cx.trim(**c) != ";")
        .map(|c| lower_expr(cx, *c, d + 1));
    let update = semis
        .get(1)
        .and_then(|&s| kids.get(s + 1))
        .filter(|c| cx.trim(**c) != ")")
        .map(|c| Box::new(expr_stmt(lower_expr(cx, *c, d + 1))));
    HirStmt::Loop {
        init,
        cond,
        update,
        iter_var: None,
        iter_expr: None,
        body,
        is_do_while: false,
        span,
    }
}

fn lower_try(cx: Ctx<'_>, n: NodeRef<'_, '_>, d: usize) -> HirStmt {
    let body = cx
        .child(n, "statement_block")
        .map(|b| lower_block(cx, b, d + 1))
        .unwrap_or_default();
    let catches = find_first(n, |c| c.kind() == "catch_clause")
        .map(|cc| {
            vec![HirCatch {
                var_name: cx.find_id(cc, "identifier_token"),
                ty: None,
                body: find_first(cc, |c| c.kind() == "statement_block")
                    .map(|b| lower_block(cx, b, d + 1))
                    .unwrap_or_default(),
                span: cx.span(cc),
            }]
        })
        .unwrap_or_default();
    let finally = find_first(n, |c| c.kind() == "finally_clause")
        .and_then(|f| find_first(f, |c| c.kind() == "statement_block"))
        .map(|b| lower_block(cx, b, d + 1))
        .unwrap_or_default();
    HirStmt::Try {
        body,
        catches,
        finally,
        span: cx.span(n),
    }
}

fn lower_expr(cx: Ctx<'_>, n: NodeRef<'_, '_>, d: usize) -> HirExpr {
    let (span, text) = (cx.span(n), cx.trim(n));
    if d >= MAX_DEPTH || text.is_empty() {
        return raw_e(text, span);
    }
    let kids = cx.kids(n);
    match n.kind() {
        "template_string" => return lower_template(cx, n, d + 1),
        "regular_expression" => {
            if let Some((pattern, flags)) = parse_regex_literal(cx.lang, text) {
                return lit_e(HirLiteral::Regex { pattern, flags }, span);
            }
        }
        "string" => {
            if let Some(s) = unescape_string(cx.lang, text) {
                return lit_e(HirLiteral::Str(s), span);
            }
        }
        "identifier_token" | "identifier" | "identifier_name" => return cx.lit_or_id(n),
        "arrow_function" | "function_expression" => return lower_closure(cx, n, d + 1),
        "call_expression" | "statement_call_expression" if kids.len() >= 2 => {
            return call_e(
                lower_expr(cx, kids[0], d + 1),
                collect_args(cx, *kids.last().unwrap(), d + 1),
                false,
                text.contains("?.("),
                span,
            );
        }
        "object_literal"
        | "statement_object_literal"
        | "candidate_object"
        | "noncandidate_object" => return lower_object(cx, n, d + 1),
        "array" | "candidate_array" | "noncandidate_array" => {
            let elements = collect_matching(n, |c| {
                !c.kind().contains("array") && !["[", "]", ",", ""].contains(&cx.trim(c))
            })
            .into_iter()
            .map(|c| lower_expr(cx, c, d + 1))
            .collect();
            return HirExpr::List { elements, span };
        }
        "satisfies_expression" | "statement_satisfies_expression" if kids.len() >= 3 => {
            return HirExpr::Cast {
                expr: Box::new(lower_expr(cx, kids[0], d + 1)),
                ty: cx.trim(*kids.last().unwrap()).into(),
                span,
            };
        }
        _ => {}
    }
    if kids.len() >= 2 && cx.trim(kids[0]) == "new" {
        return match lower_expr(cx, kids[1], d + 1) {
            HirExpr::Call {
                callee,
                args,
                optional,
                ..
            } => call_e(*callee, args, true, optional, span),
            callee => call_e(
                callee,
                kids.get(2)
                    .map(|a| collect_args(cx, *a, d + 1))
                    .unwrap_or_default(),
                true,
                false,
                span,
            ),
        };
    }
    if kids.len() == 2 && cx.trim(kids[0]) == "await" {
        return lower_expr(cx, kids[1], d + 1);
    }
    if kids.len() >= 3 {
        match cx.trim(kids[1]) {
            sep @ ("." | "?.") => {
                return fld_e(
                    lower_expr(cx, kids[0], d + 1),
                    cx.trim(kids[2]).into(),
                    sep == "?.",
                    span,
                );
            }
            sep @ ("[" | "?.[") => {
                return idx_e(
                    lower_expr(cx, kids[0], d + 1),
                    lower_expr(cx, kids[2], d + 1),
                    sep == "?.[",
                    span,
                );
            }
            "as" => {
                return HirExpr::Cast {
                    expr: Box::new(lower_expr(cx, kids[0], d + 1)),
                    ty: cx.trim(kids[2]).into(),
                    span,
                };
            }
            _ => {}
        }
    }
    lower_common_expr(cx, &kids, text, span, |c| lower_expr(cx, c, d + 1))
}

fn collect_args(cx: Ctx<'_>, n: NodeRef<'_, '_>, d: usize) -> Vec<HirArg> {
    collect_matching(n, |c| c.kind() == "argument")
        .into_iter()
        .map(|c| {
            let kids = cx.kids(c);
            if cx.trim(c).starts_with("...") && kids.len() >= 2 {
                HirArg {
                    name: None,
                    value: lower_expr(cx, kids[1], d + 1),
                    is_spread: true,
                }
            } else {
                pos_arg(lower_expr(cx, c, d + 1))
            }
        })
        .collect()
}

fn lower_template(cx: Ctx<'_>, n: NodeRef<'_, '_>, d: usize) -> HirExpr {
    let mut parts = Vec::new();
    for p in flatten_kinds(n, &["template_string", "template_parts"]) {
        if p.kind() == "template_substitution" {
            if let Some(e) = find_first(p, |c| c.kind() == "expression") {
                parts.push(HirTemplatePart::Expr(lower_expr(cx, e, d + 1)));
            }
        } else if !["", "`"].contains(&cx.text(p)) {
            parts.push(HirTemplatePart::Literal(cx.text(p).into()));
        }
    }
    HirExpr::Template {
        parts,
        span: cx.span(n),
    }
}

fn lower_object(cx: Ctx<'_>, n: NodeRef<'_, '_>, d: usize) -> HirExpr {
    let entries = collect_matching(n, |c| c.kind().ends_with("object_property"))
        .into_iter()
        .filter_map(|c| {
            let (ck, t) = (cx.kids(c), cx.trim(c));
            if t.starts_with("...") && ck.len() >= 2 {
                Some((None, lower_expr(cx, ck[1], d + 1)))
            } else if let Some(ci) = ck.iter().position(|x| cx.trim(*x) == ":") {
                Some((
                    Some(lower_expr(cx, ck[0], d + 1)),
                    ck.get(ci + 1)
                        .map(|x| lower_expr(cx, *x, d + 1))
                        .unwrap_or(lit_e(HirLiteral::Null, cx.span(c))),
                ))
            } else if !t.is_empty() {
                Some((
                    Some(lit_e(HirLiteral::Str(t.into()), cx.span(c))),
                    id_e(t, cx.span(c)),
                ))
            } else {
                None
            }
        })
        .collect();
    HirExpr::Map {
        entries,
        span: cx.span(n),
    }
}

fn lower_closure(cx: Ctx<'_>, n: NodeRef<'_, '_>, d: usize) -> HirExpr {
    let params = if let Some(p) = find_first(n, |c| c.kind().contains("parameter")) {
        collect_params(cx, p, d + 1)
    } else if let Some(id) = cx
        .child(n, "identifier_token")
        .or_else(|| cx.child(n, "identifier"))
        .or_else(|| cx.child(n, "identifier_name"))
    {
        vec![param_new(cx.trim(id).into(), None, None, cx.span(id))]
    } else {
        Vec::new()
    };
    let body = if let Some(b) = find_first(n, |c| c.kind() == "statement_block") {
        lower_block(cx, b, d + 1)
    } else if let Some(ab) = find_first(n, |c| c.kind() == "arrow_body") {
        vec![HirStmt::Return {
            value: Some(lower_expr(cx, ab, d + 1)),
            span: cx.span(ab),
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
