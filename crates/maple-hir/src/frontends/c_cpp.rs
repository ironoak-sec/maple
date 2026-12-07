//! C and C++ CST -> HIR frontend.

use ironoak::{NodeRef, Tree};

use super::{
    Ctx, MAX_DEPTH, assign_or_expr, call_e, class_new, collect_matching, collect_pos_args,
    field_new, find_first, flatten_kinds, fld_e, fn_new, id_e, idx_e, lit_e, loop_new,
    lower_c_switch, lower_common_expr, lower_paren_if, lower_paren_while, param_new, parse_literal,
    pos_arg, raw_e,
};
use crate::ir::{
    HirCatch, HirClass, HirExpr, HirFile, HirFn, HirImport, HirLiteral, HirStmt, HirTarget,
};
use crate::unescape::unescape_string;

const TOP_SPINE: &[&str] = &[
    "translation_unit",
    "declaration_list",
    "block_item_list",
    "compound_statement",
    "field_declaration_list",
    "struct_declaration_list",
];
const BLK_SPINE: &[&str] = &[
    "compound_statement",
    "block_item_list",
    "block_items",
    "statement_list",
    "statement_sequence",
    "statement",
    "matched_statement",
    "unconditional_matched_statement",
    "unmatched_statement",
    "non_if_statement",
    "non_control_statement",
];

pub fn lower(language: &'static str, tree: &Tree<'_>, source: &str) -> HirFile {
    let mut file = HirFile::new(language);
    walk_top(Ctx::new(language, source), tree.root(), &mut file, None, 0);
    file
}

fn walk_top(cx: Ctx<'_>, n: NodeRef<'_, '_>, file: &mut HirFile, cls: Option<&str>, d: usize) {
    if d >= MAX_DEPTH {
        return;
    }
    let k = n.kind();
    if TOP_SPINE.contains(&k) {
        for c in flatten_kinds(n, TOP_SPINE) {
            walk_top(cx, c, file, cls, d + 1);
        }
        return;
    }
    match k {
        "preproc_include" | "preprocessor_include" => {
            if let Some(imp) = lower_include(cx, n) {
                file.imports.push(imp);
            }
        }
        "preproc_def" | "preprocessor_define" | "preprocessor_directive" => {
            lower_preproc(cx, n, file)
        }
        "function_definition" | "constructor_definition" => {
            file.functions.push(lower_fn(cx, n, cls, d + 1))
        }
        "struct_specifier" | "class_specifier" if cx.text(n).contains('{') => {
            file.classes.push(lower_class(cx, n, d + 1))
        }
        "declaration" => file.top_stmts.extend(lower_decl(cx, n, d + 1)),
        _ => {
            for c in n.children() {
                walk_top(cx, c, file, cls, d + 1);
            }
        }
    }
}

fn lower_include(cx: Ctx<'_>, n: NodeRef<'_, '_>) -> Option<HirImport> {
    let m = cx
        .trim(n)
        .trim_start_matches('#')
        .trim()
        .strip_prefix("include")?
        .trim()
        .trim_start_matches('<')
        .trim_end_matches('>')
        .trim_matches('"');
    (!m.is_empty()).then(|| HirImport {
        module: m.into(),
        names: vec![(m.into(), None)],
        span: cx.span(n),
    })
}

fn lower_preproc(cx: Ctx<'_>, n: NodeRef<'_, '_>, file: &mut HirFile) {
    let raw = cx.trim(n).trim_start_matches('#').trim();
    if let Some(rest) = raw.strip_prefix("include") {
        let m = rest
            .trim()
            .trim_start_matches('<')
            .trim_end_matches('>')
            .trim_matches('"');
        if !m.is_empty() {
            file.imports.push(HirImport {
                module: m.into(),
                names: vec![(m.into(), None)],
                span: cx.span(n),
            });
        }
    } else if let Some(rest) = raw.strip_prefix("define") {
        let mut p = rest.trim().splitn(2, char::is_whitespace);
        if let (Some(name), Some(val)) = (p.next(), p.next())
            && !name.contains('(')
            && let Some(lit) = parse_literal("c", val.trim())
        {
            file.consts.push((name.into(), lit));
        }
    }
}

fn lower_class(cx: Ctx<'_>, n: NodeRef<'_, '_>, d: usize) -> HirClass {
    let name = cx.find_id(n, "identifier").unwrap_or_default();
    let (mut fields, mut methods) = (Vec::new(), Vec::new());
    for c in collect_matching(n, |x| {
        [
            "function_definition",
            "constructor_definition",
            "field_declaration",
        ]
        .contains(&x.kind())
    }) {
        if ["function_definition", "constructor_definition"].contains(&c.kind()) {
            methods.push(lower_fn(cx, c, Some(&name), d + 1));
        } else if let Some(m) = find_first(c, |x| {
            ["function_definition", "constructor_definition"].contains(&x.kind())
        }) {
            methods.push(lower_fn(cx, m, Some(&name), d + 1));
        } else if let Some(HirStmt::VarDecl {
            target: HirTarget::Ident(k),
            ty,
            init,
            is_const,
            span,
        }) = lower_decl(cx, c, d + 1).into_iter().next()
        {
            fields.push(field_new(k, ty, init, is_const, span));
        }
    }
    class_new(name, Vec::new(), Vec::new(), fields, methods, cx.span(n))
}

fn lower_fn(cx: Ctx<'_>, n: NodeRef<'_, '_>, cls: Option<&str>, d: usize) -> HirFn {
    let decl = find_first(n, |c| c.kind() == "function_declarator").unwrap_or(n);
    let name = find_first(decl, |c| {
        ["identifier", "ordinary_identifier"].contains(&c.kind())
    })
    .map(|c| cx.trim(c).into())
    .unwrap_or_default();
    let mut f = fn_new(name, cls, cx.span(n));
    f.is_constructor = n.kind() == "constructor_definition" || cls.is_some_and(|c| c == f.name);
    f.is_test = f.name.starts_with("test_");
    if let Some(pl) = find_first(decl, |c| c.kind() == "parameter_list") {
        f.params = collect_matching(pl, |c| {
            ["parameter_declaration", "formal_parameter"].contains(&c.kind())
        })
        .into_iter()
        .filter_map(|c| {
            let raw = cx.trim(c);
            if raw == "void" || raw.is_empty() {
                return None;
            }
            let (ty, pn) = split_c_decl(raw);
            (!pn.is_empty()).then(|| param_new(pn, ty, None, cx.span(c)))
        })
        .collect();
    }
    if let Some(b) = find_first(n, |c| c.kind() == "compound_statement") {
        f.body = lower_block(cx, b, d + 1);
    }
    f
}

fn split_c_decl(raw: &str) -> (Option<String>, String) {
    let lhs = raw
        .split('=')
        .next()
        .unwrap_or(raw)
        .trim()
        .trim_end_matches(';')
        .trim();
    let (before, arr) = match lhs.find('[') {
        Some(i) => (&lhs[..i], &lhs[i..]),
        None => (lhs, ""),
    };
    let t = before.trim();
    let sp = t
        .rfind(|c: char| !(c.is_alphanumeric() || c == '_'))
        .map(|i| i + 1)
        .unwrap_or(0);
    let ty = format!("{}{arr}", t[..sp].trim()).trim().to_string();
    ((!ty.is_empty()).then_some(ty), t[sp..].trim().into())
}

fn lower_block(cx: Ctx<'_>, n: NodeRef<'_, '_>, d: usize) -> Vec<HirStmt> {
    if d >= MAX_DEPTH {
        return Vec::new();
    }
    flatten_kinds(n, BLK_SPINE)
        .into_iter()
        .filter(|c| !["{", "}", ";"].contains(&c.kind()))
        .flat_map(|c| lower_stmt(cx, c, d + 1))
        .collect()
}

fn lower_stmt(cx: Ctx<'_>, n: NodeRef<'_, '_>, d: usize) -> Vec<HirStmt> {
    if d >= MAX_DEPTH || ["", ";"].contains(&cx.trim(n)) {
        return Vec::new();
    }
    let (span, text) = (cx.span(n), cx.trim(n));
    match n.kind() {
        "compound_statement" => vec![HirStmt::Block {
            stmts: lower_block(cx, n, d + 1),
            span,
        }],
        "expression_statement"
        | "coroutine_expression_statement"
        | "top_level_expression_statement"
        | "unresolved_macro_invocation" => {
            if let Some(expr_node) = n.children().find(|c| {
                let t = cx.trim(*c);
                !t.is_empty() && t != ";"
            }) {
                vec![assign_or_expr(lower_expr(cx, expr_node, d + 1))]
            } else {
                Vec::new()
            }
        }
        "declaration" => lower_decl(cx, n, d + 1),
        "if_statement" | "unmatched_if_statement" | "selection_statement"
            if text.starts_with("if") =>
        {
            vec![lower_paren_if(
                cx,
                n,
                |c| lower_expr(cx, c, d + 1),
                |c| lower_stmt(cx, c, d + 1),
            )]
        }
        "switch_statement" | "selection_statement" if text.starts_with("switch") => {
            vec![lower_c_switch(
                cx,
                n,
                |c| c.kind().contains("case"),
                true,
                |c| lower_expr(cx, c, d + 1),
                |c| lower_stmt(cx, c, d + 1),
            )]
        }
        "for_statement" | "unmatched_for_statement" | "iteration_statement"
            if text.starts_with("for") =>
        {
            vec![loop_new(
                None,
                None,
                None,
                n.children()
                    .last()
                    .map(|b| lower_stmt(cx, b, d + 1))
                    .unwrap_or_default(),
                false,
                span,
            )]
        }
        "while_statement"
        | "unmatched_while_statement"
        | "do_statement"
        | "iteration_statement" => vec![lower_paren_while(
            cx,
            n,
            text.starts_with("do"),
            "compound_statement",
            |c| lower_expr(cx, c, d + 1),
            |c| lower_stmt(cx, c, d + 1),
        )],
        "try_statement" => vec![lower_try(cx, n, d + 1)],
        "return_statement" => vec![HirStmt::Return {
            value: n
                .children()
                .find(|c| !["return", ";"].contains(&cx.trim(*c)))
                .map(|c| lower_expr(cx, c, d + 1)),
            span,
        }],
        "throw_statement" => vec![HirStmt::Throw {
            value: n
                .children()
                .find(|c| !["throw", ";"].contains(&cx.trim(*c)))
                .map(|c| lower_expr(cx, c, d + 1)),
            span,
        }],
        "break_statement" => vec![HirStmt::Break { label: None, span }],
        "continue_statement" => vec![HirStmt::Continue { label: None, span }],
        _ => vec![assign_or_expr(lower_expr(cx, n, d + 1))],
    }
}

fn lower_decl(cx: Ctx<'_>, n: NodeRef<'_, '_>, d: usize) -> Vec<HirStmt> {
    let raw = cx.trim(n);
    let is_const = raw.contains("const ") || raw.contains("constexpr ");
    let base = n
        .children()
        .find(|c| c.kind().contains("specifier"))
        .map(|c| cx.trim(c))
        .unwrap_or("");
    let mut out: Vec<_> = collect_matching(n, |c| c.kind() == "init_declarator")
        .into_iter()
        .filter_map(|c| {
            let ck = cx.kids(c);
            let (ty, name) = split_c_decl(&format!("{base} {}", cx.trim(*ck.first()?)));
            let init = ck
                .iter()
                .position(|x| cx.trim(*x) == "=")
                .and_then(|i| ck.get(i + 1).copied())
                .or_else(|| {
                    ck.iter()
                        .find(|x| x.kind() == "optional_initializer")
                        .and_then(|o| {
                            find_first(*o, |x| x.kind() == "initializer_value")
                                .or_else(|| o.children().nth(1))
                        })
                })
                .map(|e| lower_expr(cx, e, d + 1));
            (!name.is_empty()).then(|| HirStmt::VarDecl {
                target: HirTarget::Ident(name),
                ty,
                init,
                is_const,
                span: cx.span(c),
            })
        })
        .collect();
    if out.is_empty() {
        let (ty, name) = split_c_decl(raw);
        if !name.is_empty() {
            out.push(HirStmt::VarDecl {
                target: HirTarget::Ident(name),
                ty,
                init: None,
                is_const,
                span: cx.span(n),
            });
        }
    }
    out
}

fn lower_try(cx: Ctx<'_>, n: NodeRef<'_, '_>, d: usize) -> HirStmt {
    let body = cx
        .child(n, "compound_statement")
        .map(|b| lower_block(cx, b, d + 1))
        .unwrap_or_default();
    let catches = collect_matching(n, |c| c.kind() == "catch_clause")
        .into_iter()
        .map(|c| HirCatch {
            var_name: None,
            ty: None,
            body: find_first(c, |x| x.kind() == "compound_statement")
                .map(|b| lower_block(cx, b, d + 1))
                .unwrap_or_default(),
            span: cx.span(c),
        })
        .collect();
    HirStmt::Try {
        body,
        catches,
        finally: Vec::new(),
        span: cx.span(n),
    }
}

fn lower_expr(cx: Ctx<'_>, n: NodeRef<'_, '_>, d: usize) -> HirExpr {
    let (span, text) = (cx.span(n), cx.trim(n));
    if d >= MAX_DEPTH || text.is_empty() {
        return raw_e(text, span);
    }
    let (kind, kids) = (n.kind(), cx.non_empty_kids(n));
    if kids.len() == 2 && cx.trim(kids[1]) == ";" {
        return lower_expr(cx, kids[0], d + 1);
    }
    let ap = |c: NodeRef<'_, '_>| ["assignment_expression", "expression"].contains(&c.kind());
    if kind.contains("string")
        && let Some(s) = unescape_string(cx.lang, text)
    {
        return lit_e(HirLiteral::Str(s), span);
    }
    if ["identifier", "ordinary_identifier"].contains(&kind) {
        return cx.lit_or_id(n);
    }
    if kind.contains("lambda") {
        return HirExpr::Closure {
            params: Vec::new(),
            body: find_first(n, |c| c.kind() == "compound_statement")
                .map(|b| lower_block(cx, b, d + 1))
                .unwrap_or_default(),
            is_async: false,
            span,
        };
    }
    if text.starts_with("sizeof") && kids.len() >= 2 {
        let arg = kids
            .iter()
            .rev()
            .find(|c| cx.trim(**c) != ")")
            .copied()
            .unwrap_or(kids[1]);
        return call_e(
            id_e("sizeof", span),
            vec![pos_arg(lower_expr(cx, arg, d + 1))],
            false,
            false,
            span,
        );
    }
    if kids.len() >= 2 && cx.trim(kids[0]) == "new" {
        let args = kids[2..]
            .iter()
            .flat_map(|a| collect_pos_args(cx, *a, ap, |e| lower_expr(cx, e, d + 1)))
            .collect();
        return call_e(lower_expr(cx, kids[1], d + 1), args, true, false, span);
    }
    if kids.len() >= 2 && cx.trim(kids[0]) == "delete" {
        return call_e(
            id_e("delete", span),
            vec![pos_arg(lower_expr(cx, *kids.last().unwrap(), d + 1))],
            false,
            false,
            span,
        );
    }
    if kind.contains("cast") && kids.len() >= 4 && cx.trim(kids[0]) == "(" {
        return HirExpr::Cast {
            expr: Box::new(lower_expr(cx, *kids.last().unwrap(), d + 1)),
            ty: cx.trim(kids[1]).into(),
            span,
        };
    }
    if kind == "call_expression" && !kids.is_empty() {
        let args = kids[1..]
            .iter()
            .flat_map(|k| collect_pos_args(cx, *k, ap, |e| lower_expr(cx, e, d + 1)))
            .collect();
        return call_e(lower_expr(cx, kids[0], d + 1), args, false, false, span);
    }
    if [
        "field_expression",
        "subscript_expression",
        "postfix_expression",
    ]
    .contains(&kind)
        && kids.len() >= 3
    {
        match cx.trim(kids[1]) {
            "(" => {
                return call_e(
                    lower_expr(cx, kids[0], d + 1),
                    kids[2..kids.len() - 1]
                        .iter()
                        .flat_map(|k| collect_pos_args(cx, *k, ap, |e| lower_expr(cx, e, d + 1)))
                        .collect(),
                    false,
                    false,
                    span,
                );
            }
            "." | "->" => {
                return fld_e(
                    lower_expr(cx, kids[0], d + 1),
                    cx.trim(kids[2]).into(),
                    false,
                    span,
                );
            }
            "[" => {
                return idx_e(
                    lower_expr(cx, kids[0], d + 1),
                    lower_expr(cx, kids[2], d + 1),
                    false,
                    span,
                );
            }
            _ => {}
        }
    }
    if kind.contains("initializer_list") || (text.starts_with('{') && text.ends_with('}')) {
        return HirExpr::List {
            elements: kids
                .iter()
                .filter(|c| !["{", "}", ",", ""].contains(&cx.trim(**c)))
                .map(|c| lower_expr(cx, *c, d + 1))
                .collect(),
            span,
        };
    }
    if kids.len() == 2 {
        match cx.trim(kids[0]) {
            "&" => {
                return HirExpr::AddressOf {
                    expr: Box::new(lower_expr(cx, kids[1], d + 1)),
                    span,
                };
            }
            "*" => {
                return HirExpr::Deref {
                    expr: Box::new(lower_expr(cx, kids[1], d + 1)),
                    span,
                };
            }
            _ => {}
        }
    }
    if kids.len() == 3 && [".", "->"].contains(&cx.trim(kids[1])) {
        return fld_e(
            lower_expr(cx, kids[0], d + 1),
            cx.trim(kids[2]).into(),
            false,
            span,
        );
    }
    lower_common_expr(cx, &kids, text, span, |c| lower_expr(cx, c, d + 1))
}
