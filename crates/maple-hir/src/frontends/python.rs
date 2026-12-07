//! Python CST -> HIR frontend.

use ironoak::{NodeRef, Tree};

use super::{
    Ctx, MAX_DEPTH, bin_e, call_e, class_new, collect_const_from_decl, collect_matching, expr_stmt,
    expr_to_target, field_new, find_first, flatten_kinds, fld_e, fn_new, id_e, idx_e,
    is_test_annotation, lit_e, loop_new, lower_common_expr, param_new, parse_assign_op,
    parse_bin_op, pos_arg, raw_e, un_e,
};
use crate::ir::{
    AssignOp, HirArg, HirCatch, HirClass, HirExpr, HirFile, HirFn, HirImport, HirLiteral, HirParam,
    HirStmt, HirSwitchArm, HirTarget, HirTemplatePart, Span, UnaryOp,
};
use crate::unescape::unescape_string;

const SPINE: &[&str] = &[
    "document",
    "statements",
    "small_statements",
    "statement",
    "suite",
    "strict_suite",
];
const TRIVIA: &[&str] = &["NEWLINE", "INDENT", "DEDENT", ";", "comment"];

pub fn lower(tree: &Tree<'_>, source: &str) -> HirFile {
    let cx = Ctx::new("python", source);
    let mut file = HirFile::new("python");
    for n in collect_nodes(tree.root()) {
        lower_top(cx, n, &mut file);
    }
    file
}

fn collect_nodes<'t, 'g>(root: NodeRef<'t, 'g>) -> Vec<NodeRef<'t, 'g>> {
    flatten_kinds(root, SPINE)
        .into_iter()
        .filter(|n| !TRIVIA.contains(&n.kind()))
        .collect()
}

fn lower_top(cx: Ctx<'_>, n: NodeRef<'_, '_>, file: &mut HirFile) {
    match n.kind() {
        "function_definition" => file.functions.push(lower_fn(cx, n, None, 0)),
        "class_definition" => file.classes.push(lower_class(cx, n, 0)),
        "simple_statement" => {
            if let Some(imp) = try_lower_import(cx, n) {
                file.imports.push(imp);
                return;
            }
            for s in lower_stmt(cx, n, 0) {
                match &s {
                    HirStmt::VarDecl {
                        target,
                        init,
                        is_const,
                        ..
                    } => {
                        collect_const_from_decl(target, init.as_ref(), *is_const, &mut file.consts);
                    }
                    HirStmt::Assign {
                        target: HirTarget::Ident(k),
                        op: AssignOp::Assign,
                        value: HirExpr::Lit { value, .. },
                        ..
                    } if k
                        .chars()
                        .all(|c| c.is_uppercase() || c == '_' || c.is_ascii_digit()) =>
                    {
                        file.consts.push((k.clone(), value.clone()));
                    }
                    _ => {}
                }
                file.top_stmts.push(s);
            }
        }
        _ => file.top_stmts.extend(lower_stmt(cx, n, 0)),
    }
}

fn decorators(cx: Ctx<'_>, n: NodeRef<'_, '_>) -> Vec<String> {
    n.children()
        .filter(|c| matches!(c.kind(), "decorators" | "decorator"))
        .flat_map(|c| {
            cx.text(c)
                .lines()
                .map(str::trim)
                .filter(|l| l.starts_with('@'))
                .map(str::to_string)
        })
        .collect()
}

fn lower_class(cx: Ctx<'_>, n: NodeRef<'_, '_>, d: usize) -> HirClass {
    let anns = decorators(cx, n);
    let name = cx
        .child(n, "name")
        .map(|c| cx.trim(c).to_string())
        .or_else(|| cx.find_id(n, "identifier"))
        .unwrap_or_default();
    let bases = cx
        .child(n, "arguments")
        .map(|args| {
            flatten_kinds(args, &["arguments", "argument"])
                .into_iter()
                .filter(|c| ![",", "(", ")"].contains(&c.kind()))
                .map(|c| cx.trim(c))
                .filter(|t| !t.is_empty() && !t.contains('='))
                .map(str::to_string)
                .collect()
        })
        .unwrap_or_default();
    let (mut fields, mut methods) = (Vec::new(), Vec::new());
    if let Some(suite) = find_first(n, |c| matches!(c.kind(), "suite" | "strict_suite")) {
        for item in collect_nodes(suite) {
            if item.kind() == "function_definition" {
                methods.push(lower_fn(cx, item, Some(&name), d + 1));
            } else {
                for stmt in lower_stmt(cx, item, d + 1) {
                    match stmt {
                        HirStmt::Assign {
                            target: HirTarget::Ident(k),
                            value,
                            span,
                            ..
                        } => {
                            let ic = k.chars().all(|c| c.is_uppercase() || c == '_');
                            fields.push(field_new(k, None, Some(value), ic, span));
                        }
                        HirStmt::VarDecl {
                            target: HirTarget::Ident(k),
                            ty,
                            init,
                            is_const,
                            span,
                        } => {
                            fields.push(field_new(k, ty, init, is_const, span));
                        }
                        _ => {}
                    }
                }
            }
        }
    }
    class_new(name, bases, anns, fields, methods, cx.span(n))
}

fn lower_fn(cx: Ctx<'_>, n: NodeRef<'_, '_>, cls: Option<&str>, d: usize) -> HirFn {
    let name = cx
        .child(n, "name")
        .map(|c| cx.trim(c).to_string())
        .or_else(|| cx.find_id(n, "identifier"))
        .unwrap_or_default();
    let mut f = fn_new(name, cls, cx.span(n));
    f.annotations = decorators(cx, n);
    f.is_async = cx.trim(n).starts_with("async ") || n.children().any(|c| cx.text(c) == "async");
    f.is_constructor = f.is_method && f.name == "__init__";
    f.is_test = f.name.starts_with("test_") || f.annotations.iter().any(|a| is_test_annotation(a));
    if let Some(p) = find_first(n, |c| c.kind() == "parameters") {
        f.params = collect_params(cx, p, d + 1);
    }
    f.return_ty = find_first(n, |c| c.kind() == "function_tail").and_then(|t| {
        let rt = cx.text(t).split_once("->")?.1.split_once(':')?.0.trim();
        (!rt.is_empty()).then(|| rt.to_string())
    });
    if let Some(s) = find_first(n, |c| matches!(c.kind(), "suite" | "strict_suite")) {
        f.body = lower_suite(cx, s, d + 1);
    }
    f
}

fn collect_params(cx: Ctx<'_>, pn: NodeRef<'_, '_>, d: usize) -> Vec<HirParam> {
    const PK: &[&str] = &[
        "parameter",
        "positional_only_parameter",
        "variadic_parameter",
    ];
    collect_matching(pn, |n| PK.contains(&n.kind()))
        .into_iter()
        .filter_map(|c| {
            let id = cx.find_id(c, "identifier")?;
            let ty = cx.text(c).split_once(':').and_then(|(_, r)| {
                let t = r.split('=').next().unwrap_or(r).trim();
                (!t.is_empty()).then(|| t.to_string())
            });
            let kids = cx.kids(c);
            let def = kids
                .iter()
                .position(|k| cx.trim(*k) == "=")
                .and_then(|i| kids.get(i + 1))
                .map(|e| lower_expr(cx, *e, d + 1));
            Some(param_new(id, ty, def, cx.span(c)))
        })
        .collect()
}

fn try_lower_import(cx: Ctx<'_>, n: NodeRef<'_, '_>) -> Option<HirImport> {
    let raw = cx.trim(n);
    let split_as = |p: &str| match p.split_once(" as ") {
        Some((a, b)) => (a.trim().into(), Some(b.trim().into())),
        None => (p.into(), None),
    };
    if let Some(rest) = raw.strip_prefix("from ") {
        let (m, np) = rest.split_once(" import ")?;
        let names = np
            .trim()
            .trim_matches(['(', ')'])
            .split(',')
            .map(str::trim)
            .filter(|p| !p.is_empty())
            .map(split_as)
            .collect();
        return Some(HirImport {
            module: m.trim().into(),
            names,
            span: cx.span(n),
        });
    }
    let names: Vec<_> = raw
        .strip_prefix("import ")?
        .split(',')
        .map(str::trim)
        .filter(|p| !p.is_empty())
        .map(split_as)
        .collect();
    Some(HirImport {
        module: names.first().map(|(m, _)| m.clone()).unwrap_or_default(),
        names,
        span: cx.span(n),
    })
}

fn lower_suite(cx: Ctx<'_>, n: NodeRef<'_, '_>, d: usize) -> Vec<HirStmt> {
    if d >= MAX_DEPTH {
        return Vec::new();
    }
    collect_nodes(n)
        .into_iter()
        .flat_map(|c| lower_stmt(cx, c, d + 1))
        .collect()
}

fn lower_stmt(cx: Ctx<'_>, n: NodeRef<'_, '_>, d: usize) -> Vec<HirStmt> {
    if d >= MAX_DEPTH {
        return Vec::new();
    }
    let span = cx.span(n);
    match n.kind() {
        "function_definition" => vec![HirStmt::LocalFn(lower_fn(cx, n, None, d + 1))],
        "class_definition" => lower_class(cx, n, d + 1)
            .methods
            .into_iter()
            .map(HirStmt::LocalFn)
            .collect(),
        "if_statement" => vec![lower_if(cx, n, d + 1)],
        "while_statement" => {
            let kids = cx.kids(n);
            let cond = kids.get(1).map(|c| lower_expr(cx, *c, d + 1));
            let body = kids
                .iter()
                .find(|c| matches!(c.kind(), "suite" | "strict_suite"))
                .map(|s| lower_suite(cx, *s, d + 1))
                .unwrap_or_default();
            vec![loop_new(cond, None, None, body, false, span)]
        }
        "for_statement" => {
            let kids = cx.kids(n);
            let i = kids.iter().position(|c| cx.trim(*c) == "in").unwrap_or(2);
            let iv = kids
                .get(i.saturating_sub(1))
                .map(|c| expr_to_target(lower_expr(cx, *c, d + 1)));
            let ie = kids.get(i + 1).map(|c| lower_expr(cx, *c, d + 1));
            let body = kids
                .iter()
                .find(|c| matches!(c.kind(), "suite" | "strict_suite"))
                .map(|s| lower_suite(cx, *s, d + 1))
                .unwrap_or_default();
            vec![loop_new(None, iv, ie, body, false, span)]
        }
        "with_statement" => lower_with(cx, n, d + 1),
        "try_statement" => vec![lower_try(cx, n, d + 1)],
        "match_statement" => vec![lower_match(cx, n, d + 1)],
        "assignment" => vec![lower_assign(cx, n, d + 1)],
        "simple_statement" => lower_simple(cx, n, d + 1),
        "delete_statement" => {
            let args = n
                .children()
                .filter(|c| !["del", ","].contains(&cx.trim(*c)))
                .map(|c| pos_arg(lower_expr(cx, c, d + 1)))
                .collect();
            vec![expr_stmt(call_e(
                id_e("del", span),
                args,
                false,
                false,
                span,
            ))]
        }
        k if SPINE.contains(&k) => lower_suite(cx, n, d + 1),
        _ if ["", "pass", ";"].contains(&cx.trim(n)) => Vec::new(),
        _ => vec![expr_stmt(lower_expr(cx, n, d + 1))],
    }
}

fn lower_simple(cx: Ctx<'_>, n: NodeRef<'_, '_>, d: usize) -> Vec<HirStmt> {
    let (span, kids) = (cx.span(n), cx.kids(n));
    match kids.first().map(|c| cx.trim(*c)).unwrap_or("") {
        "pass" | "global" | "nonlocal" | "import" | "from" => Vec::new(),
        "break" => vec![HirStmt::Break { label: None, span }],
        "continue" => vec![HirStmt::Continue { label: None, span }],
        "return" => vec![HirStmt::Return {
            value: kids.get(1).map(|c| lower_expr(cx, *c, d + 1)),
            span,
        }],
        "raise" => vec![HirStmt::Throw {
            value: kids.get(1).map(|c| lower_expr(cx, *c, d + 1)),
            span,
        }],
        "assert" => {
            let cond = kids
                .get(1)
                .map(|c| lower_expr(cx, *c, d + 1))
                .unwrap_or(lit_e(HirLiteral::Bool(true), span));
            let msg = kids.get(3).map(|c| lower_expr(cx, *c, d + 1));
            vec![HirStmt::If {
                cond: un_e(UnaryOp::Not, cond, span),
                then_body: vec![HirStmt::Throw { value: msg, span }],
                else_body: Vec::new(),
                span,
            }]
        }
        _ if kids.len() == 1 && kids[0].kind() == "assignment" => {
            vec![lower_assign(cx, kids[0], d + 1)]
        }
        _ => vec![expr_stmt(lower_expr(cx, n, d + 1))],
    }
}

fn lower_assign(cx: Ctx<'_>, n: NodeRef<'_, '_>, d: usize) -> HirStmt {
    let (span, kids) = (cx.span(n), cx.kids(n));
    let target = kids
        .first()
        .map(|k| expr_to_target(lower_expr(cx, *k, d + 1)))
        .unwrap_or(HirTarget::Wildcard);
    if kids.len() >= 2 && cx.trim(kids[1]) == ":" {
        let ty = kids.get(2).map(|c| cx.trim(*c).to_string());
        let init = kids
            .iter()
            .position(|c| cx.trim(*c) == "=")
            .and_then(|i| kids.get(i + 1))
            .map(|e| lower_expr(cx, *e, d + 1));
        return HirStmt::VarDecl {
            target,
            ty,
            init,
            is_const: false,
            span,
        };
    }
    let op = kids
        .get(1)
        .and_then(|c| parse_assign_op(cx.trim(*c)))
        .unwrap_or(AssignOp::Assign);
    let value = kids
        .last()
        .map(|e| lower_expr(cx, *e, d + 1))
        .unwrap_or(lit_e(HirLiteral::Null, span));
    HirStmt::Assign {
        target,
        op,
        value,
        span,
    }
}

fn lower_if(cx: Ctx<'_>, n: NodeRef<'_, '_>, d: usize) -> HirStmt {
    let (span, kids) = (cx.span(n), cx.kids(n));
    let cond = kids
        .get(1)
        .map(|c| lower_expr(cx, *c, d + 1))
        .unwrap_or(lit_e(HirLiteral::Bool(true), span));
    let then_body = kids
        .iter()
        .find(|c| matches!(c.kind(), "suite" | "strict_suite"))
        .map(|s| lower_suite(cx, *s, d + 1))
        .unwrap_or_default();
    let mut else_body = cx
        .child(n, "else_clause")
        .and_then(|e| find_first(e, |c| matches!(c.kind(), "suite" | "strict_suite")))
        .map(|s| lower_suite(cx, s, d + 1))
        .unwrap_or_default();
    if let Some(elifs) = cx.child(n, "elif_clauses") {
        let mut clauses = Vec::new();
        collect_elifs(cx, elifs, &mut clauses, d + 1);
        for (ec, eb, es) in clauses.into_iter().rev() {
            else_body = vec![HirStmt::If {
                cond: ec,
                then_body: eb,
                else_body,
                span: es,
            }];
        }
    }
    HirStmt::If {
        cond,
        then_body,
        else_body,
        span,
    }
}

fn collect_elifs(
    cx: Ctx<'_>,
    n: NodeRef<'_, '_>,
    out: &mut Vec<(HirExpr, Vec<HirStmt>, Span)>,
    d: usize,
) {
    let kids = cx.kids(n);
    if kids.len() >= 5 && kids[0].kind() == "elif_clauses" {
        collect_elifs(cx, kids[0], out, d);
        out.push((
            lower_expr(cx, kids[2], d + 1),
            lower_suite(cx, kids[4], d + 1),
            cx.span(n),
        ));
    }
}

fn lower_with(cx: Ctx<'_>, n: NodeRef<'_, '_>, d: usize) -> Vec<HirStmt> {
    let mut out = Vec::new();
    for item in collect_matching(n, |c| c.kind() == "with_item") {
        let kids = cx.kids(item);
        if let Some(&first) = kids.first() {
            let e = lower_expr(cx, first, d + 1);
            if kids.len() >= 3 && cx.trim(kids[1]) == "as" {
                out.push(HirStmt::VarDecl {
                    target: expr_to_target(lower_expr(cx, kids[2], d + 1)),
                    ty: None,
                    init: Some(e),
                    is_const: false,
                    span: cx.span(item),
                });
            } else {
                out.push(expr_stmt(e));
            }
        }
    }
    if let Some(s) = n
        .children()
        .find(|c| matches!(c.kind(), "suite" | "strict_suite"))
    {
        out.extend(lower_suite(cx, s, d + 1));
    }
    out
}

fn lower_try(cx: Ctx<'_>, n: NodeRef<'_, '_>, d: usize) -> HirStmt {
    let body = n
        .children()
        .find(|c| matches!(c.kind(), "suite" | "strict_suite"))
        .map(|s| lower_suite(cx, s, d + 1))
        .unwrap_or_default();
    let mut catches = Vec::new();
    if let Some(ecs) = cx.child(n, "except_clauses") {
        for ec in flatten_kinds(ecs, &["except_clauses"])
            .into_iter()
            .filter(|c| c.kind() == "except_clause")
        {
            let kids = cx.kids(ec);
            let var_name = kids
                .iter()
                .position(|c| cx.trim(*c) == "as")
                .and_then(|i| kids.get(i + 1))
                .map(|c| cx.trim(*c).to_string());
            let ty = kids
                .get(1)
                .map(|c| cx.trim(*c).to_string())
                .filter(|t| t != ":" && t != "*");
            let cbody = kids
                .iter()
                .find(|c| matches!(c.kind(), "suite" | "strict_suite"))
                .map(|s| lower_suite(cx, *s, d + 1))
                .unwrap_or_default();
            catches.push(HirCatch {
                var_name,
                ty,
                body: cbody,
                span: cx.span(ec),
            });
        }
    }
    if let Some(be) = cx.child(n, "bare_except") {
        let cbody = find_first(be, |c| matches!(c.kind(), "suite" | "strict_suite"))
            .map(|s| lower_suite(cx, s, d + 1))
            .unwrap_or_default();
        catches.push(HirCatch {
            var_name: None,
            ty: None,
            body: cbody,
            span: cx.span(be),
        });
    }
    let finally = cx
        .child(n, "finally_clause")
        .and_then(|fc| find_first(fc, |c| matches!(c.kind(), "suite" | "strict_suite")))
        .map(|s| lower_suite(cx, s, d + 1))
        .unwrap_or_default();
    HirStmt::Try {
        body,
        catches,
        finally,
        span: cx.span(n),
    }
}

fn lower_match(cx: Ctx<'_>, n: NodeRef<'_, '_>, d: usize) -> HirStmt {
    let span = cx.span(n);
    let scrutinee = cx
        .child(n, "match_subject")
        .or_else(|| cx.child(n, "call_postfix"))
        .map(|c| lower_expr(cx, c, d + 1))
        .unwrap_or(lit_e(HirLiteral::Null, span));
    let (mut arms, mut default) = (Vec::new(), Vec::new());
    if let Some(cases) = cx.child(n, "match_cases") {
        for c in flatten_kinds(cases, &["match_cases"])
            .into_iter()
            .filter(|x| x.kind() == "case_clause")
        {
            let body = find_first(c, |x| matches!(x.kind(), "suite" | "strict_suite"))
                .map(|s| lower_suite(cx, s, d + 1))
                .unwrap_or_default();
            let Some(pn) = cx.child(c, "patterns") else {
                continue;
            };
            if cx.trim(pn) == "_" {
                default = body;
            } else {
                arms.push(HirSwitchArm {
                    patterns: vec![cx.lit_or_id(pn)],
                    body,
                    falls_through: false,
                    span: cx.span(c),
                });
            }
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
    let kids = cx.non_empty_kids(n);
    match n.kind() {
        "formatted_string" => return lower_fstring(cx, n, d + 1),
        "adjacent_text_strings" | "adjacent_bytes_strings" => return lower_adjacent(cx, n, d + 1),
        "string" | "bytes_string" => {
            if let Some(s) = unescape_string("python", text) {
                return lit_e(HirLiteral::Str(s), span);
            }
        }
        "identifier" | "name" | "expr_name" | "non_soft_name" => return cx.lit_or_id(n),
        "lambda_expression" | "lambda_nocond" => return lower_lambda(cx, n, d + 1),
        "named_expression" | "stmt_named_expr" if kids.len() == 3 && cx.trim(kids[1]) == ":=" => {
            return HirExpr::AssignExpr {
                target: expr_to_target(lower_expr(cx, kids[0], d + 1)),
                op: AssignOp::Assign,
                value: Box::new(lower_expr(cx, kids[2], d + 1)),
                span,
            };
        }
        "postfix" | "stmt_postfix" | "soft_stmt_postfix" | "call_postfix" | "target"
            if kids.len() >= 3 =>
        {
            match cx.trim(kids[1]) {
                "." => {
                    return fld_e(
                        lower_expr(cx, kids[0], d + 1),
                        cx.trim(kids[2]).into(),
                        false,
                        span,
                    );
                }
                "(" => {
                    let mut args = Vec::new();
                    for &k in &kids[2..kids.len() - 1] {
                        collect_call_args(cx, k, &mut args, d + 1);
                    }
                    return call_e(lower_expr(cx, kids[0], d + 1), args, false, false, span);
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
        "atom" | "stmt_atom" | "soft_stmt_atom" | "non_soft_atom" => {
            if let Some(e) = try_lower_atom(cx, n, &kids, span, d + 1) {
                return e;
            }
        }
        "expression" | "stmt_expr" if kids.len() == 5 && cx.trim(kids[1]) == "if" => {
            return HirExpr::Ternary {
                then_expr: Box::new(lower_expr(cx, kids[0], d + 1)),
                cond: Box::new(lower_expr(cx, kids[2], d + 1)),
                else_expr: Box::new(lower_expr(cx, kids[4], d + 1)),
                span,
            };
        }
        _ => {}
    }
    if kids.len() == 2 && cx.trim(kids[0]) == "await" {
        return lower_expr(cx, kids[1], d + 1);
    }
    if kids.len() == 4
        && let Some(op) = parse_bin_op(&format!("{} {}", cx.trim(kids[1]), cx.trim(kids[2])))
    {
        return bin_e(
            op,
            lower_expr(cx, kids[0], d + 1),
            lower_expr(cx, kids[3], d + 1),
            span,
        );
    }
    lower_common_expr(cx, &kids, text, span, |c| lower_expr(cx, c, d + 1))
}

fn collect_call_args(cx: Ctx<'_>, n: NodeRef<'_, '_>, out: &mut Vec<HirArg>, d: usize) {
    if n.kind() == "arguments" {
        for c in flatten_kinds(n, &["arguments"])
            .into_iter()
            .filter(|x| x.kind() != ",")
        {
            collect_call_args(cx, c, out, d);
        }
        return;
    }
    let kids = cx.kids(n);
    if kids.len() >= 3 && cx.trim(kids[1]) == "=" {
        out.push(HirArg {
            name: Some(cx.trim(kids[0]).into()),
            value: lower_expr(cx, kids[2], d + 1),
            is_spread: false,
        });
    } else if kids.len() == 2 && ["*", "**"].contains(&cx.trim(kids[0])) {
        out.push(HirArg {
            name: None,
            value: lower_expr(cx, kids[1], d + 1),
            is_spread: true,
        });
    } else {
        out.push(pos_arg(lower_expr(cx, n, d + 1)));
    }
}

fn try_lower_atom(
    cx: Ctx<'_>,
    n: NodeRef<'_, '_>,
    kids: &[NodeRef<'_, '_>],
    span: Span,
    d: usize,
) -> Option<HirExpr> {
    match cx.trim(*kids.first()?) {
        "(" if kids.len() == 2 => Some(HirExpr::List {
            elements: Vec::new(),
            span,
        }),
        "(" if kids[1].kind() == "tuple_items" => Some(HirExpr::List {
            elements: flatten_kinds(kids[1], &["tuple_items", "tuple_suffix"])
                .into_iter()
                .filter(|c| cx.trim(*c) != ",")
                .map(|c| lower_expr(cx, c, d))
                .collect(),
            span,
        }),
        "(" => Some(lower_expr(cx, kids[1], d)),
        "[" if find_first(n, |c| c.kind().contains("comprehension")).is_some() => {
            Some(HirExpr::List {
                elements: vec![
                    kids.get(1)
                        .map(|c| lower_expr(cx, *c, d))
                        .unwrap_or_else(|| raw_e(cx.text(n), span)),
                ],
                span,
            })
        }
        "[" => Some(HirExpr::List {
            elements: kids[1..kids.len().saturating_sub(1)]
                .iter()
                .flat_map(|&k| {
                    flatten_kinds(
                        k,
                        &[
                            "list_item",
                            "items",
                            "starred_expressions",
                            "starred_expressions_tail",
                        ],
                    )
                })
                .filter(|c| ![",", ""].contains(&cx.trim(*c)))
                .map(|c| lower_expr(cx, c, d))
                .collect(),
            span,
        }),
        "{" => {
            if let Some(dn) = find_first(n, |c| c.kind() == "dict_items") {
                let entries = flatten_kinds(dn, &["dict_items"])
                    .into_iter()
                    .filter(|c| c.kind() == "dict_entry")
                    .filter_map(|e| {
                        let ek = cx.kids(e);
                        if ek.len() >= 3 && cx.trim(ek[1]) == ":" {
                            Some((Some(lower_expr(cx, ek[0], d)), lower_expr(cx, ek[2], d)))
                        } else if ek.len() == 2 && cx.trim(ek[0]) == "**" {
                            Some((None, lower_expr(cx, ek[1], d)))
                        } else {
                            None
                        }
                    })
                    .collect();
                return Some(HirExpr::Map { entries, span });
            }
            if let Some(sn) = find_first(n, |c| c.kind() == "set_items") {
                let elements = flatten_kinds(sn, &["set_items"])
                    .into_iter()
                    .filter(|c| cx.trim(*c) != ",")
                    .map(|c| lower_expr(cx, c, d))
                    .collect();
                return Some(HirExpr::List { elements, span });
            }
            Some(HirExpr::Map {
                entries: Vec::new(),
                span,
            })
        }
        _ => None,
    }
}

fn lower_lambda(cx: Ctx<'_>, n: NodeRef<'_, '_>, d: usize) -> HirExpr {
    let span = cx.span(n);
    let params = cx
        .child(n, "lambda_parameters")
        .map(|p| {
            flatten_kinds(p, &["lambda_parameters", "lambda_parameter_item"])
                .into_iter()
                .filter(|c| ["identifier", "name"].contains(&c.kind()))
                .map(|c| param_new(cx.trim(c).into(), None, None, cx.span(c)))
                .collect()
        })
        .unwrap_or_default();
    let val = n
        .children()
        .last()
        .map(|c| lower_expr(cx, c, d))
        .unwrap_or(lit_e(HirLiteral::Null, span));
    HirExpr::Closure {
        params,
        body: vec![HirStmt::Return {
            value: Some(val),
            span,
        }],
        is_async: false,
        span,
    }
}

fn lower_fstring(cx: Ctx<'_>, n: NodeRef<'_, '_>, d: usize) -> HirExpr {
    let mut parts = Vec::new();
    for p in flatten_kinds(
        n,
        &[
            "formatted_string",
            "formatted_string_parts",
            "formatted_string_part",
        ],
    ) {
        if p.kind() == "formatted_field" {
            if let Some(e) = find_first(p, |c| c.kind() == "formatted_field_expression") {
                parts.push(HirTemplatePart::Expr(lower_expr(cx, e, d)));
            }
        } else if p.kind().contains("text") && !cx.text(p).is_empty() {
            parts.push(HirTemplatePart::Literal(cx.text(p).into()));
        }
    }
    HirExpr::Template {
        parts,
        span: cx.span(n),
    }
}

fn lower_adjacent(cx: Ctx<'_>, n: NodeRef<'_, '_>, d: usize) -> HirExpr {
    let (span, mut parts, mut all_lit) = (cx.span(n), Vec::new(), true);
    for c in flatten_kinds(n, &["adjacent_text_strings", "adjacent_bytes_strings"]) {
        if c.kind() == "formatted_string" {
            all_lit = false;
            if let HirExpr::Template { parts: sub, .. } = lower_fstring(cx, c, d) {
                parts.extend(sub);
            }
        } else if let Some(s) = unescape_string("python", cx.text(c)) {
            parts.push(HirTemplatePart::Literal(s));
        }
    }
    if all_lit {
        let s: String = parts
            .into_iter()
            .filter_map(|p| match p {
                HirTemplatePart::Literal(s) => Some(s),
                _ => None,
            })
            .collect();
        lit_e(HirLiteral::Str(s), span)
    } else {
        HirExpr::Template { parts, span }
    }
}
