//! Go CST -> HIR frontend.

use ironoak::{NodeRef, Tree};

use super::{
    Ctx, MAX_DEPTH, call_e, class_new, collect_const_from_decl, collect_matching, collect_pos_args,
    expr_stmt, expr_to_target, field_new, find_first, flatten_kinds, fld_e, fn_new, idx_e, lit_e,
    loop_new, lower_common_expr, param_new, parse_assign_op, raw_e,
};
use crate::ir::{
    AssignOp, HirClass, HirExpr, HirFile, HirFn, HirImport, HirLiteral, HirParam, HirStmt,
    HirSwitchArm, HirTarget,
};
use crate::unescape::unescape_string;

const TOP_SPINE: &[&str] = &[
    "source_file",
    "top_level_items",
    "statements",
    "statement_list",
    "block",
    "import_specs",
];
const BLK_SPINE: &[&str] = &[
    "block",
    "statements",
    "statements_sep",
    "statements_open",
    "statement_list",
    "statement",
];

pub fn lower(tree: &Tree<'_>, source: &str) -> HirFile {
    let mut file = HirFile::new("go");
    walk_top(Ctx::new("go", source), tree.root(), &mut file);
    file
}

fn walk_top(cx: Ctx<'_>, n: NodeRef<'_, '_>, file: &mut HirFile) {
    let k = n.kind();
    if TOP_SPINE.contains(&k) {
        for c in flatten_kinds(n, TOP_SPINE) {
            walk_top(cx, c, file);
        }
        return;
    }
    match k {
        "import_spec" => {
            if let Some(imp) = lower_import(cx, n) {
                file.imports.push(imp);
            }
        }
        "function_declaration" => file.functions.push(lower_fn(cx, n, false, 0)),
        "method_declaration" => file.functions.push(lower_fn(cx, n, true, 0)),
        "type_spec" => {
            if let Some(cls) = lower_type_spec(cx, n) {
                file.classes.push(cls);
            }
        }
        "const_declaration" | "var_declaration" => {
            for s in lower_var_const(cx, n, k == "const_declaration", 0) {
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
        _ => {
            for c in n.children() {
                walk_top(cx, c, file);
            }
        }
    }
}

fn lower_import(cx: Ctx<'_>, n: NodeRef<'_, '_>) -> Option<HirImport> {
    let module = unescape_string("go", cx.text(find_first(n, |c| c.kind() == "string")?))?;
    let alias = cx.child(n, "identifier").map(|c| cx.trim(c).into());
    Some(HirImport {
        names: vec![(module.rsplit('/').next().unwrap_or(&module).into(), alias)],
        module,
        span: cx.span(n),
    })
}

fn lower_type_spec(cx: Ctx<'_>, n: NodeRef<'_, '_>) -> Option<HirClass> {
    let name = cx.trim(cx.child(n, "identifier")?).into();
    let fields = collect_matching(n, |c| c.kind() == "field_declaration")
        .into_iter()
        .filter_map(|c| {
            let kids = cx.kids(c);
            let id = kids.first().filter(|k| k.kind() == "identifier")?;
            Some(field_new(
                cx.trim(*id).into(),
                kids.get(1).map(|t| cx.trim(*t).into()),
                None,
                false,
                cx.span(c),
            ))
        })
        .collect();
    Some(class_new(
        name,
        Vec::new(),
        Vec::new(),
        fields,
        Vec::new(),
        cx.span(n),
    ))
}

fn lower_fn(cx: Ctx<'_>, n: NodeRef<'_, '_>, is_method: bool, d: usize) -> HirFn {
    let name = cx
        .child(n, "identifier")
        .map(|c| cx.trim(c).into())
        .unwrap_or_default();
    let recv = is_method
        .then(|| {
            cx.child(n, "receiver").and_then(|r| {
                find_first(r, |c| c.kind() == "qualified_type")
                    .or_else(|| find_first(r, |c| c.kind() == "identifier"))
                    .map(|c| cx.trim(c).trim_start_matches('*').to_string())
            })
        })
        .flatten();
    let mut f = fn_new(name, recv.as_deref(), cx.span(n));
    f.is_method = is_method;
    f.is_test =
        f.name.starts_with("Test") || f.name.starts_with("Benchmark") || f.name.starts_with("Fuzz");
    if let Some(p) = cx.child(n, "parameter_list") {
        f.params = collect_params(cx, p);
    }
    f.return_ty = cx
        .child(n, "optional_return_type")
        .map(|r| cx.trim(r).into())
        .filter(|t: &String| !t.is_empty());
    if let Some(b) = cx.child(n, "block") {
        f.body = lower_block(cx, b, d + 1);
    }
    f
}

fn collect_params(cx: Ctx<'_>, pl: NodeRef<'_, '_>) -> Vec<HirParam> {
    let mut out = Vec::new();
    for c in collect_matching(pl, |x| x.kind() == "parameter_declaration") {
        let kids = cx.kids(c);
        let ty = kids.last().map(|t| cx.trim(*t).to_string());
        for &k in &kids[..kids.len().saturating_sub(1)] {
            for id in flatten_kinds(k, &["identifier_list"])
                .into_iter()
                .filter(|x| x.kind() == "identifier")
            {
                out.push(param_new(cx.trim(id).into(), ty.clone(), None, cx.span(id)));
            }
        }
    }
    out
}

fn lower_block(cx: Ctx<'_>, n: NodeRef<'_, '_>, d: usize) -> Vec<HirStmt> {
    if d >= MAX_DEPTH {
        return Vec::new();
    }
    flatten_kinds(n, BLK_SPINE)
        .into_iter()
        .filter(|c| !["{", "}", ";", "newline_semicolon"].contains(&c.kind()))
        .flat_map(|c| lower_stmt(cx, c, d + 1))
        .collect()
}

fn lower_stmt(cx: Ctx<'_>, n: NodeRef<'_, '_>, d: usize) -> Vec<HirStmt> {
    if d >= MAX_DEPTH || ["", ";"].contains(&cx.trim(n)) {
        return Vec::new();
    }
    let (span, text) = (cx.span(n), cx.trim(n));
    match n.kind() {
        "block" => vec![HirStmt::Block {
            stmts: lower_block(cx, n, d + 1),
            span,
        }],
        "short_var_declaration" | "condition_short_var_declaration" => {
            vec![lower_short_var(cx, n, d + 1)]
        }
        "assignment_statement" | "condition_assignment_statement" => {
            let kids = cx.kids(n);
            let target = kids
                .first()
                .map(|k| lower_targets(cx, *k, d))
                .unwrap_or(HirTarget::Wildcard);
            let op = kids
                .get(1)
                .and_then(|o| parse_assign_op(cx.trim(*o)))
                .unwrap_or(AssignOp::Assign);
            let value = kids
                .get(2)
                .map(|k| lower_expr(cx, *k, d + 1))
                .unwrap_or(lit_e(HirLiteral::Null, span));
            vec![HirStmt::Assign {
                target,
                op,
                value,
                span,
            }]
        }
        "const_declaration" | "var_declaration" => {
            lower_var_const(cx, n, n.kind() == "const_declaration", d + 1)
        }
        "if_statement" => lower_if(cx, n, d + 1),
        "switch_statement" | "type_switch_statement" | "select_statement" => {
            vec![lower_switch(cx, n, d + 1)]
        }
        "for_statement" => vec![lower_for(cx, n, d + 1)],
        "defer_statement" | "go_statement" => vec![expr_stmt(
            n.children()
                .find(|c| !["defer", "go"].contains(&cx.trim(*c)))
                .map(|c| lower_expr(cx, c, d + 1))
                .unwrap_or_else(|| raw_e(text, span)),
        )],
        "return_statement" => vec![HirStmt::Return {
            value: n
                .children()
                .find(|c| cx.trim(*c) != "return")
                .map(|c| lower_expr(cx, c, d + 1)),
            span,
        }],
        "break_statement" => vec![HirStmt::Break { label: None, span }],
        "continue_statement" => vec![HirStmt::Continue { label: None, span }],
        "inc_dec_statement" => n
            .children()
            .next()
            .map(|l| {
                vec![HirStmt::Assign {
                    target: expr_to_target(lower_expr(cx, l, d + 1)),
                    op: if text.ends_with("--") {
                        AssignOp::SubAssign
                    } else {
                        AssignOp::AddAssign
                    },
                    value: lit_e(HirLiteral::Int(1), span),
                    span,
                }]
            })
            .unwrap_or_default(),
        _ => vec![expr_stmt(lower_expr(cx, n, d + 1))],
    }
}

fn lower_targets(cx: Ctx<'_>, n: NodeRef<'_, '_>, d: usize) -> HirTarget {
    let elems: Vec<_> = flatten_kinds(n, &["expression_list", "identifier_list", "unary_list"])
        .into_iter()
        .filter(|c| cx.trim(*c) != ",")
        .map(|c| expr_to_target(lower_expr(cx, c, d + 1)))
        .collect();
    match elems.len() {
        0 => HirTarget::Wildcard,
        1 => elems.into_iter().next().unwrap(),
        _ => HirTarget::Destructure(elems),
    }
}

fn lower_short_var(cx: Ctx<'_>, n: NodeRef<'_, '_>, d: usize) -> HirStmt {
    let kids = cx.kids(n);
    let sep = kids.iter().position(|c| cx.trim(*c) == ":=").unwrap_or(1);
    let lhs: Vec<_> = kids[..sep]
        .iter()
        .flat_map(|k| flatten_kinds(*k, &["expression_list", "identifier_list", "unary_list"]))
        .filter(|c| cx.trim(*c) != ",")
        .map(|c| expr_to_target(lower_expr(cx, c, d + 1)))
        .collect();
    let target = match lhs.len() {
        0 => HirTarget::Wildcard,
        1 => lhs.into_iter().next().unwrap(),
        _ => HirTarget::Destructure(lhs),
    };
    HirStmt::VarDecl {
        target,
        ty: None,
        init: kids.get(sep + 1).map(|k| lower_expr(cx, *k, d + 1)),
        is_const: false,
        span: cx.span(n),
    }
}

fn lower_var_const(cx: Ctx<'_>, n: NodeRef<'_, '_>, is_const: bool, d: usize) -> Vec<HirStmt> {
    collect_matching(n, |c| {
        ["var_spec", "const_spec", "constant_spec"].contains(&c.kind())
    })
    .into_iter()
    .map(|c| {
        let kids = cx.kids(c);
        let target = kids
            .first()
            .map(|k| lower_targets(cx, *k, d))
            .unwrap_or(HirTarget::Wildcard);
        let init = kids
            .iter()
            .position(|x| cx.trim(*x) == "=")
            .and_then(|i| kids.get(i + 1))
            .map(|e| lower_expr(cx, *e, d + 1));
        HirStmt::VarDecl {
            target,
            ty: None,
            init,
            is_const,
            span: cx.span(c),
        }
    })
    .collect()
}

fn lower_if(cx: Ctx<'_>, n: NodeRef<'_, '_>, d: usize) -> Vec<HirStmt> {
    let (span, kids, mut out) = (cx.span(n), cx.kids(n), Vec::new());
    if let Some(s) = kids.iter().position(|c| cx.trim(*c) == ";")
        && let Some(&i) = kids.get(s.saturating_sub(1))
        && cx.trim(i) != "if"
    {
        out.extend(lower_stmt(cx, i, d + 1));
    }
    let cond = cx
        .child(n, "condition_expression")
        .or_else(|| cx.child(n, "optional_condition_expression"))
        .or_else(|| kids.get(1).copied())
        .map(|c| lower_expr(cx, c, d + 1))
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
    let else_body = cx
        .child(n, "if_statement")
        .map(|e| lower_if(cx, e, d + 1))
        .unwrap_or_else(|| {
            blks.get(1)
                .map(|b| lower_block(cx, *b, d + 1))
                .unwrap_or_default()
        });
    out.push(HirStmt::If {
        cond,
        then_body,
        else_body,
        span,
    });
    out
}

fn lower_switch(cx: Ctx<'_>, n: NodeRef<'_, '_>, d: usize) -> HirStmt {
    let span = cx.span(n);
    let scrutinee = cx
        .child(n, "optional_condition_expression")
        .or_else(|| cx.child(n, "condition_expression"))
        .map(|c| lower_expr(cx, c, d + 1))
        .unwrap_or(lit_e(HirLiteral::Bool(true), span));
    let (mut arms, mut default) = (Vec::new(), Vec::new());
    for cl in collect_matching(n, |c| c.kind() == "case_clause") {
        let ck = cx.kids(cl);
        let body: Vec<_> = ck
            .iter()
            .position(|c| cx.trim(*c) == ":")
            .map(|ci| {
                ck[ci + 1..]
                    .iter()
                    .flat_map(|c| lower_stmt(cx, *c, d + 1))
                    .collect()
            })
            .unwrap_or_default();
        if ck.first().is_some_and(|c| cx.trim(*c) == "default") {
            default = body;
        } else {
            let pat = ck
                .get(1)
                .map(|p| lower_expr(cx, *p, d + 1))
                .unwrap_or(lit_e(HirLiteral::Null, cx.span(cl)));
            arms.push(HirSwitchArm {
                patterns: vec![pat],
                body,
                falls_through: cx.text(cl).contains("fallthrough"),
                span: cx.span(cl),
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

fn lower_for(cx: Ctx<'_>, n: NodeRef<'_, '_>, d: usize) -> HirStmt {
    let body = cx
        .child(n, "block")
        .map(|b| lower_block(cx, b, d + 1))
        .unwrap_or_default();
    if let Some(rn) = find_first(n, |c| cx.trim(c) == "range") {
        let pk = cx.kids(rn.parent().unwrap_or(n));
        let rp = pk.iter().position(|c| cx.trim(*c) == "range").unwrap_or(0);
        return loop_new(
            None,
            (rp >= 2).then(|| lower_targets(cx, pk[0], d)),
            pk.get(rp + 1).map(|e| lower_expr(cx, *e, d + 1)),
            body,
            false,
            cx.span(n),
        );
    }
    loop_new(
        n.children()
            .find(|c| c.kind().contains("condition_expression"))
            .map(|c| lower_expr(cx, c, d + 1)),
        None,
        None,
        body,
        false,
        cx.span(n),
    )
}

fn lower_expr(cx: Ctx<'_>, n: NodeRef<'_, '_>, d: usize) -> HirExpr {
    let (span, text) = (cx.span(n), cx.trim(n));
    if d >= MAX_DEPTH || text.is_empty() {
        return raw_e(text, span);
    }
    let (kind, kids) = (n.kind(), cx.kids(n));
    match kind {
        "string" => {
            if let Some(s) = unescape_string("go", text) {
                return lit_e(HirLiteral::Str(s), span);
            }
        }
        "identifier" => return cx.lit_or_id(n),
        "function_literal" => {
            let params = cx
                .child(n, "parameter_list")
                .map(|p| collect_params(cx, p))
                .unwrap_or_default();
            return HirExpr::Closure {
                params,
                body: cx
                    .child(n, "block")
                    .map(|b| lower_block(cx, b, d + 1))
                    .unwrap_or_default(),
                is_async: false,
                span,
            };
        }
        "call_expression" if kids.len() >= 2 => {
            return call_e(
                lower_expr(cx, kids[0], d + 1),
                collect_pos_args(
                    cx,
                    kids[1],
                    |c| c.kind() == "expression",
                    |e| lower_expr(cx, e, d + 1),
                ),
                false,
                false,
                span,
            );
        }
        "index_expression" if kids.len() >= 3 => {
            return idx_e(
                lower_expr(cx, kids[0], d + 1),
                lower_expr(cx, kids[2], d + 1),
                false,
                span,
            );
        }
        _ => {}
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
    if kids.len() >= 3 && cx.trim(kids[1]) == "." {
        return fld_e(
            lower_expr(cx, kids[0], d + 1),
            cx.trim(kids[2]).into(),
            false,
            span,
        );
    }
    if text.contains('{') && text.ends_with('}') && kind.contains("literal") {
        let (mut entries, mut elems, mut is_map) = (Vec::new(), Vec::new(), false);
        for c in collect_matching(n, |x| {
            !x.kind().contains("element") && !x.kind().contains("literal")
        }) {
            let ck = cx.kids(c);
            if ck.len() >= 3 && cx.trim(ck[1]) == ":" {
                is_map = true;
                entries.push((
                    Some(lower_expr(cx, ck[0], d + 1)),
                    lower_expr(cx, ck[2], d + 1),
                ));
            } else if c.kind() == "expression" {
                elems.push(lower_expr(cx, c, d + 1));
            }
        }
        return if is_map {
            HirExpr::Map { entries, span }
        } else {
            HirExpr::List {
                elements: elems,
                span,
            }
        };
    }
    lower_common_expr(cx, &kids, text, span, |c| lower_expr(cx, c, d + 1))
}
