//! Balanced-token-tree frontend for Kotlin, Swift, and Ruby.

use ironoak::{NodeRef, Tree};

use super::{
    Ctx, MAX_DEPTH, bin_e, call_e, class_new, expr_stmt, expr_to_target, field_new, find_first,
    flatten_kinds, fld_e, fn_new, id_e, idx_e, is_ident_text, is_test_annotation, lit_e, loop_new,
    param_new, parse_assign_op, parse_bin_op, parse_unary_op, pos_arg, raw_e, un_e,
};
use crate::ir::{
    HirArg, HirClass, HirExpr, HirFile, HirFn, HirImport, HirLiteral, HirParam, HirStmt,
    HirSwitchArm, HirTarget, HirTemplatePart, Span, UnaryOp,
};
use crate::unescape::{parse_regex_literal, unescape_string};

const FLAT_SPINE: &[&str] = &[
    "source_file",
    "program",
    "_items_opt",
    "_items",
    "_item",
    "_body_opt",
    "_body_items",
    "_body_item",
];
const SKIP_MODS: &[&str] = &[
    "",
    ";",
    "\n",
    "public",
    "private",
    "protected",
    "internal",
    "open",
    "final",
    "override",
    "data",
    "sealed",
    "abstract",
    "suspend",
    "static",
    "mutating",
];
const TYPE_KWS: &[&str] = &["class", "struct", "interface", "object", "protocol", "enum"];
const PRECS: &[&[&str]] = &[
    &["||", "or", "??", "?:"],
    &["&&", "and"],
    &["==", "!=", "===", "!==", "=~", "!~"],
    &["<", "<=", ">", ">=", "in", "is"],
    &["+", "-"],
    &["*", "/", "%"],
];

pub fn lower(language: &'static str, tree: &Tree<'_>, source: &str) -> HirFile {
    let mut file = HirFile::new(language);
    lower_top(
        Ctx::new(language, source),
        &flatten_kinds(tree.root(), FLAT_SPINE),
        &mut file,
        0,
    );
    file
}

fn inner_items<'t, 'g>(n: NodeRef<'t, 'g>) -> Vec<NodeRef<'t, 'g>> {
    if let Some(opt) = n
        .children()
        .find(|c| ["_items_opt", "_body_opt"].contains(&c.kind()))
    {
        return flatten_kinds(opt, FLAT_SPINE);
    }
    let kids: Vec<_> = n.children().collect();
    if kids.len() >= 2 {
        kids[1..kids.len() - 1].to_vec()
    } else {
        Vec::new()
    }
}

fn lower_top(cx: Ctx<'_>, items: &[NodeRef<'_, '_>], file: &mut HirFile, d: usize) {
    if d >= MAX_DEPTH {
        return;
    }
    let (mut i, mut anns) = (0, Vec::new());
    while i < items.len() {
        let (cur, k, t) = (items[i], items[i].kind(), cx.trim(items[i]));
        if SKIP_MODS.contains(&t) {
            i += 1;
            continue;
        }
        if t == "@" && i + 1 < items.len() {
            let mut a = format!("@{}", cx.trim(items[i + 1]));
            i += 2;
            if i < items.len() && items[i].kind() == "parenthesized" {
                a.push_str(cx.trim(items[i]));
                i += 1;
            }
            anns.push(a);
            continue;
        }
        if t.starts_with('@') && t.len() > 1 && cx.lang != "ruby" {
            anns.push(t.into());
            i += 1;
            continue;
        }
        if k == "import" || t == "import" {
            let (imp, ni) = parse_import(cx, items, i);
            if let Some(imp) = imp {
                file.imports.push(imp);
            }
            i = ni;
            anns.clear();
            continue;
        }
        if cx.lang == "ruby" && ["require", "require_relative"].contains(&t) && i + 1 < items.len()
        {
            let raw = cx.trim(items[i + 1]);
            let m = unescape_string(cx.lang, raw).unwrap_or_else(|| raw.into());
            file.imports.push(HirImport {
                names: vec![(m.clone(), None)],
                module: m,
                span: cx.span(cur).merge(cx.span(items[i + 1])),
            });
            i += 2;
            anns.clear();
            continue;
        }
        if ["class_definition", "module_definition"].contains(&k) {
            file.classes.push(lower_rb_class(cx, cur, d + 1));
            i += 1;
            anns.clear();
            continue;
        }
        if k == "method_definition" {
            file.functions.push(lower_rb_method(cx, cur, None, d + 1));
            i += 1;
            anns.clear();
            continue;
        }
        if TYPE_KWS.contains(&t) && i + 1 < items.len() && is_ident_text(cx.trim(items[i + 1])) {
            let (cls, ni) = lower_flat_class(cx, items, i, std::mem::take(&mut anns), d + 1);
            file.classes.push(cls);
            i = ni;
            continue;
        }
        if ["fun", "func"].contains(&t) {
            let (f, ni) = lower_flat_fn(cx, items, i, None, std::mem::take(&mut anns), d + 1);
            file.functions.push(f);
            i = ni;
            continue;
        }
        let (s, ni) = lower_one_stmt(cx, items, i, d + 1);
        if let Some(s) = s {
            file.top_stmts.push(s);
        }
        i = ni.max(i + 1);
        anns.clear();
    }
}

fn parse_import(
    cx: Ctx<'_>,
    items: &[NodeRef<'_, '_>],
    start: usize,
) -> (Option<HirImport>, usize) {
    let (mut j, mut prev, mut path) = (start + 1, items[start].byte_range().end, String::new());
    while j < items.len()
        && !cx
            .src
            .get(prev..items[j].byte_range().start)
            .unwrap_or("")
            .contains('\n')
    {
        let t = cx.trim(items[j]);
        if is_ident_text(t) || t == "." || t == "*" {
            path.push_str(t);
            prev = items[j].byte_range().end;
            j += 1;
        } else {
            break;
        }
    }
    if path.is_empty() {
        return (None, j.max(start + 1));
    }
    let leaf = path.rsplit('.').next().unwrap_or(&path).into();
    (
        Some(HirImport {
            module: path,
            names: vec![(leaf, None)],
            span: cx.span(items[start]).merge(cx.span(items[j - 1])),
        }),
        j,
    )
}

fn lower_rb_class(cx: Ctx<'_>, n: NodeRef<'_, '_>, d: usize) -> HirClass {
    let inner = inner_items(n);
    let (mut name, mut bases, mut start) = (String::new(), Vec::new(), 0usize);
    if let Some(&f) = inner.first() {
        name = cx.trim(f).into();
        start = 1;
        if inner.get(1).is_some_and(|c| cx.trim(*c) == "<")
            && let Some(&b) = inner.get(2)
        {
            bases.push(cx.trim(b).into());
            start = 3;
        }
    }
    let methods = inner[start..]
        .iter()
        .filter(|c| c.kind() == "method_definition")
        .map(|&m| lower_rb_method(cx, m, Some(&name), d + 1))
        .collect();
    class_new(name, bases, Vec::new(), Vec::new(), methods, cx.span(n))
}

fn lower_rb_method(cx: Ctx<'_>, n: NodeRef<'_, '_>, cls: Option<&str>, d: usize) -> HirFn {
    let target = find_first(n, |c| c.kind() == "_def_target")
        .map(|c| cx.trim(c))
        .unwrap_or("");
    let name = target
        .rsplit_once('.')
        .map(|(_, m)| m)
        .unwrap_or(target)
        .into();
    let mut f = fn_new(name, cls, cx.span(n));
    f.is_constructor = f.is_method && f.name == "initialize";
    f.is_test = f.name.starts_with("test_");
    if let Some(pn) = find_first(n, |c| c.kind() == "method_parameters") {
        for item in flatten_kinds(pn, FLAT_SPINE)
            .into_iter()
            .filter(|c| c.kind() == "identifier")
        {
            let p = cx.trim(item).to_string();
            if !f.params.iter().any(|x| x.name == p) {
                f.params.push(param_new(p, None, None, cx.span(item)));
            }
        }
    }
    if let Some(b) = cx.child(n, "_body_opt") {
        f.body = lower_stmts(cx, &flatten_kinds(b, FLAT_SPINE), d + 1);
    }
    f
}

fn lower_flat_class(
    cx: Ctx<'_>,
    items: &[NodeRef<'_, '_>],
    start: usize,
    anns: Vec<String>,
    d: usize,
) -> (HirClass, usize) {
    let name = cx.trim(items[start + 1]).trim_matches('`').to_string();
    let (mut bases, mut j, mut colon) = (Vec::new(), start + 2, false);
    while j < items.len() && items[j].kind() != "block" {
        let t = cx.trim(items[j]);
        if t == ":" {
            colon = true;
        } else if colon && is_ident_text(t) {
            bases.push(t.into());
        } else if ["class", "struct", "fun", "func", "import"].contains(&t) {
            break;
        }
        j += 1;
    }
    let (mut fields, mut methods, mut end_sp) =
        (Vec::new(), Vec::new(), cx.span(items[j.saturating_sub(1)]));
    if j < items.len() && items[j].kind() == "block" {
        end_sp = cx.span(items[j]);
        let (body, mut bi, mut ma) = (inner_items(items[j]), 0, Vec::new());
        while bi < body.len() {
            let bt = cx.trim(body[bi]);
            if bt == "@" && bi + 1 < body.len() {
                ma.push(format!("@{}", cx.trim(body[bi + 1])));
                bi += 2;
                continue;
            }
            if ["fun", "func", "init", "constructor"].contains(&bt) {
                let (m, nbi) =
                    lower_flat_fn(cx, &body, bi, Some(&name), std::mem::take(&mut ma), d + 1);
                methods.push(m);
                bi = nbi;
                continue;
            }
            if ["val", "var", "let"].contains(&bt) {
                let (s, nbi) = lower_one_stmt(cx, &body, bi, d + 1);
                if let Some(HirStmt::VarDecl {
                    target: HirTarget::Ident(k),
                    ty,
                    init,
                    is_const,
                    span,
                }) = s
                {
                    fields.push(field_new(k, ty, init, is_const, span));
                }
                bi = nbi.max(bi + 1);
                ma.clear();
                continue;
            }
            bi += 1;
        }
        j += 1;
    }
    (
        class_new(
            name,
            bases,
            anns,
            fields,
            methods,
            cx.span(items[start]).merge(end_sp),
        ),
        j,
    )
}

fn lower_flat_fn(
    cx: Ctx<'_>,
    items: &[NodeRef<'_, '_>],
    start: usize,
    cls: Option<&str>,
    anns: Vec<String>,
    d: usize,
) -> (HirFn, usize) {
    let kw = cx.trim(items[start]);
    let is_ctor = ["init", "constructor"].contains(&kw);
    let mut j = start + 1;
    let name = if is_ctor {
        kw.into()
    } else if j < items.len() {
        let n = cx.trim(items[j]).trim_matches('`').into();
        j += 1;
        n
    } else {
        String::new()
    };
    let mut f = fn_new(name, cls, cx.span(items[start]));
    f.annotations = anns;
    f.is_constructor = is_ctor;
    f.is_test = f.annotations.iter().any(|a| is_test_annotation(a)) || f.name.starts_with("test");
    while j < items.len() && items[j].kind() != "block" {
        let t = cx.trim(items[j]);
        if items[j].kind() == "parenthesized" && f.params.is_empty() {
            f.params = parse_params(cx, items[j], d + 1);
            j += 1;
        } else if t == "async" {
            f.is_async = true;
            j += 1;
        } else if ["->", ":"].contains(&t) && j + 1 < items.len() {
            f.return_ty = Some(cx.trim(items[j + 1]).into());
            j += 2;
        } else if t == "=" {
            let end = stmt_end(cx, items, j + 1);
            let e = lower_expr(cx, &items[j + 1..end], d + 1);
            f.span = f.span.merge(e.span());
            f.body = vec![HirStmt::Return {
                value: Some(e),
                span: f.span,
            }];
            return (f, end);
        } else if ["fun", "func", "class", "struct"].contains(&t) {
            break;
        } else {
            j += 1;
        }
    }
    if j < items.len() && items[j].kind() == "block" {
        f.span = f.span.merge(cx.span(items[j]));
        f.body = lower_stmts(cx, &inner_items(items[j]), d + 1);
        j += 1;
    }
    (f, j)
}

fn parse_params(cx: Ctx<'_>, paren: NodeRef<'_, '_>, d: usize) -> Vec<HirParam> {
    split_by(cx, &inner_items(paren), ",")
        .into_iter()
        .filter_map(|g| {
            if g.is_empty() {
                return None;
            }
            let col = g.iter().position(|n| cx.trim(*n) == ":");
            let eq = g.iter().position(|n| cx.trim(*n) == "=");
            let pn = cx
                .trim(g[col.map(|c| c.saturating_sub(1)).unwrap_or(0)])
                .trim_matches('`')
                .to_string();
            let ty = col.and_then(|c| {
                let end = eq.unwrap_or(g.len());
                (c + 1 < end).then(|| {
                    g[c + 1..end]
                        .iter()
                        .map(|n| cx.trim(*n))
                        .collect::<Vec<_>>()
                        .join(" ")
                })
            });
            let def =
                eq.and_then(|e| (e + 1 < g.len()).then(|| lower_expr(cx, &g[e + 1..], d + 1)));
            is_ident_text(&pn).then(|| {
                param_new(
                    pn,
                    ty,
                    def,
                    cx.span(g[0]).merge(cx.span(*g.last().unwrap())),
                )
            })
        })
        .collect()
}

fn lower_stmts(cx: Ctx<'_>, items: &[NodeRef<'_, '_>], d: usize) -> Vec<HirStmt> {
    if d >= MAX_DEPTH {
        return Vec::new();
    }
    let (mut out, mut i) = (Vec::new(), 0);
    while i < items.len() {
        if ["", ";", "\n"].contains(&cx.trim(items[i])) {
            i += 1;
            continue;
        }
        let (s, ni) = lower_one_stmt(cx, items, i, d + 1);
        if let Some(s) = s {
            out.push(s);
        }
        i = ni.max(i + 1);
    }
    out
}

fn lower_one_stmt(
    cx: Ctx<'_>,
    items: &[NodeRef<'_, '_>],
    i: usize,
    d: usize,
) -> (Option<HirStmt>, usize) {
    if d >= MAX_DEPTH || i >= items.len() {
        return (None, items.len());
    }
    let (cur, k, t, span) = (
        items[i],
        items[i].kind(),
        cx.trim(items[i]),
        cx.span(items[i]),
    );
    if ["if_expression", "unless_expression"].contains(&k) {
        let inner = inner_items(cur);
        let ce = stmt_end(cx, &inner, 0);
        let mut cond = lower_expr(cx, &inner[..ce], d + 1);
        if k == "unless_expression" {
            cond = un_e(UnaryOp::Not, cond, span);
        }
        let ep = inner.iter().position(|n| cx.trim(*n) == "else");
        let then_body = lower_stmts(cx, &inner[ce..ep.unwrap_or(inner.len())], d + 1);
        let else_body = ep
            .map(|e| lower_stmts(cx, &inner[e + 1..], d + 1))
            .unwrap_or_default();
        return (
            Some(HirStmt::If {
                cond,
                then_body,
                else_body,
                span,
            }),
            i + 1,
        );
    }
    if ["while_expression", "until_expression", "for_expression"].contains(&k) {
        let inner = inner_items(cur);
        let ce = stmt_end(cx, &inner, 0);
        let mut cond = (!inner[..ce].is_empty()).then(|| lower_expr(cx, &inner[..ce], d + 1));
        if k == "until_expression"
            && let Some(c) = cond
        {
            cond = Some(un_e(UnaryOp::Not, c, span));
        }
        return (
            Some(loop_new(
                cond,
                None,
                None,
                lower_stmts(cx, &inner[ce..], d + 1),
                false,
                span,
            )),
            i + 1,
        );
    }
    if k == "case_expression" {
        let inner = inner_items(cur);
        return (
            Some(HirStmt::Switch {
                scrutinee: lower_expr(cx, &inner[..stmt_end(cx, &inner, 0)], d + 1),
                arms: Vec::new(),
                default: Vec::new(),
                span,
            }),
            i + 1,
        );
    }
    if k == "method_definition" {
        return (
            Some(HirStmt::LocalFn(lower_rb_method(cx, cur, None, d + 1))),
            i + 1,
        );
    }

    match t {
        "val" | "var" | "let" => {
            let end = stmt_end(cx, items, i + 1);
            let sl = &items[i + 1..end];
            if sl.is_empty() {
                return (None, end);
            }
            let init = sl
                .iter()
                .position(|n| cx.trim(*n) == "=")
                .map(|e| lower_expr(cx, &sl[e + 1..], d + 1));
            return (
                Some(HirStmt::VarDecl {
                    target: HirTarget::Ident(cx.trim(sl[0]).into()),
                    ty: None,
                    init,
                    is_const: ["val", "let"].contains(&t),
                    span: span.merge(cx.span(*sl.last().unwrap())),
                }),
                end,
            );
        }
        "if" => {
            let mut j = i + 1;
            while j < items.len() && items[j].kind() != "block" {
                j += 1;
            }
            let cond = lower_expr(cx, &items[i + 1..j], d + 1);
            let then_body = if j < items.len() && items[j].kind() == "block" {
                let b = lower_stmts(cx, &inner_items(items[j]), d + 1);
                j += 1;
                b
            } else {
                Vec::new()
            };
            let mut else_body = Vec::new();
            if j < items.len() && cx.trim(items[j]) == "else" {
                j += 1;
                if j < items.len() && items[j].kind() == "block" {
                    else_body = lower_stmts(cx, &inner_items(items[j]), d + 1);
                    j += 1;
                } else if j < items.len() && cx.trim(items[j]) == "if" {
                    let (s, nj) = lower_one_stmt(cx, items, j, d + 1);
                    if let Some(s) = s {
                        else_body.push(s);
                    }
                    j = nj;
                }
            }
            return (
                Some(HirStmt::If {
                    cond,
                    then_body,
                    else_body,
                    span,
                }),
                j,
            );
        }
        "when" | "switch" => {
            let mut j = i + 1;
            while j < items.len() && items[j].kind() != "block" {
                j += 1;
            }
            let scrutinee = lower_expr(cx, &items[i + 1..j], d + 1);
            let (mut arms, mut default) = (Vec::new(), Vec::new());
            if j < items.len() && items[j].kind() == "block" {
                let inner = inner_items(items[j]);
                if let Some(a) = inner.iter().position(|n| cx.trim(*n) == "->") {
                    let body = lower_stmts(cx, &inner[a + 1..], d + 1);
                    if cx.trim(inner[0]) == "else" {
                        default = body;
                    } else {
                        arms.push(HirSwitchArm {
                            patterns: vec![lower_expr(cx, &inner[..a], d + 1)],
                            body,
                            falls_through: false,
                            span,
                        });
                    }
                }
                j += 1;
            }
            return (
                Some(HirStmt::Switch {
                    scrutinee,
                    arms,
                    default,
                    span,
                }),
                j,
            );
        }
        "for" | "while" => {
            let mut j = i + 1;
            while j < items.len() && items[j].kind() != "block" {
                j += 1;
            }
            let cond = (t == "while").then(|| lower_expr(cx, &items[i + 1..j], d + 1));
            let body = if j < items.len() && items[j].kind() == "block" {
                let b = lower_stmts(cx, &inner_items(items[j]), d + 1);
                j += 1;
                b
            } else {
                Vec::new()
            };
            return (Some(loop_new(cond, None, None, body, false, span)), j);
        }
        "return" | "throw" | "raise" => {
            let end = stmt_end(cx, items, i + 1);
            let val = (end > i + 1).then(|| lower_expr(cx, &items[i + 1..end], d + 1));
            return (
                Some(if t == "return" {
                    HirStmt::Return { value: val, span }
                } else {
                    HirStmt::Throw { value: val, span }
                }),
                end,
            );
        }
        "break" => return (Some(HirStmt::Break { label: None, span }), i + 1),
        "continue" => return (Some(HirStmt::Continue { label: None, span }), i + 1),
        "fun" | "func" => {
            let (f, ni) = lower_flat_fn(cx, items, i, None, Vec::new(), d + 1);
            return (Some(HirStmt::LocalFn(f)), ni);
        }
        _ => {}
    }

    let end = stmt_end(cx, items, i);
    let sl = &items[i..end];
    if sl.is_empty() {
        return (None, end.max(i + 1));
    }
    if let Some(oi) = sl
        .iter()
        .position(|n| parse_assign_op(cx.trim(*n)).is_some())
        && oi > 0
        && oi + 1 < sl.len()
    {
        let (lhs, rhs) = (
            lower_expr(cx, &sl[..oi], d + 1),
            lower_expr(cx, &sl[oi + 1..], d + 1),
        );
        let sp = lhs.span().merge(rhs.span());
        return (
            Some(HirStmt::Assign {
                target: expr_to_target(lhs),
                op: parse_assign_op(cx.trim(sl[oi])).unwrap(),
                value: rhs,
                span: sp,
            }),
            end,
        );
    }
    (Some(expr_stmt(lower_expr(cx, sl, d + 1))), end)
}

fn stmt_end(cx: Ctx<'_>, items: &[NodeRef<'_, '_>], start: usize) -> usize {
    if start >= items.len() {
        return items.len();
    }
    let (mut prev, mut j) = (items[start].byte_range().end, start);
    while j < items.len() {
        let t = cx.trim(items[j]);
        if t == ";" {
            return j + 1;
        }
        if j > start
            && cx
                .src
                .get(prev..items[j].byte_range().start)
                .unwrap_or("")
                .contains('\n')
            && ![".", "?.", "else", "catch", "finally"].contains(&t)
        {
            return j;
        }
        prev = items[j].byte_range().end;
        j += 1;
    }
    j
}

fn lower_expr(cx: Ctx<'_>, sl: &[NodeRef<'_, '_>], d: usize) -> HirExpr {
    if sl.is_empty() {
        return lit_e(HirLiteral::Null, Span::default());
    }
    let span = cx.span(sl[0]).merge(cx.span(*sl.last().unwrap()));
    if d >= MAX_DEPTH {
        return raw_e(
            cx.src
                .get(span.start as usize..span.end as usize)
                .unwrap_or("")
                .trim(),
            span,
        );
    }
    for prec in PRECS {
        for idx in (1..sl.len().saturating_sub(1)).rev() {
            let tok = cx.trim(sl[idx]);
            if prec.contains(&tok)
                && let Some(op) = parse_bin_op(tok)
            {
                return bin_e(
                    op,
                    lower_expr(cx, &sl[..idx], d + 1),
                    lower_expr(cx, &sl[idx + 1..], d + 1),
                    span,
                );
            }
        }
    }
    if sl.len() >= 2
        && let Some(op) = parse_unary_op(cx.trim(sl[0]))
    {
        return un_e(op, lower_expr(cx, &sl[1..], d + 1), span);
    }
    let (mut expr, mut idx) = (lower_atom(cx, sl[0], d + 1), 1);
    while idx < sl.len() {
        let (cur, k, t) = (sl[idx], sl[idx].kind(), cx.trim(sl[idx]));
        if [".", "?."].contains(&t) && idx + 1 < sl.len() {
            let s = expr.span().merge(cx.span(sl[idx + 1]));
            expr = fld_e(expr, cx.trim(sl[idx + 1]).into(), t == "?.", s);
            idx += 2;
        } else if k == "parenthesized" {
            let args = split_by(cx, &inner_items(cur), ",")
                .into_iter()
                .filter(|g| !g.is_empty())
                .map(|g| {
                    if g.len() >= 3 && ["=", ":"].contains(&cx.trim(g[1])) {
                        HirArg {
                            name: Some(cx.trim(g[0]).into()),
                            value: lower_expr(cx, &g[2..], d + 1),
                            is_spread: false,
                        }
                    } else {
                        pos_arg(lower_expr(cx, g, d + 1))
                    }
                })
                .collect();
            let s = expr.span().merge(cx.span(cur));
            expr = call_e(expr, args, false, false, s);
            idx += 1;
        } else if ["bracketed", "array"].contains(&k) {
            let s = expr.span().merge(cx.span(cur));
            expr = idx_e(expr, lower_expr(cx, &inner_items(cur), d + 1), false, s);
            idx += 1;
        } else if ["block", "do_block"].contains(&k) {
            let cl = lower_closure(cx, cur, d + 1);
            let s = expr.span().merge(cl.span());
            expr = match expr {
                HirExpr::Call {
                    callee,
                    mut args,
                    is_new,
                    optional,
                    ..
                } => {
                    args.push(pos_arg(cl));
                    call_e(*callee, args, is_new, optional, s)
                }
                callee => call_e(callee, vec![pos_arg(cl)], false, false, s),
            };
            idx += 1;
        } else if cx.lang == "ruby" && matches!(expr, HirExpr::Ident { .. } | HirExpr::Field { .. })
        {
            let args = split_by(cx, &sl[idx..], ",")
                .into_iter()
                .filter(|g| !g.is_empty())
                .map(|g| pos_arg(lower_expr(cx, g, d + 1)))
                .collect();
            return call_e(expr, args, false, false, span);
        } else {
            break;
        }
    }
    expr
}

fn lower_atom(cx: Ctx<'_>, n: NodeRef<'_, '_>, d: usize) -> HirExpr {
    let (span, text) = (cx.span(n), cx.trim(n));
    match n.kind() {
        "parenthesized" => lower_expr(cx, &inner_items(n), d + 1),
        "bracketed" | "array" => HirExpr::List {
            elements: split_by(cx, &inner_items(n), ",")
                .into_iter()
                .filter(|g| !g.is_empty())
                .map(|g| lower_expr(cx, g, d + 1))
                .collect(),
            span,
        },
        "block" | "do_block" => lower_closure(cx, n, d + 1),
        "regex" => parse_regex_literal(cx.lang, text)
            .map(|(p, f)| {
                lit_e(
                    HirLiteral::Regex {
                        pattern: p,
                        flags: f,
                    },
                    span,
                )
            })
            .unwrap_or_else(|| raw_e(text, span)),
        "string"
        | "string_literal"
        | "raw_string_literal"
        | "multiline_string_literal"
        | "percent_string" => lower_string(cx, n, d + 1),
        _ => cx.lit_or_id(n),
    }
}

fn lower_closure(cx: Ctx<'_>, n: NodeRef<'_, '_>, d: usize) -> HirExpr {
    let inner = inner_items(n);
    let (mut params, mut start) = (Vec::new(), 0usize);
    if let Some(a) = inner
        .iter()
        .position(|c| ["->", "in"].contains(&cx.trim(*c)))
    {
        params = inner[..a]
            .iter()
            .filter(|p| is_ident_text(cx.trim(**p)))
            .map(|p| param_new(cx.trim(*p).into(), None, None, cx.span(*p)))
            .collect();
        start = a + 1;
    } else if inner.first().is_some_and(|c| cx.trim(*c) == "|")
        && let Some(cl) = inner[1..].iter().position(|c| cx.trim(*c) == "|")
    {
        params = inner[1..=cl]
            .iter()
            .filter(|p| is_ident_text(cx.trim(**p)))
            .map(|p| param_new(cx.trim(*p).into(), None, None, cx.span(*p)))
            .collect();
        start = cl + 2;
    }
    HirExpr::Closure {
        params,
        body: lower_stmts(cx, &inner[start..], d + 1),
        is_async: false,
        span: cx.span(n),
    }
}

fn lower_string(cx: Ctx<'_>, n: NodeRef<'_, '_>, d: usize) -> HirExpr {
    let (span, text) = (cx.span(n), cx.trim(n));
    if find_first(n, |c| c.kind() == "interpolation").is_none() {
        if cx.lang == "kotlin"
            && text.starts_with('"')
            && !text.starts_with("\"\"\"")
            && text.contains('$')
        {
            return parse_kt_dollar(&text[1..text.len() - 1], span);
        }
        return lit_e(
            HirLiteral::Str(
                unescape_string(cx.lang, text)
                    .unwrap_or_else(|| text.trim_matches(['"', '\'']).into()),
            ),
            span,
        );
    }
    let (mut parts, mut stack) = (Vec::new(), vec![n]);
    while let Some(c) = stack.pop() {
        if c.kind() == "interpolation" {
            parts.push(HirTemplatePart::Expr(lower_expr(
                cx,
                &inner_items(c),
                d + 1,
            )));
            continue;
        }
        if c.children().next().is_none() {
            let t = cx.text(c);
            if !["\"", "'", "\"\"\"", "#{", "${", "\\(", "}", ")"].contains(&t) && !t.is_empty() {
                parts.push(HirTemplatePart::Literal(t.into()));
            }
            continue;
        }
        let mut ck = cx.kids(c);
        ck.reverse();
        stack.extend(ck);
    }
    HirExpr::Template { parts, span }
}

fn parse_kt_dollar(inner: &str, span: Span) -> HirExpr {
    let (mut parts, mut lit, mut chars) = (Vec::new(), String::new(), inner.chars().peekable());
    while let Some(ch) = chars.next() {
        if ch == '$' && chars.peek().is_some_and(|c| c.is_alphabetic() || *c == '_') {
            if !lit.is_empty() {
                parts.push(HirTemplatePart::Literal(std::mem::take(&mut lit)));
            }
            let mut v = String::new();
            while chars
                .peek()
                .is_some_and(|c| c.is_alphanumeric() || *c == '_')
            {
                v.push(chars.next().unwrap());
            }
            parts.push(HirTemplatePart::Expr(id_e(v, span)));
        } else {
            lit.push(ch);
        }
    }
    if !lit.is_empty() {
        parts.push(HirTemplatePart::Literal(lit));
    }
    HirExpr::Template { parts, span }
}

fn split_by<'a, 't, 'g>(
    cx: Ctx<'_>,
    items: &'a [NodeRef<'t, 'g>],
    sep: &str,
) -> Vec<&'a [NodeRef<'t, 'g>]> {
    let (mut out, mut st) = (Vec::new(), 0usize);
    for (i, &n) in items.iter().enumerate() {
        if cx.trim(n) == sep {
            out.push(&items[st..i]);
            st = i + 1;
        }
    }
    if st <= items.len() {
        out.push(&items[st..]);
    }
    out
}
