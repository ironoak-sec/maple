//! Java and C# CST -> HIR frontend.

use ironoak::{NodeRef, Tree};

use super::{
    Ctx, MAX_DEPTH, assign_or_expr, call_e, class_new, collect_matching, collect_pos_args,
    field_new, find_first, flatten_kinds, fld_e, fn_new, id_e, idx_e, is_test_annotation, lit_e,
    loop_new, lower_c_switch, lower_common_expr, lower_paren_if, lower_paren_while, param_new,
    raw_e,
};
use crate::ir::{
    HirCatch, HirClass, HirExpr, HirField, HirFile, HirFn, HirImport, HirLiteral, HirParam,
    HirStmt, HirTarget, HirTemplatePart, Span,
};
use crate::unescape::unescape_string;

const TOP_SPINE: &[&str] = &[
    "compilation_unit",
    "source_file",
    "program",
    "type_declarations",
    "namespace_members",
    "class_members",
    "class_body",
    "statements",
    "statement_list",
    "block_items",
    "block_item_list",
    "declaration_list",
];
const BLK_SPINE: &[&str] = &[
    "block",
    "method_body",
    "member_body",
    "statements",
    "statement_list",
    "block_items",
    "statement",
    "matched_statement",
    "unmatched_statement",
    "closed_statement",
    "open_statement",
];
const TYPE_KINDS: &[&str] = &[
    "class_declaration",
    "interface_declaration",
    "enum_declaration",
    "struct_declaration",
    "record_declaration",
    "type_declaration_bare",
];
const POSTFIX_KINDS: &[&str] = &[
    "postfix_expression",
    "expr_postfix",
    "non_qual_postfix",
    "s_postfix",
    "s_nq_postfix",
];

pub fn lower(language: &'static str, tree: &Tree<'_>, source: &str) -> HirFile {
    let mut file = HirFile::new(language);
    walk_top(
        Ctx::new(language, source),
        tree.root(),
        &mut file,
        Vec::new(),
    );
    file
}

fn walk_top(cx: Ctx<'_>, n: NodeRef<'_, '_>, file: &mut HirFile, anns: Vec<String>) {
    let k = n.kind();
    if TOP_SPINE.contains(&k) {
        for c in flatten_kinds(n, TOP_SPINE) {
            walk_top(cx, c, file, Vec::new());
        }
        return;
    }
    if TYPE_KINDS.contains(&k) {
        file.classes.push(lower_class(cx, n, anns, 0));
        return;
    }
    match k {
        "import_declaration" | "using_directive" => {
            if let Some(imp) = lower_import(cx, n) {
                file.imports.push(imp);
            }
        }
        "namespace_declaration" => {
            for c in n.children() {
                walk_top(cx, c, file, Vec::new());
            }
        }
        "type_declaration" => {
            let a = collect_anns(cx, n);
            for c in n.children().filter(|c| {
                !c.kind().contains("modifier")
                    && !c.kind().contains("annot")
                    && !c.kind().contains("attr")
            }) {
                walk_top(cx, c, file, a.clone());
            }
        }
        "method_declaration" | "constructor_declaration" => {
            file.functions.push(lower_method(cx, n, None, anns, 0))
        }
        "block" | "method_body" => file.top_stmts.extend(lower_block(cx, n, 0)),
        _ => {
            for c in n.children() {
                walk_top(cx, c, file, Vec::new());
            }
        }
    }
}

fn collect_anns(cx: Ctx<'_>, n: NodeRef<'_, '_>) -> Vec<String> {
    const STOP: &[&str] = &[
        "block",
        "method_body",
        "member_body",
        "class_body",
        "class_members",
        "parameters",
    ];
    let (mut anns, mut stack) = (Vec::new(), vec![n]);
    while let Some(c) = stack.pop() {
        let k = c.kind();
        if k.contains("annotation")
            || k.contains("attribute_section")
            || k.contains("attribute_list")
        {
            let t = cx.trim(c);
            if t.starts_with('@') || t.starts_with('[') {
                anns.push(t.into());
            }
            continue;
        }
        if STOP.contains(&k) {
            continue;
        }
        let mut kids = cx.kids(c);
        kids.reverse();
        stack.extend(kids);
    }
    anns
}

fn lower_import(cx: Ctx<'_>, n: NodeRef<'_, '_>) -> Option<HirImport> {
    let r = cx.trim(n).trim_end_matches(';').trim();
    let r = r
        .strip_prefix("using ")
        .or_else(|| r.strip_prefix("import "))
        .unwrap_or(r)
        .trim()
        .trim_start_matches("static ")
        .trim();
    (!r.is_empty()).then(|| HirImport {
        module: r.into(),
        names: vec![(r.rsplit('.').next().unwrap_or(r).into(), None)],
        span: cx.span(n),
    })
}

fn lower_class(cx: Ctx<'_>, n: NodeRef<'_, '_>, mut anns: Vec<String>, d: usize) -> HirClass {
    anns.extend(collect_anns(cx, n));
    let name = cx.find_id(n, "identifier").unwrap_or_default();
    let hdr = cx.text(n).split('{').next().unwrap_or("");
    let mut bases = Vec::new();
    for kw in ["extends ", "implements ", " : "] {
        if let Some((_, rest)) = hdr.split_once(kw) {
            for p in rest
                .split("implements ")
                .next()
                .unwrap_or(rest)
                .split("where ")
                .next()
                .unwrap_or(rest)
                .split(',')
            {
                let b = p.trim();
                if !b.is_empty() && !bases.iter().any(|x| x == b) {
                    bases.push(b.into());
                }
            }
        }
    }
    let (mut fields, mut methods) = (Vec::new(), Vec::new());
    collect_members(cx, n, &name, &mut fields, &mut methods, Vec::new(), d + 1);
    class_new(name, bases, anns, fields, methods, cx.span(n))
}

fn collect_members(
    cx: Ctx<'_>,
    n: NodeRef<'_, '_>,
    cls: &str,
    fields: &mut Vec<HirField>,
    methods: &mut Vec<HirFn>,
    anns: Vec<String>,
    d: usize,
) {
    if d >= MAX_DEPTH {
        return;
    }
    for c in n.children() {
        match c.kind() {
            "class_member" | "member_declaration" | "member_core" => {
                let mut a = anns.clone();
                a.extend(collect_anns(cx, c));
                collect_members(cx, c, cls, fields, methods, a, d + 1);
            }
            "method_declaration" | "constructor_declaration" => {
                methods.push(lower_method(cx, c, Some(cls), anns.clone(), d + 1))
            }
            "field_declaration" | "var_decl" | "variable_declarator" => {
                if let Some(id) = cx.find_id(c, "identifier") {
                    let (raw, kids) = (cx.text(c), cx.kids(c));
                    let init = kids
                        .iter()
                        .position(|x| cx.trim(*x) == "=")
                        .and_then(|i| kids.get(i + 1))
                        .map(|e| lower_expr(cx, *e, d + 1));
                    let ic = raw.contains("final ")
                        || raw.contains("const ")
                        || raw.contains("readonly ");
                    fields.push(field_new(id, None, init, ic, cx.span(c)));
                }
            }
            k if TOP_SPINE.contains(&k) || k.contains("body") || k.contains("members") => {
                collect_members(cx, c, cls, fields, methods, Vec::new(), d + 1)
            }
            _ => {}
        }
    }
}

fn lower_method(
    cx: Ctx<'_>,
    n: NodeRef<'_, '_>,
    cls: Option<&str>,
    mut anns: Vec<String>,
    d: usize,
) -> HirFn {
    anns.extend(collect_anns(cx, n));
    let pn = find_first(n, |c| c.kind() == "parameters");
    let ps = pn.map_or(usize::MAX, |p| p.byte_range().start);
    let ids: Vec<String> = collect_matching(n, |c| {
        c.kind() == "identifier" || c.byte_range().start >= ps
    })
    .into_iter()
    .filter(|c| c.kind() == "identifier" && c.byte_range().start < ps)
    .map(|c| cx.trim(c).into())
    .collect();
    let name = ids.last().cloned().unwrap_or_default();
    let mut f = fn_new(name, cls, cx.span(n));
    f.return_ty = (ids.len() >= 2).then(|| ids[ids.len() - 2].clone());
    f.annotations = anns;
    f.is_constructor = n.kind() == "constructor_declaration" || cls.is_some_and(|c| c == f.name);
    f.is_test = f.annotations.iter().any(|a| is_test_annotation(a)) || f.name.starts_with("test");
    f.is_async = cx
        .text(n)
        .split('(')
        .next()
        .unwrap_or("")
        .contains("async ");
    if let Some(p) = pn {
        f.params = collect_matching(p, |c| c.kind() == "parameter")
            .into_iter()
            .filter_map(|c| {
                let pids: Vec<_> = collect_matching(c, |x| x.kind() == "identifier")
                    .into_iter()
                    .map(|x| cx.trim(x).to_string())
                    .collect();
                Some(HirParam {
                    name: pids.last()?.clone(),
                    ty: (pids.len() >= 2).then(|| pids[pids.len() - 2].clone()),
                    annotations: collect_anns(cx, c),
                    default: None,
                    span: cx.span(c),
                })
            })
            .collect();
    }
    if let Some(b) = find_first(n, |c| {
        ["block", "method_body", "member_body"].contains(&c.kind())
    }) {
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
        .filter(|c| !["{", "}", ";"].contains(&c.kind()))
        .flat_map(|c| lower_stmt(cx, c, d + 1))
        .collect()
}

fn lower_stmt(cx: Ctx<'_>, n: NodeRef<'_, '_>, d: usize) -> Vec<HirStmt> {
    if d >= MAX_DEPTH || ["", ";"].contains(&cx.trim(n)) {
        return Vec::new();
    }
    let span = cx.span(n);
    let sw_pred = |c: NodeRef<'_, '_>| {
        c.kind().contains("switch_section")
            || c.kind().contains("switch_block_statement_group")
            || c.kind().contains("switch_rule")
    };
    match n.kind() {
        "block" => vec![HirStmt::Block {
            stmts: lower_block(cx, n, d + 1),
            span,
        }],
        "if_statement"
        | "matched_if_statement"
        | "unmatched_if_statement"
        | "open_if_statement" => vec![lower_paren_if(
            cx,
            n,
            |c| lower_expr(cx, c, d + 1),
            |c| lower_stmt(cx, c, d + 1),
        )],
        "switch_statement" => vec![lower_c_switch(
            cx,
            n,
            sw_pred,
            false,
            |c| lower_expr(cx, c, d + 1),
            |c| lower_stmt(cx, c, d + 1),
        )],
        "for_statement" | "foreach_statement" | "enhanced_for_statement" => {
            vec![lower_for(cx, n, d + 1)]
        }
        "while_statement" => vec![lower_paren_while(
            cx,
            n,
            false,
            "block",
            |c| lower_expr(cx, c, d + 1),
            |c| lower_stmt(cx, c, d + 1),
        )],
        "do_statement" => vec![lower_paren_while(
            cx,
            n,
            true,
            "block",
            |c| lower_expr(cx, c, d + 1),
            |c| lower_stmt(cx, c, d + 1),
        )],
        "try_statement" | "using_statement" => vec![lower_try(cx, n, d + 1)],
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
        "simple_statement" => lower_simple(cx, n, d + 1),
        "local_declaration" | "local_variable_declaration" | "var_decl" | "variable_declarator" => {
            lower_var_decl(cx, n, d + 1)
        }
        _ => vec![assign_or_expr(lower_expr(cx, n, d + 1))],
    }
}

fn lower_simple(cx: Ctx<'_>, n: NodeRef<'_, '_>, d: usize) -> Vec<HirStmt> {
    let (span, kids) = (cx.span(n), cx.kids(n));
    let sw_pred = |c: NodeRef<'_, '_>| {
        c.kind().contains("switch_section")
            || c.kind().contains("switch_block_statement_group")
            || c.kind().contains("switch_rule")
    };
    match kids.first().map(|c| cx.trim(*c)).unwrap_or("") {
        "try" | "using" => vec![lower_try(cx, n, d + 1)],
        "return" => vec![HirStmt::Return {
            value: kids
                .iter()
                .skip(1)
                .find(|c| cx.trim(**c) != ";")
                .map(|c| lower_expr(cx, *c, d + 1)),
            span,
        }],
        "throw" => vec![HirStmt::Throw {
            value: kids
                .iter()
                .skip(1)
                .find(|c| cx.trim(**c) != ";")
                .map(|c| lower_expr(cx, *c, d + 1)),
            span,
        }],
        "break" => vec![HirStmt::Break { label: None, span }],
        "continue" => vec![HirStmt::Continue { label: None, span }],
        "switch" => vec![lower_c_switch(
            cx,
            n,
            sw_pred,
            false,
            |c| lower_expr(cx, c, d + 1),
            |c| lower_stmt(cx, c, d + 1),
        )],
        "for" | "foreach" => vec![lower_for(cx, n, d + 1)],
        "while" => vec![lower_paren_while(
            cx,
            n,
            false,
            "block",
            |c| lower_expr(cx, c, d + 1),
            |c| lower_stmt(cx, c, d + 1),
        )],
        "do" => vec![lower_paren_while(
            cx,
            n,
            true,
            "block",
            |c| lower_expr(cx, c, d + 1),
            |c| lower_stmt(cx, c, d + 1),
        )],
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

fn lower_var_decl(cx: Ctx<'_>, n: NodeRef<'_, '_>, d: usize) -> Vec<HirStmt> {
    let is_const = cx.text(n).contains("final ") || cx.text(n).contains("const ");
    collect_matching(n, |c| {
        ["var_decl", "variable_declarator"].contains(&c.kind())
    })
    .into_iter()
    .filter_map(|c| {
        let id = cx.find_id(c, "identifier")?;
        let kids = cx.kids(c);
        let init = kids
            .iter()
            .position(|x| cx.trim(*x) == "=")
            .and_then(|i| kids.get(i + 1))
            .map(|e| lower_expr(cx, *e, d + 1));
        Some(HirStmt::VarDecl {
            target: HirTarget::Ident(id),
            ty: None,
            init,
            is_const,
            span: cx.span(c),
        })
    })
    .collect()
}

fn lower_for(cx: Ctx<'_>, n: NodeRef<'_, '_>, d: usize) -> HirStmt {
    let kids = cx.kids(n);
    let body = kids
        .last()
        .map(|b| lower_stmt(cx, *b, d + 1))
        .unwrap_or_default();
    if let Some(i) = kids.iter().position(|c| [":", "in"].contains(&cx.trim(*c))) {
        let var = kids
            .get(i.saturating_sub(1))
            .and_then(|c| cx.find_id(*c, "identifier"))
            .map(HirTarget::Ident);
        return loop_new(
            None,
            var,
            kids.get(i + 1).map(|c| lower_expr(cx, *c, d + 1)),
            body,
            false,
            cx.span(n),
        );
    }
    loop_new(None, None, None, body, false, cx.span(n))
}

fn lower_try(cx: Ctx<'_>, n: NodeRef<'_, '_>, d: usize) -> HirStmt {
    let mut body: Vec<HirStmt> = n
        .children()
        .filter(|c| c.kind().contains("resource"))
        .flat_map(|c| lower_var_decl(cx, c, d + 1))
        .collect();
    if let Some(b) = cx.child(n, "block") {
        body.extend(lower_block(cx, b, d + 1));
    }
    let kids = cx.kids(n);
    let mut finally = kids
        .iter()
        .position(|c| cx.trim(*c) == "finally")
        .and_then(|i| kids.get(i + 1))
        .filter(|c| c.kind() == "block")
        .map(|b| lower_block(cx, *b, d + 1))
        .unwrap_or_default();
    if finally.is_empty()
        && let Some(fc) = find_first(n, |c| c.kind().contains("finally"))
        && let Some(b) = find_first(fc, |c| c.kind() == "block")
    {
        finally = lower_block(cx, b, d + 1);
    }
    let catches = collect_matching(n, |c| c.kind().contains("catch_clause"))
        .into_iter()
        .map(|c| {
            let ids: Vec<String> = c
                .children()
                .filter_map(|x| cx.find_id(x, "identifier"))
                .collect();
            HirCatch {
                var_name: ids.last().cloned(),
                ty: (ids.len() >= 2).then(|| ids[0].clone()),
                body: find_first(c, |x| x.kind() == "block")
                    .map(|b| lower_block(cx, b, d + 1))
                    .unwrap_or_default(),
                span: cx.span(c),
            }
        })
        .collect();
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
    let (kind, kids) = (n.kind(), cx.kids(n));
    if cx.lang == "csharp"
        && (text.starts_with("$\"") || text.starts_with("$@\"") || text.starts_with("@$\""))
    {
        return parse_cs_interp(text, span);
    }
    if kind.contains("string")
        && let Some(s) = unescape_string(cx.lang, text)
    {
        return lit_e(HirLiteral::Str(s), span);
    }
    if kind == "identifier" {
        return cx.lit_or_id(n);
    }
    if let Some(arr) = kids
        .iter()
        .position(|c| ["->", "=>"].contains(&cx.trim(*c)))
    {
        let params = kids[..arr]
            .iter()
            .filter_map(|&pk| find_first(pk, |c| c.kind() == "identifier"))
            .map(|id| param_new(cx.trim(id).into(), None, None, cx.span(id)))
            .collect();
        let body = kids
            .get(arr + 1)
            .map(|b| {
                if b.kind() == "block" {
                    lower_block(cx, *b, d + 1)
                } else {
                    vec![HirStmt::Return {
                        value: Some(lower_expr(cx, *b, d + 1)),
                        span: cx.span(*b),
                    }]
                }
            })
            .unwrap_or_default();
        return HirExpr::Closure {
            params,
            body,
            is_async: false,
            span,
        };
    }
    let ap = |c: NodeRef<'_, '_>| ["argument", "expression"].contains(&c.kind());
    if kids.len() >= 2 && cx.trim(kids[0]) == "new" {
        let args = kids
            .iter()
            .find(|c| ["arguments", "argument_list"].contains(&c.kind()))
            .map(|a| collect_pos_args(cx, *a, ap, |e| lower_expr(cx, e, d + 1)))
            .unwrap_or_default();
        return call_e(lower_expr(cx, kids[1], d + 1), args, true, false, span);
    }
    if POSTFIX_KINDS.contains(&kind) && kids.len() >= 2 {
        if let Some(last) = kids.last()
            && ["arguments", "argument_list"].contains(&last.kind())
        {
            return call_e(
                lower_expr(cx, kids[0], d + 1),
                collect_pos_args(cx, *last, ap, |e| lower_expr(cx, e, d + 1)),
                false,
                false,
                span,
            );
        }
        if kids.len() >= 3 && cx.trim(kids[1]) == "(" && cx.trim(*kids.last().unwrap()) == ")" {
            let args = kids[2..kids.len() - 1]
                .iter()
                .flat_map(|a| collect_pos_args(cx, *a, ap, |e| lower_expr(cx, e, d + 1)))
                .collect();
            return call_e(lower_expr(cx, kids[0], d + 1), args, false, false, span);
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
    if kind.contains("cast") && kids.len() >= 4 && cx.trim(kids[0]) == "(" {
        return HirExpr::Cast {
            expr: Box::new(lower_expr(cx, *kids.last().unwrap(), d + 1)),
            ty: cx.trim(kids[1]).into(),
            span,
        };
    }
    if kids.len() >= 3 && [".", "?."].contains(&cx.trim(kids[1])) {
        return fld_e(
            lower_expr(cx, kids[0], d + 1),
            cx.trim(kids[2]).into(),
            cx.trim(kids[1]) == "?.",
            span,
        );
    }
    lower_common_expr(cx, &kids, text, span, |c| lower_expr(cx, c, d + 1))
}

fn parse_cs_interp(raw: &str, span: Span) -> HirExpr {
    let inner = raw
        .trim_start_matches("$@\"")
        .trim_start_matches("@$\"")
        .trim_start_matches("$\"")
        .trim_end_matches('"');
    let (mut parts, mut lit, mut chars) = (Vec::new(), String::new(), inner.chars().peekable());
    while let Some(ch) = chars.next() {
        if ch == '{' {
            if chars.peek() == Some(&'{') {
                chars.next();
                lit.push('{');
                continue;
            }
            if !lit.is_empty() {
                parts.push(HirTemplatePart::Literal(std::mem::take(&mut lit)));
            }
            let (mut txt, mut d) = (String::new(), 1usize);
            for c in chars.by_ref() {
                if c == '{' {
                    d += 1;
                } else if c == '}' {
                    d -= 1;
                    if d == 0 {
                        break;
                    }
                }
                txt.push(c);
            }
            parts.push(HirTemplatePart::Expr(id_e(
                txt.split(':').next().unwrap_or(&txt).trim(),
                span,
            )));
        } else {
            lit.push(ch);
        }
    }
    if !lit.is_empty() {
        parts.push(HirTemplatePart::Literal(lit));
    }
    HirExpr::Template { parts, span }
}
