//! PHP (`php` and `php_only`) CST -> HIR frontend.

use ironoak::{NodeRef, Tree};

use super::{
    Ctx, MAX_DEPTH, assign_or_expr, bin_e, call_e, class_new, collect_matching, collect_pos_args,
    expr_stmt, expr_to_target, field_new, find_first, flatten_kinds, fld_e, fn_new, id_e, idx_e,
    is_test_annotation, lit_e, loop_new, lower_c_switch, lower_common_expr, lower_paren_if,
    lower_paren_while, param_new, parse_assign_op, parse_literal, pos_arg, raw_e,
};
use crate::ir::{
    BinOp, HirCatch, HirClass, HirExpr, HirFile, HirFn, HirImport, HirLiteral, HirParam, HirStmt,
    HirTarget, HirTemplatePart, Span,
};
use crate::unescape::unescape_string;

const SUPERGLOBALS: &[&str] = &[
    "$_GET",
    "$_POST",
    "$_REQUEST",
    "$_COOKIE",
    "$_SERVER",
    "$_FILES",
    "$_ENV",
    "$_SESSION",
    "$GLOBALS",
];
const SPINE: &[&str] = &[
    "program",
    "document",
    "statements",
    "statement_list",
    "statement",
    "items",
    "block",
    "class_members",
];
const TRIVIA: &[&str] = &[
    "php_open_tag",
    "php_close_tag",
    "optional_close_tag",
    "text",
    "html",
    ";",
    "{",
    "}",
];
const TYPE_KINDS: &[&str] = &[
    "class_declaration",
    "interface_declaration",
    "trait_declaration",
    "enum_declaration",
];

fn norm_var(raw: &str) -> String {
    let t = raw.trim();
    if SUPERGLOBALS.contains(&t) {
        t.into()
    } else {
        t.strip_prefix('$').unwrap_or(t).into()
    }
}

pub fn lower(language: &'static str, tree: &Tree<'_>, source: &str) -> HirFile {
    let mut file = HirFile::new(language);
    walk_top(Ctx::new(language, source), tree.root(), &mut file);
    file
}

fn walk_top(cx: Ctx<'_>, n: NodeRef<'_, '_>, file: &mut HirFile) {
    let k = n.kind();
    if SPINE.contains(&k) {
        for c in flatten_kinds(n, SPINE) {
            walk_top(cx, c, file);
        }
        return;
    }
    if TRIVIA.contains(&k) {
        return;
    }
    if TYPE_KINDS.contains(&k) {
        file.classes.push(lower_class(cx, n, 0));
        return;
    }
    match k {
        "import_declaration" => {
            if let Some(imp) = lower_use(cx, n) {
                file.imports.push(imp);
            }
        }
        "function_declaration" | "method_declaration" => {
            file.functions.push(lower_fn(cx, n, None, 0))
        }
        k if k.contains("namespace") => {
            for c in n.children() {
                walk_top(cx, c, file);
            }
        }
        _ => file.top_stmts.extend(lower_stmt(cx, n, 0)),
    }
}

fn lower_use(cx: Ctx<'_>, n: NodeRef<'_, '_>) -> Option<HirImport> {
    let raw = cx
        .trim(n)
        .trim_start_matches("use")
        .trim()
        .trim_end_matches(';')
        .trim();
    if raw.is_empty() {
        return None;
    }
    let (path, alias) = match raw.split_once(" as ") {
        Some((p, a)) => (p.trim(), Some(a.trim().into())),
        None => (raw, None),
    };
    Some(HirImport {
        module: path.into(),
        names: vec![(path.rsplit('\\').next().unwrap_or(path).into(), alias)],
        span: cx.span(n),
    })
}

fn lower_class(cx: Ctx<'_>, n: NodeRef<'_, '_>, d: usize) -> HirClass {
    let name = cx.find_id(n, "identifier").unwrap_or_default();
    let hdr = cx.text(n).split('{').next().unwrap_or("");
    let mut bases = Vec::new();
    for kw in ["extends ", "implements "] {
        if let Some((_, rest)) = hdr.split_once(kw) {
            for p in rest.split("implements ").next().unwrap_or(rest).split(',') {
                let b = p.trim();
                if !b.is_empty() && !bases.iter().any(|x| x == b) {
                    bases.push(b.into());
                }
            }
        }
    }
    let methods = collect_matching(n, |c| c.kind() == "method_declaration")
        .into_iter()
        .map(|m| lower_fn(cx, m, Some(&name), d + 1))
        .collect();
    let fields = collect_matching(n, |c| {
        ["property_declaration", "const_declaration_item"].contains(&c.kind())
    })
    .into_iter()
    .filter_map(|c| {
        let v = find_first(c, |x| ["variable_name", "identifier"].contains(&x.kind()))?;
        let kids = cx.kids(c);
        let init = kids
            .iter()
            .position(|x| cx.trim(*x) == "=")
            .and_then(|i| kids.get(i + 1))
            .map(|e| lower_expr(cx, *e, d + 1));
        Some(field_new(
            norm_var(cx.text(v)),
            None,
            init,
            c.kind() == "const_declaration_item" || cx.text(c).contains("readonly "),
            cx.span(c),
        ))
    })
    .collect();
    class_new(name, bases, Vec::new(), fields, methods, cx.span(n))
}

fn lower_fn(cx: Ctx<'_>, n: NodeRef<'_, '_>, cls: Option<&str>, d: usize) -> HirFn {
    let mut f = fn_new(
        cx.find_id(n, "identifier").unwrap_or_default(),
        cls,
        cx.span(n),
    );
    f.is_constructor = f.is_method && f.name == "__construct";
    f.is_test = f.name.starts_with("test") || is_test_annotation(&f.name);
    if let Some(p) = find_first(n, |c| c.kind() == "parameters") {
        f.params = collect_params(cx, p, d + 1);
    }
    if let Some(b) = find_first(n, |c| c.kind() == "block") {
        f.body = lower_block(cx, b, d + 1);
    }
    f
}

fn collect_params(cx: Ctx<'_>, pn: NodeRef<'_, '_>, d: usize) -> Vec<HirParam> {
    let mut out = Vec::new();
    for c in collect_matching(pn, |x| {
        ["parameter", "parameter_variable", "variable_name"].contains(&x.kind())
    }) {
        let Some(v) = (if c.kind() == "parameter" {
            find_first(c, |x| {
                ["parameter_variable", "variable_name"].contains(&x.kind())
            })
        } else {
            Some(c)
        }) else {
            continue;
        };
        let pname = norm_var(cx.text(v));
        if !out.iter().any(|p: &HirParam| p.name == pname) {
            let kids = cx.kids(c);
            let def = kids
                .iter()
                .position(|x| cx.trim(*x) == "=")
                .and_then(|i| kids.get(i + 1))
                .map(|e| lower_expr(cx, *e, d + 1));
            out.push(param_new(pname, None, def, cx.span(c)));
        }
    }
    out
}

fn lower_block(cx: Ctx<'_>, n: NodeRef<'_, '_>, d: usize) -> Vec<HirStmt> {
    if d >= MAX_DEPTH {
        return Vec::new();
    }
    flatten_kinds(n, &["block", "statements", "statement_list", "statement"])
        .into_iter()
        .filter(|c| !["{", "}", ";"].contains(&c.kind()))
        .flat_map(|c| lower_stmt(cx, c, d + 1))
        .collect()
}

fn lower_stmt(cx: Ctx<'_>, n: NodeRef<'_, '_>, d: usize) -> Vec<HirStmt> {
    if d >= MAX_DEPTH || ["", ";"].contains(&cx.trim(n)) || TRIVIA.contains(&n.kind()) {
        return Vec::new();
    }
    let span = cx.span(n);
    let sw = |c: NodeRef<'_, '_>| c.kind().contains("case") || c.kind().contains("default");
    match n.kind() {
        "statement_node" => lower_stmt_node(cx, n, d + 1),
        "block" => vec![HirStmt::Block {
            stmts: lower_block(cx, n, d + 1),
            span,
        }],
        "if_statement" => vec![lower_paren_if(
            cx,
            n,
            |c| lower_expr(cx, c, d + 1),
            |c| lower_stmt(cx, c, d + 1),
        )],
        "switch_statement" => vec![lower_c_switch(
            cx,
            n,
            sw,
            false,
            |c| lower_expr(cx, c, d + 1),
            |c| lower_stmt(cx, c, d + 1),
        )],
        "foreach_statement" => vec![lower_foreach(cx, n, d + 1)],
        "while_statement" | "do_statement" => vec![lower_paren_while(
            cx,
            n,
            n.kind() == "do_statement",
            "block",
            |c| lower_expr(cx, c, d + 1),
            |c| lower_stmt(cx, c, d + 1),
        )],
        "for_statement" => vec![loop_new(
            None,
            None,
            None,
            n.children()
                .last()
                .map(|b| lower_stmt(cx, b, d + 1))
                .unwrap_or_default(),
            false,
            span,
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
        "echo_statement" => vec![lower_echo(cx, n, d + 1)],
        _ => vec![assign_or_expr(lower_expr(cx, n, d + 1))],
    }
}

fn lower_stmt_node(cx: Ctx<'_>, n: NodeRef<'_, '_>, d: usize) -> Vec<HirStmt> {
    let (span, kids) = (cx.span(n), cx.kids(n));
    let sw = |c: NodeRef<'_, '_>| c.kind().contains("case") || c.kind().contains("default");
    match kids.first().map(|c| c.kind()).unwrap_or("") {
        "keyword_try" => vec![lower_try(cx, n, d)],
        "keyword_if" => vec![lower_paren_if(
            cx,
            n,
            |c| lower_expr(cx, c, d),
            |c| lower_stmt(cx, c, d),
        )],
        "keyword_switch" => vec![lower_c_switch(
            cx,
            n,
            sw,
            false,
            |c| lower_expr(cx, c, d),
            |c| lower_stmt(cx, c, d),
        )],
        "keyword_foreach" => vec![lower_foreach(cx, n, d)],
        "keyword_while" | "keyword_do" => vec![lower_paren_while(
            cx,
            n,
            kids[0].kind() == "keyword_do",
            "block",
            |c| lower_expr(cx, c, d),
            |c| lower_stmt(cx, c, d),
        )],
        "keyword_for" => vec![loop_new(
            None,
            None,
            None,
            kids.last()
                .map(|b| lower_stmt(cx, *b, d))
                .unwrap_or_default(),
            false,
            span,
        )],
        "keyword_return" => vec![HirStmt::Return {
            value: kids
                .iter()
                .skip(1)
                .find(|c| cx.trim(**c) != ";")
                .map(|c| lower_expr(cx, *c, d)),
            span,
        }],
        "keyword_throw" => vec![HirStmt::Throw {
            value: kids
                .iter()
                .skip(1)
                .find(|c| cx.trim(**c) != ";")
                .map(|c| lower_expr(cx, *c, d)),
            span,
        }],
        "keyword_break" => vec![HirStmt::Break { label: None, span }],
        "keyword_continue" => vec![HirStmt::Continue { label: None, span }],
        "keyword_echo" => vec![lower_echo(cx, n, d)],
        _ => kids
            .iter()
            .find(|c| c.kind() == "expression")
            .map(|e| vec![assign_or_expr(lower_expr(cx, *e, d))])
            .unwrap_or_default(),
    }
}

fn lower_echo(cx: Ctx<'_>, n: NodeRef<'_, '_>, d: usize) -> HirStmt {
    let span = cx.span(n);
    let args = n
        .children()
        .filter(|c| !["echo", ",", ";"].contains(&cx.trim(*c)))
        .map(|c| pos_arg(lower_expr(cx, c, d)))
        .collect();
    expr_stmt(call_e(id_e("echo", span), args, false, false, span))
}

fn lower_foreach(cx: Ctx<'_>, n: NodeRef<'_, '_>, d: usize) -> HirStmt {
    let (ie, iv) = find_first(n, |c| c.kind() == "foreach_head")
        .map(|h| {
            let hk = cx.kids(h);
            let ai = hk.iter().position(|c| cx.trim(*c) == "as");
            (
                hk.first().map(|c| lower_expr(cx, *c, d + 1)),
                ai.and_then(|i| hk.get(i + 1))
                    .map(|c| expr_to_target(lower_expr(cx, *c, d + 1))),
            )
        })
        .unwrap_or((None, None));
    loop_new(
        None,
        iv,
        ie,
        n.children()
            .last()
            .map(|b| lower_stmt(cx, b, d + 1))
            .unwrap_or_default(),
        false,
        cx.span(n),
    )
}

fn lower_try(cx: Ctx<'_>, n: NodeRef<'_, '_>, d: usize) -> HirStmt {
    let body = cx
        .child(n, "block")
        .map(|b| lower_block(cx, b, d + 1))
        .unwrap_or_default();
    let catches = collect_matching(n, |c| c.kind() == "catch_clause")
        .into_iter()
        .map(|c| HirCatch {
            var_name: find_first(c, |x| x.kind() == "variable_name").map(|v| norm_var(cx.text(v))),
            ty: cx.find_id(c, "identifier"),
            body: find_first(c, |x| x.kind() == "block")
                .map(|b| lower_block(cx, b, d + 1))
                .unwrap_or_default(),
            span: cx.span(c),
        })
        .collect();
    let finally = find_first(n, |c| c.kind().contains("finally"))
        .and_then(|f| find_first(f, |c| c.kind() == "block"))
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
    let (kind, kids) = (n.kind(), cx.non_empty_kids(n));
    let ap = |c: NodeRef<'_, '_>| c.kind() == "argument";
    match kind {
        "variable_name" | "parameter_variable" => return id_e(norm_var(text), span),
        "identifier" => return cx.lit_or_id(n),
        "qualified_name" => {
            let clean = text.trim_start_matches('\\');
            return parse_literal(cx.lang, clean)
                .map(|v| lit_e(v, span))
                .unwrap_or_else(|| id_e(clean, span));
        }
        "double_quoted_string" | "string" if text.starts_with('"') && text.contains('$') => {
            return parse_php_interp(text, span);
        }
        "double_quoted_string" | "single_quoted_string" | "string" => {
            if let Some(s) = unescape_string(cx.lang, text) {
                return lit_e(HirLiteral::Str(s), span);
            }
        }
        "anonymous_function" | "arrow_function" => {
            let params = find_first(n, |c| c.kind() == "parameters")
                .map(|p| collect_params(cx, p, d + 1))
                .unwrap_or_default();
            let body = if let Some(b) = find_first(n, |c| c.kind() == "block") {
                lower_block(cx, b, d + 1)
            } else {
                kids.iter()
                    .position(|c| cx.trim(*c) == "=>")
                    .and_then(|i| kids.get(i + 1))
                    .map(|e| {
                        vec![HirStmt::Return {
                            value: Some(lower_expr(cx, *e, d + 1)),
                            span: cx.span(*e),
                        }]
                    })
                    .unwrap_or_default()
            };
            return HirExpr::Closure {
                params,
                body,
                is_async: false,
                span,
            };
        }
        "postfix_expression" | "nullsafe_member_access" => {
            if kids.len() >= 3 && ["->", "?->", "::"].contains(&cx.trim(kids[1])) {
                let opt = cx.trim(kids[1]) == "?->";
                let fld = fld_e(
                    lower_expr(cx, kids[0], d + 1),
                    norm_var(cx.text(kids[2])),
                    opt,
                    span,
                );
                return if kids.len() >= 4 && kids[3].kind() == "arguments" {
                    call_e(
                        fld,
                        collect_pos_args(cx, kids[3], ap, |e| lower_expr(cx, e, d + 1)),
                        false,
                        opt,
                        span,
                    )
                } else {
                    fld
                };
            }
            if kids.len() >= 2 && kids.last().is_some_and(|k| k.kind() == "arguments") {
                return call_e(
                    lower_expr(cx, kids[0], d + 1),
                    collect_pos_args(cx, *kids.last().unwrap(), ap, |e| lower_expr(cx, e, d + 1)),
                    false,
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
        "throw_expression" if kids.len() >= 2 => return lower_expr(cx, kids[1], d + 1),
        _ => {}
    }
    if kids.len() == 2 && cx.trim(kids[0]) == "$" {
        return id_e(norm_var(text), span);
    }
    if kids.len() == 2 && cx.trim(kids[0]) == "\\" {
        return lower_expr(cx, kids[1], d + 1);
    }
    if kids.len() >= 2 && cx.trim(kids[0]) == "new" {
        let args = kids
            .iter()
            .find(|c| c.kind() == "arguments")
            .map(|a| collect_pos_args(cx, *a, ap, |e| lower_expr(cx, e, d + 1)))
            .unwrap_or_default();
        return call_e(lower_expr(cx, kids[1], d + 1), args, true, false, span);
    }
    if text.starts_with('[') && text.ends_with(']') {
        let (mut entries, mut elems, mut is_map) = (Vec::new(), Vec::new(), false);
        for c in collect_matching(n, |x| x.kind() == "array_entry") {
            let ak = cx.kids(c);
            if let Some(arr) = ak.iter().position(|x| cx.trim(*x) == "=>") {
                is_map = true;
                entries.push((
                    Some(lower_expr(cx, ak[0], d + 1)),
                    ak.get(arr + 1)
                        .map(|e| lower_expr(cx, *e, d + 1))
                        .unwrap_or(lit_e(HirLiteral::Null, cx.span(c))),
                ));
            } else {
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
    if kids.len() == 3 {
        let mid = cx.trim(kids[1]);
        if mid == "." {
            return bin_e(
                BinOp::Concat,
                lower_expr(cx, kids[0], d + 1),
                lower_expr(cx, kids[2], d + 1),
                span,
            );
        }
        if let Some(op) = parse_assign_op(mid)
            && cx.trim(kids[0]).starts_with("list(")
        {
            let vars = collect_matching(kids[0], |c| c.kind() == "variable_name")
                .into_iter()
                .map(|v| HirTarget::Ident(norm_var(cx.text(v))))
                .collect();
            return HirExpr::AssignExpr {
                target: HirTarget::Destructure(vars),
                op,
                value: Box::new(lower_expr(cx, kids[2], d + 1)),
                span,
            };
        }
    }
    lower_common_expr(cx, &kids, text, span, |c| lower_expr(cx, c, d + 1))
}

fn parse_php_interp(raw: &str, span: Span) -> HirExpr {
    let inner = raw
        .strip_prefix('"')
        .and_then(|s| s.strip_suffix('"'))
        .unwrap_or(raw);
    let (mut parts, mut lit, mut chars) = (Vec::new(), String::new(), inner.chars().peekable());
    while let Some(ch) = chars.next() {
        if ch == '\\' {
            if let Some(n) = chars.next() {
                lit.push(match n {
                    'n' => '\n',
                    'r' => '\r',
                    't' => '\t',
                    o => o,
                });
            }
        } else if ch == '$' && chars.peek().is_some_and(|c| c.is_alphabetic() || *c == '_') {
            if !lit.is_empty() {
                parts.push(HirTemplatePart::Literal(std::mem::take(&mut lit)));
            }
            let mut v = String::from('$');
            while chars
                .peek()
                .is_some_and(|c| c.is_alphanumeric() || *c == '_')
            {
                v.push(chars.next().unwrap());
            }
            parts.push(HirTemplatePart::Expr(id_e(norm_var(&v), span)));
        } else if ch == '{' && chars.peek() == Some(&'$') {
            if !lit.is_empty() {
                parts.push(HirTemplatePart::Literal(std::mem::take(&mut lit)));
            }
            let txt: String = chars.by_ref().take_while(|&c| c != '}').collect();
            parts.push(HirTemplatePart::Expr(id_e(norm_var(&txt), span)));
        } else {
            lit.push(ch);
        }
    }
    if !lit.is_empty() {
        parts.push(HirTemplatePart::Literal(lit));
    }
    HirExpr::Template { parts, span }
}
