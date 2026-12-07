//! Bash CST -> HIR frontend.

use ironoak::{NodeRef, Tree};

use super::{
    Ctx, MAX_DEPTH, bin_e, call_e, collect_matching, expr_stmt, find_first, flatten_kinds, fn_new,
    id_e, lit_e, loop_new, parse_bin_op, parse_literal, pos_arg, raw_e, un_e,
};
use crate::ir::{
    AssignOp, BinOp, HirExpr, HirFile, HirFn, HirImport, HirLiteral, HirStmt, HirSwitchArm,
    HirTarget, HirTemplatePart, Span, UnaryOp,
};
use crate::unescape::unescape_string;

const SPINE: &[&str] = &[
    "document",
    "list",
    "contents",
    "block",
    "brace_group",
    "and_or",
];
const TRIVIA: &[&str] = &[
    "separator",
    "linebreak",
    "spacing",
    "optional_spacing",
    ";",
    "\n",
    "{",
    "}",
];

pub fn lower(tree: &Tree<'_>, source: &str) -> HirFile {
    let mut file = HirFile::new("bash");
    walk_top(Ctx::new("bash", source), tree.root(), &mut file, 0);
    file
}

fn walk_top(cx: Ctx<'_>, n: NodeRef<'_, '_>, file: &mut HirFile, d: usize) {
    if d >= MAX_DEPTH {
        return;
    }
    let k = n.kind();
    if SPINE.contains(&k) {
        for c in flatten_kinds(n, SPINE) {
            walk_top(cx, c, file, d + 1);
        }
        return;
    }
    if TRIVIA.contains(&k) {
        return;
    }
    match k {
        "pipeline" => {
            let stages = pipeline_stages(cx, n);
            if stages.len() == 1 {
                walk_top(cx, stages[0], file, d + 1);
            } else if let Some(e) = lower_pipeline(cx, &stages, d + 1) {
                file.top_stmts.push(expr_stmt(e));
            }
        }
        "command" | "compound_command" => {
            for c in n.children() {
                walk_top(cx, c, file, d + 1);
            }
        }
        "function_definition" => file.functions.push(lower_fn(cx, n, d + 1)),
        "simple_command" if n.parent().is_none_or(|p| p.kind() != "simple_command") => {
            if let Some(imp) = try_source_import(cx, n) {
                file.imports.push(imp);
            } else {
                file.top_stmts.extend(lower_simple_cmd(cx, n, d + 1));
            }
        }
        _ => file.top_stmts.extend(lower_stmt(cx, n, d + 1)),
    }
}

fn try_source_import(cx: Ctx<'_>, n: NodeRef<'_, '_>) -> Option<HirImport> {
    let w = collect_words(n);
    if w.len() >= 2 && ["source", "."].contains(&cx.trim(w[0])) {
        let raw = cx.trim(w[1]);
        let t = unescape_string("bash", raw).unwrap_or_else(|| raw.into());
        return Some(HirImport {
            names: vec![(t.clone(), None)],
            module: t,
            span: cx.span(n),
        });
    }
    None
}

fn lower_fn(cx: Ctx<'_>, n: NodeRef<'_, '_>, d: usize) -> HirFn {
    let h = cx
        .text(n)
        .split('(')
        .next()
        .unwrap_or("")
        .split('{')
        .next()
        .unwrap_or("")
        .trim();
    let name = h.strip_prefix("function").unwrap_or(h).trim().to_string();
    let mut f = fn_new(name, None, cx.span(n));
    f.is_test = f.name.starts_with("test_");
    if let Some(b) = find_first(n, |c| ["brace_group", "block"].contains(&c.kind())) {
        f.body = lower_block(cx, b, d + 1);
    }
    f
}

fn lower_block(cx: Ctx<'_>, n: NodeRef<'_, '_>, d: usize) -> Vec<HirStmt> {
    if d >= MAX_DEPTH {
        return Vec::new();
    }
    flatten_kinds(n, SPINE)
        .into_iter()
        .filter(|c| !TRIVIA.contains(&c.kind()))
        .flat_map(|c| lower_stmt(cx, c, d + 1))
        .collect()
}

fn lower_stmt(cx: Ctx<'_>, n: NodeRef<'_, '_>, d: usize) -> Vec<HirStmt> {
    if d >= MAX_DEPTH
        || ["", ";", "{", "}", "then", "fi", "do", "done", "esac"].contains(&cx.trim(n))
    {
        return Vec::new();
    }
    match n.kind() {
        "function_definition" => vec![HirStmt::LocalFn(lower_fn(cx, n, d + 1))],
        "assignment" | "array_assignment" => vec![lower_assign(cx, n, false, d + 1)],
        "pipeline" => {
            let st = pipeline_stages(cx, n);
            if st.len() == 1 {
                lower_stmt(cx, st[0], d + 1)
            } else {
                lower_pipeline(cx, &st, d + 1)
                    .into_iter()
                    .map(expr_stmt)
                    .collect()
            }
        }
        "simple_command" if n.parent().is_none_or(|p| p.kind() != "simple_command") => {
            lower_simple_cmd(cx, n, d + 1)
        }
        "if_statement" => vec![lower_if(cx, n, d + 1)],
        "case_statement" => vec![lower_case(cx, n, d + 1)],
        "for_statement" => vec![lower_for(cx, n, d + 1)],
        "while_statement" | "until_statement" => {
            vec![lower_while(cx, n, n.kind() == "until_statement", d + 1)]
        }
        "extended_test" => vec![expr_stmt(lower_test(cx, n, d + 1))],
        "command" | "compound_command" | "subshell" => n
            .children()
            .flat_map(|c| lower_stmt(cx, c, d + 1))
            .collect(),
        k if SPINE.contains(&k) => lower_block(cx, n, d + 1),
        _ => Vec::new(),
    }
}

fn pipeline_stages<'t, 'g>(cx: Ctx<'_>, n: NodeRef<'t, 'g>) -> Vec<NodeRef<'t, 'g>> {
    flatten_kinds(n, &["pipeline", "pipeline_stages"])
        .into_iter()
        .filter(|c| {
            !TRIVIA.contains(&c.kind()) && !["|", "|&", "!", "", "\n"].contains(&cx.trim(*c))
        })
        .collect()
}

fn lower_pipeline(cx: Ctx<'_>, stages: &[NodeRef<'_, '_>], d: usize) -> Option<HirExpr> {
    let mut it = stages.iter();
    let mut acc = lower_cmd_expr(cx, *it.next()?, d);
    for &st in it {
        let r = lower_cmd_expr(cx, st, d);
        let sp = acc.span().merge(r.span());
        acc = bin_e(BinOp::Pipeline, acc, r, sp);
    }
    Some(acc)
}

fn lower_cmd_expr(cx: Ctx<'_>, n: NodeRef<'_, '_>, d: usize) -> HirExpr {
    let span = cx.span(n);
    if let Some(sc) = find_first(n, |c| c.kind() == "simple_command") {
        let w = collect_words(sc);
        if let Some(&f) = w.first() {
            return call_e(
                id_e(cx.trim(f), cx.span(f)),
                w[1..]
                    .iter()
                    .map(|x| pos_arg(lower_word(cx, *x, d + 1)))
                    .collect(),
                false,
                false,
                span,
            );
        }
    }
    find_first(n, |c| c.kind() == "extended_test")
        .map(|et| lower_test(cx, et, d + 1))
        .unwrap_or_else(|| raw_e(cx.trim(n), span))
}

fn lower_simple_cmd(cx: Ctx<'_>, n: NodeRef<'_, '_>, d: usize) -> Vec<HirStmt> {
    let (span, mut out, mut stack) = (cx.span(n), Vec::new(), vec![n]);
    while let Some(c) = stack.pop() {
        if c.kind() == "assignment" {
            out.push(lower_assign(cx, c, false, d + 1));
            continue;
        }
        if ["command_substitution", "subshell", "brace_group"].contains(&c.kind()) {
            continue;
        }
        let mut ck = cx.kids(c);
        ck.reverse();
        stack.extend(ck);
    }
    let w = collect_words(n);
    let Some(&f) = w.first() else { return out };
    match cx.trim(f) {
        "return" => out.push(HirStmt::Return {
            value: w.get(1).map(|x| lower_word(cx, *x, d + 1)),
            span,
        }),
        "break" => out.push(HirStmt::Break { label: None, span }),
        "continue" => out.push(HirStmt::Continue { label: None, span }),
        cmd @ ("local" | "export" | "readonly" | "declare") => {
            for &x in &w[1..] {
                if let Some((l, r)) = cx.trim(x).split_once('=') {
                    out.push(HirStmt::VarDecl {
                        target: HirTarget::Ident(l.trim().into()),
                        ty: None,
                        init: Some(lower_rhs(r.trim(), cx.span(x))),
                        is_const: cmd == "readonly",
                        span: cx.span(x),
                    });
                }
            }
        }
        cmd => out.push(expr_stmt(call_e(
            id_e(cmd, cx.span(f)),
            w[1..]
                .iter()
                .map(|x| pos_arg(lower_word(cx, *x, d + 1)))
                .collect(),
            false,
            false,
            span,
        ))),
    }
    out
}

fn lower_assign(cx: Ctx<'_>, n: NodeRef<'_, '_>, is_const: bool, d: usize) -> HirStmt {
    let (span, raw) = (cx.span(n), cx.trim(n));
    if let Some((l, r)) = raw.split_once('=') {
        let (name, op) = l
            .strip_suffix('+')
            .map(|x| (x.trim(), AssignOp::AddAssign))
            .unwrap_or((l.trim(), AssignOp::Assign));
        let val = n
            .children()
            .find(|c| {
                [
                    "word",
                    "double_quoted_string",
                    "single_quoted_string",
                    "command_substitution",
                ]
                .contains(&c.kind())
            })
            .map(|c| lower_word(cx, c, d + 1))
            .unwrap_or_else(|| lower_rhs(r.trim(), span));
        return if is_const {
            HirStmt::VarDecl {
                target: HirTarget::Ident(name.into()),
                ty: None,
                init: Some(val),
                is_const: true,
                span,
            }
        } else {
            HirStmt::Assign {
                target: HirTarget::Ident(name.into()),
                op,
                value: val,
                span,
            }
        };
    }
    expr_stmt(raw_e(raw, span))
}

fn lower_if(cx: Ctx<'_>, n: NodeRef<'_, '_>, d: usize) -> HirStmt {
    let (span, kids) = (cx.span(n), cx.kids(n));
    let tp = kids.iter().position(|c| cx.trim(*c) == "then").unwrap_or(1);
    let cond = kids[1..tp]
        .iter()
        .find_map(|c| {
            find_first(*c, |x| {
                ["extended_test", "pipeline", "simple_command"].contains(&x.kind())
            })
            .map(|x| lower_cmd_expr(cx, x, d + 1))
        })
        .unwrap_or(lit_e(HirLiteral::Bool(true), span));
    let tail = kids.iter().position(|c| c.kind() == "if_tail");
    let then_body = kids[tp + 1..tail.unwrap_or(kids.len())]
        .iter()
        .flat_map(|c| lower_stmt(cx, *c, d + 1))
        .collect();
    let else_body = tail
        .map(|i| {
            let tk = cx.kids(kids[i]);
            match tk.first().map(|c| cx.trim(*c)).unwrap_or("") {
                "elif" => vec![lower_if(cx, kids[i], d + 1)],
                "else" => tk[1..]
                    .iter()
                    .flat_map(|c| lower_stmt(cx, *c, d + 1))
                    .collect(),
                _ => Vec::new(),
            }
        })
        .unwrap_or_default();
    HirStmt::If {
        cond,
        then_body,
        else_body,
        span,
    }
}

fn lower_case(cx: Ctx<'_>, n: NodeRef<'_, '_>, d: usize) -> HirStmt {
    let span = cx.span(n);
    let scrutinee = find_first(n, |c| c.kind() == "word")
        .map(|w| lower_word(cx, w, d + 1))
        .unwrap_or(lit_e(HirLiteral::Null, span));
    let (mut arms, mut default) = (Vec::new(), Vec::new());
    for c in collect_matching(n, |x| ["case_arm", "case_final_arm"].contains(&x.kind())) {
        let pt = find_first(c, |x| x.kind() == "case_patterns")
            .map(|p| cx.trim(p))
            .unwrap_or("*");
        let body: Vec<_> = c
            .children()
            .filter(|x| !["case_patterns", ")", ";;"].contains(&x.kind()))
            .flat_map(|x| lower_stmt(cx, x, d + 1))
            .collect();
        if pt == "*" {
            default = body;
        } else {
            arms.push(HirSwitchArm {
                patterns: pt
                    .split('|')
                    .map(|p| lit_e(HirLiteral::Str(p.trim().into()), cx.span(c)))
                    .collect(),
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

fn lower_for(cx: Ctx<'_>, n: NodeRef<'_, '_>, d: usize) -> HirStmt {
    let (span, kids) = (cx.span(n), cx.kids(n));
    let body = kids
        .iter()
        .position(|c| cx.trim(*c) == "do")
        .map(|i| {
            kids[i + 1..]
                .iter()
                .flat_map(|c| lower_stmt(cx, *c, d + 1))
                .collect()
        })
        .unwrap_or_default();
    let w = find_first(n, |c| c.kind() == "for_header")
        .map(collect_words)
        .unwrap_or_default();
    let iv = w.first().map(|x| HirTarget::Ident(cx.trim(*x).into()));
    let ie = (w.len() > 1).then(|| HirExpr::List {
        elements: w[1..].iter().map(|x| lower_word(cx, *x, d + 1)).collect(),
        span,
    });
    loop_new(None, iv, ie, body, false, span)
}

fn lower_while(cx: Ctx<'_>, n: NodeRef<'_, '_>, is_until: bool, d: usize) -> HirStmt {
    let (span, kids) = (cx.span(n), cx.kids(n));
    let dp = kids.iter().position(|c| cx.trim(*c) == "do").unwrap_or(1);
    let mut cond = kids[1..dp].iter().find_map(|c| {
        find_first(*c, |x| {
            ["extended_test", "pipeline", "simple_command"].contains(&x.kind())
        })
        .map(|x| lower_cmd_expr(cx, x, d + 1))
    });
    if is_until && let Some(c) = cond {
        cond = Some(un_e(UnaryOp::Not, c, span));
    }
    loop_new(
        cond,
        None,
        None,
        kids[dp + 1..]
            .iter()
            .flat_map(|c| lower_stmt(cx, *c, d + 1))
            .collect(),
        false,
        span,
    )
}

fn lower_test(cx: Ctx<'_>, n: NodeRef<'_, '_>, d: usize) -> HirExpr {
    let span = cx.span(n);
    if d >= MAX_DEPTH {
        return raw_e(cx.trim(n), span);
    }
    let kids: Vec<_> = n
        .children()
        .filter(|c| !["spacing", "optional_spacing", "linebreak", "[[", "]]"].contains(&c.kind()))
        .collect();
    if kids.len() == 1 {
        return lower_test(cx, kids[0], d + 1);
    }
    if kids.len() == 2 && cx.trim(kids[0]) == "!" {
        return un_e(UnaryOp::Not, lower_test(cx, kids[1], d + 1), span);
    }
    if kids.len() >= 3 {
        let op = match cx.trim(kids[1]) {
            "==" | "=" | "-eq" => Some(BinOp::Eq),
            "!=" | "-ne" => Some(BinOp::Ne),
            "=~" => Some(BinOp::RegexMatch),
            "<" | "-lt" => Some(BinOp::Lt),
            "-le" => Some(BinOp::Le),
            ">" | "-gt" => Some(BinOp::Gt),
            "-ge" => Some(BinOp::Ge),
            o => parse_bin_op(o),
        };
        if let Some(op) = op {
            return bin_e(
                op,
                lower_test(cx, kids[0], d + 1),
                lower_test(cx, kids[2], d + 1),
                span,
            );
        }
    }
    lower_word(cx, n, d + 1)
}

fn collect_words<'t, 'g>(n: NodeRef<'t, 'g>) -> Vec<NodeRef<'t, 'g>> {
    let (mut out, mut stack) = (Vec::new(), vec![n]);
    while let Some(c) = stack.pop() {
        if c.kind() == "word" {
            out.push(c);
            continue;
        }
        if [
            "command_substitution",
            "subshell",
            "brace_group",
            "assignment",
        ]
        .contains(&c.kind())
        {
            continue;
        }
        let mut ck: Vec<_> = c.children().collect();
        ck.reverse();
        stack.extend(ck);
    }
    out
}

fn lower_word(cx: Ctx<'_>, n: NodeRef<'_, '_>, d: usize) -> HirExpr {
    let (span, text) = (cx.span(n), cx.trim(n));
    if d >= MAX_DEPTH || text.is_empty() {
        return raw_e(text, span);
    }
    if let Some(cs) = find_first(n, |c| c.kind() == "command_substitution")
        && cs.byte_range() == n.byte_range()
    {
        return lower_cmd_expr(cx, cs, d + 1);
    }
    lower_rhs(text, span)
}

fn lower_rhs(rhs: &str, span: Span) -> HirExpr {
    if let Some(i) = rhs.strip_prefix('\'').and_then(|s| s.strip_suffix('\'')) {
        return lit_e(HirLiteral::Str(i.into()), span);
    }
    if let Some(i) = rhs.strip_prefix('"').and_then(|s| s.strip_suffix('"')) {
        return lower_dquote(i, span);
    }
    if let Some(i) = rhs.strip_prefix("${").and_then(|s| s.strip_suffix('}')) {
        let name = i.split([':', '-', '+', '?', '%', '#']).next().unwrap_or(i);
        if !name.is_empty() {
            return id_e(name, span);
        }
    }
    if let Some(r) = rhs.strip_prefix('$')
        && !r.is_empty()
        && r.chars().all(|c| c.is_alphanumeric() || c == '_')
    {
        return id_e(r, span);
    }
    parse_literal("bash", rhs)
        .map(|v| lit_e(v, span))
        .unwrap_or_else(|| lit_e(HirLiteral::Str(rhs.into()), span))
}

fn lower_dquote(inner: &str, span: Span) -> HirExpr {
    if !inner.contains('$') && !inner.contains('`') {
        return lit_e(HirLiteral::Str(inner.into()), span);
    }
    let (mut parts, mut lit, mut chars) = (Vec::new(), String::new(), inner.chars().peekable());
    while let Some(ch) = chars.next() {
        if ch == '\\' {
            if let Some(n) = chars.next() {
                lit.push(n);
            }
        } else if ch == '$' {
            if !lit.is_empty() {
                parts.push(HirTemplatePart::Literal(std::mem::take(&mut lit)));
            }
            match chars.peek().copied() {
                Some('{') => {
                    chars.next();
                    let name: String = chars.by_ref().take_while(|&c| c != '}').collect();
                    parts.push(HirTemplatePart::Expr(id_e(
                        name.split([':', '-', '+', '?']).next().unwrap_or(&name),
                        span,
                    )));
                }
                Some('(') => {
                    chars.next();
                    let (mut d, mut cmd) = (1usize, String::new());
                    for c in chars.by_ref() {
                        if c == '(' {
                            d += 1;
                        } else if c == ')' {
                            d -= 1;
                            if d == 0 {
                                break;
                            }
                        }
                        cmd.push(c);
                    }
                    let mut w = cmd.split_whitespace();
                    parts.push(HirTemplatePart::Expr(call_e(
                        id_e(w.next().unwrap_or(""), span),
                        w.map(|x| pos_arg(lower_rhs(x, span))).collect(),
                        false,
                        false,
                        span,
                    )));
                }
                Some(c)
                    if c.is_alphanumeric() || c == '_' || matches!(c, '@' | '*' | '#' | '?') =>
                {
                    let mut name = String::new();
                    if c.is_ascii_digit() || matches!(c, '@' | '*' | '#' | '?') {
                        name.push(chars.next().unwrap());
                    } else {
                        while chars
                            .peek()
                            .is_some_and(|c| c.is_alphanumeric() || *c == '_')
                        {
                            name.push(chars.next().unwrap());
                        }
                    }
                    parts.push(HirTemplatePart::Expr(id_e(name, span)));
                }
                _ => lit.push('$'),
            }
        } else {
            lit.push(ch);
        }
    }
    if !lit.is_empty() {
        parts.push(HirTemplatePart::Literal(lit));
    }
    HirExpr::Template { parts, span }
}
