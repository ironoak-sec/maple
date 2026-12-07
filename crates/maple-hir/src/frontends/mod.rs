//! Pure-syntax language frontends lowering Ironoak CSTs into [`crate::ir::HirFile`].

pub mod bash;
pub mod c_cpp;
pub mod flat;
pub mod go;
pub mod js_ts;
pub mod jvm_clr;
pub mod php;
pub mod python;
pub mod rust;

use ironoak::{NodeRef, Tree};

use crate::ir::{
    AssignOp, BinOp, HirArg, HirClass, HirExpr, HirField, HirFile, HirFn, HirLiteral, HirParam,
    HirStmt, HirSwitchArm, HirTarget, Span, UnaryOp,
};
use crate::unescape::{parse_regex_literal, unescape_string};

pub(crate) const MAX_DEPTH: usize = 128;

/// Lightweight lowering context shared across all language frontends.
#[derive(Copy, Clone)]
pub(crate) struct Ctx<'a> {
    pub lang: &'static str,
    pub src: &'a str,
}

impl<'a> Ctx<'a> {
    #[inline]
    pub fn new(lang: &'static str, src: &'a str) -> Self {
        Self { lang, src }
    }
    #[inline]
    pub fn text(&self, n: NodeRef<'_, '_>) -> &'a str {
        let r = n.byte_range();
        self.src.get(r.start..r.end).unwrap_or("")
    }
    #[inline]
    pub fn trim(&self, n: NodeRef<'_, '_>) -> &'a str {
        self.text(n).trim()
    }
    #[inline]
    pub fn span(&self, n: NodeRef<'_, '_>) -> Span {
        let r = n.byte_range();
        Span::new(r.start as u32, r.end as u32)
    }
    #[inline]
    pub fn kids<'t, 'g>(&self, n: NodeRef<'t, 'g>) -> Vec<NodeRef<'t, 'g>> {
        n.children().collect()
    }
    #[inline]
    pub fn non_empty_kids<'t, 'g>(&self, n: NodeRef<'t, 'g>) -> Vec<NodeRef<'t, 'g>> {
        n.children().filter(|c| !self.text(*c).is_empty()).collect()
    }
    #[inline]
    pub fn child<'t, 'g>(&self, n: NodeRef<'t, 'g>, kind: &str) -> Option<NodeRef<'t, 'g>> {
        n.children().find(|c| c.kind() == kind)
    }
    #[inline]
    pub fn find_id(&self, n: NodeRef<'_, '_>, kind: &str) -> Option<String> {
        find_first(n, |c| c.kind() == kind).map(|c| self.trim(c).to_string())
    }
    #[inline]
    pub fn lit_or_id(&self, n: NodeRef<'_, '_>) -> HirExpr {
        let (t, s) = (self.trim(n), self.span(n));
        parse_literal(self.lang, t)
            .map(|v| lit_e(v, s))
            .unwrap_or_else(|| id_e(t, s))
    }
}

/// Public CST helper: collect all direct named children of `node`.
#[inline]
pub fn named_children<'t, 'g>(node: NodeRef<'t, 'g>) -> Vec<NodeRef<'t, 'g>> {
    node.named_children().collect()
}

pub(crate) fn find_first<'t, 'g>(
    node: NodeRef<'t, 'g>,
    pred: impl Fn(NodeRef<'t, 'g>) -> bool,
) -> Option<NodeRef<'t, 'g>> {
    let mut stack = vec![node];
    while let Some(cur) = stack.pop() {
        if pred(cur) {
            return Some(cur);
        }
        let mut kids: Vec<_> = cur.children().collect();
        kids.reverse();
        stack.extend(kids);
    }
    None
}

pub(crate) fn collect_matching<'t, 'g>(
    root: NodeRef<'t, 'g>,
    pred: impl Fn(NodeRef<'t, 'g>) -> bool,
) -> Vec<NodeRef<'t, 'g>> {
    let (mut out, mut stack) = (Vec::new(), vec![root]);
    while let Some(cur) = stack.pop() {
        if pred(cur) {
            out.push(cur);
            continue;
        }
        let mut kids: Vec<_> = cur.children().collect();
        kids.reverse();
        stack.extend(kids);
    }
    out
}

pub(crate) fn flatten_kinds<'t, 'g>(root: NodeRef<'t, 'g>, kinds: &[&str]) -> Vec<NodeRef<'t, 'g>> {
    let (mut out, mut stack) = (Vec::new(), vec![root]);
    while let Some(cur) = stack.pop() {
        if kinds.contains(&cur.kind()) {
            let mut kids: Vec<_> = cur.children().collect();
            kids.reverse();
            stack.extend(kids);
        } else {
            out.push(cur);
        }
    }
    out
}

pub(crate) fn is_test_annotation(ann: &str) -> bool {
    let l = ann.to_ascii_lowercase();
    l.contains("test") || l.contains("fact") || l.contains("theory") || l.contains("bench")
}

pub(crate) fn parse_int_lit(raw: &str) -> Option<i64> {
    let s = raw.trim().replace('_', "");
    if s.is_empty() {
        return None;
    }
    let mut t = s.as_str();
    const SFX: &[&str] = &[
        "i128", "u128", "isize", "usize", "i64", "u64", "i32", "u32", "i16", "u16", "i8", "u8",
        "ull", "ULL", "llu", "LLU", "ll", "LL", "ul", "UL", "lu", "LU", "u", "U", "l", "L", "n",
    ];
    for sfx in SFX {
        if let Some(h) = t.strip_suffix(sfx)
            && !h.is_empty()
        {
            t = h;
            break;
        }
    }
    if let Some(h) = t.strip_prefix("0x").or_else(|| t.strip_prefix("0X")) {
        return i64::from_str_radix(h, 16).ok();
    }
    if let Some(b) = t.strip_prefix("0b").or_else(|| t.strip_prefix("0B")) {
        return i64::from_str_radix(b, 2).ok();
    }
    if let Some(o) = t.strip_prefix("0o").or_else(|| t.strip_prefix("0O")) {
        return i64::from_str_radix(o, 8).ok();
    }
    t.parse::<i64>().ok()
}

pub(crate) fn parse_literal(language: &str, raw: &str) -> Option<HirLiteral> {
    let t = raw.trim();
    match t {
        "" => return None,
        "true" | "True" | "TRUE" => return Some(HirLiteral::Bool(true)),
        "false" | "False" | "FALSE" => return Some(HirLiteral::Bool(false)),
        "null" | "None" | "nil" | "NULL" | "nullptr" | "undefined" => {
            return Some(HirLiteral::Null);
        }
        _ => {}
    }
    if let Some(s) = unescape_string(language, t) {
        return Some(HirLiteral::Str(s));
    }
    if let Some((pattern, flags)) = parse_regex_literal(language, t) {
        return Some(HirLiteral::Regex { pattern, flags });
    }
    if let Some(i) = parse_int_lit(t) {
        return Some(HirLiteral::Int(i));
    }
    let f = t.replace('_', "");
    let f = f
        .strip_suffix("f64")
        .or_else(|| f.strip_suffix("f32"))
        .or_else(|| f.strip_suffix(['f', 'F', 'd', 'D', 'm', 'M']))
        .unwrap_or(&f);
    (f.contains('.') || f.contains('e') || f.contains('E'))
        .then(|| f.parse::<f64>().ok())
        .flatten()
        .map(HirLiteral::Float)
}

pub(crate) fn parse_assign_op(op: &str) -> Option<AssignOp> {
    Some(match op.trim() {
        "=" | ":=" => AssignOp::Assign,
        "+=" => AssignOp::AddAssign,
        "-=" => AssignOp::SubAssign,
        "*=" => AssignOp::MulAssign,
        "/=" | "//=" => AssignOp::DivAssign,
        "%=" => AssignOp::ModAssign,
        ".=" => AssignOp::ConcatAssign,
        "|=" | "||=" => AssignOp::BitOrAssign,
        "&=" | "&&=" => AssignOp::BitAndAssign,
        "??=" => AssignOp::NullCoalesceAssign,
        _ => return None,
    })
}

pub(crate) fn parse_bin_op(op: &str) -> Option<BinOp> {
    Some(match op.trim() {
        "+" => BinOp::Add,
        "-" => BinOp::Sub,
        "*" | "**" => BinOp::Mul,
        "/" | "//" => BinOp::Div,
        "%" => BinOp::Mod,
        "==" | "===" => BinOp::Eq,
        "!=" | "!==" | "<>" => BinOp::Ne,
        "<" => BinOp::Lt,
        "<=" => BinOp::Le,
        ">" => BinOp::Gt,
        ">=" => BinOp::Ge,
        "&&" | "and" => BinOp::And,
        "||" | "or" => BinOp::Or,
        "&" => BinOp::BitAnd,
        "|" => BinOp::BitOr,
        "^" => BinOp::BitXor,
        "<<" => BinOp::Shl,
        ">>" | ">>>" => BinOp::Shr,
        "in" => BinOp::In,
        "not in" => BinOp::NotIn,
        "is" | "instanceof" => BinOp::Is,
        "is not" => BinOp::IsNot,
        "=~" => BinOp::RegexMatch,
        "!~" => BinOp::RegexNotMatch,
        "??" | "?:" => BinOp::NullCoalesce,
        "|>" => BinOp::Pipeline,
        _ => return None,
    })
}

pub(crate) fn parse_unary_op(op: &str) -> Option<UnaryOp> {
    Some(match op.trim() {
        "-" => UnaryOp::Neg,
        "!" | "not" => UnaryOp::Not,
        "~" => UnaryOp::BitNot,
        "+" => UnaryOp::Plus,
        _ => return None,
    })
}

pub(crate) fn expr_to_target(expr: HirExpr) -> HirTarget {
    match expr {
        HirExpr::Ident { name, .. } if name == "_" => HirTarget::Wildcard,
        HirExpr::Ident { name, .. } => HirTarget::Ident(name),
        HirExpr::Field { base, field, .. } => HirTarget::Field { base, field },
        HirExpr::Index { base, index, .. } => HirTarget::Index { base, index },
        HirExpr::List { elements, .. } => {
            HirTarget::Destructure(elements.into_iter().map(expr_to_target).collect())
        }
        HirExpr::Deref { expr, .. } => expr_to_target(*expr),
        HirExpr::Raw { text, .. } => match text.trim() {
            "" | "_" => HirTarget::Wildcard,
            t => HirTarget::Ident(t.to_string()),
        },
        _ => HirTarget::Wildcard,
    }
}

// Compact HIR constructors
#[inline]
pub(crate) fn lit_e(value: HirLiteral, span: Span) -> HirExpr {
    HirExpr::Lit { value, span }
}
#[inline]
pub(crate) fn id_e(name: impl Into<String>, span: Span) -> HirExpr {
    HirExpr::Ident {
        name: name.into(),
        span,
    }
}
#[inline]
pub(crate) fn raw_e(text: impl Into<String>, span: Span) -> HirExpr {
    HirExpr::Raw {
        text: text.into(),
        span,
    }
}
#[inline]
pub(crate) fn fld_e(base: HirExpr, field: String, optional: bool, span: Span) -> HirExpr {
    HirExpr::Field {
        base: Box::new(base),
        field,
        optional,
        span,
    }
}
#[inline]
pub(crate) fn idx_e(base: HirExpr, index: HirExpr, optional: bool, span: Span) -> HirExpr {
    HirExpr::Index {
        base: Box::new(base),
        index: Box::new(index),
        optional,
        span,
    }
}
#[inline]
pub(crate) fn call_e(
    callee: HirExpr,
    args: Vec<HirArg>,
    is_new: bool,
    optional: bool,
    span: Span,
) -> HirExpr {
    HirExpr::Call {
        callee: Box::new(callee),
        args,
        is_new,
        optional,
        span,
    }
}
#[inline]
pub(crate) fn bin_e(op: BinOp, left: HirExpr, right: HirExpr, span: Span) -> HirExpr {
    HirExpr::Binary {
        op,
        left: Box::new(left),
        right: Box::new(right),
        span,
    }
}
#[inline]
pub(crate) fn un_e(op: UnaryOp, operand: HirExpr, span: Span) -> HirExpr {
    HirExpr::Unary {
        op,
        operand: Box::new(operand),
        span,
    }
}
#[inline]
pub(crate) fn pos_arg(value: HirExpr) -> HirArg {
    HirArg {
        name: None,
        value,
        is_spread: false,
    }
}
#[inline]
pub(crate) fn expr_stmt(expr: HirExpr) -> HirStmt {
    let span = expr.span();
    HirStmt::Expr { expr, span }
}
#[inline]
pub(crate) fn assign_or_expr(expr: HirExpr) -> HirStmt {
    match expr {
        HirExpr::AssignExpr {
            target,
            op,
            value,
            span,
        } => HirStmt::Assign {
            target,
            op,
            value: *value,
            span,
        },
        other => expr_stmt(other),
    }
}
#[inline]
pub(crate) fn param_new(
    name: String,
    ty: Option<String>,
    default: Option<HirExpr>,
    span: Span,
) -> HirParam {
    HirParam {
        name,
        ty,
        annotations: Vec::new(),
        default,
        span,
    }
}
#[inline]
pub(crate) fn field_new(
    name: String,
    ty: Option<String>,
    init: Option<HirExpr>,
    is_const: bool,
    span: Span,
) -> HirField {
    HirField {
        name,
        ty,
        init,
        is_const,
        span,
    }
}
#[inline]
pub(crate) fn class_new(
    name: String,
    bases: Vec<String>,
    annotations: Vec<String>,
    fields: Vec<HirField>,
    methods: Vec<HirFn>,
    span: Span,
) -> HirClass {
    HirClass {
        name,
        bases,
        annotations,
        fields,
        methods,
        span,
    }
}
#[inline]
pub(crate) fn fn_new(name: String, class_name: Option<&str>, span: Span) -> HirFn {
    HirFn {
        name,
        class_name: class_name.map(str::to_string),
        params: Vec::new(),
        return_ty: None,
        annotations: Vec::new(),
        is_method: class_name.is_some(),
        is_constructor: false,
        is_async: false,
        is_test: false,
        body: Vec::new(),
        span,
    }
}
#[inline]
pub(crate) fn loop_new(
    cond: Option<HirExpr>,
    iter_var: Option<HirTarget>,
    iter_expr: Option<HirExpr>,
    body: Vec<HirStmt>,
    is_do_while: bool,
    span: Span,
) -> HirStmt {
    HirStmt::Loop {
        init: None,
        cond,
        update: None,
        iter_var,
        iter_expr,
        body,
        is_do_while,
        span,
    }
}

pub(crate) fn lower_paren_if<'t, 'g>(
    cx: Ctx<'_>,
    node: NodeRef<'t, 'g>,
    mut le: impl FnMut(NodeRef<'t, 'g>) -> HirExpr,
    mut lb: impl FnMut(NodeRef<'t, 'g>) -> Vec<HirStmt>,
) -> HirStmt {
    let (span, kids) = (cx.span(node), cx.kids(node));
    let lp = kids.iter().position(|c| cx.trim(*c) == "(");
    let rp = kids.iter().position(|c| cx.trim(*c) == ")");
    let cond = match (lp, rp) {
        (Some(l), Some(r)) if r > l + 1 => le(kids[l + 1]),
        _ => lit_e(HirLiteral::Bool(true), span),
    };
    let then_body = rp
        .and_then(|r| kids.get(r + 1))
        .map(|n| lb(*n))
        .unwrap_or_default();
    let else_body = kids
        .iter()
        .position(|c| cx.trim(*c) == "else")
        .and_then(|e| kids.get(e + 1))
        .map(|n| lb(*n))
        .unwrap_or_default();
    HirStmt::If {
        cond,
        then_body,
        else_body,
        span,
    }
}

pub(crate) fn lower_paren_while<'t, 'g>(
    cx: Ctx<'_>,
    node: NodeRef<'t, 'g>,
    is_do: bool,
    blk_kind: &str,
    mut le: impl FnMut(NodeRef<'t, 'g>) -> HirExpr,
    mut lb: impl FnMut(NodeRef<'t, 'g>) -> Vec<HirStmt>,
) -> HirStmt {
    let (span, kids) = (cx.span(node), cx.kids(node));
    let cond = kids
        .iter()
        .position(|c| cx.trim(*c) == "(")
        .and_then(|i| kids.get(i + 1))
        .map(|n| le(*n));
    let body = kids
        .iter()
        .find(|c| c.kind() == blk_kind)
        .or_else(|| if is_do { kids.get(1) } else { kids.last() })
        .map(|b| lb(*b))
        .unwrap_or_default();
    loop_new(cond, None, None, body, is_do, span)
}

pub(crate) fn lower_c_switch<'t, 'g>(
    cx: Ctx<'_>,
    node: NodeRef<'t, 'g>,
    arm_pred: impl Fn(NodeRef<'t, 'g>) -> bool,
    falls_through: bool,
    mut le: impl FnMut(NodeRef<'t, 'g>) -> HirExpr,
    mut ls: impl FnMut(NodeRef<'t, 'g>) -> Vec<HirStmt>,
) -> HirStmt {
    let (span, kids) = (cx.span(node), cx.kids(node));
    let scrutinee = kids
        .iter()
        .position(|c| cx.trim(*c) == "(")
        .and_then(|i| kids.get(i + 1).copied())
        .map(&mut le)
        .unwrap_or(lit_e(HirLiteral::Null, span));
    let (mut arms, mut default) = (Vec::new(), Vec::new());
    for cur in collect_matching(node, arm_pred) {
        let t = cx.trim(cur);
        let body: Vec<HirStmt> = cur
            .children()
            .filter(|c| {
                !c.kind().contains("label")
                    && !["case", "default", ":", "->", ";"].contains(&cx.trim(*c))
            })
            .flat_map(&mut ls)
            .collect();
        if t.starts_with("default") {
            default = body;
        } else {
            let p = t
                .split(':')
                .next()
                .unwrap_or(t)
                .trim_start_matches("case")
                .trim();
            arms.push(HirSwitchArm {
                patterns: vec![raw_e(p, cx.span(cur))],
                body,
                falls_through,
                span: cx.span(cur),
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

pub(crate) fn lower_common_expr<'t, 'g>(
    cx: Ctx<'_>,
    kids: &[NodeRef<'t, 'g>],
    text: &str,
    span: Span,
    mut le: impl FnMut(NodeRef<'t, 'g>) -> HirExpr,
) -> HirExpr {
    if kids.len() == 2
        && let Some(op) = parse_unary_op(cx.text(kids[0]))
    {
        return un_e(op, le(kids[1]), span);
    }
    if kids.len() == 5 && cx.trim(kids[1]) == "?" && cx.trim(kids[3]) == ":" {
        return HirExpr::Ternary {
            cond: Box::new(le(kids[0])),
            then_expr: Box::new(le(kids[2])),
            else_expr: Box::new(le(kids[4])),
            span,
        };
    }
    if kids.len() == 3 {
        let mid = cx.trim(kids[1]);
        if cx.trim(kids[0]) == "(" && cx.trim(kids[2]) == ")" {
            return le(kids[1]);
        }
        if let Some(op) = parse_assign_op(mid) {
            return HirExpr::AssignExpr {
                target: expr_to_target(le(kids[0])),
                op,
                value: Box::new(le(kids[2])),
                span,
            };
        }
        if let Some(op) = parse_bin_op(mid) {
            return bin_e(op, le(kids[0]), le(kids[2]), span);
        }
    }
    if kids.len() == 1 {
        return le(kids[0]);
    }
    parse_literal(cx.lang, text)
        .map(|v| lit_e(v, span))
        .unwrap_or_else(|| raw_e(text, span))
}

pub(crate) fn collect_pos_args<'t, 'g>(
    cx: Ctx<'_>,
    node: NodeRef<'t, 'g>,
    pred: impl Fn(NodeRef<'t, 'g>) -> bool,
    mut le: impl FnMut(NodeRef<'t, 'g>) -> HirExpr,
) -> Vec<HirArg> {
    collect_matching(node, pred)
        .into_iter()
        .filter(|c| !["(", ")", ",", ""].contains(&cx.trim(*c)))
        .map(|c| pos_arg(le(c)))
        .collect()
}

pub(crate) fn is_ident_text(s: &str) -> bool {
    let mut chars = s.chars();
    chars
        .next()
        .is_some_and(|c| c.is_alphabetic() || c == '_' || c == '$')
        && chars.all(|c| c.is_alphanumeric() || c == '_' || c == '$')
}

pub(crate) fn collect_const_from_decl(
    target: &HirTarget,
    init: Option<&HirExpr>,
    is_const: bool,
    out: &mut Vec<(String, HirLiteral)>,
) {
    if is_const
        && let HirTarget::Ident(name) = target
        && let Some(HirExpr::Lit { value, .. }) = init
    {
        out.push((name.clone(), value.clone()));
    }
}

pub(crate) fn fallback_lower(language: &'static str, tree: &Tree<'_>, source: &str) -> HirFile {
    let mut file = HirFile::new(language);
    let cx = Ctx::new(language, source);
    let root = tree.root();
    let text = cx.trim(root);
    if !text.is_empty() {
        file.top_stmts.push(expr_stmt(raw_e(text, cx.span(root))));
    }
    file
}

pub(crate) fn split_top_level(s: &str, sep: char) -> Vec<&str> {
    let (mut parts, mut d, mut q, mut esc, mut st) = (Vec::new(), 0usize, None, false, 0usize);
    for (i, ch) in s.char_indices() {
        if let Some(qc) = q {
            if esc {
                esc = false;
            } else if ch == '\\' {
                esc = true;
            } else if ch == qc {
                q = None;
            }
            continue;
        }
        match ch {
            '"' | '\'' | '`' => q = Some(ch),
            '(' | '[' | '{' => d += 1,
            ')' | ']' | '}' => d = d.saturating_sub(1),
            c if c == sep && d == 0 => {
                if let Some(p) = s.get(st..i) {
                    parts.push(p.trim());
                }
                st = i + ch.len_utf8();
            }
            _ => {}
        }
    }
    if let Some(tail) = s.get(st..)
        && !tail.trim().is_empty()
    {
        parts.push(tail.trim());
    }
    parts
}
