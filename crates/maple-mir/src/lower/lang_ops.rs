//! Language-specific pure syntactic lowering helpers:
//! - JS/TS closure parameter recovery
//! - Bash parameter-expansion normalization, string interpolation expansion, and CGI env reads
//! - C# `using` / `await using` / `fixed` / `lock` statement CST recovery
//! - PHP dynamic `include` / `include_once` / `require` / `require_once` expression recovery

use ironoak::NodeRef;
use ironoak_hir::{
    HirCatch, HirExpr, HirFn, HirParam, HirStmt, HirTarget, HirTemplatePart, Span, lower_to_hir,
};

use crate::ir::{Callee, MirInstKind, MirType, Operand, Place, Rvalue};

use super::preproc::{is_ident_continue, is_ident_start, is_simple_ident};
use super::switch::with_cached_parser;
use super::{FnBuilder, slice_span};

/// Recovers missing parameters or TS type annotations from a JS/TS closure header
/// (`(req: Request, res: Response) => ...`, `async (req, res) => ...`, `req => ...`,
/// `function(req, res) { ... }`) when upstream HIR omits them.
pub(super) fn recover_closure_params(
    lang: &str,
    source: &str,
    span: Span,
    hir_params: &[HirParam],
) -> Vec<HirParam> {
    if !matches!(lang, "javascript" | "typescript") {
        return hir_params.to_vec();
    }
    let slice = slice_span(source, span).trim();
    let Some(rec) = parse_js_ts_closure_header_params(slice, span) else {
        return hir_params.to_vec();
    };
    let fills_ty = rec.len() == hir_params.len()
        && rec
            .iter()
            .zip(hir_params.iter())
            .any(|(r, h)| r.ty.is_some() && h.ty.is_none());
    if rec.len() > hir_params.len() || fills_ty {
        rec
    } else {
        hir_params.to_vec()
    }
}

fn parse_js_ts_closure_header_params(slice: &str, span: Span) -> Option<Vec<HirParam>> {
    let mut s = slice.trim();
    if let Some(rest) = s.strip_prefix("async")
        && rest.starts_with(|c: char| c.is_ascii_whitespace() || c == '(')
    {
        s = rest.trim_start();
    }
    if let Some(rest) = s.strip_prefix("function")
        && !rest
            .as_bytes()
            .first()
            .copied()
            .is_some_and(is_ident_continue)
    {
        let lp = rest.find('(')?;
        let rp = find_matching_delim(rest, lp, b'(', b')')?;
        return Some(split_js_ts_params(&rest[lp + 1..rp], span));
    }
    let arrow = find_top_level_seq(s, b"=>", false)?;
    let header = s[..arrow].trim();
    if header.starts_with('(') {
        let rp = find_matching_delim(header, 0, b'(', b')')?;
        return Some(split_js_ts_params(&header[1..rp], span));
    }
    is_simple_ident(header).then(|| {
        vec![HirParam {
            name: header.to_string(),
            ty: None,
            default: None,
            annotations: Vec::new(),
            span,
        }]
    })
}

fn skip_quoted(b: &[u8], start: usize) -> usize {
    let (q, mut i) = (b[start], start + 1);
    while i < b.len() {
        if b[i] == b'\\' {
            i += 2;
            continue;
        }
        if b[i] == q {
            return i + 1;
        }
        i += 1;
    }
    b.len()
}

fn find_matching_delim(s: &str, open_idx: usize, open: u8, close: u8) -> Option<usize> {
    let b = s.as_bytes();
    if b.get(open_idx) != Some(&open) {
        return None;
    }
    let (mut i, mut depth) = (open_idx, 0i32);
    while i < b.len() {
        match b[i] {
            b'"' | b'\'' | b'`' => {
                i = skip_quoted(b, i);
                continue;
            }
            c if c == open => depth += 1,
            c if c == close => {
                depth -= 1;
                if depth == 0 {
                    return Some(i);
                }
            }
            _ => {}
        }
        i += 1;
    }
    None
}

fn find_top_level_seq(s: &str, needle: &[u8], track_angle: bool) -> Option<usize> {
    let b = s.as_bytes();
    let (mut i, mut p, mut br, mut bk, mut an) = (0usize, 0i32, 0i32, 0i32, 0i32);
    while i + needle.len() <= b.len() {
        if p == 0 && br == 0 && bk == 0 && an == 0 && &b[i..i + needle.len()] == needle {
            return Some(i);
        }
        match b[i] {
            b'"' | b'\'' | b'`' => {
                i = skip_quoted(b, i);
                continue;
            }
            b'(' => p += 1,
            b')' => p -= 1,
            b'{' => br += 1,
            b'}' => br -= 1,
            b'[' => bk += 1,
            b']' => bk -= 1,
            b'<' if track_angle => an += 1,
            b'>' if track_angle && an > 0 => an -= 1,
            _ => {}
        }
        i += 1;
    }
    None
}

fn split_js_ts_params(inner: &str, span: Span) -> Vec<HirParam> {
    let mut out = Vec::new();
    let mut rest = inner;
    while !rest.is_empty() {
        let (part, next) = match find_top_level_seq(rest, b",", true) {
            Some(idx) => (&rest[..idx], &rest[idx + 1..]),
            None => (rest, ""),
        };
        rest = next;
        let mut p = part.trim().trim_start_matches("...").trim();
        for kw in ["public", "private", "protected", "readonly"] {
            if let Some(r) = p.strip_prefix(kw)
                && r.starts_with(char::is_whitespace)
            {
                p = r.trim_start();
            }
        }
        let no_def = find_top_level_seq(p, b"=", true)
            .map_or(p, |i| &p[..i])
            .trim();
        let (lhs, ty) = match find_top_level_seq(no_def, b":", true) {
            Some(i) => {
                let t = no_def[i + 1..].trim();
                (no_def[..i].trim(), (!t.is_empty()).then(|| t.to_string()))
            }
            None => (no_def, None),
        };
        let name = lhs.trim_end_matches('?').trim();
        if is_simple_ident(name) {
            out.push(HirParam {
                name: name.to_string(),
                ty,
                default: None,
                annotations: Vec::new(),
                span,
            });
        }
    }
    out
}

pub(super) fn is_bash_cgi_env_var(name: &str) -> bool {
    name.starts_with("HTTP_")
        || name.starts_with("REMOTE_")
        || name.starts_with("SERVER_")
        || name.starts_with("REQUEST_")
        || name.starts_with("CONTENT_")
        || name.starts_with("SCRIPT_")
        || name.starts_with("DOCUMENT_")
        || name.starts_with("REDIRECT_")
        || name.starts_with("SSL_")
        || matches!(
            name,
            "QUERY_STRING"
                | "COOKIE"
                | "PATH_INFO"
                | "PATH_TRANSLATED"
                | "GATEWAY_INTERFACE"
                | "AUTH_TYPE"
                | "PHP_SELF"
                | "ORIG_PATH_INFO"
        )
}

fn normalize_bash_var_name(raw: &str) -> &str {
    let s = raw.trim().trim_start_matches('$').trim_start_matches('!');
    s.split([',', '^', '@', '[', ':', '-', '+', '=', '?', '/', '#', '%'])
        .next()
        .unwrap_or(s)
        .trim()
}

impl<'m, 'a> FnBuilder<'m, 'a> {
    /// Lowers a Bash identifier / parameter expansion (`$HTTP_HOST`, `${var,,}`, `${#var}`,
    /// `${user_input//$'\x00'/}`), emitting `getenv(...)` for unbound CGI/HTTP env vars.
    pub(super) fn lower_bash_ident(&mut self, raw_name: &str, sp: (u32, u32)) -> Option<Operand> {
        let src = slice_span(self.mctx.source, Span::new(sp.0, sp.1)).trim();
        if src.starts_with("${#") || raw_name.is_empty() {
            let tmp = self.alloc_temp(
                MirType::Int {
                    bits: 64,
                    signed: false,
                },
                sp,
            );
            return Some(Operand::Copy(Place::Local(tmp)));
        }
        if raw_name.starts_with('$')
            && (raw_name[1..].chars().all(|c| c.is_ascii_digit())
                || matches!(&raw_name[1..], "@" | "*"))
        {
            return None;
        }
        let clean = normalize_bash_var_name(raw_name);
        if clean.is_empty() {
            return None;
        }
        if let Some(id) = self.lookup_local(clean) {
            return Some(Operand::Copy(self.local_place(id)));
        }
        if let Some(&gid) = self.mctx.global_by_name.get(clean) {
            return Some(Operand::Copy(Place::Global(gid)));
        }
        if is_bash_cgi_env_var(clean) {
            let tmp = self.alloc_temp(MirType::Str, sp);
            self.emit(
                MirInstKind::Call {
                    dest: Some(tmp),
                    callee: Callee::Direct("getenv".to_string()),
                    args: vec![Operand::ConstStr(clean.to_string())],
                    arg_names: vec![None],
                    is_new: false,
                },
                sp,
            );
            return Some(Operand::Copy(Place::Local(tmp)));
        }
        if clean != raw_name {
            let gid = self
                .mctx
                .register_global(clean.to_string(), None, None, false, false, sp);
            return Some(Operand::Copy(Place::Global(gid)));
        }
        None
    }

    /// Expands unquoted/double-quoted Bash strings or raw fragments containing `${var...}` / `$VAR`.
    pub(super) fn try_expand_bash_interp(&mut self, text: &str, sp: (u32, u32)) -> Option<Operand> {
        if !text.contains('$') {
            return None;
        }
        let raw_src = slice_span(self.mctx.source, Span::new(sp.0, sp.1)).trim();
        if (raw_src.starts_with('\'') && raw_src.ends_with('\'')) || raw_src.starts_with("$'") {
            return None;
        }
        let (bytes, mut i, mut lit_start, mut parts, mut found) =
            (text.as_bytes(), 0usize, 0usize, Vec::new(), false);
        while i < bytes.len() {
            if bytes[i] == b'\\' && i + 1 < bytes.len() {
                i += 2;
                continue;
            }
            if bytes[i] == b'$' && i + 1 < bytes.len() {
                if bytes[i + 1] == b'{'
                    && let Some(close) = find_matching_delim(text, i + 1, b'{', b'}')
                {
                    if i > lit_start {
                        parts.push(Operand::ConstStr(text[lit_start..i].to_string()));
                    }
                    let inner = &text[i + 2..close];
                    let op = if inner.starts_with('#') {
                        Operand::Copy(Place::Local(self.alloc_temp(
                            MirType::Int {
                                bits: 64,
                                signed: false,
                            },
                            sp,
                        )))
                    } else {
                        self.lower_ident_expr(normalize_bash_var_name(inner), sp)
                    };
                    parts.push(op);
                    found = true;
                    i = close + 1;
                    lit_start = i;
                    continue;
                }
                if is_ident_start(bytes[i + 1]) {
                    let mut j = i + 1;
                    while j < bytes.len() && is_ident_continue(bytes[j]) {
                        j += 1;
                    }
                    if i > lit_start {
                        parts.push(Operand::ConstStr(text[lit_start..i].to_string()));
                    }
                    parts.push(self.lower_ident_expr(&text[i + 1..j], sp));
                    found = true;
                    i = j;
                    lit_start = i;
                    continue;
                }
            }
            i += 1;
        }
        if !found {
            return None;
        }
        if lit_start < bytes.len() {
            parts.push(Operand::ConstStr(text[lit_start..].to_string()));
        }
        if parts.len() == 1 {
            return parts.pop();
        }
        let tmp = self.alloc_temp(MirType::Str, sp);
        self.emit(
            MirInstKind::Assign {
                dest: tmp,
                rvalue: Rvalue::StringConcat(parts),
            },
            sp,
        );
        Some(Operand::Copy(Place::Local(tmp)))
    }

    /// Recovers C# `using (...) body`, `await using (...) body`, `fixed (...) body`, and
    /// `lock (...) body` statements when pinned upstream HIR drops the resource declaration
    /// and/or body block inside `HirStmt::Try`.
    pub(super) fn try_lower_csharp_using_stmt(&mut self, body: &[HirStmt], span: Span) -> bool {
        let slice = slice_span(self.mctx.source, span).trim_start();
        if !is_csharp_scoped_stmt_prefix(slice) {
            return false;
        }
        // Idempotent guard: if upstream HIR already lowered the resource decl or body statements,
        // avoid redundant re-parsing.
        let has_vardecl = body.iter().any(|s| matches!(s, HirStmt::VarDecl { .. }));
        if has_vardecl || body.len() >= 2 {
            return false;
        }
        let Some((header_stmts, body_stmts)) = extract_csharp_scoped_stmt(self.mctx.source, span)
        else {
            return false;
        };
        self.push_scope();
        self.lower_stmts(&header_stmts);
        self.lower_stmts(&body_stmts);
        self.pop_scope();
        true
    }

    /// Recovers a C# `using_resource` declaration (`var s = GetAsync()`) flattened into
    /// `HirStmt::Expr(HirExpr::Ident { name: "var s = GetAsync()" })` under pinned upstream HIR
    /// when `await using (...)` is not matched as a leading keyword.
    pub(super) fn try_lower_csharp_raw_resource_decl(
        &mut self,
        expr: &HirExpr,
        span: Span,
    ) -> bool {
        let HirExpr::Ident { name, .. } = expr else {
            return false;
        };
        if !name.contains('=') {
            return false;
        }
        let start = (span.start as usize).min(self.mctx.source.len());
        let end = (span.end as usize).min(self.mctx.source.len());
        if start >= end
            || !self.mctx.source.is_char_boundary(start)
            || !self.mctx.source.is_char_boundary(end)
        {
            return false;
        }
        let Some(stmts) = parse_csharp_stmt_fragment(self.mctx.source, (start, end), true) else {
            return false;
        };
        if !stmts.iter().any(|s| matches!(s, HirStmt::VarDecl { .. })) {
            return false;
        }
        self.lower_stmts(&stmts);
        true
    }

    /// Recovers PHP dynamic `include` / `include_once` / `require` / `require_once` expressions
    /// (including optional `@` error-control prefix) into direct MIR `Call` instructions when
    /// pinned upstream HIR classifies `include_expression` as an import / flattened identifier.
    pub(super) fn try_lower_php_include_expr(
        &mut self,
        raw_text: &str,
        sp: (u32, u32),
    ) -> Option<Operand> {
        let src_raw = slice_span(self.mctx.source, Span::new(sp.0, sp.1));
        let src_trimmed = src_raw.trim();
        let use_src = !src_trimmed.is_empty() && split_php_include_expr(src_trimmed).is_some();
        let candidate = if use_src {
            src_trimmed
        } else {
            raw_text.trim()
        };
        let (kw, arg_offset_in_cand, arg_str) = split_php_include_expr(candidate)?;
        let arg_trimmed = arg_str.trim();
        if arg_trimmed.is_empty() {
            return None;
        }

        let (orig_start, orig_end) = if use_src {
            let slice_start = (sp.0 as usize).min(self.mctx.source.len());
            let lead_ws = src_raw.len() - src_raw.trim_start().len();
            let arg_lead_ws = arg_str.len() - arg_str.trim_start().len();
            let s = (slice_start + lead_ws + arg_offset_in_cand + arg_lead_ws)
                .min(self.mctx.source.len());
            let e = (s + arg_trimmed.len()).min(self.mctx.source.len());
            (s, e)
        } else {
            (sp.0 as usize, sp.1 as usize)
        };

        let arg_hir = parse_php_expr_fragment(arg_trimmed, orig_start, orig_end)?;
        let arg_op = self.lower_expr(&arg_hir);
        let ret_tmp = self.alloc_temp(MirType::Unknown, sp);
        self.emit(
            MirInstKind::Call {
                dest: Some(ret_tmp),
                callee: Callee::Direct(kw.to_string()),
                args: vec![arg_op],
                arg_names: vec![None],
                is_new: false,
            },
            sp,
        );
        Some(Operand::Copy(Place::Local(ret_tmp)))
    }
}

// =============================================================================
// C# Scoped Resource Statement (`using` / `fixed` / `lock`) CST Recovery
// =============================================================================

fn starts_with_kw(s: &str, kw: &str) -> bool {
    s.strip_prefix(kw).is_some_and(|rest| {
        !rest
            .as_bytes()
            .first()
            .copied()
            .is_some_and(is_ident_continue)
    })
}

fn is_csharp_scoped_stmt_prefix(s: &str) -> bool {
    if starts_with_kw(s, "await") {
        let rest = s["await".len()..].trim_start();
        return starts_with_kw(rest, "using")
            && rest["using".len()..].trim_start().starts_with('(');
    }
    for kw in ["using", "fixed", "lock"] {
        if starts_with_kw(s, kw) && s[kw.len()..].trim_start().starts_with('(') {
            return true;
        }
    }
    false
}

fn extract_csharp_scoped_stmt(
    source: &str,
    stmt_span: Span,
) -> Option<(Vec<HirStmt>, Vec<HirStmt>)> {
    let start = (stmt_span.start as usize).min(source.len());
    let end = (stmt_span.end as usize).min(source.len());
    if start >= end || !source.is_char_boundary(start) || !source.is_char_boundary(end) {
        return None;
    }
    let slice = &source[start..end];
    let prefix = "class __MapleUsing__ { async void __m__() {\n";
    let suffix = "\n} }";
    let wrapped = format!("{prefix}{slice}{suffix}");
    let prefix_len = prefix.len();

    let (header_range, body_range) = with_cached_parser("csharp", |parser| {
        let tree = parser.parse(&wrapped).ok()?;
        let scoped = find_csharp_scoped_stmt_node(tree.root(), &wrapped)?;
        let mut saw_lp = false;
        let mut saw_rp = false;
        let mut hdr_range = None;
        let mut bdy_range = None;
        for ch in scoped.children() {
            let r = ch.byte_range();
            let txt = wrapped.get(r.start..r.end).unwrap_or("").trim();
            if txt.is_empty() {
                continue;
            }
            if !saw_lp {
                if txt == "(" {
                    saw_lp = true;
                }
            } else if !saw_rp {
                if txt == ")" {
                    saw_rp = true;
                } else if hdr_range.is_none() {
                    hdr_range = map_subrange(r, prefix_len, start, end);
                }
            } else if bdy_range.is_none() {
                bdy_range = map_subrange(r, prefix_len, start, end);
                break;
            }
        }
        Some((hdr_range, bdy_range))
    })??;

    let header_stmts = match header_range {
        Some(hr) if hr.0 < hr.1 => parse_csharp_stmt_fragment(source, hr, true).unwrap_or_default(),
        _ => Vec::new(),
    };
    let body_stmts = match body_range {
        Some(br) if br.0 < br.1 => {
            parse_csharp_stmt_fragment(source, br, false).unwrap_or_default()
        }
        _ => Vec::new(),
    };
    if header_stmts.is_empty() && body_stmts.is_empty() {
        return None;
    }
    Some((header_stmts, body_stmts))
}

fn find_csharp_scoped_stmt_node<'t, 'g>(
    node: NodeRef<'t, 'g>,
    src: &str,
) -> Option<NodeRef<'t, 'g>> {
    if matches!(node.kind(), "closed_statement" | "open_statement") {
        let mut toks = node.children().filter_map(|c| {
            let r = c.byte_range();
            let t = src.get(r.start..r.end)?.trim();
            (!t.is_empty()).then_some(t)
        });
        let first = toks.next();
        let second = toks.next();
        if matches!(first, Some("using" | "fixed" | "lock"))
            || (first == Some("await") && second == Some("using"))
        {
            return Some(node);
        }
    }
    for ch in node.children() {
        if let Some(found) = find_csharp_scoped_stmt_node(ch, src) {
            return Some(found);
        }
    }
    None
}

fn parse_csharp_stmt_fragment(
    source: &str,
    range: (usize, usize),
    append_semi: bool,
) -> Option<Vec<HirStmt>> {
    let (start, end) = range;
    if start >= end || !source.is_char_boundary(start) || !source.is_char_boundary(end) {
        return None;
    }
    let fragment = &source[start..end];
    if fragment.trim().is_empty() {
        return Some(Vec::new());
    }
    let prefix = "class __MapleFrag__ { async void __m__() {\n";
    let suffix = if append_semi && !fragment.trim_end().ends_with(';') {
        ";\n} }"
    } else {
        "\n} }"
    };
    let wrapped = format!("{prefix}{fragment}{suffix}");
    let prefix_len = prefix.len();

    let mut stmts = with_cached_parser("csharp", |parser| {
        let tree = parser.parse(&wrapped).ok()?;
        let hir = lower_to_hir("csharp", &tree, &wrapped);
        hir.classes
            .into_iter()
            .next()
            .and_then(|c| c.methods.into_iter().next())
            .map(|m| m.body)
    })??;
    rebase_hir_stmts(&mut stmts, prefix_len, start, end);
    Some(stmts)
}

// =============================================================================
// PHP Dynamic `include` / `include_once` / `require` / `require_once` Recovery
// =============================================================================

fn split_php_include_expr(s: &str) -> Option<(&'static str, usize, &str)> {
    let mut offset = 0usize;
    let mut rest = s;
    if let Some(after_at) = rest.strip_prefix('@') {
        offset += 1;
        let ws = after_at.len() - after_at.trim_start().len();
        offset += ws;
        rest = after_at.trim_start();
    }
    for kw in ["include_once", "require_once", "include", "require"] {
        if rest.len() > kw.len()
            && rest
                .as_bytes()
                .get(..kw.len())
                .is_some_and(|b| b.eq_ignore_ascii_case(kw.as_bytes()))
            && !rest
                .as_bytes()
                .get(kw.len())
                .copied()
                .is_some_and(is_ident_continue)
        {
            let after = rest[kw.len()..].trim_end_matches(';');
            let first_non_ws = after.trim_start().as_bytes().first().copied()?;
            if matches!(first_non_ws, b'=' | b';' | b')' | b',') {
                return None;
            }
            return Some((kw, offset + kw.len(), after));
        }
    }
    None
}

fn parse_php_expr_fragment(arg_text: &str, orig_start: usize, orig_end: usize) -> Option<HirExpr> {
    let prefix = "__maple_inc__(";
    let suffix = ");";
    let wrapped = format!("{prefix}{arg_text}{suffix}");
    let prefix_len = prefix.len();
    let mut expr = with_cached_parser("php_only", |parser| {
        let tree = parser.parse(&wrapped).ok()?;
        let hir = lower_to_hir("php_only", &tree, &wrapped);
        hir.top_stmts.into_iter().find_map(|s| match s {
            HirStmt::Expr {
                expr: HirExpr::Call { args, .. },
                ..
            } => args.into_iter().next().map(|a| a.value),
            _ => None,
        })
    })??;
    rebase_hir_expr(&mut expr, prefix_len, orig_start, orig_end);
    Some(expr)
}

// =============================================================================
// Span Rebasing Helpers
// =============================================================================

fn map_subrange(
    range: std::ops::Range<usize>,
    prefix_len: usize,
    orig_start: usize,
    orig_end: usize,
) -> Option<(usize, usize)> {
    if range.start < prefix_len || range.end < prefix_len {
        return None;
    }
    let s = (orig_start + (range.start - prefix_len)).min(orig_end);
    let e = (orig_start + (range.end - prefix_len)).min(orig_end);
    (s <= e).then_some((s, e))
}

fn rebase_hir_span(sp: &mut Span, prefix_len: usize, orig_start: usize, orig_end: usize) {
    let s = (orig_start + (sp.start as usize).saturating_sub(prefix_len)).min(orig_end);
    let e = (orig_start + (sp.end as usize).saturating_sub(prefix_len)).min(orig_end);
    sp.start = s as u32;
    sp.end = e.max(s) as u32;
}

fn rebase_hir_stmts(stmts: &mut [HirStmt], prefix_len: usize, orig_start: usize, orig_end: usize) {
    for stmt in stmts {
        rebase_hir_stmt(stmt, prefix_len, orig_start, orig_end);
    }
}

fn rebase_hir_stmt(stmt: &mut HirStmt, prefix_len: usize, orig_start: usize, orig_end: usize) {
    match stmt {
        HirStmt::VarDecl {
            target, init, span, ..
        } => {
            rebase_hir_target(target, prefix_len, orig_start, orig_end);
            if let Some(e) = init {
                rebase_hir_expr(e, prefix_len, orig_start, orig_end);
            }
            rebase_hir_span(span, prefix_len, orig_start, orig_end);
        }
        HirStmt::Assign {
            target,
            value,
            span,
            ..
        } => {
            rebase_hir_target(target, prefix_len, orig_start, orig_end);
            rebase_hir_expr(value, prefix_len, orig_start, orig_end);
            rebase_hir_span(span, prefix_len, orig_start, orig_end);
        }
        HirStmt::Expr { expr, span } => {
            rebase_hir_expr(expr, prefix_len, orig_start, orig_end);
            rebase_hir_span(span, prefix_len, orig_start, orig_end);
        }
        HirStmt::If {
            cond,
            then_body,
            else_body,
            span,
        } => {
            rebase_hir_expr(cond, prefix_len, orig_start, orig_end);
            rebase_hir_stmts(then_body, prefix_len, orig_start, orig_end);
            rebase_hir_stmts(else_body, prefix_len, orig_start, orig_end);
            rebase_hir_span(span, prefix_len, orig_start, orig_end);
        }
        HirStmt::Switch {
            scrutinee,
            arms,
            default,
            span,
        } => {
            rebase_hir_expr(scrutinee, prefix_len, orig_start, orig_end);
            for arm in arms {
                for p in &mut arm.patterns {
                    rebase_hir_expr(p, prefix_len, orig_start, orig_end);
                }
                rebase_hir_stmts(&mut arm.body, prefix_len, orig_start, orig_end);
                rebase_hir_span(&mut arm.span, prefix_len, orig_start, orig_end);
            }
            rebase_hir_stmts(default, prefix_len, orig_start, orig_end);
            rebase_hir_span(span, prefix_len, orig_start, orig_end);
        }
        HirStmt::Loop {
            init,
            cond,
            update,
            iter_var,
            iter_expr,
            body,
            span,
            ..
        } => {
            if let Some(s) = init {
                rebase_hir_stmt(s, prefix_len, orig_start, orig_end);
            }
            if let Some(e) = cond {
                rebase_hir_expr(e, prefix_len, orig_start, orig_end);
            }
            if let Some(s) = update {
                rebase_hir_stmt(s, prefix_len, orig_start, orig_end);
            }
            if let Some(t) = iter_var {
                rebase_hir_target(t, prefix_len, orig_start, orig_end);
            }
            if let Some(e) = iter_expr {
                rebase_hir_expr(e, prefix_len, orig_start, orig_end);
            }
            rebase_hir_stmts(body, prefix_len, orig_start, orig_end);
            rebase_hir_span(span, prefix_len, orig_start, orig_end);
        }
        HirStmt::Try {
            body,
            catches,
            finally,
            span,
        } => {
            rebase_hir_stmts(body, prefix_len, orig_start, orig_end);
            for HirCatch {
                body: cb,
                span: csp,
                ..
            } in catches
            {
                rebase_hir_stmts(cb, prefix_len, orig_start, orig_end);
                rebase_hir_span(csp, prefix_len, orig_start, orig_end);
            }
            rebase_hir_stmts(finally, prefix_len, orig_start, orig_end);
            rebase_hir_span(span, prefix_len, orig_start, orig_end);
        }
        HirStmt::Return { value, span } | HirStmt::Throw { value, span } => {
            if let Some(e) = value {
                rebase_hir_expr(e, prefix_len, orig_start, orig_end);
            }
            rebase_hir_span(span, prefix_len, orig_start, orig_end);
        }
        HirStmt::Break { span, .. } | HirStmt::Continue { span, .. } => {
            rebase_hir_span(span, prefix_len, orig_start, orig_end);
        }
        HirStmt::Block { stmts, span } => {
            rebase_hir_stmts(stmts, prefix_len, orig_start, orig_end);
            rebase_hir_span(span, prefix_len, orig_start, orig_end);
        }
        HirStmt::LocalFn(hf) => rebase_hir_fn(hf, prefix_len, orig_start, orig_end),
    }
}

fn rebase_hir_fn(hf: &mut HirFn, prefix_len: usize, orig_start: usize, orig_end: usize) {
    for p in &mut hf.params {
        if let Some(d) = &mut p.default {
            rebase_hir_expr(d, prefix_len, orig_start, orig_end);
        }
        rebase_hir_span(&mut p.span, prefix_len, orig_start, orig_end);
    }
    rebase_hir_stmts(&mut hf.body, prefix_len, orig_start, orig_end);
    rebase_hir_span(&mut hf.span, prefix_len, orig_start, orig_end);
}

fn rebase_hir_target(
    target: &mut HirTarget,
    prefix_len: usize,
    orig_start: usize,
    orig_end: usize,
) {
    match target {
        HirTarget::Ident(_) | HirTarget::Wildcard => {}
        HirTarget::Field { base, .. } => rebase_hir_expr(base, prefix_len, orig_start, orig_end),
        HirTarget::Index { base, index } => {
            rebase_hir_expr(base, prefix_len, orig_start, orig_end);
            rebase_hir_expr(index, prefix_len, orig_start, orig_end);
        }
        HirTarget::Destructure(items) => {
            for item in items {
                rebase_hir_target(item, prefix_len, orig_start, orig_end);
            }
        }
    }
}

fn rebase_hir_expr(expr: &mut HirExpr, prefix_len: usize, orig_start: usize, orig_end: usize) {
    match expr {
        HirExpr::Lit { span, .. } | HirExpr::Ident { span, .. } | HirExpr::Raw { span, .. } => {
            rebase_hir_span(span, prefix_len, orig_start, orig_end);
        }
        HirExpr::Field { base, span, .. } => {
            rebase_hir_expr(base, prefix_len, orig_start, orig_end);
            rebase_hir_span(span, prefix_len, orig_start, orig_end);
        }
        HirExpr::Index {
            base, index, span, ..
        } => {
            rebase_hir_expr(base, prefix_len, orig_start, orig_end);
            rebase_hir_expr(index, prefix_len, orig_start, orig_end);
            rebase_hir_span(span, prefix_len, orig_start, orig_end);
        }
        HirExpr::Unary { operand, span, .. }
        | HirExpr::Cast {
            expr: operand,
            span,
            ..
        }
        | HirExpr::AddressOf {
            expr: operand,
            span,
        }
        | HirExpr::Deref {
            expr: operand,
            span,
        } => {
            rebase_hir_expr(operand, prefix_len, orig_start, orig_end);
            rebase_hir_span(span, prefix_len, orig_start, orig_end);
        }
        HirExpr::Binary {
            left, right, span, ..
        } => {
            rebase_hir_expr(left, prefix_len, orig_start, orig_end);
            rebase_hir_expr(right, prefix_len, orig_start, orig_end);
            rebase_hir_span(span, prefix_len, orig_start, orig_end);
        }
        HirExpr::Ternary {
            cond,
            then_expr,
            else_expr,
            span,
        } => {
            rebase_hir_expr(cond, prefix_len, orig_start, orig_end);
            rebase_hir_expr(then_expr, prefix_len, orig_start, orig_end);
            rebase_hir_expr(else_expr, prefix_len, orig_start, orig_end);
            rebase_hir_span(span, prefix_len, orig_start, orig_end);
        }
        HirExpr::Call {
            callee, args, span, ..
        } => {
            rebase_hir_expr(callee, prefix_len, orig_start, orig_end);
            for arg in args {
                rebase_hir_expr(&mut arg.value, prefix_len, orig_start, orig_end);
            }
            rebase_hir_span(span, prefix_len, orig_start, orig_end);
        }
        HirExpr::Template { parts, span } => {
            for part in parts {
                if let HirTemplatePart::Expr(e) = part {
                    rebase_hir_expr(e, prefix_len, orig_start, orig_end);
                }
            }
            rebase_hir_span(span, prefix_len, orig_start, orig_end);
        }
        HirExpr::List { elements, span } => {
            for e in elements {
                rebase_hir_expr(e, prefix_len, orig_start, orig_end);
            }
            rebase_hir_span(span, prefix_len, orig_start, orig_end);
        }
        HirExpr::Map { entries, span } => {
            for (k, v) in entries {
                if let Some(ke) = k {
                    rebase_hir_expr(ke, prefix_len, orig_start, orig_end);
                }
                rebase_hir_expr(v, prefix_len, orig_start, orig_end);
            }
            rebase_hir_span(span, prefix_len, orig_start, orig_end);
        }
        HirExpr::Closure {
            params, body, span, ..
        } => {
            for p in params {
                if let Some(d) = &mut p.default {
                    rebase_hir_expr(d, prefix_len, orig_start, orig_end);
                }
                rebase_hir_span(&mut p.span, prefix_len, orig_start, orig_end);
            }
            rebase_hir_stmts(body, prefix_len, orig_start, orig_end);
            rebase_hir_span(span, prefix_len, orig_start, orig_end);
        }
        HirExpr::AssignExpr {
            target,
            value,
            span,
            ..
        } => {
            rebase_hir_target(target, prefix_len, orig_start, orig_end);
            rebase_hir_expr(value, prefix_len, orig_start, orig_end);
            rebase_hir_span(span, prefix_len, orig_start, orig_end);
        }
    }
}

/// Recovers leading named parameters before `...` in C/C++ variadic function definitions
/// (e.g. `static void badVaSink(char * data, ...)`) when upstream HIR omits the param list.
pub(super) fn recover_c_variadic_params(source: &str, fn_span: (u32, u32)) -> Vec<HirParam> {
    let start = fn_span.0 as usize;
    let end = (fn_span.1 as usize).min(source.len());
    if start >= end || !source.is_char_boundary(start) || !source.is_char_boundary(end) {
        return Vec::new();
    }
    let slice = &source[start..end];
    let body_idx = slice.find('{').unwrap_or(slice.len());
    let header = &slice[..body_idx];
    let Some(open) = header.find('(') else {
        return Vec::new();
    };
    let Some(close) = header.rfind(')') else {
        return Vec::new();
    };
    if close <= open + 1 {
        return Vec::new();
    }
    let inner = &header[open + 1..close];
    if !inner.contains("...") {
        return Vec::new();
    }
    let mut out = Vec::new();
    let mut offset = start + open + 1;
    for raw_part in inner.split(',') {
        let part_len = raw_part.len();
        let trimmed = raw_part.trim();
        let part_start = offset;
        let part_end = offset + part_len;
        offset += part_len + 1;
        if trimmed.is_empty() || trimmed == "..." || trimmed == "void" {
            continue;
        }
        // Strip trailing array brackets (`char data[]`).
        let no_arr = trimmed.split('[').next().unwrap_or(trimmed).trim();
        let name_rev: String = no_arr
            .chars()
            .rev()
            .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
            .collect();
        if name_rev.is_empty() {
            continue;
        }
        let name: String = name_rev.chars().rev().collect();
        let ty_part = no_arr[..no_arr.len() - name.len()].trim();
        let ty = if ty_part.is_empty() {
            None
        } else {
            Some(ty_part.to_string())
        };
        out.push(HirParam {
            name,
            ty,
            default: None,
            annotations: Vec::new(),
            span: Span {
                start: part_start as u32,
                end: part_end as u32,
            },
        });
    }
    out
}

#[cfg(test)]
mod tests {
    use ironoak::{Language, Parser};
    use ironoak_hir::{BinOp, lower_to_hir};

    use crate::ir::{AllocKind, Callee, MirInstKind, MirModule, Operand, Place, Rvalue};
    use crate::lower::lower_hir_to_mir;

    fn lower_source(lang: &'static str, src: &str) -> MirModule {
        let language = Language::by_name(lang).expect("language");
        let mut parser = Parser::new(language);
        let tree = parser.parse(src).expect("parse");
        let hir = lower_to_hir(lang, &tree, src);
        lower_hir_to_mir(0, "test", &hir, src)
    }

    #[test]
    fn csharp_nested_using_and_using_var_lower_to_alloc_and_body_calls() {
        let src = r#"
class Client {
    public async void ReadNet(Stream s, SqlConnection existingConn, bool flag) {
        string data = "";
        using (TcpClient tcpConn = new TcpClient("host", 39544)) {
            using (StreamReader sr = new StreamReader(tcpConn.GetStream())) {
                data = sr.ReadLine();
            }
        }
        using (SqlConnection dbConnection = IO.GetDBConnection())
        using (SqlCommand cmd = new SqlCommand(data, dbConnection)) {
            cmd.ExecuteNonQuery();
        }
        using (StreamReader r1 = new StreamReader(s), r2 = new StreamReader(s)) {
            r1.Peek();
            r2.Close();
        }
        if (flag)
            using (StreamReader sr3 = new StreamReader(s))
                data = sr3.ReadLine();
        using var sr2 = new StreamReader(s);
        await using (var s3 = GetAsync()) {
            s3.Read();
        }
        using (existingConn) {
            existingConn.Open();
        }
    }
}
"#;
        let mir = lower_source("csharp", src);
        let f = mir
            .functions
            .iter()
            .find(|f| f.name == "ReadNet")
            .expect("ReadNet");

        let local_names: Vec<&str> = f.locals.iter().map(|l| l.name.as_str()).collect();
        for expected in [
            "tcpConn",
            "sr",
            "dbConnection",
            "cmd",
            "r1",
            "r2",
            "sr3",
            "sr2",
            "s3",
        ] {
            assert!(
                local_names.contains(&expected),
                "missing local `{expected}` in {local_names:?}"
            );
        }

        let mut alloc_classes = Vec::new();
        let mut method_calls = Vec::new();
        let mut direct_calls = Vec::new();
        let mut stored_to_data = false;

        for bb in &f.blocks {
            for inst in &bb.insts {
                match &inst.kind {
                    MirInstKind::Assign {
                        rvalue:
                            Rvalue::Alloc {
                                kind: AllocKind::Object,
                                class_name: Some(cls),
                                ..
                            },
                        ..
                    } => alloc_classes.push(cls.as_str()),
                    MirInstKind::Call {
                        callee: Callee::Method { method, .. },
                        ..
                    } => method_calls.push(method.as_str()),
                    MirInstKind::Call {
                        callee: Callee::Direct(name),
                        ..
                    } => direct_calls.push(name.as_str()),
                    MirInstKind::Store {
                        place: Place::Local(id),
                        ..
                    } if f.locals[id.index()].name == "data" => stored_to_data = true,
                    _ => {}
                }
            }
        }

        for cls in ["TcpClient", "StreamReader", "SqlCommand"] {
            assert!(
                alloc_classes.contains(&cls),
                "missing Object alloc `{cls}` in {alloc_classes:?}"
            );
        }
        for meth in [
            "TcpClient",
            "GetStream",
            "StreamReader",
            "ReadLine",
            "GetDBConnection",
            "SqlCommand",
            "ExecuteNonQuery",
            "Peek",
            "Close",
            "Read",
            "Open",
        ] {
            assert!(
                method_calls.contains(&meth),
                "missing method call `{meth}` in {method_calls:?}"
            );
        }
        assert!(
            direct_calls.contains(&"GetAsync"),
            "missing direct call `GetAsync` in {direct_calls:?}"
        );
        assert!(stored_to_data, "expected `data = sr.ReadLine()` store");
    }

    #[test]
    fn php_dynamic_include_expressions_and_statements_lower_to_direct_calls() {
        let src = r#"<?php
$tainted = $_GET['p'];
$var = include("'" . $tainted . ".php'");
include($tainted);
include $tainted;
include "$dir/$tainted.php";
require_once $tainted . ".php";
include_helper($tainted);
$include = 1;
function load_page($p) {
    include $p;
    $out = require($p . ".inc");
    @include_once($p);
    return $out;
}
"#;
        let mir = lower_source("php", src);
        let mod_fn = mir
            .functions
            .iter()
            .find(|f| f.name == "<module>")
            .expect("<module>");

        let mut mod_calls = Vec::new();
        let mut saw_concat = false;
        let mut saw_template_concat = false;
        let mut saw_store_var = false;
        for bb in &mod_fn.blocks {
            for inst in &bb.insts {
                match &inst.kind {
                    MirInstKind::Call {
                        callee: Callee::Direct(name),
                        args,
                        dest,
                        ..
                    } => {
                        mod_calls.push((name.as_str(), args.len(), dest.is_some()));
                    }
                    MirInstKind::Assign {
                        rvalue:
                            Rvalue::BinaryOp {
                                op: BinOp::Concat, ..
                            },
                        ..
                    } => saw_concat = true,
                    MirInstKind::Assign {
                        rvalue: Rvalue::StringConcat(_),
                        ..
                    } => saw_template_concat = true,
                    MirInstKind::Store {
                        place: Place::Global(gid),
                        ..
                    } if mir.globals[gid.index()].name == "var" => saw_store_var = true,
                    _ => {}
                }
            }
        }
        assert_eq!(
            mod_calls
                .iter()
                .filter(|(n, len, has_dest)| *n == "include" && *len == 1 && *has_dest)
                .count(),
            4,
            "expected 4 top-level include(arg) calls in <module>: {mod_calls:?}"
        );
        assert!(
            mod_calls
                .iter()
                .any(|(n, len, has_dest)| *n == "require_once" && *len == 1 && *has_dest),
            "expected top-level require_once(arg) call in <module>: {mod_calls:?}"
        );
        assert!(
            mod_calls.iter().any(|(n, _, _)| *n == "include_helper"),
            "expected `include_helper` to remain a normal direct call: {mod_calls:?}"
        );
        assert!(saw_concat, "expected BinaryOp::Concat in dynamic include");
        assert!(
            saw_template_concat,
            "expected StringConcat for interpolated double-quoted include"
        );
        assert!(saw_store_var, "expected `$var = include(...)` store");

        let load_fn = mir
            .functions
            .iter()
            .find(|f| f.name == "load_page")
            .expect("load_page");
        let mut fn_calls = Vec::new();
        for bb in &load_fn.blocks {
            for inst in &bb.insts {
                if let MirInstKind::Call {
                    callee: Callee::Direct(name),
                    args,
                    ..
                } = &inst.kind
                {
                    fn_calls.push((name.as_str(), args.clone()));
                }
            }
        }
        let fn_call_names: Vec<&str> = fn_calls.iter().map(|(n, _)| *n).collect();
        assert_eq!(fn_call_names, vec!["include", "require", "include_once"]);
        // First call `include $p` must pass Local($p), not a constant or raw string.
        assert!(
            matches!(fn_calls[0].1.as_slice(), [Operand::Copy(Place::Local(_))]),
            "expected `include $p` arg to be Local(p), got {:?}",
            fn_calls[0].1
        );
    }
}
