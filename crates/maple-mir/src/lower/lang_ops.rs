//! Language-specific pure syntactic lowering helpers:
//! - JS/TS closure parameter recovery
//! - Bash parameter-expansion normalization, string interpolation expansion, and CGI env reads

use ironoak_hir::{HirParam, Span};

use crate::ir::{Callee, MirInstKind, MirType, Operand, Place, Rvalue};

use super::preproc::{is_ident_continue, is_ident_start, is_simple_ident};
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
}
