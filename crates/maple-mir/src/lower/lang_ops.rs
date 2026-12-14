//! Language-specific pure syntactic lowering helpers:
//! - JS/TS closure parameter recovery
//! - Bash parameter-expansion normalization, string interpolation expansion, and CGI env reads
//! - C# `using` / `await using` / `fixed` / `lock` statement CST recovery
//! - PHP dynamic `include` / `include_once` / `require` / `require_once` expression recovery
//! - C++ `namespace`/`static` item recovery, C++17 `if`-init, range-for, typedef decls & Java arrays

use ironoak::NodeRef;
use ironoak_hir::{
    AssignOp, HirCatch, HirExpr, HirFn, HirParam, HirStmt, HirTarget, HirTemplatePart, Span,
    lower_to_hir,
};

use crate::ir::{Callee, MirInstKind, MirType, Operand, Place, Rvalue};

use super::preproc::{is_ident_continue, is_ident_start, is_simple_ident};
use super::switch::with_cached_parser;
use super::{FnBuilder, has_word, slice_span, span_tuple};

pub(super) fn recover_closure_params(
    lang: &str,
    source: &str,
    span: Span,
    hir_params: &[HirParam],
) -> Vec<HirParam> {
    if !matches!(lang, "javascript" | "typescript") {
        return hir_params.to_vec();
    }
    let Some(rec) = parse_js_ts_closure_header_params(slice_span(source, span).trim(), span) else {
        return hir_params.to_vec();
    };
    let fills_ty = rec.len() == hir_params.len()
        && rec
            .iter()
            .zip(hir_params)
            .any(|(r, h)| r.ty.is_some() && h.ty.is_none());
    if rec.len() > hir_params.len() || fills_ty {
        rec
    } else {
        hir_params.to_vec()
    }
}

fn hir_param(name: String, ty: Option<String>, span: Span) -> HirParam {
    HirParam {
        name,
        ty,
        default: None,
        annotations: Vec::new(),
        span,
    }
}

fn parse_js_ts_closure_header_params(slice: &str, span: Span) -> Option<Vec<HirParam>> {
    let mut s = slice.trim();
    if let Some(r) = s.strip_prefix("async")
        && r.starts_with(|c: char| c.is_ascii_whitespace() || c == '(')
    {
        s = r.trim_start();
    }
    if starts_with_kw(s, "function") {
        let r = &s["function".len()..];
        let lp = r.find('(')?;
        let rp = find_matching_delim(r, lp, b'(', b')')?;
        return Some(split_js_ts_params(&r[lp + 1..rp], span));
    }
    let arrow = find_top_level_seq(s, b"=>", false)?;
    let header = s[..arrow].trim();
    if header.starts_with('(') {
        let rp = find_matching_delim(header, 0, b'(', b')')?;
        return Some(split_js_ts_params(&header[1..rp], span));
    }
    is_simple_ident(header).then(|| vec![hir_param(header.into(), None, span)])
}

fn skip_quoted(b: &[u8], start: usize) -> usize {
    let (q, mut i) = (b[start], start + 1);
    while i < b.len() {
        if b[i] == b'\\' {
            i += 2;
        } else if b[i] == q {
            return i + 1;
        } else {
            i += 1;
        }
    }
    b.len()
}

pub(super) fn find_matching_delim(s: &str, open_idx: usize, open: u8, close: u8) -> Option<usize> {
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

fn find_top_level_at(
    s: &str,
    track_angle: bool,
    pred: impl Fn(&[u8], usize) -> bool,
) -> Option<usize> {
    let b = s.as_bytes();
    let (mut i, mut p, mut br, mut bk, mut an) = (0usize, 0i32, 0i32, 0i32, 0i32);
    while i < b.len() {
        if p == 0 && br == 0 && bk == 0 && an == 0 && pred(b, i) {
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

fn find_top_level_seq(s: &str, needle: &[u8], track_angle: bool) -> Option<usize> {
    find_top_level_at(s, track_angle, |b, i| {
        i + needle.len() <= b.len() && &b[i..i + needle.len()] == needle
    })
}

fn split_js_ts_params(inner: &str, span: Span) -> Vec<HirParam> {
    let (mut out, mut rest) = (Vec::new(), inner);
    while !rest.is_empty() {
        let (part, next) = find_top_level_seq(rest, b",", true)
            .map_or((rest, ""), |idx| (&rest[..idx], &rest[idx + 1..]));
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
        let (lhs, ty) = find_top_level_seq(no_def, b":", true).map_or((no_def, None), |i| {
            let t = no_def[i + 1..].trim();
            (no_def[..i].trim(), (!t.is_empty()).then(|| t.to_string()))
        });
        let name = lhs.trim_end_matches('?').trim();
        if is_simple_ident(name) {
            out.push(hir_param(name.to_string(), ty, span));
        }
    }
    out
}

pub(super) fn is_bash_cgi_env_var(name: &str) -> bool {
    const PFX: &str = "HTTP_|REMOTE_|SERVER_|REQUEST_|CONTENT_|SCRIPT_|DOCUMENT_|REDIRECT_|SSL_";
    const EXACT: &str = "QUERY_STRING|COOKIE|PATH_INFO|PATH_TRANSLATED|GATEWAY_INTERFACE|AUTH_TYPE|PHP_SELF|ORIG_PATH_INFO";
    PFX.split('|').any(|p| name.starts_with(p)) || EXACT.split('|').any(|e| name == e)
}

fn normalize_bash_var_name(raw: &str) -> &str {
    let s = raw.trim().trim_start_matches('$').trim_start_matches('!');
    s.split([',', '^', '@', '[', ':', '-', '+', '=', '?', '/', '#', '%'])
        .next()
        .unwrap_or(s)
        .trim()
}

impl<'m, 'a> FnBuilder<'m, 'a> {
    fn emit_unary_call(
        &mut self,
        callee: Callee,
        arg: Operand,
        ty: MirType,
        sp: (u32, u32),
    ) -> Operand {
        let dest = self.alloc_temp(ty, sp);
        self.emit(
            MirInstKind::Call {
                dest: Some(dest),
                callee,
                args: vec![arg],
                arg_names: vec![None],
                is_new: false,
            },
            sp,
        );
        Operand::Copy(Place::Local(dest))
    }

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
            return Some(self.emit_unary_call(
                Callee::Direct("getenv".into()),
                Operand::ConstStr(clean.into()),
                MirType::Str,
                sp,
            ));
        }
        (clean != raw_name).then(|| {
            let gid = self
                .mctx
                .register_global(clean.into(), None, None, false, false, sp);
            Operand::Copy(Place::Global(gid))
        })
    }

    pub(super) fn try_expand_bash_interp(&mut self, text: &str, sp: (u32, u32)) -> Option<Operand> {
        let raw_src = slice_span(self.mctx.source, Span::new(sp.0, sp.1)).trim();
        if !text.contains('$')
            || (raw_src.starts_with('\'') && raw_src.ends_with('\''))
            || raw_src.starts_with("$'")
        {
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
                        parts.push(Operand::ConstStr(text[lit_start..i].into()));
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
                    (found, i, lit_start) = (true, close + 1, close + 1);
                    continue;
                }
                if is_ident_start(bytes[i + 1]) {
                    let mut j = i + 1;
                    while j < bytes.len() && is_ident_continue(bytes[j]) {
                        j += 1;
                    }
                    if i > lit_start {
                        parts.push(Operand::ConstStr(text[lit_start..i].into()));
                    }
                    parts.push(self.lower_ident_expr(&text[i + 1..j], sp));
                    (found, i, lit_start) = (true, j, j);
                    continue;
                }
            }
            i += 1;
        }
        if !found {
            return None;
        }
        if lit_start < bytes.len() {
            parts.push(Operand::ConstStr(text[lit_start..].into()));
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

    pub(super) fn try_lower_csharp_using_stmt(&mut self, body: &[HirStmt], span: Span) -> bool {
        let slice = slice_span(self.mctx.source, span).trim_start();
        if !is_csharp_scoped_stmt_prefix(slice)
            || body.iter().any(|s| matches!(s, HirStmt::VarDecl { .. }))
            || body.len() >= 2
        {
            return false;
        }
        let Some((hdr, bdy)) = extract_csharp_scoped_stmt(self.mctx.source, span) else {
            return false;
        };
        self.push_scope();
        self.lower_stmts(&hdr);
        self.lower_stmts(&bdy);
        self.pop_scope();
        true
    }

    pub(super) fn try_lower_csharp_raw_resource_decl(
        &mut self,
        expr: &HirExpr,
        span: Span,
    ) -> bool {
        let HirExpr::Ident { name, .. } = expr else {
            return false;
        };
        let range = (
            span.start as usize,
            (span.end as usize).min(self.mctx.source.len()),
        );
        let Some(stmts) = name
            .contains('=')
            .then(|| parse_csharp_stmt_fragment(self.mctx.source, range, true))
            .flatten()
        else {
            return false;
        };
        if !stmts.iter().any(|st| matches!(st, HirStmt::VarDecl { .. })) {
            return false;
        }
        self.lower_stmts(&stmts);
        true
    }

    pub(super) fn try_lower_php_include_expr(
        &mut self,
        raw_text: &str,
        sp: (u32, u32),
    ) -> Option<Operand> {
        let src_raw = slice_span(self.mctx.source, Span::new(sp.0, sp.1));
        let src_trimmed = src_raw.trim();
        let use_src = !src_trimmed.is_empty() && split_php_include_expr(src_trimmed).is_some();
        let (kw, arg_off, arg_str) = split_php_include_expr(if use_src {
            src_trimmed
        } else {
            raw_text.trim()
        })?;
        let arg_trimmed = arg_str.trim();
        if arg_trimmed.is_empty() {
            return None;
        }
        let (orig_s, orig_e) = if use_src {
            let lead =
                (src_raw.len() - src_trimmed.len()) + (arg_str.len() - arg_str.trim_start().len());
            let s = ((sp.0 as usize) + lead + arg_off).min(self.mctx.source.len());
            (s, (s + arg_trimmed.len()).min(self.mctx.source.len()))
        } else {
            (sp.0 as usize, sp.1 as usize)
        };
        let arg_op = self.lower_expr(&parse_php_expr_fragment(arg_trimmed, orig_s, orig_e)?);
        Some(self.emit_unary_call(Callee::Direct(kw.into()), arg_op, MirType::Unknown, sp))
    }

    pub(super) fn try_lower_cpp_split_ptr_decl(&mut self, stmts: &[HirStmt]) -> usize {
        let (
            Some(HirStmt::Expr { expr: e0, span: s0 }),
            Some(HirStmt::Expr { expr: e1, span: s1 }),
        ) = (stmts.first(), stmts.get(1))
        else {
            return 0;
        };
        let HirExpr::Ident { name: var_name, .. } = e1 else {
            return 0;
        };
        let src = self.mctx.source;
        let (a0, b0, a1, b1) = (
            s0.start as usize,
            s0.end as usize,
            s1.start as usize,
            s1.end as usize,
        );
        if !matches!(e0, HirExpr::Ident { .. } | HirExpr::Field { .. })
            || !(a0 < b0 && b0 < a1 && a1 < b1)
            || !src.get(b0..a1).is_some_and(is_cpp_ptr_ref_gap)
        {
            return 0;
        }
        let full_ty = src.get(a0..a1).unwrap_or("").trim();
        let (init, end_sp, consumed) = if let Some(HirStmt::Expr { expr, span: s2 }) = stmts.get(2)
            && src
                .get(b1..s2.start as usize)
                .is_some_and(|g| g.trim() == "=")
        {
            (Some(expr), s2.end, 3)
        } else if src
            .get(b1..)
            .is_some_and(|r| r.trim_start().starts_with(';'))
        {
            (None, s1.end, 2)
        } else {
            return 0;
        };
        let is_const = has_word(full_ty, "const") || has_word(full_ty, "constexpr");
        self.lower_var_decl(
            &HirTarget::Ident(var_name.clone()),
            Some(full_ty),
            init,
            is_const,
            Span::new(s0.start, end_sp),
        );
        consumed
    }

    pub(super) fn try_lower_cpp_typedef_vardecl(&mut self, ty_ident: &str, span: Span) -> bool {
        let Some(d) = parse_cpp_typedef_vardecl(self.mctx.source, span, ty_ident) else {
            return false;
        };
        let init = d
            .rhs
            .and_then(|(s, e)| parse_cpp_expr_fragment(self.mctx.source.get(s..e)?.trim(), s, e));
        self.lower_var_decl(
            &HirTarget::Ident(d.var),
            Some(&d.ty),
            init.as_ref(),
            d.is_const,
            span,
        );
        true
    }

    pub(super) fn try_lower_cpp_mvp_call(
        &mut self,
        ty_str: &str,
        arg_name: &str,
        span: Span,
    ) -> bool {
        let Some(arg_id) = self.lookup_local(arg_name) else {
            return false;
        };
        let slice = slice_span(self.mctx.source, span).trim();
        let before = self
            .mctx
            .source
            .get(..(span.start as usize).min(self.mctx.source.len()))
            .unwrap_or("")
            .trim_end();
        if !(slice.starts_with('(') && slice.ends_with(')') && before.ends_with(ty_str.trim())) {
            return false;
        }
        let sp = span_tuple(span);
        let callee = match ty_str.trim().rsplit_once("::") {
            Some((base, method)) => Callee::Method {
                receiver: self.lower_ident_expr(base.trim(), sp),
                method: method.trim().into(),
            },
            None => Callee::Direct(self.resolve_define_callee(ty_str.trim(), 0)),
        };
        let _ = self.emit_unary_call(
            callee,
            Operand::Copy(self.local_place(arg_id)),
            MirType::Unknown,
            sp,
        );
        true
    }

    pub(super) fn try_lower_cpp_if_with_init_stmt(&mut self, if_span: Span) -> bool {
        let Some(stmts) = rewrite_cpp_if_with_init_stmt(self.mctx.source, if_span) else {
            return false;
        };
        self.push_scope();
        self.lower_stmts(&stmts);
        self.pop_scope();
        true
    }

    pub(super) fn try_lower_cpp_if_init_cond(&mut self, cond: &HirExpr) -> Option<Operand> {
        let (var, ty, owned, borrowed, is_const, span) = match cond {
            HirExpr::AssignExpr {
                target: HirTarget::Ident(n),
                op: AssignOp::Assign,
                value,
                span,
            } => {
                let (ty, c) = extract_cpp_if_init_ty(slice_span(self.mctx.source, *span), n)?;
                (n.clone(), ty, None, Some(value.as_ref()), c, *span)
            }
            HirExpr::Ident { span, .. } | HirExpr::Raw { span, .. } => {
                let s = slice_span(self.mctx.source, *span).trim();
                let first = s
                    .split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
                    .next()
                    .unwrap_or("");
                let d = (!first.is_empty() && s.contains('='))
                    .then(|| parse_cpp_typedef_vardecl(self.mctx.source, *span, first))??;
                let (rs, re) = d.rhs?;
                let p = parse_cpp_expr_fragment(self.mctx.source.get(rs..re)?.trim(), rs, re)?;
                (d.var, d.ty, Some(p), None, d.is_const, *span)
            }
            _ => return None,
        };
        self.lower_var_decl(
            &HirTarget::Ident(var.clone()),
            Some(&ty),
            borrowed.or(owned.as_ref()),
            is_const,
            span,
        );
        Some(Operand::Copy(self.local_place(self.lookup_local(&var)?)))
    }
}

pub(super) fn starts_with_kw(s: &str, kw: &str) -> bool {
    s.strip_prefix(kw)
        .is_some_and(|r| !r.as_bytes().first().is_some_and(|&b| is_ident_continue(b)))
}

fn is_csharp_scoped_stmt_prefix(s: &str) -> bool {
    let s = if starts_with_kw(s, "await") {
        s["await".len()..].trim_start()
    } else {
        s
    };
    ["using", "fixed", "lock"]
        .iter()
        .any(|kw| starts_with_kw(s, kw) && s[kw.len()..].trim_start().starts_with('('))
}

fn extract_csharp_scoped_stmt(source: &str, span: Span) -> Option<(Vec<HirStmt>, Vec<HirStmt>)> {
    let (start, end) = (span.start as usize, (span.end as usize).min(source.len()));
    let prefix = "class __M__ { async void __m__() {\n";
    let wrapped = format!("{prefix}{}\n}} }}", source.get(start..end)?);
    let (hdr_r, bdy_r) = with_cached_parser("csharp", |p| {
        let tree = p.parse(&wrapped).ok()?;
        let scoped = find_csharp_scoped_stmt_node(tree.root(), &wrapped)?;
        let (mut saw_lp, mut saw_rp, mut hdr, mut bdy) = (false, false, None, None);
        for ch in scoped.children() {
            let r = ch.byte_range();
            let txt = wrapped.get(r.start..r.end).unwrap_or("").trim();
            if txt.is_empty() {
                continue;
            }
            if !saw_lp {
                saw_lp = txt == "(";
            } else if !saw_rp {
                if txt == ")" {
                    saw_rp = true;
                } else if hdr.is_none() {
                    hdr = map_subrange(r, prefix.len(), start, end);
                }
            } else if bdy.is_none() {
                bdy = map_subrange(r, prefix.len(), start, end);
                break;
            }
        }
        Some((hdr, bdy))
    })??;
    let hdr_stmts = hdr_r
        .filter(|r| r.0 < r.1)
        .and_then(|r| parse_csharp_stmt_fragment(source, r, true))
        .unwrap_or_default();
    let bdy_stmts = bdy_r
        .filter(|r| r.0 < r.1)
        .and_then(|r| parse_csharp_stmt_fragment(source, r, false))
        .unwrap_or_default();
    (!hdr_stmts.is_empty() || !bdy_stmts.is_empty()).then_some((hdr_stmts, bdy_stmts))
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
        if matches!(
            (toks.next(), toks.next()),
            (Some("using" | "fixed" | "lock"), _) | (Some("await"), Some("using"))
        ) {
            return Some(node);
        }
    }
    node.children()
        .find_map(|ch| find_csharp_scoped_stmt_node(ch, src))
}

fn parse_csharp_stmt_fragment(
    source: &str,
    range: (usize, usize),
    semi: bool,
) -> Option<Vec<HirStmt>> {
    let frag = source.get(range.0..range.1)?;
    if frag.trim().is_empty() {
        return Some(Vec::new());
    }
    let prefix = "class __M__ { async void __m__() {\n";
    let suffix = if semi && !frag.trim_end().ends_with(';') {
        ";\n} }"
    } else {
        "\n} }"
    };
    let wrapped = format!("{prefix}{frag}{suffix}");
    let mut stmts = with_cached_parser("csharp", |p| {
        lower_to_hir("csharp", &p.parse(&wrapped).ok()?, &wrapped)
            .classes
            .into_iter()
            .next()
            .and_then(|c| c.methods.into_iter().next())
            .map(|m| m.body)
    })??;
    SpanRebase(prefix.len(), range.0, range.1).stmts(&mut stmts);
    Some(stmts)
}

fn split_php_include_expr(s: &str) -> Option<(&'static str, usize, &str)> {
    let (off, rest) = s.strip_prefix('@').map_or((0, s), |a| {
        (1 + a.len() - a.trim_start().len(), a.trim_start())
    });
    for kw in ["include_once", "require_once", "include", "require"] {
        if rest.len() > kw.len()
            && rest.as_bytes()[..kw.len()].eq_ignore_ascii_case(kw.as_bytes())
            && !is_ident_continue(rest.as_bytes()[kw.len()])
        {
            let after = rest[kw.len()..].trim_end_matches(';');
            let first = after.trim_start().as_bytes().first().copied()?;
            return (!matches!(first, b'=' | b';' | b')' | b',')).then_some((
                kw,
                off + kw.len(),
                after,
            ));
        }
    }
    None
}

fn parse_php_expr_fragment(arg_text: &str, orig_s: usize, orig_e: usize) -> Option<HirExpr> {
    let prefix = "__maple_inc__(";
    let wrapped = format!("{prefix}{arg_text});");
    let mut expr = with_cached_parser("php_only", |p| {
        lower_to_hir("php_only", &p.parse(&wrapped).ok()?, &wrapped)
            .top_stmts
            .into_iter()
            .find_map(|s| match s {
                HirStmt::Expr {
                    expr: HirExpr::Call { args, .. },
                    ..
                } => args.into_iter().next().map(|a| a.value),
                _ => None,
            })
    })??;
    SpanRebase(prefix.len(), orig_s, orig_e).expr(&mut expr);
    Some(expr)
}

// =============================================================================
// C++ Typedef / C++17 `if` / Range-For & Java Array Helpers
// =============================================================================

pub(super) fn java_trailing_array_brackets(decl_slice: &str, var_name: &str) -> Option<String> {
    let lhs = decl_slice.split('=').next().unwrap_or(decl_slice);
    let mut rest = lhs[find_whole_word(lhs, var_name)? + var_name.len()..].trim_start();
    let mut dims = 0usize;
    while let Some(r) = rest
        .strip_prefix('[')
        .and_then(|a| a.trim_start().strip_prefix(']'))
    {
        dims += 1;
        rest = r.trim_start();
    }
    (dims > 0).then(|| "[]".repeat(dims))
}

pub(super) fn find_whole_word(s: &str, word: &str) -> Option<usize> {
    let (bytes, mut off) = (s.as_bytes(), 0usize);
    while let Some(rel) = s[off..].find(word) {
        let (idx, end) = (off + rel, off + rel + word.len());
        if (idx == 0 || !is_ident_continue(bytes[idx - 1]))
            && (end >= bytes.len() || !is_ident_continue(bytes[end]))
        {
            return Some(idx);
        }
        off = idx + 1;
    }
    None
}

fn is_cpp_ptr_ref_gap(gap: &str) -> bool {
    let mut has_pr = false;
    for tok in gap.split_whitespace() {
        let mut rest = tok;
        while let Some(r) = rest.strip_prefix(['*', '&']) {
            (has_pr, rest) = (true, r);
        }
        while let Some(r) = rest.strip_suffix(['*', '&']) {
            (has_pr, rest) = (true, r);
        }
        if !rest.is_empty() && !matches!(rest, "const" | "volatile" | "restrict" | "__restrict") {
            return false;
        }
    }
    has_pr
}

fn last_ident(s: &str) -> Option<String> {
    let n = s
        .bytes()
        .rev()
        .take_while(|&b| is_ident_continue(b))
        .count();
    (n > 0).then(|| s[s.len() - n..].to_string())
}

fn find_top_level_single_eq(s: &str) -> Option<usize> {
    find_top_level_at(s, false, |b, i| {
        b[i] == b'='
            && b.get(i + 1) != Some(&b'=')
            && !matches!(
                i.checked_sub(1).and_then(|k| b.get(k)),
                Some(b'=' | b'!' | b'<' | b'>')
            )
    })
}

struct ParsedCppDecl {
    ty: String,
    var: String,
    is_const: bool,
    rhs: Option<(usize, usize)>,
}

fn parse_cpp_typedef_vardecl(source: &str, span: Span, ty_ident: &str) -> Option<ParsedCppDecl> {
    let (start, end) = (span.start as usize, (span.end as usize).min(source.len()));
    let no_semi = source
        .get(start..end)?
        .trim_end()
        .trim_end_matches(';')
        .trim_end();
    let eq = find_top_level_single_eq(no_semi);
    let lhs = eq.map_or(no_semi, |p| no_semi[..p].trim_end());
    let ty_pos = find_whole_word(lhs, ty_ident)?;
    let before_arr = lhs[ty_pos + ty_ident.len()..].split('[').next()?.trim_end();
    let var = last_ident(before_arr)?;
    if matches!(
        var.as_str(),
        "const" | "volatile" | "unsigned" | "signed" | "long" | "short" | "static"
    ) {
        return None;
    }
    let ty_part = lhs[..ty_pos + ty_ident.len() + before_arr.len() - var.len()].trim();
    if ty_part.is_empty() || ty_part.contains(['(', ';']) {
        return None;
    }
    let is_const = has_word(ty_part, "const") || has_word(ty_part, "constexpr");
    let rhs = eq.map(|p| {
        let r = &no_semi[p + 1..];
        (
            start + p + 1 + (r.len() - r.trim_start().len()),
            start + no_semi.len(),
        )
    });
    Some(ParsedCppDecl {
        ty: ty_part.into(),
        var,
        is_const,
        rhs,
    })
}

fn extract_cpp_if_init_ty(slice: &str, var_name: &str) -> Option<(String, bool)> {
    let lhs = slice[..find_top_level_single_eq(slice)?].trim();
    let ty = lhs[..find_whole_word(lhs, var_name)?].trim();
    (!ty.is_empty()).then(|| {
        (
            ty.into(),
            has_word(ty, "const") || has_word(ty, "constexpr"),
        )
    })
}

fn extract_kw_paren_header<'a>(
    source: &'a str,
    span: Span,
    kw: &str,
) -> Option<(usize, usize, usize, &'a str, &'a str)> {
    let (start, end) = (span.start as usize, (span.end as usize).min(source.len()));
    let slice = source.get(start..end)?;
    let trimmed = slice.trim_start();
    if !starts_with_kw(trimmed, kw) {
        return None;
    }
    let lp = (slice.len() - trimmed.len()) + trimmed.find('(')?;
    let rp = find_matching_delim(slice, lp, b'(', b')')?;
    Some((start, end, lp, &slice[lp + 1..rp], slice[rp + 1..].trim()))
}

fn rewrite_cpp_if_with_init_stmt(source: &str, if_span: Span) -> Option<Vec<HirStmt>> {
    let (start, end, _, header, rest) = extract_kw_paren_header(source, if_span, "if")?;
    let semi = find_top_level_seq(header, b";", false)?;
    let (init_s, cond_s) = (header[..semi].trim(), header[semi + 1..].trim());
    if init_s.is_empty() || cond_s.is_empty() || rest.is_empty() {
        return None;
    }
    let prefix = "void __m__() {\n";
    let wrapped = format!("{prefix}{init_s};\nif ({cond_s}) {rest}\n}}");
    let mut stmts = with_cached_parser("cpp", |p| {
        lower_to_hir("cpp", &p.parse(&wrapped).ok()?, &wrapped)
            .functions
            .into_iter()
            .next()
            .map(|f| f.body)
    })??;
    if stmts.len() < 2 {
        return None;
    }
    SpanRebase(prefix.len(), start, end).stmts(&mut stmts);
    Some(stmts)
}

pub(super) fn parse_cpp_range_for_header(source: &str, span: Span) -> Option<(String, HirExpr)> {
    let (start, end, lp, header, _) = extract_kw_paren_header(source, span, "for")?;
    if find_top_level_seq(header, b";", false).is_some() {
        return None;
    }
    let col = find_top_level_at(header, false, |b, i| {
        b[i] == b':'
            && b.get(i + 1) != Some(&b':')
            && i.checked_sub(1).and_then(|k| b.get(k)) != Some(&b':')
    })?;
    let var_name = last_ident(header[..col].trim())?;
    let rhs_raw = &header[col + 1..];
    let rhs = rhs_raw.trim();
    if rhs.is_empty() {
        return None;
    }
    let rs = start + lp + 1 + col + 1 + (rhs_raw.len() - rhs_raw.trim_start().len());
    let re = (rs + rhs.len()).min(end);
    let expr = if is_simple_ident(rhs) {
        HirExpr::Ident {
            name: rhs.into(),
            span: Span::new(rs as u32, re as u32),
        }
    } else {
        parse_cpp_expr_fragment(rhs, rs, re)?
    };
    Some((var_name, expr))
}

/// Recovers `(cond, update)` for C/C++ `for (init; cond; update)` headers when the parser's
/// `for_initializer` embeds its trailing `;`, causing `cond` to be dropped and `update` shifted.
pub(super) fn recover_c_for_cond_update(
    source: &str,
    span: Span,
) -> Option<(Option<HirExpr>, Option<HirStmt>)> {
    let (start, end, lp, header, _) = extract_kw_paren_header(source, span, "for")?;
    let s1 = find_top_level_seq(header, b";", false)?;
    let rest1 = &header[s1 + 1..];
    let s2 = find_top_level_seq(rest1, b";", false)?;
    let (cond_raw, upd_raw) = (&rest1[..s2], &rest1[s2 + 1..]);
    let (cond_t, upd_t) = (cond_raw.trim(), upd_raw.trim());
    let cond = if cond_t.is_empty() {
        None
    } else {
        let cs = start + lp + 1 + s1 + 1 + (cond_raw.len() - cond_raw.trim_start().len());
        Some(parse_cpp_expr_fragment(
            cond_t,
            cs,
            (cs + cond_t.len()).min(end),
        )?)
    };
    let upd = if upd_t.is_empty() {
        None
    } else {
        let us = start + lp + 1 + s1 + 1 + s2 + 1 + (upd_raw.len() - upd_raw.trim_start().len());
        let ue = (us + upd_t.len()).min(end);
        Some(HirStmt::Expr {
            expr: parse_cpp_expr_fragment(upd_t, us, ue)?,
            span: Span::new(us as u32, ue as u32),
        })
    };
    Some((cond, upd))
}

fn parse_cpp_expr_fragment(expr_text: &str, orig_s: usize, orig_e: usize) -> Option<HirExpr> {
    let prefix = "void __m__() { __maple_e__(";
    let wrapped = format!("{prefix}{expr_text}); }}");
    let mut expr = with_cached_parser("cpp", |p| {
        let body = lower_to_hir("cpp", &p.parse(&wrapped).ok()?, &wrapped)
            .functions
            .into_iter()
            .next()?
            .body;
        body.into_iter().find_map(|s| match s {
            HirStmt::Expr {
                expr: HirExpr::Call { args, .. },
                ..
            } => args.into_iter().next().map(|a| a.value),
            _ => None,
        })
    })??;
    SpanRebase(prefix.len(), orig_s, orig_e).expr(&mut expr);
    Some(expr)
}

// =============================================================================
// Span Rebasing & Variadic Param Recovery
// =============================================================================

fn map_subrange(
    r: std::ops::Range<usize>,
    pfx: usize,
    os: usize,
    oe: usize,
) -> Option<(usize, usize)> {
    (r.start >= pfx && r.end >= pfx)
        .then(|| ((os + r.start - pfx).min(oe), (os + r.end - pfx).min(oe)))
        .filter(|(s, e)| s <= e)
}

#[derive(Clone, Copy)]
pub(super) struct SpanRebase(pub(super) usize, pub(super) usize, pub(super) usize);

impl SpanRebase {
    fn span(self, sp: &mut Span) {
        let s = (self.1 + (sp.start as usize).saturating_sub(self.0)).min(self.2);
        let e = (self.1 + (sp.end as usize).saturating_sub(self.0)).min(self.2);
        (sp.start, sp.end) = (s as u32, e.max(s) as u32);
    }

    fn stmts(self, stmts: &mut [HirStmt]) {
        stmts.iter_mut().for_each(|s| self.stmt(s));
    }

    fn params(self, params: &mut [HirParam]) {
        for p in params {
            p.default.iter_mut().for_each(|d| self.expr(d));
            self.span(&mut p.span);
        }
    }

    fn stmt(self, stmt: &mut HirStmt) {
        match stmt {
            HirStmt::VarDecl {
                target: t,
                init: e,
                span: s,
                ..
            } => {
                self.target(t);
                e.iter_mut().for_each(|x| self.expr(x));
                self.span(s);
            }
            HirStmt::Assign {
                target: t,
                value: v,
                span: s,
                ..
            } => {
                self.target(t);
                self.expr(v);
                self.span(s);
            }
            HirStmt::Expr { expr: e, span: s } => {
                self.expr(e);
                self.span(s);
            }
            HirStmt::If {
                cond: c,
                then_body: t,
                else_body: e,
                span: s,
            } => {
                self.expr(c);
                self.stmts(t);
                self.stmts(e);
                self.span(s);
            }
            HirStmt::Switch {
                scrutinee: sc,
                arms,
                default: d,
                span: s,
            } => {
                self.expr(sc);
                for a in arms {
                    a.patterns.iter_mut().for_each(|p| self.expr(p));
                    self.stmts(&mut a.body);
                    self.span(&mut a.span);
                }
                self.stmts(d);
                self.span(s);
            }
            HirStmt::Loop {
                init: i,
                cond: c,
                update: u,
                iter_var: v,
                iter_expr: x,
                body: b,
                span: s,
                ..
            } => {
                i.iter_mut().for_each(|n| self.stmt(n));
                c.iter_mut().for_each(|n| self.expr(n));
                u.iter_mut().for_each(|n| self.stmt(n));
                v.iter_mut().for_each(|n| self.target(n));
                x.iter_mut().for_each(|n| self.expr(n));
                self.stmts(b);
                self.span(s);
            }
            HirStmt::Try {
                body: b,
                catches,
                finally: f,
                span: s,
            } => {
                self.stmts(b);
                for HirCatch {
                    body: cb,
                    span: csp,
                    ..
                } in catches
                {
                    self.stmts(cb);
                    self.span(csp);
                }
                self.stmts(f);
                self.span(s);
            }
            HirStmt::Return { value: v, span: s } | HirStmt::Throw { value: v, span: s } => {
                v.iter_mut().for_each(|e| self.expr(e));
                self.span(s);
            }
            HirStmt::Break { span: s, .. } | HirStmt::Continue { span: s, .. } => self.span(s),
            HirStmt::Block { stmts: b, span: s } => {
                self.stmts(b);
                self.span(s);
            }
            HirStmt::LocalFn(hf) => self.func(hf),
        }
    }

    pub(super) fn func(self, hf: &mut HirFn) {
        self.params(&mut hf.params);
        self.stmts(&mut hf.body);
        self.span(&mut hf.span);
    }

    fn target(self, target: &mut HirTarget) {
        match target {
            HirTarget::Ident(_) | HirTarget::Wildcard => {}
            HirTarget::Field { base, .. } => self.expr(base),
            HirTarget::Index { base, index } => {
                self.expr(base);
                self.expr(index);
            }
            HirTarget::Destructure(items) => items.iter_mut().for_each(|i| self.target(i)),
        }
    }

    pub(super) fn expr(self, expr: &mut HirExpr) {
        match expr {
            HirExpr::Lit { span: s, .. }
            | HirExpr::Ident { span: s, .. }
            | HirExpr::Raw { span: s, .. } => self.span(s),
            HirExpr::Field {
                base: b, span: s, ..
            }
            | HirExpr::Unary {
                operand: b,
                span: s,
                ..
            }
            | HirExpr::Cast {
                expr: b, span: s, ..
            }
            | HirExpr::AddressOf { expr: b, span: s }
            | HirExpr::Deref { expr: b, span: s } => {
                self.expr(b);
                self.span(s);
            }
            HirExpr::Index {
                base: a,
                index: b,
                span: s,
                ..
            }
            | HirExpr::Binary {
                left: a,
                right: b,
                span: s,
                ..
            } => {
                self.expr(a);
                self.expr(b);
                self.span(s);
            }
            HirExpr::Ternary {
                cond: c,
                then_expr: t,
                else_expr: e,
                span: s,
            } => {
                self.expr(c);
                self.expr(t);
                self.expr(e);
                self.span(s);
            }
            HirExpr::Call {
                callee: c,
                args,
                span: s,
                ..
            } => {
                self.expr(c);
                args.iter_mut().for_each(|a| self.expr(&mut a.value));
                self.span(s);
            }
            HirExpr::Template { parts, span: s } => {
                for p in parts {
                    if let HirTemplatePart::Expr(e) = p {
                        self.expr(e);
                    }
                }
                self.span(s);
            }
            HirExpr::List { elements, span: s } => {
                elements.iter_mut().for_each(|e| self.expr(e));
                self.span(s);
            }
            HirExpr::Map { entries, span: s } => {
                for (k, v) in entries {
                    k.iter_mut().for_each(|ke| self.expr(ke));
                    self.expr(v);
                }
                self.span(s);
            }
            HirExpr::Closure {
                params: p,
                body: b,
                span: s,
                ..
            } => {
                self.params(p);
                self.stmts(b);
                self.span(s);
            }
            HirExpr::AssignExpr {
                target: t,
                value: v,
                span: s,
                ..
            } => {
                self.target(t);
                self.expr(v);
                self.span(s);
            }
        }
    }
}

/// Recovers leading named parameters before `...` in C/C++ variadic function definitions.
pub(super) fn recover_c_variadic_params(source: &str, fn_span: (u32, u32)) -> Vec<HirParam> {
    let (start, end) = (fn_span.0 as usize, (fn_span.1 as usize).min(source.len()));
    let Some(slice) = source.get(start..end) else {
        return Vec::new();
    };
    let header = &slice[..slice.find('{').unwrap_or(slice.len())];
    let (Some(open), Some(close)) = (header.find('('), header.rfind(')')) else {
        return Vec::new();
    };
    if close <= open + 1 || !header[open + 1..close].contains("...") {
        return Vec::new();
    }
    let (mut out, mut offset) = (Vec::new(), start + open + 1);
    for raw_part in header[open + 1..close].split(',') {
        let (part_start, part_end) = (offset, offset + raw_part.len());
        offset = part_end + 1;
        let trimmed = raw_part.trim();
        if trimmed.is_empty() || trimmed == "..." || trimmed == "void" {
            continue;
        }
        let no_arr = trimmed.split('[').next().unwrap_or(trimmed).trim();
        let Some(name) = last_ident(no_arr) else {
            continue;
        };
        let ty_part = no_arr[..no_arr.len() - name.len()].trim();
        let ty = (!ty_part.is_empty()).then(|| ty_part.to_string());
        out.push(hir_param(
            name,
            ty,
            Span::new(part_start as u32, part_end as u32),
        ));
    }
    out
}

#[cfg(test)]
mod tests {
    use ironoak::{Language, Parser};
    use ironoak_hir::{BinOp, lower_to_hir};

    use crate::ir::{
        AllocKind, Callee, MirFn, MirInstKind, MirModule, MirTerm, MirType, Operand, Place, Rvalue,
    };
    use crate::lower::lower_hir_to_mir;

    fn lower_source(lang: &'static str, src: &str) -> MirModule {
        let mut p = Parser::new(Language::by_name(lang).expect("lang"));
        let tree = p.parse(src).expect("parse");
        lower_hir_to_mir(0, "test", &lower_to_hir(lang, &tree, src), src)
    }

    fn fn_by_name<'a>(mir: &'a MirModule, name: &str) -> &'a MirFn {
        mir.functions.iter().find(|f| f.name == name).expect(name)
    }

    fn calls_of(f: &MirFn) -> (Vec<&str>, Vec<&str>) {
        let (mut d, mut m) = (Vec::new(), Vec::new());
        for i in f.blocks.iter().flat_map(|b| &b.insts) {
            match &i.kind {
                MirInstKind::Call {
                    callee: Callee::Direct(n),
                    ..
                } => d.push(n.as_str()),
                MirInstKind::Call {
                    callee: Callee::Method { method, .. },
                    ..
                } => m.push(method.as_str()),
                _ => {}
            }
        }
        (d, m)
    }

    #[test]
    fn csharp_nested_using_and_using_var_lower_to_alloc_and_body_calls() {
        let src = r#"class Client { public async void ReadNet(Stream s, SqlConnection existingConn, bool flag) {
            string data = "";
            using (TcpClient tcpConn = new TcpClient("host", 39544)) { using (StreamReader sr = new StreamReader(tcpConn.GetStream())) { data = sr.ReadLine(); } }
            using (SqlConnection dbConnection = IO.GetDBConnection())
            using (SqlCommand cmd = new SqlCommand(data, dbConnection)) { cmd.ExecuteNonQuery(); }
            using (StreamReader r1 = new StreamReader(s), r2 = new StreamReader(s)) { r1.Peek(); r2.Close(); }
            if (flag) using (StreamReader sr3 = new StreamReader(s)) data = sr3.ReadLine();
            using var sr2 = new StreamReader(s);
            await using (var s3 = GetAsync()) { s3.Read(); }
            using (existingConn) { existingConn.Open(); }
        } }"#;
        let mir = lower_source("csharp", src);
        let f = fn_by_name(&mir, "ReadNet");
        let names: Vec<&str> = f.locals.iter().map(|l| l.name.as_str()).collect();
        for e in "tcpConn sr dbConnection cmd r1 r2 sr3 sr2 s3".split(' ') {
            assert!(names.contains(&e), "missing `{e}`");
        }
        let allocs: Vec<&str> = f
            .blocks
            .iter()
            .flat_map(|b| &b.insts)
            .filter_map(|i| match &i.kind {
                MirInstKind::Assign {
                    rvalue:
                        Rvalue::Alloc {
                            kind: AllocKind::Object,
                            class_name: Some(c),
                            ..
                        },
                    ..
                } => Some(c.as_str()),
                _ => None,
            })
            .collect();
        for c in ["TcpClient", "StreamReader", "SqlCommand"] {
            assert!(allocs.contains(&c));
        }
        let (directs, methods) = calls_of(f);
        for m in "TcpClient GetStream StreamReader ReadLine GetDBConnection SqlCommand ExecuteNonQuery Peek Close Read Open".split(' ') {
            assert!(methods.contains(&m), "missing `{m}`");
        }
        assert!(directs.contains(&"GetAsync"));
        assert!(f.blocks.iter().flat_map(|b| &b.insts).any(|i| matches!(
            &i.kind,
            MirInstKind::Store { place: Place::Local(id), .. } if f.locals[id.index()].name == "data"
        )));
    }

    #[test]
    fn php_dynamic_include_expressions_and_statements_lower_to_direct_calls() {
        let src = r#"<?php
$tainted = $_GET['p']; $var = include("'" . $tainted . ".php'");
include($tainted); include $tainted; include "$dir/$tainted.php";
require_once $tainted . ".php"; include_helper($tainted); $include = 1;
function load_page($p) { include $p; $out = require($p . ".inc"); @include_once($p); return $out; }"#;
        let mir = lower_source("php", src);
        let m = fn_by_name(&mir, "<module>");
        let (mut calls, mut concat, mut tpl, mut stored) = (Vec::new(), false, false, false);
        for inst in m.blocks.iter().flat_map(|b| &b.insts) {
            match &inst.kind {
                MirInstKind::Call {
                    callee: Callee::Direct(n),
                    args,
                    dest,
                    ..
                } => calls.push((n.as_str(), args.len(), dest.is_some())),
                MirInstKind::Assign {
                    rvalue:
                        Rvalue::BinaryOp {
                            op: BinOp::Concat, ..
                        },
                    ..
                } => concat = true,
                MirInstKind::Assign {
                    rvalue: Rvalue::StringConcat(_),
                    ..
                } => tpl = true,
                MirInstKind::Store {
                    place: Place::Global(g),
                    ..
                } if mir.globals[g.index()].name == "var" => stored = true,
                _ => {}
            }
        }
        assert_eq!(
            calls
                .iter()
                .filter(|(n, l, d)| *n == "include" && *l == 1 && *d)
                .count(),
            4
        );
        assert!(
            calls
                .iter()
                .any(|(n, l, d)| *n == "require_once" && *l == 1 && *d)
        );
        assert!(calls.iter().any(|(n, _, _)| *n == "include_helper") && concat && tpl && stored);
        let lf = fn_by_name(&mir, "load_page");
        assert_eq!(calls_of(lf).0, vec!["include", "require", "include_once"]);
        assert!(lf.blocks.iter().flat_map(|b| &b.insts).any(|i| matches!(
            &i.kind,
            MirInstKind::Call { callee: Callee::Direct(n), args, .. } if n == "include" && matches!(args.as_slice(), [Operand::Copy(Place::Local(_))])
        )));
    }

    #[test]
    fn cpp_namespace_if_init_typedef_wide_strings_and_java_c_style_arrays() {
        let ns = r#"#define FOPEN fopen
extern "C" int ext_exec(const char *s);
namespace { static int flag = 0; static const int K = 5;
    static char *src(char *d) { if (flag) { return d; } return d; }
    void run(char *d) { flag = 1; d = src(d); FILE *fp = FOPEN(d, "r"); ext_exec(d); } }"#;
        let mir = lower_source("cpp", ns);
        let flag = mir.globals.iter().find(|g| g.name == "flag").expect("flag");
        let k = mir.globals.iter().find(|g| g.name == "K").expect("K");
        assert!(
            !flag.is_const
                && flag.is_static
                && flag.init_const.is_some()
                && k.is_const
                && k.is_static
        );
        assert!(
            !mir.globals.iter().any(|g| g.name == "ext_exec")
                && fn_by_name(&mir, "src").params.len() == 1
        );
        let run = fn_by_name(&mir, "run");
        assert!(
            ["src", "fopen", "ext_exec"]
                .iter()
                .all(|c| calls_of(run).0.contains(c))
        );
        assert!(run.blocks.iter().flat_map(|b| &b.insts).any(|i| matches!(
            &i.kind,
            MirInstKind::Store { place: Place::Global(g), .. } if mir.globals[g.index()].name == "flag"
        )));

        let cpp = r#"#define WIDE_S L"AAAA"
void handle(void *data) {
    std::string out, dst;
    if (FILE *_fp = std::fopen("/tmp/x", "r")) { char buf[64]; if (std::fgets(buf, sizeof(buf), _fp)) { out = buf; } std::fclose(_fp); }
    if (FILE *fp2 = std::fopen("/tmp/y", "r"); fp2 != nullptr) { std::fclose(fp2); }
    for (char c : out) dst.push_back(c);
    { size_t dataLen = strlen((char *)data); FILE *fp = fopen("a", "r");
      wchar_t *w1 = L"BBBB"; wchar_t *w2 = WIDE_S; char *n1 = "narrow"; char16_t *u1 = u"CCCC"; wchar_t wbuf[16] = L"DDDD"; }
    finish(dst);
}"#;
        let m2 = lower_source("cpp", cpp);
        let f = fn_by_name(&m2, "handle");
        let lnames: Vec<&str> = f.locals.iter().map(|l| l.name.as_str()).collect();
        for e in "_fp fp2 c dataLen fp w1 w2 n1 u1 wbuf".split(' ') {
            assert!(lnames.contains(&e), "missing `{e}` in {lnames:?}");
        }
        assert!(
            !lnames.contains(&"size_t")
                && matches!(
                    f.locals.iter().find(|l| l.name == "_fp").unwrap().ty,
                    MirType::Ptr { .. }
                )
        );
        assert!(f.blocks.iter().any(|b| matches!(
            &b.term,
            MirTerm::Branch { cond: Operand::Copy(Place::Local(id)), .. } if f.locals[id.index()].name == "_fp"
        )));
        let (dc, mc) = calls_of(f);
        assert!(
            dc.contains(&"strlen")
                && dc.contains(&"finish")
                && mc.contains(&"fclose")
                && mc.contains(&"__has_next__")
                && mc.contains(&"push_back")
        );
        let raws: Vec<&str> = f
            .blocks
            .iter()
            .flat_map(|b| &b.insts)
            .filter_map(|i| match &i.kind {
                MirInstKind::Assign {
                    rvalue: Rvalue::RawExpr(s),
                    ..
                } => Some(s.as_str()),
                _ => None,
            })
            .collect();
        for e in [r#"L"AAAA""#, r#"L"BBBB""#, r#"u"CCCC""#, r#"L"DDDD""#] {
            assert!(raws.contains(&e), "missing `{e}` in {raws:?}");
        }
        assert!(f.blocks.iter().flat_map(|b| &b.insts).any(|i| matches!(
            &i.kind,
            MirInstKind::Assign { rvalue: Rvalue::Use(Operand::ConstStr(s)), .. } if s == "narrow"
        )));

        let jm = lower_source(
            "java",
            r#"class T { void m(String args[], String data) { String names[] = data.split("-"); int results[] = exec(); } }"#,
        );
        let jf = fn_by_name(&jm, "m");
        for (v, t) in [
            ("args", "String[]"),
            ("names", "String[]"),
            ("results", "int[]"),
        ] {
            let loc = jf.locals.iter().find(|l| l.name == v).expect(v);
            assert!(matches!(loc.ty, MirType::Ptr { .. }) && loc.type_name.as_deref() == Some(t));
        }
    }
}
