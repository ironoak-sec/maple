//! Dual-Boundary Channel Algebra (`InputHttp` & `OutputHttp`).
//!
//! Eliminates framework-specific request-getter and response-writer catalogs via pure
//! monotonic channel provenance:
//! - Any field/index read or non-predicate method call on a `ChannelKind::InputHttp` handle
//!   yields tainted HTTP input carrying `ChannelKind::InputHttp` (handling chained reads
//!   such as `req.query.name`, `r.URL.Query().Get("x")`, `request.cookies.get("x")`).
//! - Any derived return handle from a `ChannelKind::OutputHttp` receiver inherits
//!   `ChannelKind::OutputHttp` (handling `resp.getWriter()`, `resp.getOutputStream()`,
//!   fluent `res.status(200).send(s)`). Tainted writes verify redirect, header, or HTML5
//!   noninterference directly through Maple's formal differential oracles.

use maple_abi::{
    ALL_INJECTION_HAZ, BIT_HTTP_PARAM, HAZ_HEADER, HAZ_REDIRECT, HAZ_XSS, TS_COOKIE_NO_SECURE,
};
use maple_lower::charset::{
    charset_for_php_filter_var, hazards_cleared_by_charset, lookup_stdlib_encoder,
};
use maple_lower::{boundary, catalog};
use maple_vm::oracle::SinkGrammar;

use crate::ir::{AllocKind, Callee, MirType, Place};
use crate::state::val::ChannelKind;
use crate::state::{MirState, MirVal, NumInterval, PtrVal, StrDomain, StrPiece};
use crate::summary::is_session_boundary_name;

use super::exec::ExecState;
use super::helpers::{
    collect_region_leaf_vals, effective_hole_charset, extract_location_header_value,
    format_str_domain, i64_type, is_stdout_stderr_receiver,
};
use super::{
    CallCtx, FnAnalyzer, RULE_FORMAT_STRING, RULE_HEADER, RULE_REDIRECT, RULE_XSS,
    ResolvedCalleeInfo, SinkCheckSpec,
};

/// Tags an entrypoint parameter's [`MirVal`] with its dual-boundary [`ChannelKind`].
pub(super) fn seed_param_channel(
    lang: &str,
    name: &str,
    ty_hint: Option<&str>,
    annotations: &[String],
    val: &mut MirVal,
) {
    if boundary::is_response_param(lang, name, ty_hint) {
        val.channel = ChannelKind::OutputHttp;
    } else if boundary::is_request_channel_param(lang, name, ty_hint, annotations) {
        val.channel = ChannelKind::InputHttp;
    }
}

/// Monotonic Input-Channel propagation for field and index reads (`req.query.name`, `r.URL`).
pub(super) fn propagate_input_channel_access(base: &MirVal, span: (u32, u32)) -> Option<MirVal> {
    if base.channel != ChannelKind::InputHttp {
        return None;
    }
    if base.str_dom.source_bits != 0 {
        let mut out = base.clone();
        out.channel = ChannelKind::InputHttp;
        out.num.external = true;
        return Some(out);
    }
    let mut out = MirVal::tainted_str(
        BIT_HTTP_PARAM,
        ALL_INJECTION_HAZ,
        None,
        base.str_dom.origin_span.or(Some(span)),
    )
    .with_channel(ChannelKind::InputHttp);
    out.num.external = true;
    Some(out)
}

/// Returns `true` when `raw` is a constant RFC-9110 HTTP header field-name token
/// (e.g. `Content-Type`, `Set-Cookie`, `X-Custom`, `Cache-Control`, `Location`).
pub(super) fn is_constant_http_header_name(raw: &str) -> bool {
    let trimmed = raw.trim().trim_matches(['\'', '"']).trim();
    let bytes = trimmed.as_bytes();
    if bytes.len() < 2
        || bytes.len() > 64
        || !bytes[0].is_ascii_alphabetic()
        || !bytes
            .iter()
            .all(|&b| b.is_ascii_alphanumeric() || b == b'-' || b == b'_')
    {
        return false;
    }
    if bytes.contains(&b'-') {
        return true;
    }
    const SINGLE_WORD_HEADERS: &str = "accept age allow authorization connection cookie date etag \
        expect expires forwarded from host link location origin pragma range referer refresh \
        server te trailer upgrade vary via warning";
    let low = trimmed.to_ascii_lowercase();
    SINGLE_WORD_HEADERS
        .split_ascii_whitespace()
        .any(|h| h == low)
}

/// Returns `true` when a two-argument header call's first argument designates the
/// RFC-9110 `Location` header (constant `"Location"` or path ending in `location`).
pub(super) fn is_location_header_arg(header_lit: Option<&str>, expr_path: Option<&str>) -> bool {
    if let Some(lit) = header_lit {
        let norm = lit.trim().trim_matches(['\'', '"']).trim();
        if norm.eq_ignore_ascii_case("location") || crate::state::is_location_header_prefix(lit) {
            return true;
        }
    }
    if let Some(path) = expr_path {
        let tail = path
            .rsplit(['.', ':', '/'])
            .next()
            .unwrap_or(path)
            .trim()
            .to_ascii_lowercase();
        if tail == "location" || tail.ends_with("_location") {
            return true;
        }
    }
    false
}

fn is_tainted_output_arg(val: &MirVal, state: &ExecState) -> bool {
    !(val.ty.is_numeric() || matches!(val.ty, MirType::Bool))
        && state.mir.resolve_str_domain(val).source_bits != 0
}

fn is_cookie_object(val: &MirVal, state: &ExecState) -> bool {
    if (val.typestate & TS_COOKIE_NO_SECURE) != 0 {
        return true;
    }
    val.ptr
        .as_ref()
        .and_then(|p| state.mir.regions.get(p.region.index()))
        .and_then(|r| r.class_name.as_deref())
        .is_some_and(|c| c.eq_ignore_ascii_case("cookie") || c.eq_ignore_ascii_case("httpcookie"))
}

/// Records constructor arguments (`new Cookie(name, val)`, `new HttpCookie(name, val)`)
/// onto the cookie object's backing region so downstream HTTP header verification inspects them.
pub(super) fn record_cookie_ctor_args(
    val: &mut MirVal,
    arg_vals: &[MirVal],
    state: &mut ExecState,
    span: (u32, u32),
) {
    if arg_vals.is_empty() {
        return;
    }
    let rid = match &val.ptr {
        Some(p) if p.region.index() < state.mir.regions.len() => p.region,
        _ => {
            let Some(new_rid) = state.mir.alloc_region(
                AllocKind::Object,
                1,
                None,
                None,
                Some("Cookie".to_string()),
                span,
            ) else {
                return;
            };
            val.ptr = Some(PtrVal::new(new_rid));
            new_rid
        }
    };
    for (i, av) in arg_vals.iter().enumerate() {
        let iv = NumInterval::exact(i as i128, i64_type());
        state.mir.regions[rid.index()].write_elem(&iv, av.clone());
    }
}

/// Returns a view of `val` with leading untainted `StrPiece::Hole` placeholders removed
/// (e.g. from compound `cmd.CommandText += "UPDATE ..."` on an uninitialized external field)
/// so embedded grammar classification sees the exact appended template prefix.
pub(super) fn strip_leading_clean_holes(val: &MirVal, state: &ExecState) -> MirVal {
    let mut rdom = state.mir.resolve_str_domain(val);
    let lead_clean = rdom
        .pieces
        .iter()
        .take_while(|p| matches!(p, StrPiece::Hole { source_bits: 0, .. }))
        .count();
    if lead_clean > 0 && lead_clean < rdom.pieces.len() {
        rdom.pieces.drain(..lead_clean);
    }
    let mut out = val.clone();
    out.str_dom = rdom;
    out
}

/// Collects leaf values from an argument, expanding array/collection elements (via
/// `collect_region_leaf_vals`) as well as tainted object fields (e.g. `Cookie.Value`).
fn collect_output_leaf_vals(val: &MirVal, state: &ExecState, out: &mut Vec<MirVal>) {
    let before = out.len();
    collect_region_leaf_vals(val, &state.mir.regions, 0, out);
    if let Some(ptr) = &val.ptr
        && let Some(reg) = state.mir.regions.get(ptr.region.index())
        && !reg.fields.is_empty()
    {
        let mut fkeys: Vec<&String> = reg.fields.keys().collect();
        fkeys.sort_unstable();
        for fk in fkeys {
            if let Some(fv) = reg.fields.get(fk)
                && is_tainted_output_arg(fv, state)
            {
                out.push(fv.clone());
            }
        }
    }
    if out.len() == before {
        out.push(val.clone());
    }
}

fn has_tainted_output_arg(val: &MirVal, state: &ExecState) -> bool {
    if is_tainted_output_arg(val, state) {
        return true;
    }
    let mut leaves = Vec::new();
    collect_output_leaf_vals(val, state, &mut leaves);
    leaves.iter().any(|lv| is_tainted_output_arg(lv, state))
}

/// Expands array/varargs containers passed to `format`/`printf` while preserving exact
/// 0-based positional indices (e.g. `Object[] obj = {"a", bar}; writer.format("%1$s %2$s", obj)`).
fn expand_format_varargs(raw_args: &[MirVal], state: &ExecState) -> Vec<MirVal> {
    if raw_args.len() == 1
        && let Some(ptr) = &raw_args[0].ptr
        && let Some(reg) = state.mir.regions.get(ptr.region.index())
        && !reg.elems.is_empty()
        && raw_args[0].str_dom.exact_lit.is_none()
        && let Some(max_k) = reg
            .elems
            .keys()
            .copied()
            .filter(|&k| (0..32).contains(&k))
            .max()
    {
        let len = (max_k as usize) + 1;
        let fallback = reg
            .any_elem
            .as_deref()
            .cloned()
            .unwrap_or_else(|| MirVal::unknown(MirType::Unknown));
        let mut dense = Vec::with_capacity(len);
        for idx in 0..len {
            dense.push(
                reg.elems
                    .get(&(idx as i64))
                    .cloned()
                    .unwrap_or_else(|| fallback.clone()),
            );
        }
        return dense;
    }
    let mut expanded = Vec::with_capacity(raw_args.len());
    for av in raw_args {
        if let Some(ptr) = &av.ptr
            && let Some(reg) = state.mir.regions.get(ptr.region.index())
            && !reg.elems.is_empty()
            && av.str_dom.exact_lit.is_none()
        {
            collect_region_leaf_vals(av, &state.mir.regions, 0, &mut expanded);
        } else {
            expanded.push(av.clone());
        }
    }
    expanded
}

fn has_positional_percent_spec(lit: &str) -> bool {
    let bytes = lit.as_bytes();
    let mut i = 0usize;
    while i + 2 < bytes.len() {
        if bytes[i] == b'%' {
            if bytes[i + 1] == b'%' {
                i += 2;
                continue;
            }
            let mut j = i + 1;
            while j < bytes.len() && bytes[j].is_ascii_digit() {
                j += 1;
            }
            if j > i + 1 && j < bytes.len() && bytes[j] == b'$' {
                return true;
            }
        }
        i += 1;
    }
    false
}

/// Formats `%N$s` positional specifiers (Java/POSIX 1-based indexing) in addition to standard `%s`.
fn format_positional_str_domain(fmt: &StrDomain, args: &[MirVal], mir: &MirState) -> StrDomain {
    let Some(fmt_lit) = &fmt.exact_lit else {
        return format_str_domain(fmt, args, mir);
    };
    if !has_positional_percent_spec(fmt_lit) {
        return format_str_domain(fmt, args, mir);
    }

    let bytes = fmt_lit.as_bytes();
    let mut parts = Vec::new();
    let mut lit_buf = String::new();
    let mut arg_idx = 0usize;
    let mut i = 0usize;

    while i < bytes.len() {
        if bytes[i] == b'%' && i + 1 < bytes.len() {
            if bytes[i + 1] == b'%' {
                lit_buf.push('%');
                i += 2;
                continue;
            }
            let mut j = i + 1;
            let mut explicit_pos: Option<usize> = None;
            let digit_start = j;
            while j < bytes.len() && bytes[j].is_ascii_digit() {
                j += 1;
            }
            if j > digit_start && j < bytes.len() && bytes[j] == b'$' {
                if let Ok(pos_1) = fmt_lit[digit_start..j].parse::<usize>()
                    && pos_1 >= 1
                {
                    explicit_pos = Some(pos_1 - 1);
                }
                j += 1;
            } else {
                j = digit_start;
            }
            while j < bytes.len()
                && matches!(
                    bytes[j],
                    b'-' | b'+' | b' ' | b'#' | b'0'
                        ..=b'9' | b'.' | b'*' | b'h' | b'l' | b'z' | b',' | b'(' | b'<'
                )
            {
                j += 1;
            }
            if j < bytes.len() && bytes[j].is_ascii_alphabetic() {
                let spec = bytes[j];
                if !lit_buf.is_empty() {
                    parts.push(StrDomain::constant(std::mem::take(&mut lit_buf)));
                }
                let target_idx = explicit_pos.unwrap_or(arg_idx);
                if explicit_pos.is_none() {
                    arg_idx += 1;
                }
                if matches!(
                    spec,
                    b'd' | b'i'
                        | b'u'
                        | b'o'
                        | b'x'
                        | b'X'
                        | b'f'
                        | b'F'
                        | b'e'
                        | b'E'
                        | b'g'
                        | b'G'
                ) {
                    parts.push(StrDomain::numeric_clean());
                } else if let Some(av) = args.get(target_idx) {
                    parts.push(mir.resolve_str_domain(av));
                }
                i = j + 1;
                continue;
            }
        }
        lit_buf.push(bytes[i] as char);
        i += 1;
    }
    if !lit_buf.is_empty() {
        parts.push(StrDomain::constant(lit_buf));
    }
    StrDomain::concat(&parts)
}

fn try_format_output_args(
    arg_vals: &[MirVal],
    is_explicit_fmt: bool,
    state: &ExecState,
) -> Option<MirVal> {
    for (idx, av) in arg_vals.iter().enumerate().take(2) {
        let fmt_dom = state.mir.resolve_str_domain(av);
        if let Some(ref lit) = fmt_dom.exact_lit
            && idx + 1 < arg_vals.len()
        {
            if lit.contains('%') || lit.contains('{') {
                let expanded = expand_format_varargs(&arg_vals[idx + 1..], state);
                let mut out = MirVal::unknown(MirType::Str);
                out.str_dom = format_positional_str_domain(&fmt_dom, &expanded, &state.mir);
                return Some(out);
            }
            if is_explicit_fmt {
                return Some(MirVal::from_string(lit.clone()));
            }
        }
    }
    None
}

impl<'a> FnAnalyzer<'a> {
    /// **Output-Channel Derivation & Sink Verification (`ChannelKind::OutputHttp`):**
    ///
    /// Runs BEFORE `is_non_exec_for_zero_catalog` so `writer.println(s)` / `resp.write(s)`
    /// on an HTTP response channel is verified while `System.out.println(s)` stays ignored.
    pub(super) fn try_exec_output_channel_call(
        &mut self,
        info: &ResolvedCalleeInfo,
        call: &CallCtx<'_>,
        state: &mut ExecState,
    ) -> bool {
        let Callee::Method { receiver, .. } = call.callee else {
            return false;
        };
        let (rv, _) = self.eval_operand(receiver, state, call.span);
        if rv.channel != ChannelKind::OutputHttp
            || is_stdout_stderr_receiver(info.recv_expr_lower.as_deref())
        {
            return false;
        }

        let lang = self.module.language;
        let leaf_low = info.method_leaf.to_ascii_lowercase();

        // Cookie attachment on `OutputHttp` (`response.addCookie(c)`, `resp.AppendCookie(c)`):
        // verify RFC-6265 `Set-Cookie` CRLF header injection (`RULE_HEADER`, CWE-113) on any
        // tainted cookie field/constructor arg, while still allowing typestate to check `setSecure`!
        let is_cookie_call = matches!(leaf_low.as_str(), "addcookie" | "appendcookie")
            || call
                .arg_vals
                .first()
                .is_some_and(|a0| is_cookie_object(a0, state));
        let has_typestate =
            catalog::lookup_typestate(lang, &info.full_callee, &info.method_leaf).is_some();
        if is_cookie_call {
            for av in call.arg_vals {
                self.verify_cookie_header_leaves(
                    av,
                    info.recv_expr_lower.as_deref(),
                    call.span,
                    state,
                );
            }
            if has_typestate {
                return false;
            }
            self.propagate_output_channel_dest(call, state);
            return true;
        }

        if catalog::is_pure_predicate_or_numeric(&leaf_low)
            || has_typestate
            || lookup_stdlib_encoder(lang, &info.full_callee, &info.method_leaf).is_some()
            || matches!(leaf_low.as_str(), "encodeurl" | "encoderedirecturl")
        {
            return false;
        }

        let mk = |rule_id, hazard_mask, grammar| SinkCheckSpec {
            rule_id,
            hazard_mask,
            grammar: Some(grammar),
            recv_expr_lower: info.recv_expr_lower.as_deref(),
            span: call.span,
            custom_trace: None,
        };

        // Explicit redirect primitive (`sendRedirect` / `redirect`) verifies `RULE_REDIRECT` only.
        if catalog::lookup_os_exec_sink(lang, &info.full_callee, &info.method_leaf, false)
            .is_some_and(|s| s.rule_id == RULE_REDIRECT)
        {
            if let Some(a0) = call.arg_vals.first()
                && is_tainted_output_arg(a0, state)
            {
                self.verify_and_emit_injection_sink(
                    a0,
                    mk(RULE_REDIRECT, HAZ_REDIRECT, SinkGrammar::UrlRedirect),
                    state,
                );
            }
            self.propagate_output_channel_dest(call, state);
            return true;
        }

        let is_explicit_fmt = matches!(leaf_low.as_str(), "format" | "printf");
        if is_explicit_fmt {
            self.check_format_string_sink(info, &leaf_low, call, state);
        }

        if call
            .arg_vals
            .iter()
            .any(|v| has_tainted_output_arg(v, state))
        {
            if call.arg_vals.len() >= 2 {
                let arg0_lit = state.mir.resolve_str_domain(&call.arg_vals[0]).exact_lit;
                let arg0_path = call.args.first().and_then(|op| self.operand_expr_path(op));
                let val_arg = &call.arg_vals[1];

                if is_location_header_arg(arg0_lit.as_deref(), arg0_path.as_deref()) {
                    self.verify_and_emit_injection_sink(
                        val_arg,
                        mk(RULE_HEADER, HAZ_HEADER, SinkGrammar::HttpHeader),
                        state,
                    );
                    self.verify_and_emit_injection_sink(
                        val_arg,
                        mk(RULE_REDIRECT, HAZ_REDIRECT, SinkGrammar::UrlRedirect),
                        state,
                    );
                } else if arg0_lit
                    .as_deref()
                    .is_some_and(is_constant_http_header_name)
                    || matches!(
                        leaf_low.as_str(),
                        "setheader" | "addheader" | "appendheader" | "set_header" | "header"
                    )
                {
                    self.verify_and_emit_injection_sink(
                        val_arg,
                        mk(RULE_HEADER, HAZ_HEADER, SinkGrammar::HttpHeader),
                        state,
                    );
                } else if let Some(formatted) =
                    try_format_output_args(call.arg_vals, is_explicit_fmt, state)
                {
                    self.verify_and_emit_injection_sink(
                        &formatted,
                        mk(RULE_XSS, HAZ_XSS, SinkGrammar::Html),
                        state,
                    );
                } else {
                    self.verify_output_body_xss(info, call, state);
                }
            } else if let Some(arg0) = call.arg_vals.first() {
                let mut resolved_arg0 = arg0.clone();
                resolved_arg0.str_dom = state.mir.resolve_str_domain(arg0);
                if let Some(url_val) = extract_location_header_value(&resolved_arg0) {
                    self.verify_and_emit_injection_sink(
                        arg0,
                        mk(RULE_HEADER, HAZ_HEADER, SinkGrammar::HttpHeader),
                        state,
                    );
                    self.verify_and_emit_injection_sink(
                        &url_val,
                        mk(RULE_REDIRECT, HAZ_REDIRECT, SinkGrammar::UrlRedirect),
                        state,
                    );
                } else {
                    self.verify_output_body_xss(info, call, state);
                }
            }
        }

        self.propagate_output_channel_dest(call, state);
        true
    }

    /// Verifies all tainted leaf elements/fields of a `Cookie`/`HttpCookie` value against
    /// `RULE_HEADER` (`CWE-113`, `SinkGrammar::HttpHeader`).
    pub(super) fn verify_cookie_header_leaves(
        &mut self,
        cookie_val: &MirVal,
        recv_expr_lower: Option<&str>,
        span: (u32, u32),
        state: &ExecState,
    ) {
        let mut leaves = Vec::new();
        collect_output_leaf_vals(cookie_val, state, &mut leaves);
        for lv in &leaves {
            if !is_tainted_output_arg(lv, state) {
                continue;
            }
            let before = self.findings.len();
            self.verify_and_emit_injection_sink(
                lv,
                SinkCheckSpec {
                    rule_id: RULE_HEADER,
                    hazard_mask: HAZ_HEADER,
                    grammar: Some(SinkGrammar::HttpHeader),
                    recv_expr_lower,
                    span,
                    custom_trace: None,
                },
                state,
            );
            if self.findings.len() > before {
                break;
            }
        }
    }

    /// Handles cookie value mutation (`cookie.setValue(tainted)`) and non-`OutputHttp`
    /// cookie-jar attachments (`Response.AppendCookie(c)`, `Response.Cookies.Add(c)`).
    pub(super) fn check_cookie_mutation_or_sink(
        &mut self,
        info: &ResolvedCalleeInfo,
        leaf_low: &str,
        call: &CallCtx<'_>,
        state: &mut ExecState,
    ) {
        if leaf_low == "setvalue"
            && let Callee::Method { receiver, .. } = call.callee
            && let Some(val_arg) = call.arg_vals.first()
        {
            let (rv, _) = self.eval_operand(receiver, state, call.span);
            if is_cookie_object(&rv, state)
                && let Some(ptr) = &rv.ptr
                && ptr.region.index() < state.mir.regions.len()
            {
                state.mir.regions[ptr.region.index()]
                    .write_field("value".to_string(), val_arg.clone());
            }
            return;
        }
        let is_cookie_attach = matches!(leaf_low, "addcookie" | "appendcookie")
            || (leaf_low == "add"
                && (info
                    .recv_expr_lower
                    .as_deref()
                    .is_some_and(|r| r == "cookies" || r.ends_with(".cookies"))
                    || info
                        .recv_type_lower
                        .as_deref()
                        .is_some_and(|t| t.contains("cookie"))));
        if is_cookie_attach
            && let Some(c0) = call.arg_vals.first()
            && is_cookie_object(c0, state)
        {
            self.verify_cookie_header_leaves(c0, info.recv_expr_lower.as_deref(), call.span, state);
        }
    }

    /// Universal format-string specifier operational semantics (`RULE_FORMAT_STRING`, CWE-134).
    ///
    /// Runs BEFORE `if !recv_is_stdout` so `System.out.format(tainted)` and
    /// `vfprintf(stdout, tainted, args)` are verified. Fires ONLY when the format-specifier
    /// argument itself is attacker-controlled (`source_bits != 0`, `exact_lit.is_none()`,
    /// non-numeric, and `'%'` survives in its allowed charset).
    pub(super) fn check_format_string_sink(
        &mut self,
        info: &ResolvedCalleeInfo,
        leaf_low: &str,
        call: &CallCtx<'_>,
        state: &ExecState,
    ) {
        let lang = self.module.language;
        let fmt_idx: Option<usize> = if matches!(lang, "c" | "cpp") {
            match leaf_low {
                "printf" | "vprintf" | "wprintf" | "vwprintf" => Some(0),
                "fprintf" | "vfprintf" | "fwprintf" | "vfwprintf" | "sprintf" | "vsprintf"
                | "dprintf" | "vdprintf" | "syslog" => Some(1),
                "swprintf" | "vswprintf" => {
                    let arg1_is_size = call.arg_vals.get(1).is_some_and(|v| {
                        v.ty.is_numeric() || (v.num.is_known && v.str_dom.source_bits == 0)
                    });
                    if arg1_is_size && call.arg_vals.len() >= 3 {
                        Some(2)
                    } else {
                        Some(1)
                    }
                }
                "snprintf" | "vsnprintf" | "snwprintf" | "vsnwprintf" | "_snprintf"
                | "_vsnprintf" | "_snwprintf" | "_vsnwprintf" => Some(2),
                _ => None,
            }
        } else if matches!(lang, "java" | "kotlin") && matches!(leaf_low, "format" | "printf") {
            let arg0_is_locale = call
                .args
                .first()
                .and_then(|op| self.operand_expr_path(op))
                .is_some_and(|p| p.to_ascii_lowercase().contains("locale"));
            if arg0_is_locale && call.arg_vals.len() >= 2 {
                Some(1)
            } else {
                Some(0)
            }
        } else {
            None
        };

        let Some(idx) = fmt_idx else {
            return;
        };
        let Some(fmt_v) = call.arg_vals.get(idx) else {
            return;
        };
        if fmt_v.ty.is_numeric() || matches!(fmt_v.ty, MirType::Bool) {
            return;
        }
        let rdom = state.mir.resolve_str_domain(fmt_v);
        if rdom.source_bits == 0
            || rdom.exact_lit.is_some()
            || !effective_hole_charset(&rdom).contains_byte(b'%')
        {
            return;
        }
        self.verify_and_emit_injection_sink(
            fmt_v,
            SinkCheckSpec {
                rule_id: RULE_FORMAT_STRING,
                hazard_mask: ALL_INJECTION_HAZ,
                grammar: Some(SinkGrammar::FormatString),
                recv_expr_lower: info.recv_expr_lower.as_deref(),
                span: call.span,
                custom_trace: None,
            },
            state,
        );
    }

    /// Pure RFC character-class abstract transformer for PHP `filter_var($val, FILTER_*)`.
    pub(super) fn try_exec_php_filter_var(
        &mut self,
        leaf_low: &str,
        call: &CallCtx<'_>,
        state: &mut ExecState,
    ) -> bool {
        if !matches!(self.module.language, "php" | "php_only") || leaf_low != "filter_var" {
            return false;
        }
        let mut out = call
            .arg_vals
            .first()
            .cloned()
            .unwrap_or_else(|| MirVal::unknown(MirType::Str));
        let flag_text = call
            .arg_vals
            .get(1)
            .and_then(|v| v.str_dom.exact_lit.clone())
            .or_else(|| call.args.get(1).and_then(|op| self.operand_expr_path(op)))
            .unwrap_or_default();
        if let Some((cs, clears_all)) = charset_for_php_filter_var(&flag_text) {
            out.str_dom.intersect_charset(cs);
            let norm = flag_text
                .trim()
                .trim_start_matches('\\')
                .to_ascii_uppercase();
            if matches!(
                norm.as_str(),
                "FILTER_SANITIZE_ADD_SLASHES" | "FILTER_SANITIZE_MAGIC_QUOTES"
            ) {
                out.str_dom.backslash_escaped_quotes = true;
            }
            let clear = if clears_all {
                ALL_INJECTION_HAZ
            } else {
                hazards_cleared_by_charset(out.str_dom.charset)
            };
            if clear != 0 {
                out.str_dom.hazards &= !clear;
                for piece in &mut out.str_dom.pieces {
                    if let StrPiece::Hole { hazards, .. } = piece {
                        *hazards &= !clear;
                    }
                }
            }
        }
        if let Some(d) = call.dest {
            let _ = state
                .mir
                .write_place(&Place::Local(d), out, call.span, self.module);
        }
        true
    }

    fn propagate_output_channel_dest(&self, call: &CallCtx<'_>, state: &mut ExecState) {
        if let Some(d) = call.dest {
            let derived = MirVal::unknown(MirType::Aggregate).with_channel(ChannelKind::OutputHttp);
            let _ = state
                .mir
                .write_place(&Place::Local(d), derived, call.span, self.module);
        }
    }

    fn verify_output_body_xss(
        &mut self,
        info: &ResolvedCalleeInfo,
        call: &CallCtx<'_>,
        state: &ExecState,
    ) {
        for av in call.arg_vals {
            let mut leaves = Vec::new();
            collect_output_leaf_vals(av, state, &mut leaves);
            for lv in &leaves {
                if !is_tainted_output_arg(lv, state) {
                    continue;
                }
                let before = self.findings.len();
                self.verify_and_emit_injection_sink(
                    lv,
                    SinkCheckSpec {
                        rule_id: RULE_XSS,
                        hazard_mask: HAZ_XSS,
                        grammar: Some(SinkGrammar::Html),
                        recv_expr_lower: info.recv_expr_lower.as_deref(),
                        span: call.span,
                        custom_trace: None,
                    },
                    state,
                );
                if self.findings.len() > before {
                    return;
                }
            }
        }
    }

    /// **Input-Channel Monotonic Propagation (`ChannelKind::InputHttp`):**
    ///
    /// Any non-predicate, non-sanitizer, non-session method call on an `InputHttp` receiver
    /// returns a tainted `MirVal` (`BIT_HTTP_PARAM | ALL_INJECTION_HAZ`) preserving `InputHttp`.
    pub(super) fn try_exec_input_channel_call(
        &mut self,
        info: &ResolvedCalleeInfo,
        call: &CallCtx<'_>,
        state: &mut ExecState,
    ) -> bool {
        let Callee::Method { receiver, .. } = call.callee else {
            return false;
        };
        let (rv, _) = self.eval_operand(receiver, state, call.span);
        if rv.channel != ChannelKind::InputHttp {
            return false;
        }

        let lang = self.module.language;
        let leaf_low = info.method_leaf.to_ascii_lowercase();
        if is_session_boundary_name(&leaf_low)
            || catalog::is_pure_predicate_or_numeric(&leaf_low)
            || catalog::is_string_view_passthrough(&leaf_low)
            || matches!(leaf_low.as_str(), "substring" | "slice")
            || catalog::is_reversible_decoder(&info.full_callee, &info.method_leaf)
            || lookup_stdlib_encoder(lang, &info.full_callee, &info.method_leaf).is_some()
        {
            return false;
        }

        let Some(d) = call.dest else {
            return false;
        };
        let mut tv = MirVal::tainted_str(
            BIT_HTTP_PARAM,
            ALL_INJECTION_HAZ,
            Some(info.full_callee.clone()),
            Some(call.span),
        )
        .with_channel(ChannelKind::InputHttp);
        tv.num.external = true;
        tv.num.sym = Some(format!("local_{}", d.0));
        let _ = state
            .mir
            .write_place(&Place::Local(d), tv, call.span, self.module);
        true
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn http_header_name_and_location_detection() {
        assert!(is_constant_http_header_name("Content-Type"));
        assert!(is_constant_http_header_name("Set-Cookie"));
        assert!(is_constant_http_header_name("X-Custom-Header"));
        assert!(is_constant_http_header_name("Cache-Control"));
        assert!(is_constant_http_header_name("Location"));
        assert!(!is_constant_http_header_name("Hello %s"));
        assert!(!is_constant_http_header_name("<p>body</p>"));
        assert!(!is_constant_http_header_name("a"));

        assert!(is_location_header_arg(Some("Location"), None));
        assert!(is_location_header_arg(Some("'location'"), None));
        assert!(is_location_header_arg(None, Some("header::LOCATION")));
        assert!(is_location_header_arg(None, Some("HttpHeaders.LOCATION")));
        assert!(!is_location_header_arg(Some("Content-Type"), None));
    }

    #[test]
    fn input_channel_monotonic_field_propagation() {
        let mut req = MirVal::unknown(MirType::Aggregate);
        seed_param_channel("go", "r", Some("*http.Request"), &[], &mut req);
        assert_eq!(req.channel, ChannelKind::InputHttp);

        let url = propagate_input_channel_access(&req, (1, 10)).expect("InputHttp propagation");
        assert_eq!(url.channel, ChannelKind::InputHttp);
        assert_ne!(url.str_dom.source_bits, 0);

        let mut resp = MirVal::unknown(MirType::Aggregate);
        seed_param_channel("java", "resp", Some("HttpServletResponse"), &[], &mut resp);
        assert_eq!(resp.channel, ChannelKind::OutputHttp);
        assert!(propagate_input_channel_access(&resp, (1, 10)).is_none());
    }

    fn scan_rules(lang: &'static str, src: &str, with_host_ctx: bool) -> Vec<u32> {
        let mut parser = ironoak::Parser::new(ironoak::Language::by_name(lang).expect("lang"));
        let tree = parser.parse(src).expect("parse");
        let module = super::super::lower_file_to_mir(0, lang, "sample", &tree, src);
        let host = if with_host_ctx {
            maple_lower::host_context::HtmlHostContextMap::parse_php(src)
        } else {
            None
        };
        super::super::analyze_workspace_mir(&[module], &[host], 1)
            .findings
            .into_iter()
            .map(|f| f.rule_id)
            .collect()
    }

    #[test]
    fn output_channel_varargs_format_xss_and_positional_safety() {
        let java_varargs_xss = r#"
class ServletA {
    public void doGet(HttpServletRequest request, HttpServletResponse response) {
        String bar = request.getParameter("q");
        Object[] obj = {"a", bar};
        response.getWriter().format("Formatted like: %1$s and %2$s.", obj);
    }
}
"#;
        let rules = scan_rules("java", java_varargs_xss, false);
        assert!(
            rules.contains(&RULE_XSS),
            "Object[] varargs format on OutputHttp must fire XSS; got {rules:?}"
        );
        assert!(
            !rules.contains(&RULE_FORMAT_STRING),
            "constant format template must not fire CWE-134; got {rules:?}"
        );

        let java_locale_varargs = r#"
class ServletLocale {
    public void doGet(HttpServletRequest request, HttpServletResponse response) {
        String bar = request.getParameter("q");
        Object[] obj = {"a", bar};
        response.getWriter().format(java.util.Locale.US, "Formatted like: %1$s and %2$s.", obj);
    }
}
"#;
        assert!(scan_rules("java", java_locale_varargs, false).contains(&RULE_XSS));

        let java_safe_positional = r#"
class ServletSafePos {
    public void doGet(HttpServletRequest request, HttpServletResponse response) {
        String bar = request.getParameter("q");
        Object[] obj = {"safe", bar};
        response.getWriter().format("Formatted like: %1$s.", obj);
    }
}
"#;
        assert!(
            !scan_rules("java", java_safe_positional, false).contains(&RULE_XSS),
            "%1$s referencing untainted obj[0] must not fire XSS"
        );

        let java_println_arr = r#"
class ServletArrPrint {
    public void doGet(HttpServletRequest request, HttpServletResponse response) {
        String bar = request.getParameter("q");
        Object[] obj = {"a", bar};
        response.getWriter().println(obj);
    }
}
"#;
        assert!(scan_rules("java", java_println_arr, false).contains(&RULE_XSS));
    }

    #[test]
    fn cookie_http_response_splitting_and_secure_typestate() {
        let java_cookie_both = r#"
class CookieRespSplit {
    public void doGet(HttpServletRequest request, HttpServletResponse response) {
        String bar = request.getParameter("lang");
        Cookie cookie = new Cookie("lang", bar);
        response.addCookie(cookie);
    }
}
"#;
        let rules = scan_rules("java", java_cookie_both, false);
        assert!(
            rules.contains(&RULE_HEADER),
            "addCookie(tainted) must fire CWE-113 header injection; got {rules:?}"
        );
        assert!(
            rules.contains(&20),
            "addCookie without setSecure(true) must also fire CWE-614; got {rules:?}"
        );

        let java_cookie_secure_still_crlf = r#"
class CookieSecureCrlf {
    public void doGet(HttpServletRequest request, HttpServletResponse response) {
        String bar = request.getParameter("lang");
        Cookie cookie = new Cookie("lang", bar);
        cookie.setSecure(true);
        response.addCookie(cookie);
    }
}
"#;
        let rules_sec = scan_rules("java", java_cookie_secure_still_crlf, false);
        assert!(rules_sec.contains(&RULE_HEADER));
        assert!(!rules_sec.contains(&20));

        let java_cookie_sanitized = r#"
class CookieClean {
    public void doGet(HttpServletRequest request, HttpServletResponse response) {
        String bar = request.getParameter("lang").replace("\r", "").replace("\n", "");
        Cookie cookie = new Cookie("lang", bar);
        cookie.setSecure(true);
        response.addCookie(cookie);
    }
}
"#;
        let rules_clean = scan_rules("java", java_cookie_sanitized, false);
        assert!(!rules_clean.contains(&RULE_HEADER));
        assert!(!rules_clean.contains(&20));

        let csharp_append_cookie = r#"
class CookieHandler {
    public void Handle(HttpRequest req, HttpResponse resp) {
        string data = req.QueryString["lang"];
        HttpCookie cookie = new HttpCookie("lang", data);
        resp.AppendCookie(cookie);
    }
}
"#;
        assert!(scan_rules("csharp", csharp_append_cookie, false).contains(&RULE_HEADER));

        let csharp_cookies_add = r#"
class CookieJarHandler {
    public void Handle(HttpRequest req, HttpResponse resp) {
        string data = req.QueryString["lang"];
        HttpCookie cookie = new HttpCookie("lang", data);
        resp.Cookies.Add(cookie);
    }
}
"#;
        assert!(scan_rules("csharp", csharp_cookies_add, false).contains(&RULE_HEADER));
    }

    #[test]
    fn universal_format_string_specifier_semantics() {
        let java_fmt_bad = r#"
class FmtBad {
    public void run() {
        String data = System.getenv("MSG");
        System.out.format(data);
    }
}
"#;
        let bad_rules = scan_rules("java", java_fmt_bad, false);
        assert!(
            bad_rules.contains(&RULE_FORMAT_STRING),
            "System.out.format(tainted) must fire CWE-134; got {bad_rules:?}"
        );
        assert!(!bad_rules.contains(&RULE_XSS));

        let java_fmt_safe = r#"
class FmtSafe {
    public void run() {
        String data = System.getenv("MSG");
        System.out.format("%s%n", data);
        System.out.println(data);
    }
}
"#;
        assert!(
            !scan_rules("java", java_fmt_safe, false).contains(&RULE_FORMAT_STRING),
            "constant format string and println must not fire CWE-134"
        );

        let c_vfwprintf_bad = r#"
void bad_sink(wchar_t *data, va_list args) {
    vfwprintf(stdout, data, args);
}
void bad_entry() {
    wchar_t *data = _wgetenv(L"ADD");
    va_list args;
    bad_sink(data, args);
}
"#;
        let c_rules = scan_rules("c", c_vfwprintf_bad, false);
        assert!(
            c_rules.contains(&RULE_FORMAT_STRING),
            "vfwprintf(stdout, tainted, args) must fire CWE-134; got {c_rules:?}"
        );

        let c_vsnprintf_bad = r#"
void bad_buf(char *data, va_list args) {
    char buf[64];
    vsnprintf(buf, 64, data, args);
}
void bad_buf_entry() {
    char *data = getenv("FMT");
    va_list args;
    bad_buf(data, args);
}
"#;
        assert!(
            scan_rules("c", c_vsnprintf_bad, false).contains(&RULE_FORMAT_STRING),
            "vsnprintf(buf, 64, tainted, args) must fire CWE-134"
        );

        let c_vfwprintf_safe = r#"
void safe_sink(wchar_t *data, va_list args) {
    vfwprintf(stdout, L"%s", args);
    fprintf(stdout, "%s\n", data);
}
void safe_entry() {
    wchar_t *data = _wgetenv(L"ADD");
    va_list args;
    safe_sink(data, args);
}
"#;
        assert!(
            !scan_rules("c", c_vfwprintf_safe, false).contains(&RULE_FORMAT_STRING),
            "vfwprintf/fprintf with constant format string must not fire CWE-134"
        );
    }

    #[test]
    fn compound_sql_field_store_php_filter_var_and_os_spawn_boundaries() {
        let cs_compound_sql = r#"
class DbUpdater {
    public void Run(HttpRequest req) {
        string data = req.QueryString["name"];
        SqlCommand badSqlCommand = new SqlCommand(null, null);
        badSqlCommand.CommandText += "update users set hitcount=hitcount+1 where name='" + data + "';";
    }
}
"#;
        assert!(
            scan_rules("csharp", cs_compound_sql, false).contains(&1),
            "compound `+=` SQL template store on external SqlCommand.CommandText must fire SQLi"
        );

        let php_email_html_body = r#"<html><body><?php
$e = filter_var($_GET['e'], FILTER_SANITIZE_EMAIL);
echo $e;
?></body></html>"#;
        assert!(
            !scan_rules("php", php_email_html_body, true).contains(&RULE_XSS),
            "FILTER_SANITIZE_EMAIL strips < and > so HTML body echo must be safe"
        );

        let php_email_sqli = r#"<?php
$e = filter_var($_GET['e'], FILTER_SANITIZE_EMAIL);
$q = "SELECT * FROM users WHERE email = '" . $e . "'";
mysqli_query($conn, $q);
?>"#;
        assert!(
            scan_rules("php", php_email_sqli, false).contains(&1),
            "FILTER_SANITIZE_EMAIL preserves single quote so SQL single-quoted query must fire SQLi"
        );

        let php_int_safe = r#"<?php
$id = filter_var($_GET['id'], FILTER_SANITIZE_NUMBER_INT);
$q = "SELECT * FROM users WHERE id = " . $id;
mysqli_query($conn, $q);
?>"#;
        assert!(
            !scan_rules("php", php_int_safe, false).contains(&1),
            "FILTER_SANITIZE_NUMBER_INT must clear SQLi"
        );

        let c_spawnlp = r#"
void run_cmd() {
    char *data = getenv("CMD");
    _spawnlp(_P_WAIT, COMMAND_INT_PATH, COMMAND_INT_PATH, data, NULL);
}
"#;
        assert!(
            scan_rules("c", c_spawnlp, false).contains(&2),
            "_spawnlp with tainted arg must fire CWE-78"
        );

        let java_forname = r#"
class Loader {
    public void load(HttpServletRequest req) {
        String cls = req.getParameter("cls");
        Class.forName(cls);
    }
}
"#;
        assert!(
            scan_rules("java", java_forname, false).contains(&10),
            "Class.forName(tainted) must fire CWE-94/470"
        );
    }
}
