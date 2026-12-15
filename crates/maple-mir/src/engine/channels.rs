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

use std::collections::HashMap;

use maple_abi::{
    ALL_INJECTION_HAZ, BIT_HTTP_PARAM, HAZ_HEADER, HAZ_REDIRECT, HAZ_XSS, MapleCharSet128,
    TS_COOKIE_NO_SECURE,
};
use maple_lower::charset::{
    charset_for_php_filter_var, hazards_cleared_by_charset, lookup_stdlib_encoder,
};
use maple_lower::{boundary, catalog};
use maple_vm::oracle::SinkGrammar;

use crate::ir::{AllocKind, Callee, MirFn, MirModule, MirType, Operand, Place};
use crate::state::val::ChannelKind;
use crate::state::{MirState, MirVal, NumInterval, PtrVal, StrDomain, StrPiece};
use crate::summary::{fn_explicit_params, is_session_boundary_name};

use super::exec::ExecState;
use super::helpers::{
    classify_extra_http_channel, collect_region_leaf_vals, effective_hole_charset,
    extract_location_header_value, extract_template_affixes, extract_template_holes,
    format_str_domain, i64_type, is_dual_http_context_receiver, is_json_response_method,
    is_paired_response_receiver, is_stdout_stderr_receiver, mir_type_hint_str,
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
    } else if let Some(ch) = classify_extra_http_channel(lang, ty_hint) {
        val.channel = ch;
    }
}

/// Seeds Python context-local HTTP `request` proxy globals (e.g. `from flask import request`,
/// `from bottle import request`, or `@route`/`@get`/`@post` handlers referencing global `request`).
pub(super) fn seed_module_request_globals(module: &MirModule, func: &MirFn, mir: &mut MirState) {
    if module.language != "python" {
        return;
    }
    let mut names: Vec<String> = Vec::new();
    for imp in &module.imports {
        let root = imp
            .module
            .split('.')
            .next()
            .unwrap_or(&imp.module)
            .to_ascii_lowercase();
        if matches!(
            root.as_str(),
            "flask" | "bottle" | "quart" | "sanic" | "aiohttp" | "pyramid" | "tornado"
        ) {
            for (orig, alias) in &imp.names {
                if orig == "request" {
                    let b = alias.as_deref().unwrap_or(orig).to_string();
                    if !names.contains(&b) {
                        names.push(b);
                    }
                }
            }
        }
    }
    if !names.iter().any(|n| n == "request")
        && !func.annotations.is_empty()
        && catalog::is_entrypoint_fn("python", &func.name, &func.annotations, &[])
        && module.globals.iter().any(|g| g.name == "request")
    {
        names.push("request".into());
    }
    for name in names {
        let mut v = MirVal::tainted_str(
            BIT_HTTP_PARAM,
            ALL_INJECTION_HAZ,
            Some(name.clone()),
            Some(func.span),
        )
        .with_channel(ChannelKind::InputHttp);
        v.num.external = true;
        mir.globals.insert(name, v);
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

fn reg_of<'s>(val: &MirVal, state: &'s ExecState) -> Option<&'s crate::state::MemoryRegion> {
    state.mir.regions.get(val.ptr.as_ref()?.region.index())
}

fn is_cookie_object(val: &MirVal, state: &ExecState) -> bool {
    (val.typestate & TS_COOKIE_NO_SECURE) != 0
        || reg_of(val, state)
            .and_then(|r| r.class_name.as_deref())
            .is_some_and(|c| {
                c.eq_ignore_ascii_case("cookie") || c.eq_ignore_ascii_case("httpcookie")
            })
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
            let Some(id) = state.mir.alloc_region(
                AllocKind::Object,
                1,
                None,
                None,
                Some("Cookie".into()),
                span,
            ) else {
                return;
            };
            val.ptr = Some(PtrVal::new(id));
            id
        }
    };
    for (i, av) in arg_vals.iter().enumerate() {
        let iv = NumInterval::exact(i as i128, i64_type());
        state.mir.regions[rid.index()].write_elem(&iv, av.clone());
    }
}

/// Returns a view of `val` with leading untainted `StrPiece::Hole` placeholders removed
/// (e.g. from compound `cmd.CommandText += "UPDATE ..."` on an uninitialized external field).
pub(super) fn strip_leading_clean_holes(val: &MirVal, state: &ExecState) -> MirVal {
    let mut rdom = state.mir.resolve_str_domain(val);
    let n = rdom
        .pieces
        .iter()
        .take_while(|p| matches!(p, StrPiece::Hole { source_bits: 0, .. }))
        .count();
    if n > 0 && n < rdom.pieces.len() {
        rdom.pieces.drain(..n);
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
    if let Some(reg) = reg_of(val, state).filter(|r| !r.fields.is_empty()) {
        let mut fkeys: Vec<&String> = reg.fields.keys().collect();
        fkeys.sort_unstable();
        for fk in fkeys {
            if let Some(fv) = reg
                .fields
                .get(fk)
                .filter(|v| is_tainted_output_arg(v, state))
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

/// Expands array/varargs containers passed to `format`/`printf` preserving 0-based indices.
fn expand_format_varargs(raw_args: &[MirVal], state: &ExecState) -> Vec<MirVal> {
    if raw_args.len() == 1
        && raw_args[0].str_dom.exact_lit.is_none()
        && let Some(reg) = reg_of(&raw_args[0], state).filter(|r| !r.elems.is_empty())
        && let Some(max_k) = reg
            .elems
            .keys()
            .copied()
            .filter(|&k| (0..32).contains(&k))
            .max()
    {
        let fb = reg
            .any_elem
            .as_deref()
            .cloned()
            .unwrap_or_else(|| MirVal::unknown(MirType::Unknown));
        return (0..=(max_k as usize))
            .map(|i| {
                reg.elems
                    .get(&(i as i64))
                    .cloned()
                    .unwrap_or_else(|| fb.clone())
            })
            .collect();
    }
    let mut expanded = Vec::with_capacity(raw_args.len());
    for av in raw_args {
        if av.str_dom.exact_lit.is_none() && reg_of(av, state).is_some_and(|r| !r.elems.is_empty())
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
            while j < bytes.len() && b"-+ #0123456789.*hlz,(<".contains(&bytes[j]) {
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
                if b"diuoxXfFeEgG".contains(&spec) {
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

fn is_non_html_content_type(ct: &str) -> bool {
    let low = ct.trim().to_ascii_lowercase();
    let is_mime = [
        "text/",
        "application/",
        "image/",
        "audio/",
        "video/",
        "font/",
    ]
    .iter()
    .any(|p| low.starts_with(p));
    is_mime && !low.contains("html") && !low.contains("xml") && !low.contains("svg")
}

fn collect_template_context(
    call: &CallCtx<'_>,
    skip_idx: Option<usize>,
    state: &ExecState,
) -> (HashMap<String, MirVal>, Option<MirVal>) {
    let (mut map, mut any_t) = (HashMap::new(), None);
    let mut note = |v: &MirVal| {
        if any_t.is_none() && state.mir.resolve_str_domain(v).source_bits != 0 {
            any_t = Some(v.clone());
        }
    };
    for (i, av) in call.arg_vals.iter().enumerate() {
        if skip_idx == Some(i) {
            continue;
        }
        if let Some(Some(kw)) = call.arg_names.get(i) {
            note(av);
            map.insert(kw.clone(), av.clone());
        } else if let Some(reg) = av
            .ptr
            .as_ref()
            .and_then(|p| state.mir.regions.get(p.region.index()))
            .filter(|r| !r.fields.is_empty())
        {
            for (fk, fv) in reg.fields.iter().filter(|(k, _)| !k.starts_with("__")) {
                note(fv);
                map.insert(fk.clone(), fv.clone());
            }
        } else {
            note(av);
        }
    }
    (map, any_t)
}

fn render_template_str_domain(
    tpl_val: &MirVal,
    ctx: &HashMap<String, MirVal>,
    any_t: Option<&MirVal>,
    mir: &MirState,
) -> StrDomain {
    let tpl_dom = mir.resolve_str_domain(tpl_val);
    let Some(tpl) = tpl_dom.exact_lit.as_deref() else {
        return tpl_dom;
    };
    let mut holes = extract_template_holes(tpl, catalog::TemplateSyntax::BraceDouble);
    let mut pos = 0usize;
    while let Some(off) = tpl[pos..].find("<%-") {
        let s = pos + off;
        let Some(rel) = tpl[s + 3..].find("%>") else {
            break;
        };
        let var = tpl[s + 3..s + 3 + rel]
            .trim()
            .split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
            .find(|t| !t.is_empty())
            .unwrap_or("")
            .to_string();
        holes.push((s, s + 3 + rel + 2, var, true));
        pos = s + 3 + rel + 2;
    }
    holes.sort_by_key(|h| h.0);
    if holes.is_empty() {
        return tpl_dom;
    }
    let (mut parts, mut cur) = (Vec::with_capacity(holes.len() * 2 + 1), 0usize);
    for (start, end, var, raw) in holes {
        if start < cur || end > tpl.len() {
            continue;
        }
        if start > cur {
            parts.push(StrDomain::constant(&tpl[cur..start]));
        }
        let val = ctx.get(&var).or_else(|| {
            (ctx.is_empty() || var.is_empty())
                .then_some(any_t)
                .flatten()
        });
        if let Some(v) = val {
            let mut hdom = mir.resolve_str_domain(v);
            if !raw {
                hdom.intersect_charset(MapleCharSet128::after_html_escape());
            }
            parts.push(hdom);
        }
        cur = end;
    }
    if cur < tpl.len() {
        parts.push(StrDomain::constant(&tpl[cur..]));
    }
    StrDomain::concat(&parts)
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
        let lang = self.module.language;
        let leaf_low = info.method_leaf.to_ascii_lowercase();
        let full_low = info.full_callee.to_ascii_lowercase();

        // Check `string.Format` / `String.format` CWE-134 BEFORE `builtins_val.rs` intercepts it.
        if matches!(lang, "csharp" | "java" | "kotlin")
            && leaf_low == "format"
            && (full_low.starts_with("string.")
                || full_low.ends_with(".string.format")
                || info.recv_expr_lower.as_deref() == Some("string"))
        {
            self.check_format_string_sink(info, &leaf_low, call, state);
        }

        if self.try_exec_template_or_response_ctor(info, &leaf_low, call, state) {
            return true;
        }

        let Callee::Method { receiver, .. } = call.callee else {
            return false;
        };
        let (rv, _) = self.eval_operand(receiver, state, call.span);
        let is_dual_ctx = rv.channel == ChannelKind::InputHttp
            && is_dual_http_context_receiver(self.func, receiver, info.recv_type_lower.as_deref());
        let is_paired_res = rv.channel == ChannelKind::None
            && is_paired_response_receiver(self.func, lang, receiver, &state.mir);
        if is_paired_res
            && let Operand::Copy(Place::Local(rid)) = receiver
            && rid.index() < state.mir.locals.len()
        {
            state.mir.locals[rid.index()].channel = ChannelKind::OutputHttp;
        }
        let is_output_recv = rv.channel == ChannelKind::OutputHttp || is_paired_res;
        if (!is_output_recv && !is_dual_ctx)
            || is_stdout_stderr_receiver(info.recv_expr_lower.as_deref())
        {
            return false;
        }

        let has_tainted = call
            .arg_vals
            .iter()
            .any(|v| has_tainted_output_arg(v, state));
        if is_dual_ctx && !has_tainted {
            return false;
        }

        // Respect explicit non-HTML MIME type (`text/plain`, `application/json`) and JSON response writers.
        let has_non_html_ct = call.arg_vals.iter().any(|v| {
            state
                .mir
                .resolve_str_domain(v)
                .exact_lit
                .is_some_and(|ct| is_non_html_content_type(&ct))
        });
        if is_json_response_method(&leaf_low) || has_non_html_ct {
            if is_output_recv {
                self.propagate_output_channel_dest(call, state);
            }
            return true;
        }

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
            if let Some(target) = call
                .arg_vals
                .iter()
                .find(|v| is_tainted_output_arg(v, state))
            {
                self.verify_and_emit_injection_sink(
                    target,
                    mk(RULE_REDIRECT, HAZ_REDIRECT, SinkGrammar::UrlRedirect),
                    state,
                );
            }
            if is_output_recv {
                self.propagate_output_channel_dest(call, state);
            }
            return true;
        }

        let is_explicit_fmt = matches!(leaf_low.as_str(), "format" | "printf");
        if is_explicit_fmt {
            self.check_format_string_sink(info, &leaf_low, call, state);
        }

        if has_tainted {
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

        if is_output_recv {
            self.propagate_output_channel_dest(call, state);
        }
        true
    }

    fn write_dest_val(&self, call: &CallCtx<'_>, val: MirVal, state: &mut ExecState) {
        if let Some(d) = call.dest {
            let _ = state
                .mir
                .write_place(&Place::Local(d), val, call.span, self.module);
        }
    }

    fn verify_xss_once(
        &mut self,
        val: &MirVal,
        recv_expr_lower: Option<&str>,
        span: (u32, u32),
        state: &ExecState,
    ) -> bool {
        if !is_tainted_output_arg(val, state) {
            return false;
        }
        let before = self.findings.len();
        self.verify_and_emit_injection_sink(
            val,
            SinkCheckSpec {
                rule_id: RULE_XSS,
                hazard_mask: HAZ_XSS,
                grammar: Some(SinkGrammar::Html),
                recv_expr_lower,
                span,
                custom_trace: None,
            },
            state,
        );
        self.findings.len() > before
    }

    /// Handles HTTP response constructors (`HttpResponse`, `HTMLResponse`, `make_response`,
    /// `Response`, `render_template_string`, `jsonify`/`JsonResponse`) and pure auto-escape vs
    /// explicit `|safe`/`{{{ }}}`/`<%- %>` `Template(...).render(Context(...))` semantics.
    fn try_exec_template_or_response_ctor(
        &mut self,
        info: &ResolvedCalleeInfo,
        leaf_low: &str,
        call: &CallCtx<'_>,
        state: &mut ExecState,
    ) -> bool {
        let cap_or_direct = call.is_new
            || matches!(call.callee, Callee::Direct(_))
            || info
                .method_leaf
                .as_bytes()
                .first()
                .is_some_and(u8::is_ascii_uppercase);

        // 1. `Template(src)` / `from_string(src)` object capture.
        if ((leaf_low == "template" && cap_or_direct) || leaf_low == "from_string")
            && call.arg_vals.len() == 1
            && let Some(rid) = state.mir.alloc_region(
                AllocKind::Object,
                1,
                None,
                None,
                Some("Template".into()),
                call.span,
            )
        {
            state.mir.regions[rid.index()].write_field("__tpl__".into(), call.arg_vals[0].clone());
            let mut out = MirVal::from_ptr(PtrVal::new(rid), MirType::Aggregate);
            (out.may_be_null, out.definitely_null) = (false, false);
            self.write_dest_val(call, out, state);
            return true;
        }

        // 2. `Context(dict)` / `RequestContext(req, dict)` wrapper passthrough.
        if matches!(leaf_low, "context" | "requestcontext")
            && cap_or_direct
            && !call.arg_vals.is_empty()
        {
            let ctx_val = call
                .arg_vals
                .iter()
                .find(|v| reg_of(v, state).is_some_and(|r| !r.fields.is_empty()))
                .cloned()
                .unwrap_or_else(|| call.arg_vals[0].clone());
            self.write_dest_val(call, ctx_val, state);
            return true;
        }

        // 3. `tpl.render(ctx_or_kwargs)` on a captured `Template` object.
        if leaf_low == "render"
            && let Callee::Method { receiver, .. } = call.callee
            && let (rv, _) = self.eval_operand(receiver, state, call.span)
            && let Some(tpl_val) = reg_of(&rv, state)
                .and_then(|r| r.read_field("__tpl__"))
                .cloned()
        {
            let (ctx, any_t) = collect_template_context(call, None, state);
            let mut out = MirVal::unknown(MirType::Str);
            out.str_dom = render_template_str_domain(&tpl_val, &ctx, any_t.as_ref(), &state.mir);
            out.num.external = out.str_dom.source_bits != 0;
            self.write_dest_val(call, out, state);
            return true;
        }

        // 4. `jsonify(...)` / `JsonResponse(...)` -> non-HTML JSON response (0 FPs).
        if matches!(leaf_low, "jsonify" | "jsonresponse") {
            self.write_dest_val(call, MirVal::unknown(MirType::Aggregate), state);
            return true;
        }

        // 5. `render_template_string(tpl, **kwargs)` -> splice + verify XSS + tag `OutputHttp`.
        if leaf_low == "render_template_string"
            && let Some(tpl_v) = call.arg_vals.first()
        {
            let (ctx, any_t) = collect_template_context(call, Some(0), state);
            let mut out = MirVal::unknown(MirType::Str).with_channel(ChannelKind::OutputHttp);
            out.str_dom = render_template_str_domain(tpl_v, &ctx, any_t.as_ref(), &state.mir);
            if self.verify_xss_once(&out, info.recv_expr_lower.as_deref(), call.span, state) {
                out.str_dom = StrDomain::unknown_clean();
            }
            self.write_dest_val(call, out, state);
            return true;
        }

        // 6. `HttpResponse(page)` / `HTMLResponse(page)` / `make_response(page)` / `Response(page)`.
        let is_resp = matches!(leaf_low, "httpresponse" | "htmlresponse" | "make_response")
            || (leaf_low == "response" && cap_or_direct && !call.arg_vals.is_empty());
        if !is_resp {
            return false;
        }
        let ct_non_html = |v: &MirVal| {
            state
                .mir
                .resolve_str_domain(v)
                .exact_lit
                .is_some_and(|ct| is_non_html_content_type(&ct))
        };
        let non_html = call.arg_vals.get(1).is_some_and(ct_non_html)
            || call.arg_names.iter().enumerate().any(|(i, kw)| {
                kw.as_deref().is_some_and(|k| {
                    matches!(
                        k.to_ascii_lowercase().as_str(),
                        "content_type" | "mimetype" | "media_type"
                    )
                }) && call.arg_vals.get(i).is_some_and(ct_non_html)
            });
        let mut out = MirVal::unknown(MirType::Aggregate).with_channel(ChannelKind::OutputHttp);
        if !non_html
            && let Some(body) = call
                .arg_names
                .iter()
                .position(|k| matches!(k.as_deref(), Some("content" | "body")))
                .and_then(|i| call.arg_vals.get(i))
                .or_else(|| call.arg_vals.first())
        {
            out.str_dom = state.mir.resolve_str_domain(body);
            if self.verify_xss_once(&out, info.recv_expr_lower.as_deref(), call.span, state) {
                out.str_dom = StrDomain::unknown_clean();
            }
        }
        self.write_dest_val(call, out, state);
        true
    }

    /// Verifies HTTP route-handler `return` values as an `OutputHttp` boundary (`RULE_XSS`).
    pub(super) fn check_route_return_output(
        &mut self,
        ret_val: &MirVal,
        span: (u32, u32),
        state: &ExecState,
    ) {
        if self.inline_depth > 0
            || self.func.is_constructor
            || matches!(self.func.name.as_str(), "<module>" | "main")
        {
            return;
        }
        let lang = self.module.language;
        let is_output = ret_val.channel == ChannelKind::OutputHttp;
        let has_dec = !self.func.annotations.is_empty()
            && catalog::is_entrypoint_fn(lang, &self.func.name, &self.func.annotations, &[]);
        let is_py_entry = lang == "python" && {
            let pm: Vec<_> = fn_explicit_params(self.func)
                .iter()
                .filter_map(|pid| self.func.locals.get(pid.index()))
                .map(|l| {
                    (
                        l.name.clone(),
                        l.type_name.clone().or_else(|| mir_type_hint_str(&l.ty)),
                        vec![],
                    )
                })
                .collect();
            catalog::is_entrypoint_fn(lang, &self.func.name, &self.func.annotations, &pm)
        };
        let body_lang = matches!(
            lang,
            "python" | "ruby" | "javascript" | "typescript" | "rust"
        );
        if (!is_output && !(body_lang && (has_dec || is_py_entry)))
            || self
                .findings
                .iter()
                .any(|f| f.rule_id == RULE_XSS && f.span.0 >= span.0 && f.span.1 <= span.1)
        {
            return;
        }
        let reg_opt = reg_of(ret_val, state);
        if !is_output
            && ret_val.str_dom.source_bits == 0
            && reg_opt.is_some_and(|r| !r.fields.is_empty())
        {
            return;
        }
        let mut leaves = Vec::new();
        if is_output {
            collect_output_leaf_vals(ret_val, state, &mut leaves);
        } else if has_dec
            && ret_val.str_dom.source_bits == 0
            && let Some(first) = reg_opt
                .filter(|r| r.fields.is_empty())
                .and_then(|r| r.elems.get(&0))
        {
            leaves.push(first.clone());
        } else {
            leaves.push(ret_val.clone());
        }
        for lv in &leaves {
            if !is_output && !has_dec {
                let rdom = state.mir.resolve_str_domain(lv);
                let (pfx, sfx, has_ctx) = extract_template_affixes(&rdom, None);
                if !has_ctx || (!pfx.contains('<') && !sfx.contains('>')) {
                    continue;
                }
            }
            if self.verify_xss_once(lv, None, span, state) {
                return;
            }
        }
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
        } else if lang == "csharp" {
            let has_prov = |s: &str| {
                let l = s.to_ascii_lowercase();
                l.contains("culture") || l.contains("provider")
            };
            match leaf_low {
                "format" if !call.arg_vals.is_empty() => {
                    let p0 = call.args.first().and_then(|o| self.operand_expr_path(o));
                    let c0 = call.arg_vals[0]
                        .ptr
                        .as_ref()
                        .and_then(|p| state.mir.regions.get(p.region.index()))
                        .and_then(|r| r.class_name.as_deref());
                    let t0 = match call.args.first() {
                        Some(Operand::Copy(Place::Local(id))) => self
                            .func
                            .locals
                            .get(id.index())
                            .and_then(|l| l.type_name.as_deref()),
                        _ => None,
                    };
                    let arg0_prov = call.arg_vals.len() >= 2
                        && (p0.as_deref().is_some_and(has_prov)
                            || c0.is_some_and(has_prov)
                            || t0.is_some_and(has_prov));
                    Some(usize::from(arg0_prov))
                }
                "write" | "writeline" if call.arg_vals.len() >= 2 => {
                    let is_out = info.recv_expr_lower.as_deref().is_some_and(|r| {
                        matches!(r, "console" | "debug" | "trace")
                            || r.ends_with(".console")
                            || r.contains("writer")
                            || r.contains("out")
                    }) || info.full_callee.to_ascii_lowercase().contains("console.")
                        || info
                            .recv_type_lower
                            .as_deref()
                            .is_some_and(|t| t.contains("writer"));
                    is_out.then_some(0)
                }
                _ => None,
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
        let hole_cs = effective_hole_charset(&rdom);
        let spec_byte = if lang == "csharp" { b'{' } else { b'%' };
        if rdom.source_bits == 0 || rdom.exact_lit.is_some() || !hole_cs.contains_byte(spec_byte) {
            return;
        }
        let grammar = if lang == "csharp" && !hole_cs.contains_byte(b'%') {
            None
        } else {
            Some(SinkGrammar::FormatString)
        };
        self.verify_and_emit_injection_sink(
            fmt_v,
            SinkCheckSpec {
                rule_id: RULE_FORMAT_STRING,
                hazard_mask: ALL_INJECTION_HAZ,
                grammar,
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
                for p in &mut out.str_dom.pieces {
                    if let StrPiece::Hole { hazards, .. } = p {
                        *hazards &= !clear;
                    }
                }
            }
        }
        self.write_dest_val(call, out, state);
        true
    }

    fn propagate_output_channel_dest(&self, call: &CallCtx<'_>, state: &mut ExecState) {
        let derived = MirVal::unknown(MirType::Aggregate).with_channel(ChannelKind::OutputHttp);
        self.write_dest_val(call, derived, state);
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
            if leaves.iter().any(|lv| {
                self.verify_xss_once(lv, info.recv_expr_lower.as_deref(), call.span, state)
            }) {
                return;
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
    use crate::ir::MirTerm;
    use crate::summary::{SymFnKey, build_workspace_summaries};

    #[test]
    fn http_header_name_location_and_monotonic_input_channel() {
        for ok in [
            "Content-Type",
            "Set-Cookie",
            "X-Custom-Header",
            "Cache-Control",
            "Location",
        ] {
            assert!(is_constant_http_header_name(ok));
        }
        for bad in ["Hello %s", "<p>body</p>", "a"] {
            assert!(!is_constant_http_header_name(bad));
        }
        assert!(is_location_header_arg(Some("Location"), None));
        assert!(is_location_header_arg(Some("'location'"), None));
        assert!(is_location_header_arg(None, Some("header::LOCATION")));
        assert!(is_location_header_arg(None, Some("HttpHeaders.LOCATION")));
        assert!(!is_location_header_arg(Some("Content-Type"), None));
        let mut req = MirVal::unknown(MirType::Aggregate);
        seed_param_channel("go", "r", Some("*http.Request"), &[], &mut req);
        assert_eq!(req.channel, ChannelKind::InputHttp);
        let url = propagate_input_channel_access(&req, (1, 10)).expect("InputHttp");
        assert!(url.channel == ChannelKind::InputHttp && url.str_dom.source_bits != 0);
        let mut resp = MirVal::unknown(MirType::Aggregate);
        seed_param_channel("java", "resp", Some("HttpServletResponse"), &[], &mut resp);
        assert_eq!(resp.channel, ChannelKind::OutputHttp);
        assert!(propagate_input_channel_access(&resp, (1, 10)).is_none());
    }

    fn scan_rules(lang: &'static str, src: &str, with_host_ctx: bool) -> Vec<u32> {
        let mut p = ironoak::Parser::new(ironoak::Language::by_name(lang).expect("lang"));
        let m = super::super::lower_file_to_mir(0, lang, "sample", &p.parse(src).unwrap(), src);
        let h = with_host_ctx
            .then(|| maple_lower::host_context::HtmlHostContextMap::parse_php(src))
            .flatten();
        let r = super::super::analyze_workspace_mir(&[m], &[h], 1);
        r.findings.into_iter().map(|f| f.rule_id).collect()
    }

    fn run_py_fn_with_channel_hooks(src: &str, fn_name: &str) -> Vec<u32> {
        let mut p = ironoak::Parser::new(ironoak::Language::by_name("python").unwrap());
        let mods = [super::super::lower_file_to_mir(
            0,
            "python",
            "app.py",
            &p.parse(src).unwrap(),
            src,
        )];
        let sums = build_workspace_summaries(&mods);
        let func = mods[0]
            .functions
            .iter()
            .find(|f| f.name == fn_name)
            .unwrap();
        let mut mir = MirState::from_fn(func, &mods[0]);
        seed_module_request_globals(&mods[0], func, &mut mir);
        for loc in func.locals.iter().filter(|l| l.is_param) {
            let mut v = MirVal::tainted_str(
                BIT_HTTP_PARAM,
                ALL_INJECTION_HAZ,
                Some(loc.name.clone()),
                Some(loc.span),
            );
            seed_param_channel("python", &loc.name, loc.type_name.as_deref(), &[], &mut v);
            mir.locals[loc.id.index()] = v;
        }
        let mut state = ExecState::from_mir(mir);
        let key = SymFnKey {
            file_id: 0,
            fn_id: func.id,
        };
        let ctx = super::super::InlineContext {
            depth: 0,
            budget: 512,
            calls_left: 16,
            call_stack: vec![key],
            faulted_regions: Default::default(),
        };
        let mut az = FnAnalyzer::new_inlined(&mods[0], &mods, func, &sums, None, ctx);
        for bb in &func.blocks {
            for inst in &bb.insts {
                az.exec_inst(inst, &mut state);
            }
            if let MirTerm::Return(Some(op), sp) = &bb.term {
                let (rv, _) = az.eval_operand(op, &state, *sp);
                az.check_route_return_output(&rv, *sp, &state);
            }
        }
        az.findings.into_iter().map(|f| f.rule_id).collect()
    }

    #[test]
    fn output_channel_varargs_cookies_and_format_string_semantics() {
        let has = |l, s, r| scan_rules(l, s, false).contains(&r);
        let j1 = "class A{public void doGet(HttpServletRequest request,HttpServletResponse response){String bar=request.getParameter(\"q\");Object[] obj={\"a\",bar};response.getWriter().format(\"Formatted like: %1$s and %2$s.\",obj);}}";
        let r1 = scan_rules("java", j1, false);
        assert!(r1.contains(&RULE_XSS) && !r1.contains(&RULE_FORMAT_STRING));
        let j2 = "class B{public void doGet(HttpServletRequest request,HttpServletResponse response){String bar=request.getParameter(\"q\");Object[] obj={\"a\",bar};response.getWriter().format(java.util.Locale.US,\"Formatted like: %1$s and %2$s.\",obj);}}";
        let j3 = "class C{public void doGet(HttpServletRequest request,HttpServletResponse response){String bar=request.getParameter(\"q\");Object[] obj={\"safe\",bar};response.getWriter().format(\"Formatted like: %1$s.\",obj);}}";
        let j4 = "class D{public void doGet(HttpServletRequest request,HttpServletResponse response){String bar=request.getParameter(\"q\");Object[] obj={\"a\",bar};response.getWriter().println(obj);}}";
        assert!(
            has("java", j2, RULE_XSS) && !has("java", j3, RULE_XSS) && has("java", j4, RULE_XSS)
        );
        let ck1 = "class A{public void doGet(HttpServletRequest request,HttpServletResponse response){String bar=request.getParameter(\"lang\");Cookie cookie=new Cookie(\"lang\",bar);response.addCookie(cookie);}}";
        let ck2 = "class B{public void doGet(HttpServletRequest request,HttpServletResponse response){String bar=request.getParameter(\"lang\");Cookie cookie=new Cookie(\"lang\",bar);cookie.setSecure(true);response.addCookie(cookie);}}";
        let ck3 = "class C{public void doGet(HttpServletRequest request,HttpServletResponse response){String bar=request.getParameter(\"lang\").replace(\"\\r\",\"\").replace(\"\\n\",\"\");Cookie cookie=new Cookie(\"lang\",bar);cookie.setSecure(true);response.addCookie(cookie);}}";
        let cs1 = "class A{public void Handle(HttpRequest req,HttpResponse resp){string data=req.QueryString[\"lang\"];HttpCookie cookie=new HttpCookie(\"lang\",data);resp.AppendCookie(cookie);}}";
        let cs2 = "class B{public void Handle(HttpRequest req,HttpResponse resp){string data=req.QueryString[\"lang\"];HttpCookie cookie=new HttpCookie(\"lang\",data);resp.Cookies.Add(cookie);}}";
        let (cr1, cr2, cr3) = (
            scan_rules("java", ck1, false),
            scan_rules("java", ck2, false),
            scan_rules("java", ck3, false),
        );
        assert!(cr1.contains(&RULE_HEADER) && cr1.contains(&20));
        assert!(cr2.contains(&RULE_HEADER) && !cr2.contains(&20));
        assert!(!cr3.contains(&RULE_HEADER) && !cr3.contains(&20));
        assert!(has("csharp", cs1, RULE_HEADER) && has("csharp", cs2, RULE_HEADER));
        let j_bad = "class A{public void run(){String data=System.getenv(\"MSG\");System.out.format(data);}}";
        let j_ok = "class B{public void run(){String data=System.getenv(\"MSG\");System.out.format(\"%s%n\",data);System.out.println(data);}}";
        let c_vfw = "void bad_sink(wchar_t *data,va_list args){vfwprintf(stdout,data,args);} void bad_entry(){wchar_t *data=_wgetenv(L\"ADD\");va_list args;bad_sink(data,args);}";
        let c_vsn = "void bad_buf(char *data,va_list args){char buf[64];vsnprintf(buf,64,data,args);} void bad_entry(){char *data=getenv(\"FMT\");va_list args;bad_buf(data,args);}";
        let c_ok = "void safe_sink(wchar_t *data,va_list args){vfwprintf(stdout,L\"%s\",args);fprintf(stdout,\"%s\\n\",data);} void safe_entry(){wchar_t *data=_wgetenv(L\"ADD\");va_list args;safe_sink(data,args);}";
        let cs_f1 =
            "class A{void F(){string data=Console.ReadLine();Console.Write(string.Format(data));}}";
        let cs_f2 = "class B{void F(){string data=Console.ReadLine();String.Format(CultureInfo.InvariantCulture,data);}}";
        let cs_f3 = "class C{void F(){string data=Console.ReadLine();Console.WriteLine(data,1);}}";
        let cs_ok = "class D{void F(){string data=Console.ReadLine();Console.Write(string.Format(\"{0}\",data));Console.WriteLine(data);}}";
        let rj = scan_rules("java", j_bad, false);
        assert!(rj.contains(&RULE_FORMAT_STRING) && !rj.contains(&RULE_XSS));
        assert!(!has("java", j_ok, RULE_FORMAT_STRING) && !has("c", c_ok, RULE_FORMAT_STRING));
        assert!(has("c", c_vfw, RULE_FORMAT_STRING) && has("c", c_vsn, RULE_FORMAT_STRING));
        assert!(
            has("csharp", cs_f1, RULE_FORMAT_STRING) && has("csharp", cs_f2, RULE_FORMAT_STRING)
        );
        assert!(
            has("csharp", cs_f3, RULE_FORMAT_STRING) && !has("csharp", cs_ok, RULE_FORMAT_STRING)
        );
        let cs_sql = "class A{public void Run(HttpRequest req){string data=req.QueryString[\"name\"];SqlCommand cmd=new SqlCommand(null,null);cmd.CommandText+=\"update users set hitcount=hitcount+1 where name='\"+data+\"';\";}}";
        let p1 = "<html><body><?php $e=filter_var($_GET['e'],FILTER_SANITIZE_EMAIL);echo $e;?></body></html>";
        let p2 = "<?php $e=filter_var($_GET['e'],FILTER_SANITIZE_EMAIL);$q=\"SELECT * FROM users WHERE email = '\".$e.\"'\";mysqli_query($conn,$q);?>";
        let p3 = "<?php $id=filter_var($_GET['id'],FILTER_SANITIZE_NUMBER_INT);$q=\"SELECT * FROM users WHERE id = \".$id;mysqli_query($conn,$q);?>";
        let c_sp = "void run_cmd(){char *data=getenv(\"CMD\");_spawnlp(_P_WAIT,COMMAND_INT_PATH,COMMAND_INT_PATH,data,NULL);}";
        let j_fn = "class L{public void load(HttpServletRequest req){String cls=req.getParameter(\"cls\");Class.forName(cls);}}";
        assert!(has("csharp", cs_sql, 1) && !scan_rules("php", p1, true).contains(&RULE_XSS));
        assert!(has("php", p2, 1) && !has("php", p3, 1));
        assert!(has("c", c_sp, 2) && has("java", j_fn, 10));
    }

    #[test]
    fn flask_global_request_django_templates_route_return_and_cpp_httplib() {
        let has = |l, s, r| scan_rules(l, s, false).contains(&r);
        let flask_path = "from flask import request\nimport codecs, urllib.parse\n@app.route('/f')\ndef get_file():\n    p = request.cookies.get('k', 'def')\n    bar = urllib.parse.unquote_plus(p)\n    f = codecs.open(f'/srv/data/{bar}', 'r', 'utf-8')\n    return f.read()\n";
        assert!(run_py_fn_with_channel_hooks(flask_path, "get_file").contains(&4));
        let flask_ret = "from flask import request, jsonify\nimport html\n@app.route('/bad')\ndef bad():\n    return f'<h1>{request.args.get(\"q\")}</h1>'\n@app.route('/safe')\ndef safe():\n    return f'<h1>{html.escape(request.args.get(\"q\"))}</h1>'\n@app.route('/json')\ndef api():\n    return jsonify({'q': request.args.get('q')})\ndef helper(request):\n    return request.args.get('q')\n";
        assert!(run_py_fn_with_channel_hooks(flask_ret, "bad").contains(&RULE_XSS));
        assert!(!run_py_fn_with_channel_hooks(flask_ret, "safe").contains(&RULE_XSS));
        assert!(!run_py_fn_with_channel_hooks(flask_ret, "api").contains(&RULE_XSS));
        assert!(!run_py_fn_with_channel_hooks(flask_ret, "helper").contains(&RULE_XSS));
        let dj_join = "def view(request):\n    fwd = request.META.get('HTTP_X_FORWARDED_FOR', '')\n    ip = ' '.join(str(fwd).split())\n    return HttpResponse(ip)\n";
        let dj_bad = "def view(request):\n    data = request.GET.get('v', '')\n    page = Template('<div>{{ value|safe }}</div>').render(Context({'value': str(data)}))\n    return HttpResponse(page)\n";
        let dj_ok = "def view(request):\n    data = request.GET.get('v', '')\n    page = Template('<div>{{ value }}</div>').render(Context({'value': str(data)}))\n    return HttpResponse(page)\n";
        let dj_txt = "def view(request):\n    data = request.GET.get('v', '')\n    return HttpResponse(data, content_type='text/plain')\n";
        assert!(has("python", dj_join, RULE_XSS) && has("python", dj_bad, RULE_XSS));
        assert!(!has("python", dj_ok, RULE_XSS) && !has("python", dj_txt, RULE_XSS));
        let cpp_bad = "void handle(const httplib::Request& req, httplib::Response& res) { std::string q = req.get_param_value(\"q\"); res.set_content(\"<b>\" + q + \"</b>\", \"text/html\"); }";
        let cpp_ok = "void handle(const httplib::Request& req, httplib::Response& res) { std::string q = req.get_param_value(\"q\"); res.set_content(q, \"text/plain\"); }";
        assert!(has("cpp", cpp_bad, RULE_XSS) && !has("cpp", cpp_ok, RULE_XSS));
    }
}
