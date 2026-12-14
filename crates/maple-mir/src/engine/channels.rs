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

use maple_abi::{ALL_INJECTION_HAZ, BIT_HTTP_PARAM, HAZ_HEADER, HAZ_REDIRECT, HAZ_XSS};
use maple_lower::charset::lookup_stdlib_encoder;
use maple_lower::{boundary, catalog};
use maple_vm::oracle::SinkGrammar;

use crate::ir::{Callee, MirType, Place};
use crate::state::MirVal;
use crate::state::val::ChannelKind;
use crate::summary::is_session_boundary_name;

use super::exec::ExecState;
use super::helpers::{extract_location_header_value, format_str_domain, is_stdout_stderr_receiver};
use super::{
    CallCtx, FnAnalyzer, RULE_HEADER, RULE_REDIRECT, RULE_XSS, ResolvedCalleeInfo, SinkCheckSpec,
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

fn try_format_output_args(arg_vals: &[MirVal], state: &ExecState) -> Option<MirVal> {
    for (idx, av) in arg_vals.iter().enumerate().take(2) {
        let fmt_dom = state.mir.resolve_str_domain(av);
        if let Some(ref lit) = fmt_dom.exact_lit
            && (lit.contains('%') || lit.contains('{'))
            && idx + 1 < arg_vals.len()
        {
            let mut out = MirVal::unknown(MirType::Str);
            out.str_dom = format_str_domain(&fmt_dom, &arg_vals[idx + 1..], &state.mir);
            return Some(out);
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
        if catalog::is_pure_predicate_or_numeric(&leaf_low)
            || catalog::lookup_typestate(lang, &info.full_callee, &info.method_leaf).is_some()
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

        if call
            .arg_vals
            .iter()
            .any(|v| is_tainted_output_arg(v, state))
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
                } else if let Some(formatted) = try_format_output_args(call.arg_vals, state) {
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
            if !is_tainted_output_arg(av, state) {
                continue;
            }
            let before = self.findings.len();
            self.verify_and_emit_injection_sink(
                av,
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
                break;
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
}
