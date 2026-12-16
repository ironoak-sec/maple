//! Unified Sink, OS/Process-Boundary ABI, Pure Grammar-Driven Boundary
//! Inference, Typestate, Template XSS, HTTP Header, and Differential Oracle Gate.

use std::collections::HashMap;

use maple_abi::{
    ALL_INJECTION_HAZ, BIT_FILE_INPUT, HAZ_HEADER, HAZ_PATH, HAZ_REDIRECT, HAZ_TRUSTBOUND, HAZ_XSS,
    MapleCharSet128, TS_COOKIE_NO_SECURE, TS_DESER_SAFE, TS_DESER_UNSAFE, TS_XML_UNSAFE,
};
use maple_lower::boundary;
use maple_lower::catalog::{self, OsExecSink, TS_XML_HARDENED, TypestateAction, rule_by_id};
use maple_lower::charset::{
    EncoderKind, charset_for_php_html_escape, hazards_cleared_by_charset, lookup_stdlib_encoder,
};
use maple_lower::host_context::HtmlHostContext;
use maple_vm::oracle::SinkGrammar;

use crate::ir::{AllocKind, Callee, MirType, Operand, Place};
use crate::state::{MirVal, StrPiece};
use crate::summary::{
    infer_embedded_grammar, is_session_boundary_name, is_sql_template, rule_id_to_hazard_mask,
    rule_id_to_sink_grammar,
};

use super::exec::ExecState;
use super::helpers::{
    collect_region_leaf_vals, effective_hole_charset, effective_hole_exclusions,
    extract_location_header_value, extract_template_affixes, extract_template_holes,
    is_stdout_stderr_receiver, run_differential_oracle, str_dom_provably_safe,
    tainted_val_from_mask,
};
use super::{
    CallCtx, FnAnalyzer, MirTraceStep, RULE_HEADER, RULE_REDIRECT, RULE_XSS, ResolvedCalleeInfo,
    SinkCheckSpec,
};

impl<'a> FnAnalyzer<'a> {
    fn is_internal_store_base(&self, base: &Place, state: &ExecState) -> bool {
        if let Place::Local(loc) = base
            && Some(*loc) == self.this_local
        {
            return true;
        }
        let (bv, _) = state.mir.read_place(base, self.module);
        if let Some(ptr) = &bv.ptr
            && let Some(reg) = state.mir.regions.get(ptr.region.index())
        {
            if matches!(
                reg.alloc_kind,
                AllocKind::Stack | AllocKind::Malloc | AllocKind::NewArray
            ) {
                return true;
            }
            if reg.alloc_kind == AllocKind::Object {
                let Some(ref cls) = reg.class_name else {
                    return true;
                };
                let low = cls.to_ascii_lowercase();
                if matches!(
                    low.as_str(),
                    "dict" | "list" | "map" | "hashmap" | "arraylist" | "array" | "object" | "set"
                ) || self.module.classes.iter().any(|c| &c.name == cls)
                {
                    return true;
                }
            }
        }
        false
    }

    fn try_check_grammar_store_val(
        &mut self,
        val: &MirVal,
        base_path: Option<&str>,
        state: &ExecState,
        span: (u32, u32),
    ) -> bool {
        if val.ty.is_numeric() || matches!(val.ty, MirType::Bool) {
            return false;
        }
        let norm = super::channels::strip_leading_clean_holes(val, state);
        if norm.str_dom.source_bits == 0 || norm.str_dom.exact_lit.is_some() {
            return false;
        }
        let (prefix, suffix, has_ctx) = extract_template_affixes(&norm.str_dom, None);
        if !has_ctx {
            return false;
        }
        let skeleton = format!("{prefix}__HOLE__{suffix}");
        if let Some((rule_id, grammar)) = infer_embedded_grammar(&prefix, &suffix, &skeleton)
            .or_else(|| {
                maple_vm::oracle::is_odbc_call_escape(&skeleton).then_some((1, SinkGrammar::Sql))
            })
        {
            self.verify_and_emit_injection_sink(
                &norm,
                SinkCheckSpec {
                    rule_id,
                    hazard_mask: rule_id_to_hazard_mask(rule_id),
                    grammar: Some(grammar),
                    recv_expr_lower: base_path,
                    span,
                    custom_trace: None,
                },
                state,
            );
            return true;
        }
        false
    }

    pub(super) fn check_store_sinks(
        &mut self,
        place: &Place,
        val: &MirVal,
        state: &ExecState,
        span: (u32, u32),
    ) {
        let mk = |rule_id, hazard_mask, grammar, recv_expr_lower| SinkCheckSpec {
            rule_id,
            hazard_mask,
            grammar,
            recv_expr_lower,
            span,
            custom_trace: None,
        };
        match place {
            Place::Field { base, field } => {
                if self.is_internal_store_base(base, state) {
                    return;
                }
                let base_path = self.place_expr_path(base).map(|s| s.to_ascii_lowercase());
                if self.try_check_grammar_store_val(val, base_path.as_deref(), state, span) {
                    return;
                }
                // Bare-string DOM/browser execution properties (`innerHTML`, `outerHTML`, `location.href`).
                let flow = field.to_ascii_lowercase();
                if matches!(
                    flow.as_str(),
                    "innerhtml" | "outerhtml" | "dangerouslysetinnerhtml"
                ) {
                    self.verify_and_emit_injection_sink(
                        val,
                        mk(
                            RULE_XSS,
                            HAZ_XSS,
                            Some(SinkGrammar::Html),
                            base_path.as_deref(),
                        ),
                        state,
                    );
                } else if matches!(self.module.language, "javascript" | "typescript")
                    && flow == "href"
                    && base_path.as_deref().is_some_and(|b| b.contains("location"))
                {
                    self.verify_and_emit_injection_sink(
                        val,
                        mk(
                            RULE_REDIRECT,
                            HAZ_REDIRECT,
                            Some(SinkGrammar::UrlRedirect),
                            base_path.as_deref(),
                        ),
                        state,
                    );
                }
            }
            Place::Index { base, index } => {
                let base_path = self.place_expr_path(base).map(|s| s.to_ascii_lowercase());
                let base_ty = self
                    .place_class_hint(base, state)
                    .map(|s| s.to_ascii_lowercase());
                // HTTP server-side session trust boundary (`flask.session[k] = v`, `$_SESSION[k] = v`).
                if base_path.as_deref().is_some_and(is_session_boundary_name)
                    || base_ty.as_deref().is_some_and(is_session_boundary_name)
                {
                    let spec = mk(15, HAZ_TRUSTBOUND, None, base_path.as_deref());
                    if state.mir.resolve_str_domain(val).source_bits != 0 {
                        self.verify_and_emit_injection_sink(val, spec, state);
                    } else {
                        let (idx_v, _) = self.eval_operand(index, state, span);
                        if state.mir.resolve_str_domain(&idx_v).source_bits != 0 {
                            self.verify_and_emit_injection_sink(&idx_v, spec, state);
                        }
                    }
                    return;
                }
                if self.module.language == "csharp"
                    && (base_path
                        .as_deref()
                        .is_some_and(|b| b == "headers" || b.ends_with(".headers"))
                        || base_ty.as_deref().is_some_and(|t| t.contains("headers")))
                {
                    self.verify_and_emit_injection_sink(
                        val,
                        mk(
                            RULE_HEADER,
                            HAZ_HEADER,
                            Some(SinkGrammar::HttpHeader),
                            base_path.as_deref(),
                        ),
                        state,
                    );
                    return;
                }
                if !self.is_internal_store_base(base, state) {
                    self.try_check_grammar_store_val(val, base_path.as_deref(), state, span);
                }
            }
            _ => {}
        }
    }

    pub(super) fn exec_http_header_call(
        &mut self,
        args: &[Operand],
        arg_vals: &[MirVal],
        state: &ExecState,
        span: (u32, u32),
    ) {
        let mk = |rule_id, hazard_mask, grammar| SinkCheckSpec {
            rule_id,
            hazard_mask,
            grammar: Some(grammar),
            recv_expr_lower: None,
            span,
            custom_trace: None,
        };
        if arg_vals.len() >= 2 {
            // Two-arg form: `setHeader("Location", url)` or `setHeader(header::LOCATION, url)`
            let header_lit = state.mir.resolve_str_domain(&arg_vals[0]).exact_lit;
            let header_val = &arg_vals[1];
            self.verify_and_emit_injection_sink(
                header_val,
                mk(RULE_HEADER, HAZ_HEADER, SinkGrammar::HttpHeader),
                state,
            );
            let arg0_path = args.first().and_then(|op| self.operand_expr_path(op));
            if super::channels::is_location_header_arg(header_lit.as_deref(), arg0_path.as_deref())
            {
                self.verify_and_emit_injection_sink(
                    header_val,
                    mk(RULE_REDIRECT, HAZ_REDIRECT, SinkGrammar::UrlRedirect),
                    state,
                );
            }
        } else if let Some(arg0) = arg_vals.first() {
            // Single-arg form: PHP `header("Location: " . $url)` or `header("'Location: " . $url . "'")`
            self.verify_and_emit_injection_sink(
                arg0,
                mk(RULE_HEADER, HAZ_HEADER, SinkGrammar::HttpHeader),
                state,
            );
            let mut resolved_arg0 = arg0.clone();
            resolved_arg0.str_dom = state.mir.resolve_str_domain(arg0);
            let loc_val = extract_location_header_value(&resolved_arg0)
                .or_else(|| extract_quoted_location_value(&resolved_arg0));
            if let Some(url_val) = loc_val {
                self.verify_and_emit_injection_sink(
                    &url_val,
                    mk(RULE_REDIRECT, HAZ_REDIRECT, SinkGrammar::UrlRedirect),
                    state,
                );
            }
        }
    }

    pub(super) fn exec_external_boundary_call(
        &mut self,
        info: &ResolvedCalleeInfo,
        call: &CallCtx<'_>,
        state: &mut ExecState,
    ) {
        let CallCtx {
            dest,
            callee,
            args,
            arg_vals,
            span,
            ..
        } = *call;
        let lang = self.module.language;
        let full_low = info.full_callee.to_ascii_lowercase();
        let leaf_low = info.method_leaf.to_ascii_lowercase();

        // 1. Direct posture rules (weak cipher, weak hash, weak PRNG, TLS bypass).
        //    Also checks constructor calls (`new java.util.Random()`, `new Random()`) and chained calls on `Random`.
        let const_arg_strs: Vec<Option<String>> = arg_vals
            .iter()
            .map(|v| {
                state.mir.resolve_str_domain(v).exact_lit.or_else(|| {
                    if matches!(v.ty, MirType::Bool) {
                        v.num
                            .exact_val()
                            .map(|n| if n != 0 { "true" } else { "false" }.to_string())
                    } else {
                        None
                    }
                })
            })
            .collect();
        let lookup_direct =
            |c: &str| catalog::lookup_direct_call(lang, c, &info.method_leaf, &const_arg_strs);
        let is_jvm_clr_rand = matches!(lang, "java" | "kotlin" | "csharp")
            && info.recv_class_hint.as_deref() == Some("Random");
        let direct_hit = lookup_direct(&info.full_callee).or_else(|| {
            if call.is_new {
                if let Some(r) = info.recv_raw_class.as_deref().and_then(lookup_direct) {
                    return Some(r);
                }
                if is_jvm_clr_rand {
                    return lookup_direct("java.util.Random");
                }
            } else if is_jvm_clr_rand
                && matches!(
                    leaf_low.as_str(),
                    "nextint"
                        | "nextlong"
                        | "nextfloat"
                        | "nextdouble"
                        | "nextbytes"
                        | "nextboolean"
                        | "next"
                )
            {
                return lookup_direct("java.util.Random");
            }
            None
        });
        if let Some(drule) = direct_hit
            && state.mir.is_fault_feasible(&[])
        {
            self.emit_finding(
                drule.rule_id,
                span,
                drule.message.to_string(),
                format!("direct posture violation at `{}`", info.full_callee),
                true,
                vec![MirTraceStep {
                    file_id: self.module.file_id,
                    span,
                    label: format!("call to `{}`", info.full_callee),
                }],
            );
        }

        // 2. Typestate rules (XXE, unsafe deserialization, insecure cookie).
        let mut typestate_wrote_dest = false;
        if let Some(trule) = catalog::lookup_typestate(lang, &info.full_callee, &info.method_leaf) {
            typestate_wrote_dest = self.exec_typestate_rule(trule.action, call, state);
        }
        // Also check parser arguments passed to XML parse sinks (e.g. `minidom.parseString(data, parser)`).
        if matches!(leaf_low.as_str(), "parse" | "parsestring" | "parsefile") {
            for av in arg_vals {
                if (av.typestate & TS_XML_UNSAFE) != 0
                    && (av.ts_must_safe & TS_XML_HARDENED) == 0
                    && state.mir.is_fault_feasible(&[])
                {
                    let msg = rule_by_id(7)
                        .map(|r| r.description.to_string())
                        .unwrap_or_else(|| "XML external entity processing enabled.".to_string());
                    self.emit_finding(
                        7,
                        span,
                        msg,
                        "unhardened XML parser passed to XML parse sink".to_string(),
                        true,
                        vec![MirTraceStep {
                            file_id: self.module.file_id,
                            span,
                            label: "unhardened XML parser used here".to_string(),
                        }],
                    );
                    break;
                }
            }
        }
        if typestate_wrote_dest {
            return;
        }

        // 2b. Constant template rendering XSS verification (`render_template_string`, ERB, XSLT).
        if let Some(tpl_rule) =
            catalog::lookup_template_rule(lang, &info.full_callee, &info.method_leaf)
        {
            self.check_constant_template_xss(tpl_rule, call, state);
        }

        // 3. OS / language process-boundary input sources (`getenv`, `Console.ReadLine`, `req.getParameter`, ...).
        let recv_is_req = self.callee_recv_is_request_param(callee);
        if let Some(src_mask) =
            catalog::lookup_os_io_source(lang, &info.full_callee, &info.method_leaf, recv_is_req)
        {
            if let Some(d) = dest {
                let mut tv =
                    tainted_val_from_mask(src_mask, Some(info.full_callee.clone()), Some(span));
                tv.num.sym = Some(format!("local_{}", d.0));
                let _ = state
                    .mir
                    .write_place(&Place::Local(d), tv, span, self.module);
            }
            return;
        }

        // 4. Tiny RFC / language-stdlib character-bijection encoders (`htmlspecialchars`, `html.escape`,
        //    `urlencode`, `shlex.quote`, `mysqli_real_escape_string`, `basename`, `ldap_escape`).
        if let Some(enc) = lookup_stdlib_encoder(lang, &info.full_callee, &info.method_leaf) {
            let input_val = match callee {
                Callee::Method { receiver, .. } if arg_vals.is_empty() => {
                    self.eval_operand(receiver, state, span).0
                }
                _ => {
                    // For 2-arg SQL escape (`mysqli_real_escape_string($conn, $val)`), input is arg 1 if arg 0 is untainted!
                    if arg_vals.len() >= 2
                        && matches!(enc.kind, EncoderKind::SqlQuoteEscape)
                        && state.mir.resolve_str_domain(&arg_vals[0]).source_bits == 0
                    {
                        arg_vals[1].clone()
                    } else {
                        arg_vals
                            .first()
                            .cloned()
                            .unwrap_or_else(|| MirVal::unknown(MirType::Str))
                    }
                }
            };
            let mut out = input_val;
            let cs_opt = match enc.kind {
                EncoderKind::Charset(cs) => Some(cs),
                EncoderKind::PhpHtmlEscape => {
                    let arg_texts: Vec<String> = args
                        .iter()
                        .enumerate()
                        .map(|(i, op)| {
                            arg_vals
                                .get(i)
                                .and_then(|v| v.str_dom.exact_lit.clone())
                                .or_else(|| self.operand_expr_path(op))
                                .unwrap_or_default()
                        })
                        .collect();
                    Some(charset_for_php_html_escape(&arg_texts))
                }
                EncoderKind::SqlQuoteEscape => Some(MapleCharSet128::after_sql_escape()),
                EncoderKind::ShellQuote | EncoderKind::LdapEscape => None,
            };
            if let Some(cs) = cs_opt {
                out.str_dom.intersect_charset(cs);
            }
            out.str_dom.backslash_escaped_quotes = matches!(enc.kind, EncoderKind::SqlQuoteEscape);
            if enc.clear_mask != 0 {
                // Only clear hazards when NOT PHP HTML escape with weakened ENT_COMPAT/ENT_NOQUOTES
                // (so single-quoted attribute bypasses still fire in HTML5 context!).
                let clear = if matches!(enc.kind, EncoderKind::PhpHtmlEscape) {
                    hazards_cleared_by_charset(out.str_dom.charset)
                } else {
                    enc.clear_mask
                };
                out.str_dom.hazards &= !clear;
                for piece in &mut out.str_dom.pieces {
                    if let StrPiece::Hole { hazards, .. } = piece {
                        *hazards &= !clear;
                    }
                }
            }
            if let Some(d) = dest {
                let _ = state
                    .mir
                    .write_place(&Place::Local(d), out, span, self.module);
            }
            return;
        }
        if self.try_exec_php_filter_var(&leaf_low, call, state) {
            return;
        }

        // 4b. Universal format-string specifier operational semantics (runs BEFORE `!recv_is_stdout`)
        //     and cookie value mutation / non-OutputHttp cookie-jar header verification.
        self.check_format_string_sink(info, &leaf_low, call, state);
        self.check_cookie_mutation_or_sink(info, &leaf_low, call, state);

        // 5. Minimal OS / language runtime execution primitives (`system`, `exec`, `eval`, `open`, `fopen`, `pickle.loads`, `echo`, `redirect`, ...).
        let recv_is_stdout = is_stdout_stderr_receiver(info.recv_expr_lower.as_deref());
        let mut matched_os_sink = false;
        let os_sink_opt = catalog::lookup_os_exec_sink(
            lang,
            &info.full_callee,
            &info.method_leaf,
            recv_is_stdout,
        )
        .or_else(
            || match (lang, leaf_low.as_str(), info.recv_type_lower.as_deref()) {
                ("java" | "kotlin", "exec", Some(t)) if t.contains("runtime") => {
                    catalog::lookup_os_exec_sink(lang, "Runtime.exec", "exec", recv_is_stdout)
                }
                ("csharp", "createinstance", Some(t)) if t.contains("assembly") => {
                    catalog::lookup_os_exec_sink(
                        lang,
                        "Assembly.CreateInstance",
                        "CreateInstance",
                        recv_is_stdout,
                    )
                }
                _ => None,
            },
        );
        if let Some(sink) = os_sink_opt {
            matched_os_sink = true;
            self.check_os_exec_sink(sink, info, call, state);
            // OS Process-Output Semantics: return-channel dual of process execution
            // (`shell_exec`, `popen`, `_popen`, `wpopen`, `execSync`, `check_output`)
            // executes a child OS process AND returns its stdout as an external source!
            if sink.returns_process_stdout
                && let Some(d) = dest
            {
                let mut out = tainted_val_from_mask(
                    BIT_FILE_INPUT | ALL_INJECTION_HAZ,
                    Some(info.full_callee.clone()),
                    Some(span),
                );
                out.num.sym = Some(format!("local_{}", d.0));
                let _ = state
                    .mir
                    .write_place(&Place::Local(d), out, span, self.module);
                return;
            }
        }

        // 5a. HTTP server-side session trust-boundary mutators (`session.setAttribute`, `session.put`, `session.set`).
        if !matched_os_sink
            && matches!(
                leaf_low.as_str(),
                "setattribute" | "putvalue" | "put" | "set"
            )
            && (info
                .recv_expr_lower
                .as_deref()
                .is_some_and(is_session_boundary_name)
                || info
                    .recv_type_lower
                    .as_deref()
                    .is_some_and(is_session_boundary_name)
                || full_low.contains("getsession."))
        {
            matched_os_sink = true;
            self.verify_first_tainted_in(
                arg_vals,
                SinkCheckSpec {
                    rule_id: 15,
                    hazard_mask: HAZ_TRUSTBOUND,
                    grammar: None,
                    recv_expr_lower: info.recv_expr_lower.as_deref(),
                    span,
                    custom_trace: None,
                },
                state,
            );
        }

        // 5b. Pure Grammar-Driven Boundary Inference across ANY unresolved external call:
        // inspects tainted SQL/HTML/XPath/LDAP/URL/FilePath templates crossing external calls
        // and verifies strictly through Ironoak's real parsers & differential noninterference oracles!
        if !matched_os_sink && !recv_is_stdout {
            self.check_grammar_boundary_inference(info, &full_low, &leaf_low, call, state);
            if self.check_tomography_boundary(info, call, state) {
                return;
            }
        }

        // 6. Reversible decoders restore full charset & injection hazards if input or receiver was tainted.
        if catalog::is_reversible_decoder(&info.full_callee, &info.method_leaf) {
            if let Some(d) = dest {
                let mut candidate: Option<MirVal> = None;
                if let Some(a0) = arg_vals.first()
                    && state.mir.resolve_str_domain(a0).source_bits != 0
                {
                    candidate = Some(a0.clone());
                } else if let Callee::Method { receiver, .. } = callee {
                    let rv = self.eval_operand(receiver, state, span).0;
                    if state.mir.resolve_str_domain(&rv).source_bits != 0 {
                        candidate = Some(rv);
                    }
                }
                let src_val = candidate.or_else(|| arg_vals.first().cloned());
                if let Some(a0) = src_val {
                    let dom = state.mir.resolve_str_domain(&a0);
                    let out = if dom.source_bits != 0 {
                        MirVal::tainted_str(
                            dom.source_bits,
                            ALL_INJECTION_HAZ,
                            None,
                            dom.origin_span.or(Some(span)),
                        )
                    } else {
                        a0
                    };
                    let _ = state
                        .mir
                        .write_place(&Place::Local(d), out, span, self.module);
                }
            }
            return;
        }

        // 7. String-view & non-sanitizing value-extraction methods (`trim`, `strip`, `toString`,
        //    `substring`, `slice`, `toLowerCase`, `toUpperCase`, `nextElement`, `next`, `getValue`,
        //    `getHeader`, `getParameter`, `readLine`, `decode`, `get`, `elementAt`, `peek`, `pop`, `poll`).
        let is_value_extractor = matches!(
            leaf_low.as_str(),
            "nextelement"
                | "next"
                | "getheader"
                | "getparameter"
                | "readline"
                | "substring"
                | "slice"
                | "decode"
                | "get"
                | "elementat"
                | "peek"
                | "pop"
                | "poll"
        );
        if catalog::is_string_view_passthrough(&leaf_low) || is_value_extractor {
            let mut pass = match callee {
                Callee::Method { receiver, .. } => {
                    let mut rv = self.eval_operand(receiver, state, span).0;
                    let resolved = state.mir.resolve_str_domain(&rv);
                    if resolved.source_bits != 0 && rv.str_dom.source_bits == 0 {
                        rv.str_dom = resolved;
                    } else if rv.str_dom.source_bits == 0
                        && let Some(ptr) = &rv.ptr
                        && let Some(reg) = state.mir.regions.get(ptr.region.index())
                    {
                        // Propagate element taint from collections/iterators (`peek`, `pop`, `poll`, `next`, `nextElement`, `elementAt`).
                        let mut elem_acc: Option<MirVal> = None;
                        for ev in reg.elems.values() {
                            if state.mir.resolve_str_domain(ev).source_bits != 0 {
                                elem_acc = Some(match elem_acc {
                                    None => ev.clone(),
                                    Some(prev) => prev.join(ev),
                                });
                            }
                        }
                        if let Some(ea) = elem_acc {
                            rv = ea;
                        }
                    }
                    rv
                }
                _ => arg_vals
                    .first()
                    .cloned()
                    .unwrap_or_else(|| MirVal::unknown(MirType::Unknown)),
            };
            // Constant-fold exact `substring`/`slice` or clear stale `exact_lit` when slicing.
            if matches!(leaf_low.as_str(), "substring" | "slice")
                && !arg_vals.is_empty()
                && let Some(ref lit) = pass.str_dom.exact_lit
            {
                let start = arg_vals
                    .first()
                    .and_then(|v| v.num.exact_val())
                    .and_then(|n| usize::try_from(n).ok());
                let end = arg_vals
                    .get(1)
                    .and_then(|v| v.num.exact_val())
                    .and_then(|n| usize::try_from(n).ok());
                let chars: Vec<char> = lit.chars().collect();
                if let Some(s) = start {
                    let e = end.unwrap_or(chars.len()).min(chars.len());
                    if s <= e {
                        let sliced: String = chars[s..e].iter().collect();
                        pass = MirVal::from_string(sliced);
                    } else {
                        pass.str_dom.exact_lit = None;
                    }
                } else {
                    pass.str_dom.exact_lit = None;
                }
            }
            if let Some(d) = dest {
                let _ = state
                    .mir
                    .write_place(&Place::Local(d), pass, span, self.module);
            }
            return;
        }

        // 8. Default return value for unknown external calls:
        // propagate taint from a tainted receiver on non-predicate method calls (e.g.
        // `request.args.get("q", "")`, `fiberCtx.QueryParam("id")`, `c.getValue()`).
        if let Some(d) = dest {
            let mut ret = if !catalog::is_pure_predicate_or_numeric(&leaf_low)
                && let Callee::Method { receiver, .. } = callee
            {
                let (rv, _) = self.eval_operand(receiver, state, span);
                let rdom = state.mir.resolve_str_domain(&rv);
                if rdom.source_bits != 0 {
                    MirVal::tainted_str(
                        rdom.source_bits,
                        rdom.hazards,
                        None,
                        rdom.origin_span.or(Some(span)),
                    )
                } else {
                    MirVal::unknown(MirType::Unknown)
                }
            } else {
                MirVal::unknown(MirType::Unknown)
            };
            ret.num.sym = Some(format!("local_{}", d.0));
            let _ = state
                .mir
                .write_place(&Place::Local(d), ret, span, self.module);
        }
    }

    pub(super) fn exec_typestate_rule(
        &mut self,
        action: TypestateAction,
        call: &CallCtx<'_>,
        state: &mut ExecState,
    ) -> bool {
        let CallCtx {
            dest,
            callee,
            args,
            arg_vals,
            is_new,
            span,
            ..
        } = *call;
        let recv_place = match callee {
            Callee::Method {
                receiver: Operand::Copy(p),
                ..
            } => Some(p.clone()),
            _ => None,
        };

        match action {
            TypestateAction::SetRet(bits) => {
                // Propagate factory hardening (`TS_XML_HARDENED`) from receiver when constructing
                // a derived builder (`dbf.newDocumentBuilder()`, `spf.newSAXParser()`).
                let recv_hardened = if bits == TS_XML_UNSAFE
                    && let Some(ref rp) = recv_place
                {
                    let (rv, _) = self.read_place_exec(rp, state, span);
                    (rv.ts_must_safe & TS_XML_HARDENED) != 0
                } else {
                    false
                };
                let apply_ts = |v: &mut MirVal, st: &mut ExecState| {
                    if bits == TS_XML_HARDENED || recv_hardened {
                        v.ts_must_safe |= TS_XML_HARDENED;
                    } else {
                        v.typestate |= bits;
                    }
                    if bits == TS_COOKIE_NO_SECURE {
                        super::channels::record_cookie_ctor_args(v, arg_vals, st, span);
                    }
                };
                if let Some(d) = dest {
                    let mut v = MirVal::unknown(MirType::Aggregate);
                    apply_ts(&mut v, state);
                    let _ = state
                        .mir
                        .write_place(&Place::Local(d), v, span, self.module);
                    return true;
                }
                if is_new && let Some(ref rp) = recv_place {
                    let (mut rv, _) = self.read_place_exec(rp, state, span);
                    apply_ts(&mut rv, state);
                    let _ = state.mir.write_place(rp, rv, span, self.module);
                }
                false
            }
            TypestateAction::SetRecv(bits) => {
                if let Some(ref rp) = recv_place {
                    let (mut rv, _) = self.read_place_exec(rp, state, span);
                    if bits == TS_DESER_SAFE {
                        rv.ts_must_safe |= TS_DESER_SAFE;
                        rv.typestate &= !TS_DESER_UNSAFE;
                    } else {
                        rv.typestate |= bits;
                    }
                    let _ = state.mir.write_place(rp, rv, span, self.module);
                }
                false
            }
            TypestateAction::ClearRecv(bits) => {
                if let Some(ref rp) = recv_place {
                    let (mut rv, _) = self.read_place_exec(rp, state, span);
                    rv.typestate &= !bits;
                    let _ = state.mir.write_place(rp, rv, span, self.module);
                }
                false
            }
            TypestateAction::CheckRecv { rule_id, mask } => {
                if let Some(ref rp) = recv_place {
                    let (rv, _) = self.read_place_exec(rp, state, span);
                    let hardened = (mask == TS_XML_UNSAFE
                        && (rv.ts_must_safe & TS_XML_HARDENED) != 0)
                        || (mask == TS_DESER_UNSAFE && (rv.ts_must_safe & TS_DESER_SAFE) != 0);
                    if (rv.typestate & mask) != 0 && !hardened && state.mir.is_fault_feasible(&[]) {
                        let msg = rule_by_id(rule_id)
                            .map(|r| r.description.to_string())
                            .unwrap_or_else(|| "Typestate safety violation.".to_string());
                        self.emit_finding(
                            rule_id,
                            span,
                            msg,
                            format!("object typestate bit {mask:#x} active at sink"),
                            true,
                            vec![MirTraceStep {
                                file_id: self.module.file_id,
                                span,
                                label: "typestate violation".to_string(),
                            }],
                        );
                    }
                }
                // For `addCookie(cookie)`, check arg 0's `TS_COOKIE_NO_SECURE` bit as well!
                if mask == TS_COOKIE_NO_SECURE
                    && let Some(c0) = arg_vals.first()
                    && (c0.typestate & TS_COOKIE_NO_SECURE) != 0
                    && state.mir.is_fault_feasible(&[])
                {
                    self.emit_finding(
                        rule_id,
                        span,
                        "HTTP cookie added without Secure flag enabled.".to_string(),
                        "cookie lacks setSecure(true)".to_string(),
                        true,
                        vec![MirTraceStep {
                            file_id: self.module.file_id,
                            span,
                            label: "insecure cookie added".to_string(),
                        }],
                    );
                }
                false
            }
            TypestateAction::ToggleRecvOnBoolArg {
                arg_idx,
                on_true_clear,
                on_true_set,
                on_false_clear,
                on_false_set,
            } => {
                if let (Some(rp), Some(av)) = (recv_place, arg_vals.get(arg_idx))
                    && let Some(b) = av.num.exact_val().map(|n| n != 0)
                {
                    let (mut rv, _) = self.read_place_exec(&rp, state, span);
                    if b {
                        rv.typestate &= !on_true_clear;
                        rv.typestate |= on_true_set;
                    } else {
                        rv.typestate &= !on_false_clear;
                        rv.typestate |= on_false_set;
                    }
                    let _ = state.mir.write_place(&rp, rv, span, self.module);
                }
                false
            }
            TypestateAction::XmlFeatureToggle => {
                if let Some(rp) = recv_place {
                    let feat = arg_vals
                        .first()
                        .and_then(|v| v.str_dom.exact_lit.clone())
                        .or_else(|| args.first().and_then(|op| self.operand_expr_path(op)))
                        .unwrap_or_default()
                        .to_ascii_lowercase();
                    let flag_val = arg_vals
                        .get(1)
                        .and_then(|v| v.num.exact_val())
                        .map(|n| n != 0);
                    const EXT_ENTS: &[&str] = &[
                        "external-general-entities",
                        "external-parameter-entities",
                        "feature_external_ges",
                        "feature_external_pes",
                    ];
                    let has_ext = EXT_ENTS.iter().any(|k| feat.contains(k));
                    let disables_xxe = (feat.contains("disallow-doctype-decl")
                        && flag_val == Some(true))
                        || ((has_ext
                            || feat.contains("load-external-dtd")
                            || feat.contains("support_dtd"))
                            && flag_val == Some(false));
                    if disables_xxe || (has_ext && flag_val == Some(true)) {
                        let (mut rv, _) = self.read_place_exec(&rp, state, span);
                        if disables_xxe {
                            rv.typestate &= !TS_XML_UNSAFE;
                            rv.ts_must_safe |= TS_XML_HARDENED;
                        } else {
                            rv.ts_must_safe &= !TS_XML_HARDENED;
                            rv.typestate |= TS_XML_UNSAFE;
                        }
                        let _ = state.mir.write_place(&rp, rv, span, self.module);
                    }
                }
                false
            }
            TypestateAction::DeserPermissionCheck => {
                if let Some(rp) = recv_place {
                    let (mut rv, _) = self.read_place_exec(&rp, state, span);
                    rv.ts_must_safe |= TS_DESER_SAFE;
                    rv.typestate &= !TS_DESER_UNSAFE;
                    let _ = state.mir.write_place(&rp, rv, span, self.module);
                }
                false
            }
        }
    }

    fn callee_recv_is_request_param(&self, callee: &Callee) -> bool {
        let Callee::Method { receiver, .. } = callee else {
            return false;
        };
        let Operand::Copy(p) = receiver else {
            return false;
        };
        let mut place: &Place = p;
        for _ in 0..6 {
            match place {
                Place::Field { base, .. }
                | Place::Index { base, .. }
                | Place::Deref(base)
                | Place::UnionAlias(base) => place = base.as_ref(),
                Place::Local(loc) => {
                    let Some(local) = self.func.locals.get(loc.index()) else {
                        return false;
                    };
                    if !local.is_param {
                        return false;
                    }
                    return boundary::is_request_channel_param(
                        self.module.language,
                        &local.name,
                        local.type_name.as_deref(),
                        &[],
                    );
                }
                Place::Global(_) => return false,
            }
        }
        false
    }

    pub(super) fn check_constant_template_xss(
        &mut self,
        tpl_rule: &catalog::TemplateRule,
        call: &CallCtx<'_>,
        state: &ExecState,
    ) {
        let Some(tpl_val) = call.arg_vals.get(tpl_rule.template_arg) else {
            return;
        };
        let Some(ref tpl) = tpl_val.str_dom.exact_lit else {
            return;
        };
        if !state.mir.is_fault_feasible(&[]) {
            return;
        }
        // Collect tainted context variables (keyword args or any tainted non-template arg).
        let mut tainted_vars: HashMap<String, MirVal> = HashMap::new();
        let mut any_tainted: Option<MirVal> = None;
        for (i, av) in call.arg_vals.iter().enumerate() {
            if i == tpl_rule.template_arg {
                continue;
            }
            let rdom = state.mir.resolve_str_domain(av);
            if rdom.source_bits != 0 {
                let mut rv = av.clone();
                rv.str_dom = rdom;
                if any_tainted.is_none() {
                    any_tainted = Some(rv.clone());
                }
                if let Some(Some(kw)) = call.arg_names.get(i) {
                    tainted_vars.insert(kw.clone(), rv);
                }
            }
        }
        if any_tainted.is_none() {
            return;
        }

        // Scan template interpolations and verify each tainted slot via HTML5 Differential Oracle.
        let holes = extract_template_holes(tpl, tpl_rule.syntax);
        for (start, end, var_name, raw_unescaped) in holes {
            let matching_val = tainted_vars.get(&var_name).or(any_tainted.as_ref());
            let Some(tval) = matching_val else {
                continue;
            };
            let slot_cs = if raw_unescaped {
                effective_hole_charset(&tval.str_dom)
            } else {
                effective_hole_charset(&tval.str_dom)
                    .intersect(MapleCharSet128::after_html_escape())
            };
            let prefix = &tpl[..start];
            let suffix = &tpl[end..];
            if let Some(witness) =
                run_differential_oracle(SinkGrammar::Html, prefix, suffix, slot_cs, &[])
            {
                self.verified_count += 1;
                let trace = self.build_direct_sink_trace(tval, call.span, RULE_XSS);
                let msg = rule_by_id(RULE_XSS)
                    .map(|r| r.description.to_string())
                    .unwrap_or_else(|| "Cross-site scripting via template rendering.".to_string());
                self.emit_finding(RULE_XSS, call.span, msg, witness.to_string(), true, trace);
                return;
            }
        }
    }

    pub(super) fn check_grammar_boundary_inference(
        &mut self,
        info: &ResolvedCalleeInfo,
        full_low: &str,
        leaf_low: &str,
        call: &CallCtx<'_>,
        state: &ExecState,
    ) {
        if !state.mir.is_fault_feasible(&[]) {
            return;
        }
        // Filesystem-path object query methods (`Path.exists()`, `File.exists()`, `Path.read_text()`, ...):
        // inspect a receiver carrying a concrete FilePath template crossing an OS stat/open method.
        if matches!(
            leaf_low,
            "exists"
                | "is_file"
                | "isfile"
                | "is_dir"
                | "isdir"
                | "isdirectory"
                | "stat"
                | "read_text"
                | "readtext"
                | "read_bytes"
                | "readbytes"
                | "write_text"
                | "writetext"
                | "write_bytes"
                | "writebytes"
                | "delete"
                | "createnewfile"
        ) && let Callee::Method { receiver, .. } = call.callee
        {
            let (rv, _) = self.eval_operand(receiver, state, call.span);
            let rdom = state.mir.resolve_str_domain(&rv);
            if rdom.source_bits != 0 && rdom.exact_lit.is_none() {
                let (prefix, suffix, has_ctx) = extract_template_affixes(&rdom, None);
                if has_ctx {
                    let skeleton = format!("{prefix}__HOLE__{suffix}");
                    if matches!(
                        infer_embedded_grammar(&prefix, &suffix, &skeleton),
                        Some((4, SinkGrammar::FilePath))
                    ) {
                        self.verify_and_emit_injection_sink(
                            &rv,
                            SinkCheckSpec {
                                rule_id: 4,
                                hazard_mask: HAZ_PATH,
                                grammar: Some(SinkGrammar::FilePath),
                                recv_expr_lower: info.recv_expr_lower.as_deref(),
                                span: call.span,
                                custom_trace: None,
                            },
                            state,
                        );
                        return;
                    }
                }
            }
        }

        // Anti-FP invariant: never fire Grammar-Driven Boundary Inference on pure string
        // manipulation, formatting, logging, comparison, assertion, regex, or container calls!
        if catalog::is_non_exec_for_zero_catalog(full_low, leaf_low) {
            return;
        }

        // Skip parameterized SQL calls where arg 0 is a constant SQL template and bind args follow.
        if call.arg_vals.len() >= 2
            && let Some(a0) = call.arg_vals.first()
            && state.mir.resolve_str_domain(a0).source_bits == 0
            && let Some(ref lit) = state.mir.resolve_str_domain(a0).exact_lit
            && (is_sql_template(lit) || maple_vm::oracle::is_odbc_call_escape(lit))
        {
            return;
        }

        for av in call.arg_vals {
            if av.ty.is_numeric() || matches!(av.ty, MirType::Bool) {
                continue;
            }
            let norm = super::channels::strip_leading_clean_holes(av, state);
            if norm.str_dom.source_bits == 0 || norm.str_dom.exact_lit.is_some() {
                continue;
            }
            let (prefix, suffix, has_ctx) = extract_template_affixes(&norm.str_dom, None);
            if !has_ctx {
                continue;
            }
            let skeleton = format!("{prefix}__HOLE__{suffix}");
            if let Some((rule_id, grammar)) = infer_embedded_grammar(&prefix, &suffix, &skeleton)
                .or_else(|| {
                    maple_vm::oracle::is_odbc_call_escape(&skeleton)
                        .then_some((1, SinkGrammar::Sql))
                })
            {
                let before = self.findings.len();
                self.verify_and_emit_injection_sink(
                    &norm,
                    SinkCheckSpec {
                        rule_id,
                        hazard_mask: rule_id_to_hazard_mask(rule_id),
                        grammar: Some(grammar),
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

    fn verify_first_tainted_in(
        &mut self,
        vals: &[MirVal],
        spec: SinkCheckSpec<'_>,
        state: &ExecState,
    ) -> bool {
        let mk = || SinkCheckSpec {
            custom_trace: None,
            ..spec
        };
        for v in vals {
            if state.mir.resolve_str_domain(v).source_bits != 0 {
                let before = self.findings.len();
                self.verify_and_emit_injection_sink(v, mk(), state);
                if self.findings.len() > before {
                    return true;
                }
            } else if v.ptr.is_some() {
                let mut leaves = Vec::new();
                collect_region_leaf_vals(v, &state.mir.regions, 0, &mut leaves);
                for lv in &leaves {
                    if state.mir.resolve_str_domain(lv).source_bits != 0 {
                        let before = self.findings.len();
                        self.verify_and_emit_injection_sink(lv, mk(), state);
                        if self.findings.len() > before {
                            return true;
                        }
                    }
                }
            }
        }
        false
    }

    pub(super) fn check_os_exec_sink(
        &mut self,
        sink: OsExecSink,
        info: &ResolvedCalleeInfo,
        call: &CallCtx<'_>,
        state: &ExecState,
    ) {
        let CallCtx {
            callee,
            arg_vals,
            arg_names,
            span,
            ..
        } = *call;
        if sink.rule_id == RULE_HEADER {
            self.exec_http_header_call(call.args, arg_vals, state, span);
            return;
        }
        let grammar = rule_id_to_sink_grammar(sink.rule_id);
        let mk_spec = || SinkCheckSpec {
            rule_id: sink.rule_id,
            hazard_mask: sink.hazard_mask,
            grammar,
            recv_expr_lower: info.recv_expr_lower.as_deref(),
            span,
            custom_trace: None,
        };
        let shell_true_kwarg = arg_names.iter().enumerate().any(|(i, kw)| {
            kw.as_deref()
                .is_some_and(|k| k.eq_ignore_ascii_case("shell"))
                && arg_vals
                    .get(i)
                    .and_then(|v| v.num.exact_val())
                    .is_some_and(|n| n != 0)
        });

        // Array execve handling (`subprocess.run(["ls", user])` vs `subprocess.run(["sh", "-c", user])`
        // and Java `Runtime.exec(safeCmd, taintedEnvp)`).
        if sink.array_execve_safe
            && let Some(arg0) = arg_vals.first()
            && arg0.ptr.is_some()
        {
            let mut arg0_leaves = Vec::new();
            collect_region_leaf_vals(arg0, &state.mir.regions, 0, &mut arg0_leaves);
            let bin_is_const_non_shell = arg0_leaves
                .first()
                .and_then(|v| state.mir.resolve_str_domain(v).exact_lit)
                .is_some_and(|bin| !catalog::is_shell_binary(&bin));
            if bin_is_const_non_shell && !shell_true_kwarg {
                if let Some(envp) = arg_vals.get(1) {
                    let mut envp_leaves = Vec::new();
                    collect_region_leaf_vals(envp, &state.mir.regions, 0, &mut envp_leaves);
                    self.verify_first_tainted_in(&envp_leaves, mk_spec(), state);
                }
                return;
            }
            if !self.verify_first_tainted_in(&arg0_leaves, mk_spec(), state)
                && let Some(envp) = arg_vals.get(1)
            {
                let mut envp_leaves = Vec::new();
                collect_region_leaf_vals(envp, &state.mir.regions, 0, &mut envp_leaves);
                self.verify_first_tainted_in(&envp_leaves, mk_spec(), state);
            }
            return;
        }

        // Go `exec.Command("sh", "-c", cmd)` / C `execl("/bin/sh", "sh", "-c", data, NULL)` / `execv("/bin/sh", argv)` check:
        if sink.array_execve_safe
            && arg_vals.len() >= 2
            && let Some(bin) = arg_vals
                .first()
                .and_then(|v| state.mir.resolve_str_domain(v).exact_lit)
            && !shell_true_kwarg
        {
            if !catalog::is_shell_binary(&bin) {
                return;
            }
            if self.verify_first_tainted_in(&arg_vals[1..], mk_spec(), state) {
                return;
            }
        }

        // Hardened XML parser argument check (`minidom.parseString(data, hardened_parser)`).
        if sink.rule_id == 7
            && arg_vals.iter().any(|av| {
                (av.ts_must_safe & TS_XML_HARDENED) != 0 && (av.typestate & TS_XML_UNSAFE) == 0
            })
        {
            self.refuted_count += 1;
            return;
        }

        if sink.check_recv
            && let Callee::Method { receiver, .. } = callee
        {
            let (rv, _) = self.eval_operand(receiver, state, span);
            self.verify_and_emit_injection_sink(&rv, mk_spec(), state);
        }

        if let Some(mut idx) = sink.primary_arg {
            if sink.rule_id == 5
                && let Some(k) = arg_names
                    .iter()
                    .position(|n| n.as_deref().is_some_and(|s| s.eq_ignore_ascii_case("url")))
            {
                idx = k;
            }
            if let Some(v) = arg_vals.get(idx) {
                self.verify_and_emit_injection_sink(v, mk_spec(), state);
            }
        } else {
            self.verify_first_tainted_in(arg_vals, mk_spec(), state);
        }
    }

    // =========================================================================
    // 9. Unified Sink, Loop-Bound, Memory-Leak & Fault Verification Gate
    // =========================================================================

    /// Single Unified Injection Sink Verification Gate (ZERO bypass paths!).
    pub(super) fn verify_and_emit_injection_sink(
        &mut self,
        val: &MirVal,
        spec: SinkCheckSpec<'_>,
        state: &ExecState,
    ) {
        let SinkCheckSpec {
            rule_id,
            hazard_mask,
            grammar,
            recv_expr_lower,
            span,
            custom_trace,
        } = spec;
        // Gate 1: Never fire XSS on stdout / stderr console sinks!
        if rule_id == RULE_XSS && is_stdout_stderr_receiver(recv_expr_lower) {
            return;
        }

        // Gate 2: Universal numeric type theorem — numeric/boolean primitives cannot carry injection.
        if val.ty.is_numeric() || matches!(val.ty, MirType::Bool) {
            return;
        }

        // Resolve effective `StrDomain`, following pointer provenance into backing `MemoryRegion`!
        let resolved_dom = state.mir.resolve_str_domain(val);
        // Must carry attacker taint provenance.
        if resolved_dom.source_bits == 0 {
            return;
        }

        // Gate 3: SMT path-feasibility check.
        if !state.mir.is_fault_feasible(&[]) {
            self.refuted_count += 1;
            return;
        }

        // Determine host HTML5 context when checking XSS in embedded server scripts (PHP).
        let html_host = if grammar == Some(SinkGrammar::Html) {
            self.host_ctx.and_then(|hc| hc.context_at(span.0))
        } else {
            None
        };
        let host_needs_context_oracle = matches!(
            html_host,
            Some(
                HtmlHostContext::RawScript
                    | HtmlHostContext::RawStyle
                    | HtmlHostContext::HtmlComment
                    | HtmlHostContext::TagOpen { .. }
                    | HtmlHostContext::TagAttr { .. }
            )
        );

        // Gate 4: Allowlist / CharSet / Excluded-Substring safety theorem.
        let has_inline_html_template = grammar == Some(SinkGrammar::Html)
            && !resolved_dom.pieces.is_empty()
            && resolved_dom.allowlist.is_none();
        let needs_xpath_backslash_oracle =
            grammar == Some(SinkGrammar::XPath) && resolved_dom.backslash_escaped_quotes;
        if !host_needs_context_oracle
            && !has_inline_html_template
            && !needs_xpath_backslash_oracle
            && str_dom_provably_safe(&resolved_dom, hazard_mask)
        {
            self.refuted_count += 1;
            return;
        }
        // Even in a host HTML context, exact literals or finite safe allowlists are safe.
        if resolved_dom.exact_lit.is_some() {
            self.refuted_count += 1;
            return;
        }

        let mut trace_val = val.clone();
        trace_val.str_dom = resolved_dom.clone();

        // Gate 5: Differential Noninterference Oracle (`AST(O_attack) != AST(O_benign)`).
        if let Some(g) = grammar {
            let (prefix, suffix, has_concrete_context) =
                extract_template_affixes(&resolved_dom, html_host);
            let mut hole_cs = effective_hole_charset(&resolved_dom);
            if needs_xpath_backslash_oracle {
                // W3C XPath 1.0 has no backslash escape sequences: `addslashes()` turns `'` into `\'`,
                // which STILL contains an unescaped quote closing `'...'` in XPath 1.0!
                hole_cs = hole_cs.union(MapleCharSet128::from_bytes(b"'\"\\"));
            }
            let hole_excl = effective_hole_exclusions(&resolved_dom);

            let has_ctx = has_concrete_context || html_host.is_some();
            let (p_ref, s_ref) = if has_ctx {
                (prefix.as_str(), suffix.as_str())
            } else {
                ("", "")
            };
            if let Some(witness) = run_differential_oracle(g, p_ref, s_ref, hole_cs, &hole_excl) {
                if self.inline_depth == 0
                    && crate::twin::verify_injection_barrier(self.module, self.func, g, span)
                        == crate::twin::PhysicsVerdict::BarrierRefuted
                {
                    self.refuted_count += 1;
                    return;
                }
                self.verified_count += 1;
                let trace = custom_trace
                    .unwrap_or_else(|| self.build_direct_sink_trace(&trace_val, span, rule_id));
                let msg = rule_by_id(rule_id)
                    .map(|r| r.description.to_string())
                    .unwrap_or_else(|| "Injection vulnerability detected.".to_string());
                self.emit_finding(rule_id, span, msg, witness.to_string(), true, trace);
                return;
            }
            if has_ctx || g == SinkGrammar::Html || (resolved_dom.hazards & hazard_mask) == 0 {
                self.refuted_count += 1;
                return;
            }
        } else if (resolved_dom.hazards & hazard_mask) == 0 {
            self.refuted_count += 1;
            return;
        }

        // Unrefuted tainted flow without a grammar-specific oracle (e.g. Deserialization, TrustBoundary, SSTI).
        let trace =
            custom_trace.unwrap_or_else(|| self.build_direct_sink_trace(&trace_val, span, rule_id));
        let msg = rule_by_id(rule_id)
            .map(|r| r.description.to_string())
            .unwrap_or_else(|| "Tainted data reaches security sink.".to_string());
        self.emit_finding(
            rule_id,
            span,
            msg,
            format!(
                "untrusted source ({:#x}) reaches sink",
                resolved_dom.source_bits
            ),
            false,
            trace,
        );
    }
}

/// Fallback RFC-9110 `Location:` value extractor handling arbitrary combinations of leading
/// whitespace, single/double quotes, and optional whitespace before `:` (e.g. `"'Location : " . $u`).
fn extract_quoted_location_value(arg0: &MirVal) -> Option<MirVal> {
    let Some(StrPiece::Lit(first_lit)) = arg0.str_dom.pieces.first() else {
        return None;
    };
    let trimmed = first_lit.trim_start_matches([' ', '\t', '\r', '\n', '\'', '"']);
    if !trimmed
        .as_bytes()
        .get(..8)
        .is_some_and(|p| p.eq_ignore_ascii_case(b"location"))
    {
        return None;
    }
    let after_colon = trimmed[8..].trim_start().strip_prefix(':')?.trim_start();
    let mut pieces = Vec::with_capacity(arg0.str_dom.pieces.len());
    if !after_colon.is_empty() {
        pieces.push(StrPiece::Lit(after_colon.to_string()));
    }
    pieces.extend(arg0.str_dom.pieces[1..].iter().cloned());
    let mut out = arg0.clone();
    out.str_dom.pieces = pieces;
    Some(out)
}

#[cfg(test)]
mod tests {
    use super::super::{analyze_workspace_mir, lower_file_to_mir};

    fn has(lang: &'static str, src: &str, rule: u32, php_host: bool) -> bool {
        let mut p = ironoak::Parser::new(ironoak::Language::by_name(lang).unwrap());
        let m = lower_file_to_mir(0, lang, "t", &p.parse(src).unwrap(), src);
        let h = php_host
            .then(|| maple_lower::host_context::HtmlHostContextMap::parse_php(src))
            .flatten();
        analyze_workspace_mir(&[m], &[h], 1)
            .findings
            .iter()
            .any(|f| f.rule_id == rule)
    }

    #[test]
    fn os_boundaries_odbc_call_and_html5_rawtext_breakout() {
        let j_prop = "class A{void f()throws Exception{String d=System.getProperty(\"user.home\");new FileInputStream(\"/srv/\"+d);}}";
        let c_cf = "void f(){char *d=getenv(\"P\");CreateFileA(d,0,0,NULL,0,0,NULL);}";
        let c_ld = "void f(){char *d=getenv(\"F\");ldap_search_s(ld,\"dc=x\",2,d,NULL,0,&res);}";
        let cs_c1 = "class A{void F(HttpRequest req){string s=req.QueryString[\"c\"];provider.CompileAssemblyFromSource(cp,s);}}";
        let cs_c2 =
            "class A{void F(HttpRequest req){string t=req.QueryString[\"t\"];Type.GetType(t);}}";
        let py_ssrf_stdlib = "import urllib.request\ndef v(request):\n    data = request.GET.get('u', '')\n    return urllib.request.urlopen(str(data))\n";
        let py_ssrf_uri_grammar = "def v(request):\n    host = request.GET.get('h', '')\n    return opaque_client.fetch(f'https://{host}/api')\n";
        let j_call_bad = "class A{void doGet(HttpServletRequest req){String p=req.getParameter(\"p\");String sql=\"{call \"+p+\"}\";connection.prepareCall(sql);}}";
        let j_call_ok = "class A{void doGet(HttpServletRequest req){String p=req.getParameter(\"p\");String sql=\"{call proc(?)}\";CallableStatement cs=connection.prepareCall(sql);cs.setString(1,p);}}";
        let php_bad = "<script>\n<?php\n$t = `cat /tmp/tainted.txt`;\n$t = mysql_real_escape_string($t);\necho \"alert('\" . $t . \"')\";\n?>\n</script>";
        let php_ok = "<script>\n<?php\n$t = `cat /tmp/tainted.txt`;\n$t = htmlspecialchars($t);\necho \"alert('\" . $t . \"')\";\n?>\n</script>";
        assert!(
            has("java", j_prop, 4, false) && has("c", c_cf, 4, false) && has("c", c_ld, 8, false)
        );
        assert!(has("csharp", cs_c1, 10, false) && has("csharp", cs_c2, 10, false));
        assert!(
            has("python", py_ssrf_stdlib, 5, false) && has("python", py_ssrf_uri_grammar, 5, false)
        );
        assert!(has("java", j_call_bad, 1, false) && !has("java", j_call_ok, 1, false));
        assert!(has("php", php_bad, 3, true) && !has("php", php_ok, 3, true));
    }
}
