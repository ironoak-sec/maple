//! String equality, substring/prefix search, POSIX/PCRE/JVM/JS regex
//! predicate builtins, and string-replacement sanitizers.

use maple_dataflow::charset::{charset_for_regex_strip_for_lang, charset_for_removed_substring};

use crate::ir::{Callee, MirType, Operand, Place};
use crate::state::{MirVal, PredOrigin, StrDomain};

use super::exec::ExecState;
use super::helpers::i64_type;
use super::{CallCtx, FnAnalyzer, ResolvedCalleeInfo};

impl<'a> FnAnalyzer<'a> {
    pub(super) fn try_exec_pred_builtin(
        &mut self,
        info: &ResolvedCalleeInfo,
        call: &CallCtx<'_>,
        state: &mut ExecState,
    ) -> bool {
        let CallCtx {
            dest,
            callee,
            args,
            arg_vals,
            span,
            ..
        } = *call;
        let leaf = info.method_leaf.to_ascii_lowercase();
        let full = info.full_callee.to_ascii_lowercase();
        let lang = self.module.language;

        // 8. String equality predicates (`strcmp`, `strncmp`, `strcasecmp`, `wcscmp`, `equals`, `equalsIgnoreCase`).
        if matches!(
            leaf.as_str(),
            "strcmp"
                | "strncmp"
                | "strcasecmp"
                | "strncasecmp"
                | "wcscmp"
                | "wcsncmp"
                | "equals"
                | "equalsignorecase"
        ) {
            let is_c_zero_eq = !matches!(leaf.as_str(), "equals" | "equalsignorecase");
            let pred = if is_c_zero_eq {
                let arg0_lit = arg_vals
                    .first()
                    .and_then(|v| state.mir.resolve_str_domain(v).exact_lit);
                let arg1_lit = arg_vals
                    .get(1)
                    .and_then(|v| state.mir.resolve_str_domain(v).exact_lit);
                match (args.first(), arg0_lit, args.get(1), arg1_lit) {
                    (Some(Operand::Copy(p)), _, _, Some(rlit)) => Some(PredOrigin::StrEq {
                        place: p.clone(),
                        literal: rlit,
                        negated: false, // `zero_means_true = true` expresses `== 0` means equal
                    }),
                    (_, Some(llit), Some(Operand::Copy(p)), _) => Some(PredOrigin::StrEq {
                        place: p.clone(),
                        literal: llit,
                        negated: false,
                    }),
                    _ => None,
                }
            } else {
                // `a.equals("lit")` or `"lit".equals(a)` -> truthy means EQUAL (`negated: false`).
                match (callee, args.first(), arg_vals.first()) {
                    (Callee::Method { receiver, .. }, _, Some(av)) => {
                        let rv = self.eval_operand(receiver, state, span).0;
                        let rlit = state.mir.resolve_str_domain(&rv).exact_lit;
                        let alit = state.mir.resolve_str_domain(av).exact_lit;
                        if let (Operand::Copy(rp), Some(lit)) = (receiver, alit) {
                            Some(PredOrigin::StrEq {
                                place: rp.clone(),
                                literal: lit,
                                negated: false,
                            })
                        } else if let (Some(lit), Some(Operand::Copy(ap))) = (rlit, args.first()) {
                            Some(PredOrigin::StrEq {
                                place: ap.clone(),
                                literal: lit,
                                negated: false,
                            })
                        } else {
                            None
                        }
                    }
                    _ => None,
                }
            };

            let mut const_eq: Option<bool> = None;
            if !is_c_zero_eq
                && let (Callee::Method { receiver, .. }, Some(av)) = (callee, arg_vals.first())
            {
                let rv = self.eval_operand(receiver, state, span).0;
                if let (Some(a), Some(b)) = (
                    state.mir.resolve_str_domain(&rv).exact_lit,
                    state.mir.resolve_str_domain(av).exact_lit,
                ) {
                    const_eq = Some(if leaf == "equalsignorecase" {
                        a.eq_ignore_ascii_case(&b)
                    } else {
                        a == b
                    });
                }
            }

            if let Some(d) = dest {
                let mut ret = if let Some(eq_b) = const_eq {
                    MirVal::from_bool(eq_b)
                } else {
                    MirVal::unknown(if is_c_zero_eq {
                        MirType::Int {
                            bits: 32,
                            signed: true,
                        }
                    } else {
                        MirType::Bool
                    })
                };
                ret.str_dom = StrDomain::numeric_clean();
                ret.pred_origin = pred;
                ret.zero_means_true = is_c_zero_eq;
                let _ = state
                    .mir
                    .write_place(&Place::Local(d), ret, span, self.module);
            }
            return true;
        }

        // 9. POSIX `regcomp(&re, pattern, flags)` -> store compiled regex pattern on `&re` & aliased local!
        if leaf == "regcomp" {
            if let (Some(re_op), Some(pat_v)) = (args.first(), arg_vals.get(1))
                && let Some(pat) = state.mir.resolve_str_domain(pat_v).exact_lit
            {
                let mut rv = arg_vals
                    .first()
                    .cloned()
                    .unwrap_or_else(|| MirVal::unknown(MirType::Aggregate));
                rv.regex_pat = Some(pat);
                self.write_out_arg(re_op, arg_vals.first(), rv, state, span);
            }
            if let Some(d) = dest {
                let mut ret = MirVal::unknown(MirType::Int {
                    bits: 32,
                    signed: true,
                });
                ret.str_dom = StrDomain::numeric_clean();
                let _ = state
                    .mir
                    .write_place(&Place::Local(d), ret, span, self.module);
            }
            return true;
        }

        // 10. Regex match predicates (`regexec`, `preg_match`, `re.match`, `re.fullmatch`, `re.search`, `Regex.IsMatch`, `.matches`, `.test`).
        if let Some(pred) = self.try_build_regex_pred(&leaf, &full, call, state) {
            if let Some(d) = dest {
                let is_c_regexec = leaf == "regexec";
                let mut ret = MirVal::unknown(if is_c_regexec {
                    MirType::Int {
                        bits: 32,
                        signed: true,
                    }
                } else {
                    MirType::Bool
                });
                ret.str_dom = StrDomain::numeric_clean();
                ret.pred_origin = Some(pred);
                ret.zero_means_true = is_c_regexec;
                let _ = state
                    .mir
                    .write_place(&Place::Local(d), ret, span, self.module);
            }
            return true;
        }

        // 11. Substring & prefix search predicates (`strchr`, `strstr`, `contains`, `includes`, `startsWith`, `starts_with`, `endsWith`, `indexOf`).
        if matches!(leaf.as_str(), "startswith" | "starts_with") {
            let component_wise = lang == "rust";
            let (recv_val_lit, pred) = match (callee, args.first(), arg_vals.first()) {
                (
                    Callee::Method {
                        receiver: Operand::Copy(rp),
                        ..
                    },
                    Some(arg0_op),
                    Some(av),
                ) => {
                    let (rv, _) = self.read_place_exec(rp, state, span);
                    let pfx_place = match arg0_op {
                        Operand::Copy(p) => Some(p.clone()),
                        _ => None,
                    };
                    let const_res = match (&rv.str_dom.exact_lit, &av.str_dom.exact_lit) {
                        (Some(s), Some(p)) => Some(s.starts_with(p.as_str())),
                        _ => None,
                    };
                    (
                        const_res,
                        Some(PredOrigin::StrStartsWith {
                            place: rp.clone(),
                            prefix_lit: av.str_dom.exact_lit.clone(),
                            prefix_place: pfx_place,
                            component_wise,
                            negated: false,
                        }),
                    )
                }
                _ => (None, None),
            };
            if let Some(d) = dest {
                let mut ret = match recv_val_lit {
                    Some(b) => MirVal::from_bool(b),
                    None => MirVal::unknown(MirType::Bool),
                };
                ret.str_dom = StrDomain::numeric_clean();
                ret.pred_origin = pred;
                let _ = state
                    .mir
                    .write_place(&Place::Local(d), ret, span, self.module);
            }
            return true;
        }
        if matches!(
            leaf.as_str(),
            "strchr"
                | "strstr"
                | "contains"
                | "includes"
                | "endswith"
                | "indexof"
                | "strpos"
                | "stripos"
        ) {
            let mut const_eval: Option<MirVal> = None;
            if let (Callee::Method { receiver, .. }, Some(av)) = (callee, arg_vals.first()) {
                let (rv, _) = self.eval_operand(receiver, state, span);
                if let (Some(hay), Some(ndl)) = (&rv.str_dom.exact_lit, &av.str_dom.exact_lit) {
                    const_eval = match leaf.as_str() {
                        "contains" | "includes" => {
                            Some(MirVal::from_bool(hay.contains(ndl.as_str())))
                        }
                        "endswith" => Some(MirVal::from_bool(hay.ends_with(ndl.as_str()))),
                        "indexof" => {
                            let idx = hay.find(ndl.as_str()).map_or(-1i128, |p| p as i128);
                            Some(MirVal::from_int(idx, i64_type()))
                        }
                        _ => None,
                    };
                }
            }
            let extract_needle = |v: &MirVal| -> Option<String> {
                v.str_dom.exact_lit.clone().or_else(|| {
                    v.num
                        .exact_val()
                        .filter(|&c| (1..=127).contains(&c))
                        .map(|c| (c as u8 as char).to_string())
                })
            };
            let pred = match (
                callee,
                args.first(),
                arg_vals.first(),
                args.get(1),
                arg_vals.get(1),
            ) {
                (
                    Callee::Method {
                        receiver: Operand::Copy(rp),
                        ..
                    },
                    _,
                    Some(av),
                    _,
                    _,
                ) => extract_needle(av).map(|needle| PredOrigin::StrContains {
                    place: rp.clone(),
                    needle,
                    negated: false,
                }),
                (_, Some(Operand::Copy(hp)), _, _, Some(nv)) => {
                    extract_needle(nv).map(|needle| PredOrigin::StrContains {
                        place: hp.clone(),
                        needle,
                        negated: false,
                    })
                }
                _ => None,
            };
            if let Some(d) = dest {
                let mut ret = const_eval.unwrap_or_else(|| {
                    if leaf == "indexof" {
                        MirVal::unknown(i64_type())
                    } else {
                        MirVal::unknown(MirType::Bool)
                    }
                });
                ret.str_dom = StrDomain::numeric_clean();
                ret.pred_origin = pred;
                let _ = state
                    .mir
                    .write_place(&Place::Local(d), ret, span, self.module);
            }
            return true;
        }

        false
    }

    pub(super) fn try_build_regex_pred(
        &self,
        leaf: &str,
        full: &str,
        call: &CallCtx<'_>,
        state: &ExecState,
    ) -> Option<PredOrigin> {
        let CallCtx {
            callee,
            args,
            arg_vals,
            span,
            ..
        } = *call;
        // POSIX `regexec(&re, str, ...)` — returns 0 on match (`zero_means_true = true`, so `negated: false`).
        if leaf == "regexec" {
            let pat = self.extract_regex_pattern(args.first()?, arg_vals.first()?, state, span)?;
            if let Some(Operand::Copy(subj)) = args.get(1) {
                return Some(PredOrigin::RegexMatch {
                    place: subj.clone(),
                    pattern: pat,
                    negated: false,
                });
            }
            return None;
        }

        // PHP `preg_match(pat, str)` / Python `re.match(pat, str)` / `re.fullmatch(pat, str)` / `re.search(pat, str)`.
        if leaf == "preg_match"
            || (matches!(leaf, "match" | "fullmatch" | "search")
                && (full.starts_with("re.") || full.contains(".re.")))
        {
            let mut pat = arg_vals.first()?.str_dom.exact_lit.clone()?;
            if leaf == "fullmatch" && !pat.starts_with('^') && !pat.starts_with("\\A") {
                pat = format!("^{pat}$");
            }
            if let Some(Operand::Copy(subj)) = args.get(1) {
                return Some(PredOrigin::RegexMatch {
                    place: subj.clone(),
                    pattern: pat,
                    negated: false,
                });
            }
            return None;
        }

        // C# `Regex.IsMatch(str, pat)`
        if leaf == "ismatch" && (full.contains("regex") || args.len() >= 2) {
            if args.len() >= 2 {
                let pat = arg_vals.get(1)?.str_dom.exact_lit.clone()?;
                if let Some(Operand::Copy(subj)) = args.first() {
                    return Some(PredOrigin::RegexMatch {
                        place: subj.clone(),
                        pattern: pat,
                        negated: false,
                    });
                }
            } else if let Callee::Method { receiver, .. } = callee {
                let rv = self.eval_operand(receiver, state, span).0;
                let pat = rv.regex_pat?;
                if let Some(Operand::Copy(subj)) = args.first() {
                    return Some(PredOrigin::RegexMatch {
                        place: subj.clone(),
                        pattern: pat,
                        negated: false,
                    });
                }
            }
            return None;
        }

        // Java/Kotlin `str.matches(pat)` (implicitly full-string anchored!).
        if leaf == "matches"
            && let Callee::Method {
                receiver: Operand::Copy(subj),
                ..
            } = callee
            && let Some(pat_raw) = arg_vals.first().and_then(|v| v.str_dom.exact_lit.clone())
        {
            let pat = if pat_raw.starts_with('^') || pat_raw.starts_with("\\A") {
                pat_raw
            } else {
                format!("^{pat_raw}$")
            };
            return Some(PredOrigin::RegexMatch {
                place: subj.clone(),
                pattern: pat,
                negated: false,
            });
        }

        // JS/TS `regex.test(str)`
        if leaf == "test"
            && let Callee::Method { receiver, .. } = callee
        {
            let rv = self.eval_operand(receiver, state, span).0;
            let pat = rv.regex_pat.or(rv.str_dom.exact_lit)?;
            if let Some(Operand::Copy(subj)) = args.first() {
                return Some(PredOrigin::RegexMatch {
                    place: subj.clone(),
                    pattern: pat,
                    negated: false,
                });
            }
        }

        None
    }

    pub(super) fn extract_regex_pattern(
        &self,
        arg_op: &Operand,
        arg_val: &MirVal,
        state: &ExecState,
        span: (u32, u32),
    ) -> Option<String> {
        if let Some(p) = &arg_val.regex_pat {
            return Some(p.clone());
        }
        if let Some(ptr) = &arg_val.ptr {
            if let Some(aliased) = state.addr_aliases.get(&ptr.region) {
                let (av, _) = self.read_place_exec(aliased, state, span);
                if let Some(p) = av.regex_pat {
                    return Some(p);
                }
            }
            if let Some(reg) = state.mir.regions.get(ptr.region.index())
                && let Some(elem) = reg.read_elem(&ptr.offset_elems)
                && let Some(p) = elem.regex_pat
            {
                return Some(p);
            }
        }
        if let Operand::Copy(place) = arg_op {
            let (v, _) = self.read_place_exec(place, state, span);
            if let Some(p) = v.regex_pat {
                return Some(p);
            }
        }
        None
    }

    pub(super) fn try_exec_string_replace(
        &self,
        leaf: &str,
        full: &str,
        callee: &Callee,
        arg_vals: &[MirVal],
        state: &ExecState,
        span: (u32, u32),
    ) -> Option<MirVal> {
        let lang = self.module.language;
        match leaf {
            "replace" | "replaceall" | "gsub" | "sub" => {
                // `re.sub(pat, repl, subj)`
                if leaf == "sub" && (full.starts_with("re.") || full.contains(".re.")) {
                    let pat = arg_vals.first()?.str_dom.exact_lit.as_deref()?;
                    let repl = arg_vals.get(1)?.str_dom.exact_lit.as_deref()?;
                    let mut subj = arg_vals.get(2)?.clone();
                    if repl.is_empty()
                        && let Some(cs) = charset_for_regex_strip_for_lang(pat, lang, false)
                    {
                        subj.str_dom.intersect_charset(cs);
                    }
                    return Some(subj);
                }
                let Callee::Method { receiver, .. } = callee else {
                    return None;
                };
                let mut subj = self.eval_operand(receiver, state, span).0;
                let needle_val = arg_vals.first()?;
                let repl = arg_vals.get(1)?.str_dom.exact_lit.as_deref().unwrap_or("");
                if repl.is_empty() {
                    if let Some(ref pat) = needle_val.regex_pat {
                        let req_global = leaf == "replace" || leaf == "sub";
                        if let Some(cs) = charset_for_regex_strip_for_lang(pat, lang, req_global) {
                            subj.str_dom.intersect_charset(cs);
                        }
                    } else if let Some(ref needle) = needle_val.str_dom.exact_lit {
                        if leaf == "replaceall" {
                            if let Some(cs) = charset_for_regex_strip_for_lang(needle, lang, false)
                            {
                                subj.str_dom.intersect_charset(cs);
                            }
                        } else if let Some(cs) = charset_for_removed_substring(needle) {
                            subj.str_dom.intersect_charset(cs);
                        }
                    }
                }
                Some(subj)
            }
            "str_replace" | "preg_replace" => {
                let mut subj = arg_vals.get(2)?.clone();
                let repl = arg_vals.get(1)?.str_dom.exact_lit.as_deref().unwrap_or("");
                if repl.is_empty() {
                    if leaf == "preg_replace" {
                        if let Some(ref pat) = arg_vals.first()?.str_dom.exact_lit
                            && let Some(cs) = charset_for_regex_strip_for_lang(pat, lang, false)
                        {
                            subj.str_dom.intersect_charset(cs);
                        }
                    } else if let Some(needle_v) = arg_vals.first() {
                        if let Some(ref lit) = needle_v.str_dom.exact_lit
                            && let Some(cs) = charset_for_removed_substring(lit)
                        {
                            subj.str_dom.intersect_charset(cs);
                        } else if let Some(ptr) = &needle_v.ptr
                            && let Some(reg) = state.mir.regions.get(ptr.region.index())
                        {
                            for elem in reg.elems.values() {
                                if let Some(ref lit) = elem.str_dom.exact_lit
                                    && let Some(cs) = charset_for_removed_substring(lit)
                                {
                                    subj.str_dom.intersect_charset(cs);
                                }
                            }
                        }
                    }
                }
                Some(subj)
            }
            _ => None,
        }
    }
}
