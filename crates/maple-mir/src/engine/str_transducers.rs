//! Universal string-to-container split, PHP `array_keys`/`array_values` & `str_replace`
//! character-transducer abstract interpretation, and PHP `filter_var` charset narrowing.

use maple_abi::{ALL_INJECTION_HAZ, BIT_HTTP_PARAM, HAZ_LDAPI, MapleCharSet128 as Cs};
use maple_dataflow::charset::unescape_literal_bytes;

use crate::ir::{AllocKind, Callee, MirType, Operand, Place};
use crate::state::val::ChannelKind;
use crate::state::{
    InitState, MirVal, NumInterval, PredOrigin, PtrVal, RegionLife, StrDomain, StrPiece,
};

use super::exec::ExecState;
use super::helpers::{i64_type, u64_type};
use super::{CallCtx, FnAnalyzer};

type FvSpec = (Cs, bool, bool, Option<&'static str>);

/// Exact PHP-spec `(charset, clears_all, bs_quotes, validate_regex)` for `filter_var`.
pub(super) fn php_filter_var_charset(flag: &str, no_q: bool) -> Option<FvSpec> {
    let k = flag.trim().trim_start_matches('\\').to_ascii_uppercase();
    let suf = k.strip_prefix("FILTER_")?;
    let u = |a: Cs, b: &[u8]| a.union(Cs::from_bytes(b));
    let (d, a, h) = (Cs::digits(), Cs::alnum(), Cs::hex());
    let re = |p| suf.starts_with("VAL").then_some(p);
    let html = Cs::after_html_escape();
    let ctrl = Cs::from_range(0, 32).with_byte(127);
    let sq = Cs::ALL.difference(Cs::from_bytes(if no_q { b"<>" } else { b"<>\"'" }));
    let sql = Cs::after_sql_escape();
    let re_em = Some(r"\A[a-zA-Z0-9!#$%&'*+/=?^_`{|}~@.-]+\z");
    let (ri, rf) = (re(r"\A[+-]?[0-9]+\z"), re(r"\A[+-]?[0-9.eE,]+\z"));
    Some(match suf {
        "SANITIZE_NUMBER_INT" | "VALIDATE_INT" => (u(d, b"+-"), true, false, ri),
        "SANITIZE_NUMBER_FLOAT" | "VALIDATE_FLOAT" => (u(d, b"+-.eE,"), true, false, rf),
        "VALIDATE_BOOLEAN" | "VALIDATE_BOOL" => (a, true, false, Some(r"\A[a-zA-Z0-9]+\z")),
        "VALIDATE_IP" => (u(h, b".:"), false, false, Some(r"\A[0-9a-fA-F.:]+\z")),
        "VALIDATE_MAC" => (u(h, b":-."), false, false, Some(r"\A[0-9a-fA-F:.-]+\z")),
        "VALIDATE_DOMAIN" => (u(a, b".-"), false, false, Some(r"\A[a-zA-Z0-9.-]+\z")),
        "SANITIZE_EMAIL" => (u(a, b"!#$%&'*+-=?^_`{|}~@.[]"), false, false, None),
        "VALIDATE_EMAIL" => (u(a, b"!#$%&'*+-/=?^_`{|}~@."), false, false, re_em),
        "SANITIZE_FULL_SPECIAL_CHARS" => (html, false, false, None),
        "SANITIZE_SPECIAL_CHARS" => (html.difference(Cs::from_range(0, 31)), false, false, None),
        "SANITIZE_ENCODED" => (Cs::urlencoded_alphabet(), false, false, None),
        "SANITIZE_URL" | "VALIDATE_URL" => (Cs::ALL.difference(ctrl), false, false, None),
        "SANITIZE_ADD_SLASHES" | "SANITIZE_MAGIC_QUOTES" => (sql, false, true, None),
        "SANITIZE_STRING" | "SANITIZE_STRIPPED" => (sq, false, false, None),
        _ => return None,
    })
}

/// Computes `(removed_bytes, clears_ldap)` for `s[i] -> r[i]` character transducers.
pub(super) fn compute_transducer_effect(s: &[String], r: &[String], ci: bool) -> (Cs, bool) {
    let (mut rem, mut has_5c) = (Cs::EMPTY, false);
    for (k, v) in s.iter().zip(r) {
        let u = unescape_literal_bytes(k);
        if u.len() != 1 || u[0] >= 128 {
            continue;
        }
        let c = u[0];
        has_5c |= c == b'\\' && v.eq_ignore_ascii_case("\\5c");
        let eq = |x: u8| x == c || (ci && x.is_ascii_alphabetic() && x.eq_ignore_ascii_case(&c));
        if !r.iter().any(|rep| rep.bytes().any(eq)) {
            rem = rem.with_byte(c);
            if ci && c.is_ascii_alphabetic() {
                rem = rem.with_byte(c ^ 32);
            }
        }
    }
    let hex_ok = r.iter().all(|v| {
        let mut sp = v.as_bytes().split(|&b| b == b'\\').skip(1);
        sp.all(|g| g.len() >= 2 && g[0].is_ascii_hexdigit() && g[1].is_ascii_hexdigit())
    });
    let ok = b"*()\0".iter().all(|&b| rem.contains_byte(b));
    (rem, ok && (rem.contains_byte(b'\\') || (has_5c && hex_ok)))
}

impl<'a> FnAnalyzer<'a> {
    pub(super) fn try_exec_str_transducer(
        &mut self,
        leaf: &str,
        full: &str,
        call: &CallCtx<'_>,
        state: &mut ExecState,
    ) -> bool {
        let (lang, av) = (self.module.language, call.arg_vals);
        let php = matches!(lang, "php" | "php_only");

        // 0. C++ `std::string(ptr)` / `push_back(ch)` / `append(...)` / `c_str()` / `data()`.
        if matches!(lang, "c" | "cpp") && self.try_exec_cpp_string(leaf, full, call, state) {
            return true;
        }
        // 0b. JSON parsers (`json.loads`, `JSON.parse`, `serde_json::from_str`, `json_decode`,
        //     `json.Unmarshal`) & string/bytes decoders (`b'...'.decode(...)`, `str(x)`, `String(x)`).
        if self.try_exec_json_and_decode(lang, leaf, full, call, state) {
            return true;
        }

        // 1. PHP `array_keys` / `array_values` (deterministic sorted key-value parity).
        if php && matches!(leaf, "array_keys" | "array_values") {
            let keys = leaf == "array_keys";
            let Some(src) = av.first().and_then(|v| reg_of(v, state)).cloned() else {
                return false;
            };
            let mut items = Vec::new();
            if !src.fields.is_empty() {
                let mut ks: Vec<_> = src.fields.keys().filter(|k| !k.starts_with("__")).collect();
                ks.sort();
                for k in ks {
                    items.push(if keys {
                        MirVal::from_string(k.clone())
                    } else {
                        src.fields[k].clone()
                    });
                }
            } else {
                let mut ks: Vec<i64> = src.elems.keys().copied().collect();
                ks.sort_unstable();
                for k in ks {
                    items.push(if keys {
                        MirVal::from_int(i128::from(k), i64_type())
                    } else {
                        src.elems[&k].clone()
                    });
                }
            }
            let fb = (items.is_empty() && !keys)
                .then(|| src.any_elem.map(|b| *b))
                .flatten();
            self.write_arr(call, items, fb, state);
            return true;
        }

        // 2. Character-transducer `str_replace` / `str_ireplace`.
        if matches!(leaf, "str_replace" | "str_ireplace") && av.len() >= 3 {
            let mut dom = state.mir.resolve_str_domain(&av[2]);
            dom.exact_lit = None;
            let rdom = state.mir.resolve_str_domain(&av[1]);
            if rdom.is_tainted() {
                dom = dom.join(&rdom);
            }
            if let Some(ks) = extract_const_strings(&av[0], state) {
                let rs = rdom.exact_lit.map(|x| vec![x; ks.len()]).or_else(|| {
                    let mut v = extract_const_strings(&av[1], state)?;
                    v.resize(ks.len(), String::new());
                    Some(v)
                });
                if let Some(rs) = rs {
                    let (rem, ldap) = compute_transducer_effect(&ks, &rs, leaf == "str_ireplace");
                    if !rem.is_empty() {
                        dom.intersect_charset(Cs::ALL.difference(rem));
                    }
                    if ldap {
                        clear_hazards(&mut dom, HAZ_LDAPI);
                    }
                }
            }
            self.put_str(call, (dom, None), av[2].num.external, state);
            return true;
        }

        // 3. PHP `filter_var($val, $flag)` RFC character-class transformer.
        if php && leaf == "filter_var" && !av.is_empty() {
            let mut dom = state.mir.resolve_str_domain(&av[0]);
            let arg_p = |i: usize| call.args.get(i).and_then(|o| self.operand_expr_path(o));
            let flag = arg_p(1).or_else(|| state.mir.resolve_str_domain(av.get(1)?).exact_lit);
            let no_q =
                arg_p(2).is_some_and(|p| p.to_ascii_uppercase().contains("NO_ENCODE_QUOTES"));
            let mut pred = None;
            if let Some((cs, all, bsq, pat)) = flag
                .as_deref()
                .and_then(|f| php_filter_var_charset(f, no_q))
            {
                dom.intersect_charset(cs);
                dom.backslash_escaped_quotes |= bsq;
                if all {
                    clear_hazards(&mut dom, ALL_INJECTION_HAZ);
                }
                if let (Some(pat), Some(Operand::Copy(p))) = (pat, call.args.first()) {
                    pred = Some(PredOrigin::RegexMatch {
                        place: p.clone(),
                        pattern: pat.into(),
                        negated: false,
                    });
                }
            }
            self.put_str(call, (dom, pred), av[0].num.external, state);
            return true;
        }

        // 4. Universal string-join (`sep.join`, `arr.join`, `String.join`, `strings.Join`, `implode`).
        let is_gs = full.starts_with("strings.") || full.contains(".strings.");
        let is_path = full.contains("path") || full.contains("file.") || lang == "rust";
        if matches!(leaf, "join" | "implode") && !is_path {
            let rv;
            let (sep_opt, def, items): (Option<&MirVal>, &str, &[MirVal]) = match lang {
                _ if php && !av.is_empty() => match av.len() {
                    1 => (None, "", &av[..1]),
                    _ if av[0].ptr.is_some() && av[1].ptr.is_none() => (Some(&av[1]), "", &av[..1]),
                    _ => (Some(&av[0]), "", &av[1..2]),
                },
                _ if leaf == "join" && is_gs && av.len() >= 2 => (Some(&av[1]), "", &av[..1]),
                "java" | "kotlin" | "csharp" if leaf == "join" && av.len() >= 2 => {
                    (Some(&av[0]), "", &av[1..])
                }
                "python" | "javascript" | "typescript" | "ruby"
                    if leaf == "join"
                        && let Callee::Method { receiver, .. } = call.callee =>
                {
                    rv = self.eval_operand(receiver, state, call.span).0;
                    match lang {
                        "python" if av.len() == 1 => (Some(&rv), "", &av[..1]),
                        "python" => return false,
                        "ruby" => (av.first(), "", std::slice::from_ref(&rv)),
                        _ => (av.first(), ",", std::slice::from_ref(&rv)),
                    }
                }
                _ => return false,
            };
            let sep = sep_opt
                .map(|s| state.mir.resolve_str_domain(s))
                .unwrap_or_else(|| StrDomain::constant(def));
            let dom = eval_join_domain(items, &sep, state);
            let ext =
                items.iter().any(|v| v.num.external) || sep_opt.is_some_and(|s| s.num.external);
            self.put_str(call, (dom, None), ext, state);
            return true;
        }

        // 4b. String-partition 3-tuples: Go `strings.Cut(s, sep)` -> `(before, after, found)` and
        //     Python `s.partition(sep)` / `s.rpartition(sep)` -> `(head, sep, tail)`.
        if (lang == "go" && leaf == "cut" && is_gs && av.len() >= 2)
            || (lang == "python"
                && matches!(leaf, "partition" | "rpartition")
                && av.len() == 1
                && matches!(call.callee, Callee::Method { .. }))
        {
            let rv_p;
            let (subj, sep, right, py_part) = if lang == "go" {
                (&av[0], &av[1], false, false)
            } else if let Callee::Method { receiver, .. } = call.callee {
                rv_p = self.eval_operand(receiver, state, call.span).0;
                (&rv_p, &av[0], leaf == "rpartition", true)
            } else {
                return false;
            };
            let (a, b, ok) = eval_partition_tuple(subj, sep, right, &state.mir);
            let tuple = if py_part {
                vec![a, sep.join(&MirVal::from_string("")), b]
            } else {
                vec![a, b, ok]
            };
            self.write_arr(call, tuple, None, state);
            return true;
        }

        // 5. Universal string-to-array split (`split`, `Split`, `explode`, `preg_split`, `strings.Split`).
        let rv_owned;
        let is_re = full.starts_with("re.") || full.contains(".re.");
        let (subj, dv, rx, lim) = match leaf {
            "explode" | "preg_split" if php && av.len() >= 2 => {
                (&av[1], Some(&av[0]), leaf == "preg_split", av.len() >= 3)
            }
            "split" if is_re && av.len() >= 2 => (&av[1], Some(&av[0]), true, av.len() >= 3),
            "split" | "splitn" | "splitafter" | "fields" if is_gs && !av.is_empty() => (
                &av[0],
                (leaf == "split").then(|| av.get(1)).flatten(),
                false,
                leaf != "split",
            ),
            "split" | "rsplit" | "splitlines" | "split_whitespace" | "lines" => {
                let Callee::Method { receiver, .. } = call.callee else {
                    return false;
                };
                rv_owned = self.eval_operand(receiver, state, call.span).0;
                let hd = matches!(leaf, "split" | "rsplit");
                let d = hd.then(|| av.first()).flatten();
                let rx = (matches!(lang, "java" | "kotlin") && leaf == "split")
                    || d.is_some_and(|x| x.regex_pat.is_some());
                (&rv_owned, d, rx, hd && av.len() >= 2)
            }
            _ => return false,
        };
        let mut dom = state.mir.resolve_str_domain(subj);
        (dom.exact_lit, dom.allowlist) = (None, None);
        if matches!(leaf, "splitlines" | "lines" | "split_whitespace" | "fields") {
            let ws: &[&str] = match leaf {
                "split_whitespace" | "fields" => &["\n", "\r", " ", "\t"],
                _ => &["\n", "\r"],
            };
            ws.iter().for_each(|&w| dom.exclude_substring(w.into()));
        }
        if !lim && let Some(v) = dv {
            let ch = v.num.exact_val().filter(|&c| (1..=127).contains(&c));
            let lit = v.str_dom.exact_lit.clone().filter(|s| !s.is_empty());
            if let Some(d) = lit.or_else(|| ch.map(|c| (c as u8 as char).to_string())) {
                let b = d.as_bytes();
                if !rx || (b.len() == 1 && b[0] < 128 && !b".^$|()[]{}+*?\\".contains(&b[0])) {
                    dom.exclude_substring(d);
                }
            }
        }
        let mut elem = MirVal::unknown(MirType::Str);
        (elem.num.external, elem.str_dom) = (subj.num.external || dom.source_bits != 0, dom);
        self.write_arr(call, Vec::new(), Some(elem), state);
        true
    }

    fn put_str(
        &self,
        c: &CallCtx<'_>,
        dp: (StrDomain, Option<PredOrigin>),
        ex: bool,
        s: &mut ExecState,
    ) {
        let Some(id) = c.dest else { return };
        let mut out = MirVal::unknown(MirType::Str);
        out.num.external = ex || dp.0.source_bits != 0;
        (out.str_dom, out.pred_origin) = dp;
        let _ = s
            .mir
            .write_place(&Place::Local(id), out, c.span, self.module);
    }

    fn write_arr(&self, c: &CallCtx<'_>, v: Vec<MirVal>, any: Option<MirVal>, s: &mut ExecState) {
        let cap = (!v.is_empty()).then(|| NumInterval::exact(v.len() as i128, u64_type()));
        let (Some(id), m) = (c.dest, &mut s.mir) else {
            return;
        };
        let Some(rid) = m.alloc_region(AllocKind::Object, 1, cap, None, None, c.span) else {
            return;
        };
        let reg = &mut m.regions[rid.index()];
        for (i, it) in v.into_iter().enumerate() {
            reg.write_elem(&NumInterval::exact(i as i128, i64_type()), it);
        }
        (reg.any_elem, reg.life, reg.init) =
            (any.map(Box::new), RegionLife::Alive, InitState::Init);
        let mut out = MirVal::from_ptr(PtrVal::new(rid), MirType::Aggregate);
        (out.may_be_null, out.definitely_null) = (false, false);
        let _ = m.write_place(&Place::Local(id), out, c.span, self.module);
    }

    fn try_exec_cpp_string(
        &mut self,
        leaf: &str,
        full: &str,
        call: &CallCtx<'_>,
        s: &mut ExecState,
    ) -> bool {
        let (av, sp) = (call.arg_vals, call.span);
        let rc = match call.callee {
            Callee::Method { receiver, .. } => Some(receiver),
            _ => None,
        };
        if matches!(leaf, "string" | "wstring")
            && (rc.is_none()
                || full.starts_with("std.")
                || full.contains("std::string")
                || full.contains("std.string")
                || call.is_new)
        {
            let mut o = av
                .first()
                .map_or_else(|| MirVal::from_string(""), |a| str_resolved_copy(a, &s.mir));
            (o.ty, o.may_be_null, o.definitely_null, o.init) =
                (MirType::Str, false, false, InitState::Init);
            if call.is_new
                && let Some(Operand::Copy(rp)) = rc
            {
                let _ = self.write_place_exec(rp, o.clone(), sp, s);
            }
            if let Some(d) = call.dest {
                let _ = s.mir.write_place(&Place::Local(d), o, sp, self.module);
            }
            return true;
        }
        let Some(op) = rc else {
            return false;
        };
        if matches!(leaf, "c_str" | "data") && av.is_empty() {
            let mut o = str_resolved_copy(&self.eval_operand(op, s, sp).0, &s.mir);
            (o.may_be_null, o.definitely_null, o.init) = (false, false, InitState::Init);
            if let Some(d) = call.dest {
                let _ = s.mir.write_place(&Place::Local(d), o, sp, self.module);
            }
            return true;
        }
        if matches!(leaf, "push_back" | "append") && !av.is_empty() {
            let mut rv = self.eval_operand(op, s, sp).0;
            let src = if leaf == "append" && av.len() >= 2 && av[0].ty.is_int() {
                &av[1]
            } else {
                &av[0]
            };
            let (rd, ad) = (s.mir.resolve_str_domain(&rv), s.mir.resolve_str_domain(src));
            let nd = if rd.is_unpopulated_clean() || rd.exact_lit.as_deref() == Some("") {
                ad
            } else {
                StrDomain::concat(&[rd, ad])
            };
            rv.num.external = rv.num.external || src.num.external || nd.source_bits != 0;
            (rv.str_dom, rv.init) = (nd.clone(), InitState::Init);
            if let Some(p) = &rv.ptr
                && p.region.index() < s.mir.regions.len()
            {
                if nd.is_tainted() || nd.exact_lit.is_some() {
                    s.mir.taint_region_str(p.region, nd, false);
                }
                if leaf == "push_back" && !matches!(rv.ty, MirType::Str) {
                    let r = &mut s.mir.regions[p.region.index()];
                    let k = r.elems.keys().copied().max().map_or(0, |m| m + 1);
                    r.write_elem(
                        &NumInterval::exact(i128::from(k), i64_type()),
                        av[0].clone(),
                    );
                }
            }
            if let Operand::Copy(rp) = op {
                let _ = self.write_place_exec(rp, rv.clone(), sp, s);
            }
            if let Some(d) = call.dest {
                let _ = s.mir.write_place(&Place::Local(d), rv, sp, self.module);
            }
            return true;
        }
        false
    }

    fn try_exec_json_and_decode(
        &mut self,
        lang: &str,
        leaf: &str,
        full: &str,
        call: &CallCtx<'_>,
        s: &mut ExecState,
    ) -> bool {
        let (av, sp) = (call.arg_vals, call.span);
        let has_json = full.contains("json");
        let is_json = (lang == "python" && matches!(leaf, "loads" | "load") && has_json)
            || (matches!(lang, "javascript" | "typescript") && leaf == "parse" && has_json)
            || (lang == "rust"
                && matches!(leaf, "from_str" | "from_slice" | "from_reader")
                && full.contains("serde_json"))
            || (matches!(lang, "php" | "php_only") && leaf == "json_decode")
            || (lang == "go" && leaf == "unmarshal" && has_json);
        if is_json && let Some(a0) = av.first() {
            let dom = s.mir.resolve_str_domain(a0);
            let tainted =
                dom.source_bits != 0 || a0.num.external || a0.channel == ChannelKind::InputHttp;
            let out = if let Some(id) = s.mir.alloc_region(
                AllocKind::Object,
                1,
                None,
                None,
                Some("JsonObject".into()),
                sp,
            ) {
                let r = &mut s.mir.regions[id.index()];
                (r.life, r.init) = (RegionLife::Alive, InitState::Init);
                let mut o = MirVal::from_ptr(PtrVal::new(id), MirType::Aggregate);
                (o.may_be_null, o.definitely_null) = (false, false);
                if tainted {
                    let src = if dom.source_bits != 0 {
                        dom.source_bits
                    } else {
                        BIT_HTTP_PARAM
                    };
                    let mut el = MirVal::tainted_str(
                        src,
                        ALL_INJECTION_HAZ,
                        None,
                        dom.origin_span.or(Some(sp)),
                    )
                    .with_channel(a0.channel);
                    el.num.external = true;
                    r.any_elem = Some(Box::new(el.clone()));
                    (o.str_dom, o.num.external, o.channel) = (el.str_dom, true, a0.channel);
                }
                o
            } else {
                MirVal::unknown(MirType::Aggregate)
            };
            if lang == "go" && leaf == "unmarshal" && call.args.len() >= 2 {
                self.write_out_arg(&call.args[1], av.get(1), out, s, sp);
                if let Some(d) = call.dest {
                    let mut err = MirVal::unknown(MirType::Aggregate);
                    err.may_be_null = true;
                    let _ = s.mir.write_place(&Place::Local(d), err, sp, self.module);
                }
            } else if let Some(d) = call.dest {
                let _ = s.mir.write_place(&Place::Local(d), out, sp, self.module);
            }
            return true;
        }
        let py_dec = lang == "python"
            && leaf == "decode"
            && matches!(call.callee, Callee::Method { .. })
            && !full.contains("base64");
        let str_cast = !call.is_new
            && av.len() == 1
            && matches!(call.callee, Callee::Direct(_))
            && ((lang == "python" && leaf == "str")
                || (matches!(lang, "javascript" | "typescript") && leaf == "string"));
        if py_dec || str_cast {
            let src = if py_dec && let Callee::Method { receiver, .. } = call.callee {
                self.eval_operand(receiver, s, sp).0
            } else {
                av[0].clone()
            };
            let mut o = str_resolved_copy(&src, &s.mir);
            o.ty = MirType::Str;
            if let Some(d) = call.dest {
                let _ = s.mir.write_place(&Place::Local(d), o, sp, self.module);
            }
            return true;
        }
        false
    }
}

fn str_resolved_copy(v: &MirVal, mir: &crate::state::MirState) -> MirVal {
    let dom = mir.resolve_str_domain(v);
    let mut o = v.clone();
    (o.num.external, o.str_dom) = (v.num.external || dom.source_bits != 0, dom);
    o
}

fn eval_partition_tuple(
    subj: &MirVal,
    sep: &MirVal,
    right: bool,
    mir: &crate::state::MirState,
) -> (MirVal, MirVal, MirVal) {
    let (sdom, ddom) = (mir.resolve_str_domain(subj), mir.resolve_str_domain(sep));
    if sdom.source_bits == 0
        && ddom.source_bits == 0
        && let (Some(sl), Some(dl)) = (&sdom.exact_lit, &ddom.exact_lit)
        && !dl.is_empty()
    {
        let hit = if right {
            sl.rsplit_once(dl.as_str())
        } else {
            sl.split_once(dl.as_str())
        };
        return match hit {
            Some((a, b)) => (
                MirVal::from_string(a),
                MirVal::from_string(b),
                MirVal::from_bool(true),
            ),
            None => (
                MirVal::from_string(sl.clone()),
                MirVal::from_string(""),
                MirVal::from_bool(false),
            ),
        };
    }
    let mut base = sdom;
    (base.exact_lit, base.allowlist) = (None, None);
    let (mut a, mut b) = (base.clone(), base);
    if let Some(dl) = ddom.exact_lit.filter(|x| !x.is_empty()) {
        if right {
            b.exclude_substring(dl);
        } else {
            a.exclude_substring(dl);
        }
    }
    let mk = |d: StrDomain| {
        let mut v = MirVal::unknown(MirType::Str).with_channel(subj.channel);
        (v.num.external, v.str_dom) = (subj.num.external || d.source_bits != 0, d);
        v
    };
    let mut ok = MirVal::unknown(MirType::Bool);
    ok.str_dom = StrDomain::numeric_clean();
    (mk(a), mk(b), ok)
}

fn reg_of<'s>(v: &MirVal, s: &'s ExecState) -> Option<&'s crate::state::MemoryRegion> {
    s.mir.regions.get(v.ptr.as_ref()?.region.index())
}

fn eval_join_domain(items: &[MirVal], sep: &StrDomain, s: &ExecState) -> StrDomain {
    let rsd = |v: &MirVal| s.mir.resolve_str_domain(v);
    let mut seq = (items.len() > 1).then(|| items.iter().map(rsd).collect::<Vec<_>>());
    let mut dom = rsd(&items[0]);
    if seq.is_none()
        && let Some(r) =
            reg_of(&items[0], s).filter(|r| !r.elems.is_empty() || r.any_elem.is_some())
    {
        let mut ks: Vec<i64> = r.elems.keys().copied().collect();
        ks.sort_unstable();
        if r.any_elem.is_none() {
            seq = Some(ks.iter().map(|k| rsd(&r.elems[k])).collect());
        } else {
            let mut acc = r.any_elem.as_deref().map(rsd);
            for d in ks.into_iter().map(|k| rsd(&r.elems[&k])) {
                acc = Some(acc.map_or(d.clone(), |p| p.join(&d)));
            }
            dom = acc.unwrap_or_else(StrDomain::unknown_clean);
        }
    }
    if let Some(elems) = seq {
        let mut out = Vec::with_capacity(elems.len() * 2);
        for (i, d) in elems.into_iter().enumerate() {
            if i > 0 && sep.exact_lit.as_deref() != Some("") {
                out.push(sep.clone());
            }
            out.push(d);
        }
        return StrDomain::concat(&out);
    }
    (dom.exact_lit, dom.allowlist) = (None, None);
    if sep.source_bits != 0 {
        dom = dom.join(sep);
    }
    let cs = match sep.exact_lit.as_deref() {
        Some(t) => Cs::from_bytes(t.as_bytes()),
        None => sep.charset,
    };
    if !cs.is_empty() {
        dom.charset = dom.charset.union(cs);
        let ok = |e: &String| !e.bytes().any(|b| cs.contains_byte(b));
        dom.excluded_substrings.retain(ok);
        for p in &mut dom.pieces {
            if let StrPiece::Hole {
                charset: c,
                excluded_substrings: ex,
                ..
            } = p
            {
                (*c, ()) = (c.union(cs), ex.retain(ok));
            }
        }
    }
    dom
}

fn clear_hazards(dom: &mut StrDomain, mask: u64) {
    dom.hazards &= !mask;
    for p in &mut dom.pieces {
        if let StrPiece::Hole { hazards, .. } = p {
            *hazards &= !mask;
        }
    }
}

fn extract_const_strings(val: &MirVal, state: &ExecState) -> Option<Vec<String>> {
    if let Some(lit) = state.mir.resolve_str_domain(val).exact_lit {
        return Some(vec![lit]);
    }
    let reg = reg_of(val, state)?;
    let mut keys: Vec<i64> = reg.elems.keys().copied().collect();
    keys.sort_unstable();
    let mut out = Vec::with_capacity(keys.len());
    for k in keys {
        let ev = reg.elems.get(&k).filter(|e| e.str_dom.source_bits == 0)?;
        out.push(ev.str_dom.exact_lit.clone()?);
    }
    (!out.is_empty()).then_some(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::engine::{
        RULE_CMDI, RULE_INT_OVERFLOW, RULE_OOB_READ, RULE_RESOURCE_EXHAUSTION,
        RULE_UNCONTROLLED_ALLOC, RULE_XSS, analyze_workspace_mir, lower_file_to_mir,
    };

    fn scan(lang: &'static str, src: &str) -> Vec<u32> {
        let mut p = ironoak::Parser::new(ironoak::Language::by_name(lang).expect("lang"));
        let m = lower_file_to_mir(0, lang, "s", &p.parse(src).expect("parse"), src);
        let r = analyze_workspace_mir(&[m], &[None], 1);
        r.findings.into_iter().map(|f| f.rule_id).collect()
    }

    #[test]
    fn transducers_filter_var_split_join_cap_and_random() {
        let ks: Vec<String> = ["\\", "*", "(", ")", "\0"].map(String::from).into();
        let vs: Vec<String> = ["\\5c", "\\2a", "\\28", "\\29", "\\00"]
            .map(String::from)
            .into();
        let (rem, ldap) = compute_transducer_effect(&ks, &vs, false);
        assert!(ldap && rem.contains_byte(b'*'));
        assert!(!compute_transducer_effect(&ks[..3], &vs[..3], false).1);
        let (em, all, _, _) = php_filter_var_charset("FILTER_SANITIZE_EMAIL", false).unwrap();
        assert!(!all && !em.contains_byte(b'<') && em.contains_byte(b'\''));
        let (_, vi, _, _) = php_filter_var_charset("FILTER_VALIDATE_INT", false).unwrap();
        assert!(vi && php_filter_var_charset("FILTER_UNSAFE_RAW", false).is_none());
        let has = |l, s, r| scan(l, s).contains(&r);
        let j = "class A{void f(HttpServletRequest req,HttpServletResponse res)throws Exception{String d=req.getParameter(\"n\");String[] ns=d.split(\"-\");for(int i=0;i<ns.length;i++){res.getWriter().println(ns[i]);}}}";
        let jf = scan("java", j);
        assert!(jf.contains(&RULE_XSS) && !jf.contains(&RULE_OOB_READ));
        assert!(!jf.contains(&RULE_RESOURCE_EXHAUSTION));
        let p1 = "<?php $t=$_GET['e'];$s=filter_var($t,FILTER_SANITIZE_EMAIL);if(filter_var($s,FILTER_VALIDATE_EMAIL)){$t=$s;}else{$t='';}system(\"mail '$t'\");?>";
        let p2 = "<?php $t=$_GET['e'];$s=filter_var($t,FILTER_SANITIZE_EMAIL);if(filter_var($s,FILTER_VALIDATE_EMAIL)){$t=$s;}else{$t='';}echo $t;?>";
        let p3 = "<?php $t=$_GET['u'];$m=array('\\\\'=>'\\5c','*'=>'\\2a','('=>'\\28',')'=>'\\29',\"\\x00\"=>'\\00');$s=str_replace(array_keys($m),array_values($m),$t);ldap_search($ds,'dc=x','(uid='.$s.')');?>";
        assert!(has("php", p1, RULE_CMDI) && !has("php", p2, RULE_XSS) && !has("php", p3, 8));
        let c1 = "class C{void F(){int n=int.Parse(Console.ReadLine());var a=new ArrayList(n);}}";
        let c2 = "class C{void F(){int n=int.Parse(Console.ReadLine());if(n>=0&&n<=100){var a=new ArrayList(n);}}}";
        let c3 = "class R{void F(){byte d=(byte)(new Random().Next(byte.MinValue,byte.MaxValue));byte r=(byte)(d*2);}}";
        assert!(has("csharp", c1, RULE_UNCONTROLLED_ALLOC));
        assert!(
            !has("csharp", c2, RULE_UNCONTROLLED_ALLOC) && has("csharp", c3, RULE_INT_OVERFLOW)
        );
        let py = "import os\ndef f(request):\n    s=' '.join(str(request.args['x']).split())\n    os.system(s)\n";
        let js = "function f(req,res){const s=req.query.q.split('-').join(',');res.send(s);}";
        let jv = "class A{void f(HttpServletRequest req,HttpServletResponse res)throws Exception{String[] a=req.getParameter(\"x\").split(\"-\");res.getWriter().println(String.join(\",\",a));}}";
        let cs = "class A{void F(HttpRequest req,HttpResponse res){string[] a=req.QueryString[\"x\"].Split(',');res.Write(string.Join(\",\",a));}}";
        let go = "package p\nimport (\"net/http\";\"strings\")\nfunc H(w http.ResponseWriter,r *http.Request){s:=strings.Join(strings.Split(r.URL.Query().Get(\"x\"),\"-\"),\",\");w.Write([]byte(s))}";
        let ph = "<?php $s=implode(',',explode('-',$_GET['x']));echo $s;?>";
        assert!(has("python", py, RULE_CMDI) && has("javascript", js, RULE_XSS));
        assert!(has("java", jv, RULE_XSS) && has("csharp", cs, RULE_XSS));
        assert!(has("go", go, RULE_XSS) && has("php", ph, RULE_XSS));
    }

    #[test]
    fn string_partition_cut_and_python_partition() {
        let has = |l, s, r| scan(l, s).contains(&r);
        let go_cut = "package p\nimport (\"net/http\";\"strings\")\nfunc H(w http.ResponseWriter,r *http.Request){a,b,_:=strings.Cut(r.URL.Query().Get(\"x\"),\":\");w.Write([]byte(\"<b>\"+a+b+\"</b>\"))}";
        let go_cut_safe = "package p\nimport (\"net/http\";\"strings\")\nfunc H(w http.ResponseWriter,r *http.Request){a,_,_:=strings.Cut(\"hello:world\",\":\");w.Write([]byte(\"<b>\"+a+\"</b>\"))}";
        let py_part = "import os\ndef f(request):\n    p=request.args.get('x').partition(':')\n    os.system(p[0])\n";
        let py_rpart = "import os\ndef f(request):\n    p=request.args.get('x').rpartition('/')\n    os.system(p[2])\n";
        assert!(has("go", go_cut, RULE_XSS) && !has("go", go_cut_safe, RULE_XSS));
        assert!(has("python", py_part, RULE_CMDI) && has("python", py_rpart, RULE_CMDI));

        let cpp_pb = "void f(std::string u){std::string d;size_t w=0;while(w<u.size()){d.push_back(u[w]);++w;}system(d.c_str());}";
        let cpp_ctor = "void g(const char *p){std::string s=std::string(p);system(s.data());}";
        let py_json = "import os, json\ndef f(request):\n    d = json.loads(request.body or b'{}')\n    os.system(d.get('cmd'))\n";
        let py_dec =
            "import os\ndef f(request):\n    s = request.body.decode('utf-8')\n    os.system(s)\n";
        let js_json = "async function f(req,res){const d=JSON.parse(req.body||'{}');res.status(200).send('<b>'+d.name+'</b>');}";
        let php_json = "<?php $d=json_decode($_POST['p'],true);system($d['c']);?>";
        assert!(has("cpp", cpp_pb, RULE_CMDI) && has("cpp", cpp_ctor, RULE_CMDI));
        assert!(has("python", py_json, RULE_CMDI) && has("python", py_dec, RULE_CMDI));
        assert!(has("javascript", js_json, RULE_XSS) && has("php", php_json, RULE_CMDI));
    }
}
