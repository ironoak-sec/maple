//! Cross-language value, container, iterator, StringBuilder, path/Command,
//! formatter, math (`abs`/`sqrt`), Base64, PHP `settype`/`shell_exec`,
//! deserializer, HTTP header dispatch, and numeric parser builtins.

use std::collections::HashMap;

use maple_abi::{ALL_INJECTION_HAZ, BIT_FILE_INPUT, BIT_IPC_NET, HAZ_CMDI, HAZ_DESER};
use maple_lower::catalog;
use maple_vm::oracle::SinkGrammar;
use maple_vm::smt::{CmpOp, LinearExpr, SmtAtom, SmtVar};

use crate::ir::{AllocKind, Callee, MirType, Operand, Place};
use crate::state::{FloatState, InitState, MirVal, NumInterval, PtrVal, StrDomain};

use super::exec::ExecState;
use super::helpers::{
    base64_decode_str, base64_encode_bytes, format_str_domain, i64_type,
    resolve_numeric_parser_type, unwrap_value_place,
};
use super::{
    CallCtx, FnAnalyzer, MAX_SAFE_ALLOC_BYTES, MirTraceStep, RULE_CMDI, RULE_DESER,
    RULE_RESOURCE_EXHAUSTION, ResolvedCalleeInfo, SinkCheckSpec,
};

impl<'a> FnAnalyzer<'a> {
    pub(super) fn try_exec_runtime_builtin(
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

        // 0. Loop iterator protocol (`__has_next__`, `__next__`) lowered from enhanced `for` / `for-in`.
        if leaf == "__has_next__" {
            if let Some(d) = dest {
                let mut ret = MirVal::unknown(MirType::Bool);
                ret.str_dom = StrDomain::numeric_clean();
                let _ = state
                    .mir
                    .write_place(&Place::Local(d), ret, span, self.module);
            }
            return true;
        }
        if leaf == "__next__" {
            if let Some(d) = dest {
                let mut elem_val = MirVal::unknown(MirType::Unknown);
                if let Callee::Method { receiver, .. } = callee {
                    let (rv, _) = self.eval_operand(receiver, state, span);
                    if let Some(ptr) = &rv.ptr
                        && let Some(reg) = state.mir.regions.get(ptr.region.index())
                    {
                        let mut acc: Option<MirVal> = None;
                        for ev in reg.elems.values() {
                            acc = Some(match acc {
                                None => ev.clone(),
                                Some(prev) => prev.join(ev),
                            });
                        }
                        if let Some(ref unk) = reg.any_elem {
                            acc = Some(match acc {
                                None => (**unk).clone(),
                                Some(prev) => prev.join(unk),
                            });
                        }
                        if let Some(v) = acc {
                            elem_val = v;
                        } else {
                            let rdom = state.mir.resolve_str_domain(&rv);
                            if rdom.source_bits != 0 {
                                let mut v = rv.clone();
                                v.str_dom = rdom;
                                elem_val = v;
                            }
                        }
                    } else if rv.str_dom.source_bits != 0 {
                        elem_val = rv;
                    }
                }
                let _ = state
                    .mir
                    .write_place(&Place::Local(d), elem_val, span, self.module);
            }
            return true;
        }

        // 0b. Filesystem path canonicalizers (`realpath`, `abspath`, `normpath`, `canonicalize`, `getCanonicalPath`, `GetFullPath`, `path.resolve`).
        if matches!(
            leaf.as_str(),
            "realpath"
                | "abspath"
                | "normpath"
                | "canonicalize"
                | "getcanonicalpath"
                | "getfullpath"
        ) || (leaf == "resolve"
            && (full.contains("path")
                || info
                    .recv_type_lower
                    .as_deref()
                    .is_some_and(|t| t.contains("path"))))
        {
            let mut out = if let Some(a0) = arg_vals.first() {
                a0.clone()
            } else if let Callee::Method { receiver, .. } = callee {
                self.eval_operand(receiver, state, span).0
            } else {
                MirVal::unknown(MirType::Str)
            };
            // Combine additional path arguments (e.g. `path.resolve(base, rel)`).
            if arg_vals.len() > 1 {
                let mut doms = vec![out.str_dom.clone()];
                for av in &arg_vals[1..] {
                    doms.push(StrDomain::constant("/"));
                    doms.push(av.str_dom.clone());
                }
                out.str_dom = StrDomain::concat(&doms);
            }
            out.str_dom.canonicalized = true;
            if let Some(d) = dest {
                let _ = state
                    .mir
                    .write_place(&Place::Local(d), out, span, self.module);
            }
            return true;
        }

        // 0c. Higher-order closure invocation (`arr.map(x => ...)`, `forEach`, `filter`, `flatMap`, `some`, `every`, `find`).
        if matches!(
            leaf.as_str(),
            "map" | "foreach" | "filter" | "flatmap" | "some" | "every" | "find"
        ) && let Some(cb_val) = arg_vals.first()
            && let Some(ref fn_name) = cb_val.fn_ref
            && let Some(cb_key) = self.summaries.resolve_call(
                self.module.file_id,
                self.func.class_name.as_deref(),
                None,
                fn_name,
                self.modules,
            )
            && let Some(cb_sum) = self.summaries.get(cb_key)
        {
            let elem_val = if let Callee::Method { receiver, .. } = callee {
                let (rv, _) = self.eval_operand(receiver, state, span);
                if let Some(ptr) = &rv.ptr
                    && let Some(reg) = state.mir.regions.get(ptr.region.index())
                {
                    let mut acc: Option<MirVal> = None;
                    for ev in reg.elems.values() {
                        acc = Some(match acc {
                            None => ev.clone(),
                            Some(prev) => prev.join(ev),
                        });
                    }
                    if let Some(ref unk) = reg.any_elem {
                        acc = Some(match acc {
                            None => (**unk).clone(),
                            Some(prev) => prev.join(unk),
                        });
                    }
                    acc.unwrap_or(rv)
                } else {
                    rv
                }
            } else {
                MirVal::unknown(MirType::Unknown)
            };
            let cb_callee = Callee::Direct(fn_name.clone());
            let cb_args = [Operand::ConstNull];
            let cb_arg_vals = [elem_val];
            let cb_ctx = CallCtx {
                dest,
                callee: &cb_callee,
                args: &cb_args,
                arg_names: &[],
                arg_vals: &cb_arg_vals,
                is_new: false,
                span,
            };
            self.apply_workspace_summary(cb_sum, &cb_ctx, state);
            return true;
        }

        // 0d. Mutable StringBuilder / StringBuffer (`new StringBuilder(s)`, `.append(x)`, `.toString()`).
        if call.is_new
            && matches!(leaf.as_str(), "stringbuilder" | "stringbuffer")
            && let Callee::Method { receiver, .. } = callee
        {
            let (rv, _) = self.eval_operand(receiver, state, span);
            if let Some(ptr) = &rv.ptr
                && ptr.region.index() < state.mir.regions.len()
            {
                let init_v = arg_vals
                    .first()
                    .cloned()
                    .unwrap_or_else(|| MirVal::from_string(""));
                state.mir.regions[ptr.region.index()].write_field("__sb_buf__".to_string(), init_v);
            }
            return true;
        }
        if leaf == "append"
            && let Callee::Method { receiver, .. } = callee
            && let Some(arg0) = arg_vals.first()
        {
            let (rv, _) = self.eval_operand(receiver, state, span);
            if let Some(ptr) = &rv.ptr
                && ptr.region.index() < state.mir.regions.len()
                && state.mir.regions[ptr.region.index()]
                    .class_name
                    .as_deref()
                    .is_some_and(|c| {
                        c.eq_ignore_ascii_case("stringbuilder")
                            || c.eq_ignore_ascii_case("stringbuffer")
                    })
            {
                let prev = state.mir.regions[ptr.region.index()]
                    .read_field("__sb_buf__")
                    .cloned()
                    .unwrap_or_else(|| MirVal::from_string(""));
                let mut combined = MirVal::unknown(MirType::Str);
                combined.str_dom = StrDomain::concat(&[prev.str_dom, arg0.str_dom.clone()]);
                state.mir.regions[ptr.region.index()]
                    .write_field("__sb_buf__".to_string(), combined);
                if let Some(d) = dest {
                    let _ = state
                        .mir
                        .write_place(&Place::Local(d), rv, span, self.module);
                }
                return true;
            }
        }
        if matches!(leaf.as_str(), "tostring" | "to_string")
            && let Callee::Method { receiver, .. } = callee
        {
            let (rv, _) = self.eval_operand(receiver, state, span);
            if let Some(ptr) = &rv.ptr
                && let Some(reg) = state.mir.regions.get(ptr.region.index())
                && let Some(buf) = reg.read_field("__sb_buf__").cloned()
            {
                if let Some(d) = dest {
                    let _ = state
                        .mir
                        .write_place(&Place::Local(d), buf, span, self.module);
                }
                return true;
            }
        }

        // 0e. Key-sensitive Map/HashMap & element-sensitive List/ArrayList container operations.
        if matches!(leaf.as_str(), "put" | "set")
            && arg_vals.len() >= 2
            && let Callee::Method { receiver, .. } = callee
        {
            let (rv, _) = self.eval_operand(receiver, state, span);
            if let Some(ptr) = &rv.ptr
                && ptr.region.index() < state.mir.regions.len()
                && let Some(ref kstr) = arg_vals[0].str_dom.exact_lit
            {
                state.mir.regions[ptr.region.index()]
                    .write_field(kstr.clone(), arg_vals[1].clone());
                return true;
            }
        }
        if leaf == "add"
            && arg_vals.len() == 1
            && let Callee::Method { receiver, .. } = callee
        {
            let (rv, _) = self.eval_operand(receiver, state, span);
            if let Some(ptr) = &rv.ptr
                && ptr.region.index() < state.mir.regions.len()
            {
                let reg = &mut state.mir.regions[ptr.region.index()];
                let next_idx = reg.elems.keys().copied().max().map_or(0, |m| m + 1);
                let iv = NumInterval::exact(i128::from(next_idx), i64_type());
                reg.write_elem(&iv, arg_vals[0].clone());
                return true;
            }
        }
        if leaf == "remove"
            && arg_vals.len() == 1
            && let Callee::Method { receiver, .. } = callee
            && let Some(rm_idx) = arg_vals[0]
                .num
                .exact_val()
                .and_then(|n| i64::try_from(n).ok())
        {
            let (rv, _) = self.eval_operand(receiver, state, span);
            if let Some(ptr) = &rv.ptr
                && ptr.region.index() < state.mir.regions.len()
            {
                let reg = &mut state.mir.regions[ptr.region.index()];
                let mut shifted = HashMap::new();
                for (&k, v) in &reg.elems {
                    if k < rm_idx {
                        shifted.insert(k, v.clone());
                    } else if k > rm_idx {
                        shifted.insert(k - 1, v.clone());
                    }
                }
                reg.elems = shifted;
                return true;
            }
        }
        if leaf == "get"
            && !arg_vals.is_empty()
            && let Callee::Method { receiver, .. } = callee
        {
            let (rv, _) = self.eval_operand(receiver, state, span);
            if let Some(ptr) = &rv.ptr
                && let Some(reg) = state.mir.regions.get(ptr.region.index())
            {
                let lookup_res = if let Some(ref kstr) = arg_vals[0].str_dom.exact_lit {
                    reg.read_field(kstr).cloned()
                } else {
                    reg.read_elem(&arg_vals[0].num)
                };
                if let Some(found) = lookup_res {
                    if let Some(d) = dest {
                        let _ = state
                            .mir
                            .write_place(&Place::Local(d), found, span, self.module);
                    }
                    return true;
                }
            }
        }

        // 0f. Path / File object constructors & joins (`pathlib.Path(s)`, `Path::new(s)`, `new File(s)`, `path.join(x)`).
        if (leaf == "path" && (full.contains("pathlib") || lang == "python"))
            || (call.is_new && leaf == "file" && matches!(lang, "java" | "kotlin" | "csharp"))
            || (leaf == "new" && full.starts_with("path."))
        {
            let path_v = if arg_vals.len() >= 2 {
                let mut v = MirVal::unknown(MirType::Str);
                v.str_dom = StrDomain::concat(&[
                    arg_vals[0].str_dom.clone(),
                    StrDomain::constant("/"),
                    arg_vals[1].str_dom.clone(),
                ]);
                v
            } else {
                arg_vals
                    .first()
                    .cloned()
                    .unwrap_or_else(|| MirVal::unknown(MirType::Str))
            };
            if call.is_new
                && let Callee::Method {
                    receiver: Operand::Copy(rp),
                    ..
                } = callee
            {
                let (mut rv, _) = self.read_place_exec(rp, state, span);
                rv.str_dom = path_v.str_dom;
                let _ = state.mir.write_place(rp, rv, span, self.module);
                return true;
            }
            if let Some(d) = dest {
                let mut out = path_v;
                out.ty = MirType::Str;
                if let Some(rid) = state.mir.alloc_region(
                    AllocKind::Object,
                    1,
                    None,
                    None,
                    Some("Path".to_string()),
                    span,
                ) {
                    out.ptr = Some(PtrVal::new(rid));
                }
                let _ = state
                    .mir
                    .write_place(&Place::Local(d), out, span, self.module);
            }
            return true;
        }
        if leaf == "join"
            && lang == "rust"
            && let Callee::Method { receiver, .. } = callee
            && let Some(arg0) = arg_vals.first()
        {
            let (rv, _) = self.eval_operand(receiver, state, span);
            if let Some(d) = dest {
                let mut out = MirVal::unknown(MirType::Str);
                out.str_dom = StrDomain::concat(&[
                    rv.str_dom,
                    StrDomain::constant("/"),
                    arg0.str_dom.clone(),
                ]);
                let _ = state
                    .mir
                    .write_place(&Place::Local(d), out, span, self.module);
            }
            return true;
        }

        // 0g. Rust `Command::new(bin).arg(a).status()/.output()/.spawn()` execve builder chain!
        if lang == "rust" && leaf == "new" && {
            let norm = full.replace("::", ".");
            norm == "command.new" || norm.ends_with(".command.new")
        } {
            if let Some(d) = dest {
                let mut out = MirVal::unknown(MirType::Aggregate);
                if let Some(rid) = state.mir.alloc_region(
                    AllocKind::Object,
                    1,
                    None,
                    None,
                    Some("Command".to_string()),
                    span,
                ) {
                    if let Some(bin_v) = arg_vals.first() {
                        let iv = NumInterval::exact(0, i64_type());
                        state.mir.regions[rid.index()].write_elem(&iv, bin_v.clone());
                    }
                    out.ptr = Some(PtrVal::new(rid));
                }
                let _ = state
                    .mir
                    .write_place(&Place::Local(d), out, span, self.module);
            }
            return true;
        }
        if lang == "rust"
            && matches!(leaf.as_str(), "arg" | "args")
            && let Callee::Method { receiver, .. } = callee
        {
            let (rv, _) = self.eval_operand(receiver, state, span);
            if let Some(ptr) = &rv.ptr
                && ptr.region.index() < state.mir.regions.len()
                && state.mir.regions[ptr.region.index()]
                    .class_name
                    .as_deref()
                    .is_some_and(|c| c == "Command")
            {
                let reg = &mut state.mir.regions[ptr.region.index()];
                for av in arg_vals {
                    let next_idx = reg.elems.keys().copied().max().map_or(0, |m| m + 1);
                    let iv = NumInterval::exact(i128::from(next_idx), i64_type());
                    reg.write_elem(&iv, av.clone());
                }
                if let Some(d) = dest {
                    let _ = state
                        .mir
                        .write_place(&Place::Local(d), rv, span, self.module);
                }
                return true;
            }
        }
        if lang == "rust"
            && matches!(leaf.as_str(), "status" | "output" | "spawn")
            && let Callee::Method { receiver, .. } = callee
        {
            let (rv, _) = self.eval_operand(receiver, state, span);
            if let Some(ptr) = &rv.ptr
                && let Some(reg) = state.mir.regions.get(ptr.region.index())
                && reg.class_name.as_deref().is_some_and(|c| c == "Command")
            {
                let bin_is_const_non_shell = reg
                    .elems
                    .get(&0)
                    .and_then(|v| v.str_dom.exact_lit.as_deref())
                    .is_some_and(|b| !catalog::is_shell_binary(b));
                if !bin_is_const_non_shell {
                    for ev in reg.elems.values() {
                        if ev.str_dom.source_bits != 0 {
                            self.verify_and_emit_injection_sink(
                                ev,
                                SinkCheckSpec {
                                    rule_id: RULE_CMDI,
                                    hazard_mask: HAZ_CMDI,
                                    grammar: Some(SinkGrammar::Shell),
                                    recv_expr_lower: None,
                                    span,
                                    custom_trace: None,
                                },
                                state,
                            );
                            break;
                        }
                    }
                }
                return true;
            }
        }

        // 0h. Return-value formatters outside C/C++ (PHP `sprintf`, Rust `format!`, Java/C# `String.format`, Go `fmt.Sprintf`, Python `"...".format`).
        // Note: Java/C# HTTP writer formatting (`response.getWriter().format(...)`, `out.format(...)`) MUST NOT be intercepted here!
        let is_string_format_call = leaf == "format"
            && (full.starts_with("string.")
                || full.ends_with(".string.format")
                || info.recv_expr_lower.as_deref() == Some("string")
                || (lang == "python"
                    && !info
                        .recv_type_lower
                        .as_deref()
                        .is_some_and(|t| t.contains("writer") || t.contains("response"))));
        if !matches!(lang, "c" | "cpp")
            && (leaf == "sprintf" || leaf == "format!" || is_string_format_call)
        {
            let (fmt_opt, fmt_args) = if let Callee::Method { receiver, .. } = callee
                && lang == "python"
                && leaf == "format"
            {
                (Some(self.eval_operand(receiver, state, span).0), arg_vals)
            } else {
                (arg_vals.first().cloned(), arg_vals.get(1..).unwrap_or(&[]))
            };
            if let Some(fmt_v) = fmt_opt {
                let fmt_dom = state.mir.resolve_str_domain(&fmt_v);
                let mut out = MirVal::unknown(MirType::Str);
                out.str_dom = format_str_domain(&fmt_dom, fmt_args, &state.mir);
                if let Some(d) = dest {
                    let _ = state
                        .mir
                        .write_place(&Place::Local(d), out, span, self.module);
                }
                return true;
            }
        }

        // 0h2. HTTP response writer/stream & session accessors (`response.getWriter()`,
        //      `response.getOutputStream()`, `request.getSession()`, `getServletContext()`)
        //      -> tag returned object region so chained `.format(...)` / `.println(...)` / `.setAttribute(...)` resolves cleanly!
        if matches!(
            leaf.as_str(),
            "getwriter" | "getoutputstream" | "getsession" | "getservletcontext"
        ) && args.len() <= 1
            && let Some(d) = dest
        {
            let cls = match leaf.as_str() {
                "getwriter" => "PrintWriter",
                "getoutputstream" => "ServletOutputStream",
                "getsession" => "HttpSession",
                _ => "ServletContext",
            };
            let mut out = MirVal::unknown(MirType::Aggregate);
            if let Some(rid) = state.mir.alloc_region(
                AllocKind::Object,
                1,
                None,
                None,
                Some(cls.to_string()),
                span,
            ) {
                out.ptr = Some(PtrVal::new(rid));
            }
            let _ = state
                .mir
                .write_place(&Place::Local(d), out, span, self.module);
            return true;
        }

        // 0h3. Collection initial-capacity constructors (`new ArrayList(n)`, `new ArrayList<T>(n)`, `new HashMap(n)`, `new List<T>(n)`, ...):
        //      check external unbounded integer capacity against `MAX_SAFE_ALLOC_BYTES`.
        let ctor_cls_low = if call.is_new {
            info.recv_class_hint
                .as_deref()
                .map(str::to_ascii_lowercase)
                .unwrap_or_else(|| leaf.split('<').next().unwrap_or(&leaf).trim().to_string())
        } else {
            String::new()
        };
        if call.is_new
            && matches!(
                ctor_cls_low.as_str(),
                "arraylist"
                    | "hashmap"
                    | "hashset"
                    | "hashtable"
                    | "vector"
                    | "list"
                    | "dictionary"
                    | "linkedhashmap"
                    | "linkedhashset"
                    | "concurrenthashmap"
                    | "arraydeque"
                    | "priorityqueue"
            )
        {
            if let Some(cap_v) = arg_vals.first()
                && cap_v.ptr.is_none()
                && (cap_v.ty.is_int() || cap_v.num.is_known)
                && cap_v.num.external
                && (!cap_v.num.is_known || cap_v.num.hi > MAX_SAFE_ALLOC_BYTES)
            {
                let extra = cap_v
                    .num
                    .sym
                    .as_ref()
                    .map(|s| {
                        vec![SmtAtom::LinearCmp {
                            lhs: LinearExpr::from_var(SmtVar(s.clone())),
                            op: CmpOp::Gt,
                            rhs: MAX_SAFE_ALLOC_BYTES,
                        }]
                    })
                    .unwrap_or_default();
                if state.mir.is_fault_feasible(&extra) {
                    self.emit_finding(
                        RULE_RESOURCE_EXHAUSTION,
                        span,
                        format!(
                            "Unbounded external initial capacity passed to collection constructor `{}`.",
                            info.method_leaf
                        ),
                        format!(
                            "collection capacity upper bound {} exceeds safe limit",
                            cap_v.num.hi
                        ),
                        true,
                        vec![MirTraceStep {
                            file_id: self.module.file_id,
                            span,
                            label: format!("unbounded `{}` allocation", info.method_leaf),
                        }],
                    );
                } else {
                    self.refuted_count += 1;
                }
            }
            return true;
        }

        // 0h4. Array / collection length calls (`arr.size()`, `arr.length()`, `len(arr)`) -> symbolic `region_length_val`.
        if matches!(leaf.as_str(), "size" | "length")
            && args.is_empty()
            && let Callee::Method { receiver, .. } = callee
        {
            let (rv, _) = self.eval_operand(receiver, state, span);
            if let Some(ptr) = &rv.ptr
                && let Some(len_val) = state.mir.region_length_val(ptr)
            {
                if let Some(d) = dest {
                    if let Some(c) = len_val.num.exact_val() {
                        state.linear_exprs.insert(d, LinearExpr::from_const(c));
                    } else if let Some(ref sym) = len_val.num.sym {
                        state
                            .linear_exprs
                            .insert(d, LinearExpr::from_var(SmtVar(sym.clone())));
                    }
                    let _ = state
                        .mir
                        .write_place(&Place::Local(d), len_val, span, self.module);
                }
                return true;
            }
        }
        if leaf == "len"
            && args.len() == 1
            && let Some(arg0) = arg_vals.first()
            && let Some(ptr) = &arg0.ptr
            && let Some(len_val) = state.mir.region_length_val(ptr)
        {
            if let Some(d) = dest {
                if let Some(c) = len_val.num.exact_val() {
                    state.linear_exprs.insert(d, LinearExpr::from_const(c));
                } else if let Some(ref sym) = len_val.num.sym {
                    state
                        .linear_exprs
                        .insert(d, LinearExpr::from_var(SmtVar(sym.clone())));
                }
                let _ = state
                    .mir
                    .write_place(&Place::Local(d), len_val, span, self.module);
            }
            return true;
        }

        // 0h5. Numeric `abs`/`fabs`/`Math.abs`/`Math.Abs` and constant-folded `sqrt`/`Math.sqrt`/`Math.Sqrt`.
        if matches!(
            leaf.as_str(),
            "abs" | "fabs" | "labs" | "llabs" | "fabsf" | "fabsl"
        ) && arg_vals.len() == 1
        {
            let a0 = &arg_vals[0];
            let ret = if a0.ty.is_float() || a0.flt.is_some() {
                let flt = a0.flt.clone().unwrap_or_else(|| {
                    if a0.num.is_known {
                        FloatState::range(a0.num.lo as f64, a0.num.hi as f64, a0.num.external)
                    } else {
                        FloatState::top(a0.num.external)
                    }
                });
                let abs_flt = if let Some(v) = flt.val {
                    let mut f = FloatState::exact(v.abs());
                    f.external = flt.external;
                    f
                } else if flt.lo.is_finite() && flt.hi.is_finite() {
                    let (alo, ahi) = if flt.lo <= 0.0 && flt.hi >= 0.0 {
                        (0.0, (-flt.lo).max(flt.hi))
                    } else {
                        (
                            flt.lo.abs().min(flt.hi.abs()),
                            flt.lo.abs().max(flt.hi.abs()),
                        )
                    };
                    let mut f = FloatState::range(alo, ahi, flt.external);
                    f.may_be_zero = flt.may_be_zero && alo <= 0.0;
                    f
                } else {
                    let mut f = FloatState::range(0.0, f64::INFINITY, flt.external);
                    f.may_be_zero = flt.may_be_zero;
                    f
                };
                let mut v = MirVal::unknown(if a0.ty.is_float() {
                    a0.ty.clone()
                } else {
                    MirType::Float { bits: 64 }
                });
                v.flt = Some(abs_flt);
                v.num.external = a0.num.external || flt.external;
                v.str_dom = StrDomain::numeric_clean();
                v
            } else {
                let ty = if a0.ty.is_int() {
                    a0.ty.clone()
                } else {
                    i64_type()
                };
                let abs_num = if let Some(c) = a0.num.exact_val() {
                    NumInterval::range(
                        c.saturating_abs(),
                        c.saturating_abs(),
                        ty.clone(),
                        a0.num.external,
                    )
                } else if a0.num.is_known {
                    let alo = if a0.num.lo <= 0 && a0.num.hi >= 0 {
                        0
                    } else {
                        let a = a0.num.lo.unsigned_abs().min(a0.num.hi.unsigned_abs());
                        i128::try_from(a).unwrap_or(i128::MAX)
                    };
                    let ahi = {
                        let b = a0.num.lo.unsigned_abs().max(a0.num.hi.unsigned_abs());
                        i128::try_from(b).unwrap_or(i128::MAX)
                    };
                    NumInterval::range(alo, ahi, ty.clone(), a0.num.external)
                } else {
                    let (_, ty_max) = ty.int_bounds().unwrap_or((0, i64::MAX as i128));
                    NumInterval::range(0, ty_max, ty.clone(), a0.num.external)
                };
                let mut v = MirVal::unknown(ty);
                v.num = abs_num;
                v.str_dom = StrDomain::numeric_clean();
                v
            };
            if let Some(d) = dest {
                let _ = state
                    .mir
                    .write_place(&Place::Local(d), ret, span, self.module);
                if let Some(arg_op) = args.first()
                    && let Some(orig_place) = unwrap_value_place(arg_op, state)
                {
                    state.abs_of.insert(d, orig_place);
                }
            }
            return true;
        }
        if matches!(leaf.as_str(), "sqrt" | "sqrtf" | "sqrtl") && arg_vals.len() == 1 {
            let a0 = &arg_vals[0];
            let c_opt = a0
                .flt
                .as_ref()
                .and_then(|f| f.val)
                .or_else(|| a0.num.exact_val().map(|v| v as f64));
            let ret = if let Some(c) = c_opt
                && c >= 0.0
            {
                MirVal::from_float(c.sqrt(), MirType::Float { bits: 64 })
            } else {
                let ext = a0.num.external || a0.flt.as_ref().is_some_and(|f| f.external);
                let mut v = MirVal::unknown(MirType::Float { bits: 64 });
                v.flt = Some(FloatState::range(0.0, f64::INFINITY, ext));
                v.num.external = ext;
                v.str_dom = StrDomain::numeric_clean();
                v
            };
            if let Some(d) = dest {
                let _ = state
                    .mir
                    .write_place(&Place::Local(d), ret, span, self.module);
            }
            return true;
        }

        // 0i. Small-string & Base64 micro-evaluator (`getBytes`, `new String(x)`, `charAt`, `substring`, Base64 encode/decode).
        if leaf == "getbytes"
            && let Callee::Method { receiver, .. } = callee
        {
            let (rv, _) = self.eval_operand(receiver, state, span);
            if let Some(d) = dest {
                let _ = state
                    .mir
                    .write_place(&Place::Local(d), rv, span, self.module);
            }
            return true;
        }
        if call.is_new
            && leaf == "string"
            && let Callee::Method {
                receiver: Operand::Copy(rp),
                ..
            } = callee
            && let Some(arg0) = arg_vals.first()
        {
            let mut out = arg0.clone();
            out.ty = MirType::Str;
            let _ = state.mir.write_place(rp, out, span, self.module);
            return true;
        }
        if leaf == "charat"
            && let Callee::Method { receiver, .. } = callee
            && let Some(idx_v) = arg_vals.first()
        {
            let (rv, _) = self.eval_operand(receiver, state, span);
            if let Some(d) = dest {
                let out = if let (Some(s), Some(i)) = (&rv.str_dom.exact_lit, idx_v.num.exact_val())
                    && i >= 0
                    && let Some(ch) = s.chars().nth(i as usize)
                {
                    let mut v = MirVal::from_int(i128::from(ch as u32), i64_type());
                    v.str_dom = StrDomain::constant(ch.to_string());
                    v
                } else {
                    MirVal::unknown(i64_type())
                };
                let _ = state
                    .mir
                    .write_place(&Place::Local(d), out, span, self.module);
            }
            return true;
        }
        if matches!(leaf.as_str(), "getencoder" | "getdecoder")
            && (full.contains("base64") || lang == "java")
        {
            if let Some(d) = dest {
                let cls = if leaf == "getencoder" {
                    "Base64Encoder"
                } else {
                    "Base64Decoder"
                };
                let mut out = MirVal::unknown(MirType::Aggregate);
                if let Some(rid) = state.mir.alloc_region(
                    AllocKind::Object,
                    1,
                    None,
                    None,
                    Some(cls.to_string()),
                    span,
                ) {
                    out.ptr = Some(PtrVal::new(rid));
                }
                let _ = state
                    .mir
                    .write_place(&Place::Local(d), out, span, self.module);
            }
            return true;
        }
        if matches!(
            leaf.as_str(),
            "encodetostring" | "b64encode" | "base64_encode"
        ) && let Some(a0) = arg_vals.first()
        {
            if let Some(d) = dest {
                let out = if let Some(ref lit) = a0.str_dom.exact_lit {
                    MirVal::from_string(base64_encode_bytes(lit.as_bytes()))
                } else {
                    a0.clone()
                };
                let _ = state
                    .mir
                    .write_place(&Place::Local(d), out, span, self.module);
            }
            return true;
        }
        if (matches!(leaf.as_str(), "b64decode" | "base64_decode")
            || (leaf == "decode"
                && (full.contains("base64")
                    || info
                        .recv_type_lower
                        .as_deref()
                        .is_some_and(|t| t.contains("base64")))))
            && let Some(a0) = arg_vals.first()
        {
            if let Some(d) = dest {
                let out = if let Some(ref lit) = a0.str_dom.exact_lit
                    && let Some(decoded) = base64_decode_str(lit)
                {
                    MirVal::from_string(decoded)
                } else if a0.str_dom.source_bits != 0 {
                    MirVal::tainted_str(
                        a0.str_dom.source_bits,
                        ALL_INJECTION_HAZ,
                        None,
                        a0.str_dom.origin_span.or(Some(span)),
                    )
                } else {
                    a0.clone()
                };
                let _ = state
                    .mir
                    .write_place(&Place::Local(d), out, span, self.module);
            }
            return true;
        }

        if self.try_exec_mem_builtin(info, call, state) {
            return true;
        }
        if self.try_exec_pred_builtin(info, call, state) {
            return true;
        }

        // 12. PHP `settype($x, "int"|"float"|"bool")` — in-place type-narrowing mutation!
        if matches!(lang, "php" | "php_only") && leaf == "settype" {
            if let (Some(Operand::Copy(target_place)), Some(ty_v)) = (args.first(), arg_vals.get(1))
                && let Some(ty_str) = &ty_v.str_dom.exact_lit
            {
                let tlow = ty_str.to_ascii_lowercase();
                let narrowed_ty = match tlow.as_str() {
                    "int" | "integer" => Some(MirType::Int {
                        bits: 64,
                        signed: true,
                    }),
                    "float" | "double" => Some(MirType::Float { bits: 64 }),
                    "bool" | "boolean" => Some(MirType::Bool),
                    _ => None,
                };
                if let Some(nty) = narrowed_ty {
                    let old_v = arg_vals
                        .first()
                        .cloned()
                        .unwrap_or_else(|| MirVal::unknown(MirType::Unknown));
                    let (mut nv, _) = old_v.cast_to(nty);
                    nv.str_dom = StrDomain::numeric_clean();
                    if old_v.str_dom.source_bits != 0 {
                        nv.num.external = true;
                    }
                    let _ = self.write_place_exec(target_place, nv, span, state);
                }
            }
            if let Some(d) = dest {
                let mut ret = MirVal::unknown(MirType::Bool);
                ret.str_dom = StrDomain::numeric_clean();
                let _ = state
                    .mir
                    .write_place(&Place::Local(d), ret, span, self.module);
            }
            return true;
        }

        // 13. OS process execution builtins (`shell_exec`, PHP `exec`/`system`/`passthru`/`popen`,
        //     Ruby backtick `shell_exec`/`popen`/`IO.popen`/`system`, C/C++ `popen`):
        //     check `cmd` against `RULE_CMDI` (only fires if `cmd` is tainted!) AND return a
        //     `MirVal` tainted with `BIT_FILE_INPUT | BIT_IPC_NET` (process stdout is external!).
        let is_shell_stdout_source = (leaf == "shell_exec" && matches!(callee, Callee::Direct(_)))
            || (matches!(lang, "php" | "php_only")
                && matches!(leaf.as_str(), "exec" | "system" | "passthru" | "popen")
                && matches!(callee, Callee::Direct(_)))
            || (lang == "ruby"
                && ((matches!(leaf.as_str(), "popen" | "system")
                    && matches!(callee, Callee::Direct(_)))
                    || full == "io.popen"))
            || (matches!(lang, "c" | "cpp")
                && leaf == "popen"
                && matches!(callee, Callee::Direct(_)));
        if is_shell_stdout_source {
            if let Some(cmd_v) = arg_vals.first() {
                self.verify_and_emit_injection_sink(
                    cmd_v,
                    SinkCheckSpec {
                        rule_id: RULE_CMDI,
                        hazard_mask: HAZ_CMDI,
                        grammar: Some(SinkGrammar::Shell),
                        recv_expr_lower: None,
                        span,
                        custom_trace: None,
                    },
                    state,
                );
            }
            let mut out_tainted = MirVal::tainted_str(
                BIT_FILE_INPUT | BIT_IPC_NET,
                ALL_INJECTION_HAZ,
                Some(info.full_callee.clone()),
                Some(span),
            );
            out_tainted.num.external = true;
            if matches!(lang, "php" | "php_only")
                && leaf == "exec"
                && let Some(out_op) = args.get(1)
            {
                self.write_out_arg(out_op, arg_vals.get(1), out_tainted.clone(), state, span);
            }
            if let Some(d) = dest {
                let _ = state
                    .mir
                    .write_place(&Place::Local(d), out_tainted, span, self.module);
            }
            return true;
        }

        // 14. `unserialize` / deserializers: emit `RULE_DESER` (6) AND return a tainted `MirVal`
        //     so downstream XSS/SQLi/LDAPi/XPathi/Redirect sinks are STILL caught!
        if matches!(
            leaf.as_str(),
            "unserialize" | "readobject" | "readunshared" | "loads"
        ) && (leaf != "loads"
            || full.contains("pickle")
            || full.contains("marshal")
            || full.contains("yaml"))
        {
            if let Some(arg0) = arg_vals.first() {
                self.verify_and_emit_injection_sink(
                    arg0,
                    SinkCheckSpec {
                        rule_id: RULE_DESER,
                        hazard_mask: HAZ_DESER,
                        grammar: None,
                        recv_expr_lower: None,
                        span,
                        custom_trace: None,
                    },
                    state,
                );
                if let Some(d) = dest {
                    let arg0_dom = state.mir.resolve_str_domain(arg0);
                    let mut ret = if arg0_dom.source_bits != 0 {
                        let mut v = arg0.clone();
                        v.str_dom = arg0_dom;
                        v
                    } else {
                        MirVal::unknown(MirType::Unknown)
                    };
                    ret.str_dom.hazards |= if ret.str_dom.source_bits != 0 {
                        ALL_INJECTION_HAZ
                    } else {
                        0
                    };
                    let _ = state
                        .mir
                        .write_place(&Place::Local(d), ret, span, self.module);
                }
            }
            return true;
        }

        // 15. `header("Location: " + x)` / `setHeader("Location", x)` -> emit BOTH
        //     `RULE_HEADER` (12) AND `RULE_REDIRECT` (11)!
        if matches!(
            leaf.as_str(),
            "header" | "setheader" | "addheader" | "appendheader"
        ) || matches!(
            full.as_str(),
            "res.set" | "res.header" | "w.header.set" | "w.header.add"
        ) {
            self.exec_http_header_call(args, arg_vals, state, span);
            return true;
        }

        // 16. Generic string-replacement / regex-strip sanitizers (`str_replace`, `replace`, `replaceAll`, `re.sub`, `preg_replace`, `gsub`).
        if let Some(res_val) =
            self.try_exec_string_replace(&leaf, &full, callee, arg_vals, state, span)
        {
            if let Some(d) = dest {
                let _ = state
                    .mir
                    .write_place(&Place::Local(d), res_val, span, self.module);
            }
            return true;
        }

        // 17. Standard numeric parsers with exact bit-width types & external bounds
        //     (`Byte.parseByte`, `Short.parseShort`, `Integer.parseInt`, `Long.parseLong`,
        //      `Float.parseFloat`, `Double.parseDouble`, C# `T.Parse`, `Convert.To*`,
        //      `Scanner.nextByte/nextShort/nextInt/nextLong/nextFloat/nextDouble`,
        //      C `atoi`/`atol`/`strtol`/`strtod`, PHP `intval`/`floatval`, Python `int`/`float`).
        let is_random_recv = full.contains("random")
            || info
                .recv_type_lower
                .as_deref()
                .is_some_and(|t| t.contains("random"))
            || info
                .recv_expr_lower
                .as_deref()
                .is_some_and(|r| r.contains("random"));
        if let Some((target_ty, inherently_external)) =
            resolve_numeric_parser_type(lang, &leaf, &full, is_random_recv)
        {
            let is_external = inherently_external
                || arg_vals.iter().any(|v| {
                    state.mir.resolve_str_domain(v).source_bits != 0
                        || v.num.external
                        || v.flt.as_ref().is_some_and(|f| f.external)
                });
            // ISO C §7.22.1.4: `strtol`/`strtoul`/`strtoll`/`strtod(nptr, &endptr, ...)` always
            // writes a valid non-null pointer into `*endptr` when `endptr != NULL`.
            if matches!(
                leaf.as_str(),
                "strtol" | "strtoul" | "strtoll" | "strtoull" | "strtod" | "strtof"
            ) && let Some(end_op) = args.get(1)
                && arg_vals.get(1).is_some_and(|v| !v.definitely_null)
            {
                let mut end_ptr = arg_vals
                    .first()
                    .cloned()
                    .unwrap_or_else(|| MirVal::unknown(MirType::Ptr { elem_bits: Some(8) }));
                end_ptr.definitely_null = false;
                end_ptr.may_be_null = false;
                end_ptr.init = InitState::Init;
                self.write_out_arg(end_op, arg_vals.get(1), end_ptr, state, span);
            }

            if let Some(d) = dest {
                let mut ret = if target_ty.is_float() {
                    let exact_f = arg_vals
                        .first()
                        .and_then(|a0| state.mir.resolve_str_domain(a0).exact_lit)
                        .and_then(|lit| lit.trim().parse::<f64>().ok());
                    if let Some(fv) = exact_f
                        && !inherently_external
                    {
                        MirVal::from_float(fv, target_ty)
                    } else {
                        let mut v = MirVal::unknown(target_ty);
                        v.flt = Some(FloatState::top(is_external));
                        v.num.external = is_external;
                        v.str_dom = StrDomain::numeric_clean();
                        v
                    }
                } else {
                    let mut v = if is_external {
                        MirVal::tainted_int(target_ty.clone(), Some(format!("local_{}", d.0)))
                    } else {
                        let mut u = MirVal::unknown(target_ty.clone());
                        u.str_dom = StrDomain::numeric_clean();
                        u
                    };
                    if !inherently_external
                        && let Some(a0) = arg_vals.first()
                        && let Some(lit) = state.mir.resolve_str_domain(a0).exact_lit
                        && let Ok(parsed) = lit.trim().parse::<i128>()
                    {
                        v = MirVal::from_int(parsed, target_ty);
                    }
                    v
                };
                if ret.num.sym.is_none() {
                    ret.num.sym = Some(format!("local_{}", d.0));
                }
                let _ = state
                    .mir
                    .write_place(&Place::Local(d), ret, span, self.module);
            }
            return true;
        }

        false
    }
}
