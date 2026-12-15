//! Cross-language value, container, iterator, StringBuilder, path/Command,
//! formatter, math (`abs`/`sqrt`), Base64, PHP `settype`/`shell_exec`,
//! deserializer, HTTP header dispatch, and numeric parser builtins.

use std::collections::HashMap;

use maple_abi::{ALL_INJECTION_HAZ, BIT_FILE_INPUT, BIT_IPC_NET, HAZ_CMDI, HAZ_DESER};
use maple_lower::catalog;
use maple_vm::oracle::SinkGrammar;
use maple_vm::smt::{LinearExpr, SmtVar};

use crate::ir::{AllocKind, Callee, MirFn, MirType, Operand, Place};
use crate::state::numeric::resolve_primitive_type_bound;
use crate::state::{FloatState, InitState, MirVal, NumInterval, PredOrigin, PtrVal, StrDomain};

use super::exec::ExecState;
use super::exec_ops::{
    build_parsed_numeric_val, extract_const_string_allowlist, primitive_bound_to_val,
    resolve_membership_needle_place, resolve_numeric_parser_ext,
};
use super::helpers::{
    base64_decode_str, base64_encode_bytes, format_str_domain, i64_type, immediate_int_cast_target,
    is_ipc_db_result_method, is_os_input_stream_ctor, primitive_numeric_type,
    resolve_numeric_parser_type,
};
use super::{CallCtx, FnAnalyzer, RULE_CMDI, RULE_DESER, ResolvedCalleeInfo, SinkCheckSpec};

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
            let mut ret = MirVal::unknown(MirType::Bool);
            ret.str_dom = StrDomain::numeric_clean();
            self.write_dest(call, ret, state);
            return true;
        }
        if leaf == "__next__" {
            if dest.is_some() {
                let mut elem_val = MirVal::unknown(MirType::Unknown);
                if let Callee::Method { receiver, .. } = callee {
                    let (rv, _) = self.eval_operand(receiver, state, span);
                    if let Some(ptr) = &rv.ptr
                        && let Some(reg) = state.mir.regions.get(ptr.region.index())
                    {
                        if let Some(v) = join_region_elems(reg) {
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
                self.write_dest(call, elem_val, state);
            }
            return true;
        }

        // 0b. Filesystem path canonicalizers (`realpath`, `abspath`, `normpath`, `canonicalize`, `getCanonicalPath`, `GetFullPath`, `path.resolve`).
        if has_tok(
            "realpath abspath normpath canonicalize getcanonicalpath getfullpath",
            &leaf,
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
            self.write_dest(call, out, state);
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
                    join_region_elems(reg).unwrap_or(rv)
                } else {
                    rv
                }
            } else {
                MirVal::unknown(MirType::Unknown)
            };
            let cb_ctx = CallCtx {
                dest,
                callee: &Callee::Direct(fn_name.clone()),
                args: &[Operand::ConstNull],
                arg_names: &[],
                arg_vals: &[elem_val],
                is_new: false,
                span,
            };
            self.apply_workspace_summary(cb_sum, &cb_ctx, state);
            return true;
        }

        // 0d. Mutable StringBuilder / StringBuffer (`new StringBuilder(s|cap)`, `.append(x)`, `.toString()`).
        if call.is_new
            && matches!(leaf.as_str(), "stringbuilder" | "stringbuffer")
            && let Callee::Method { receiver, .. } = callee
        {
            let is_cap = arg_vals.first().is_some_and(|a0| {
                self.check_collection_capacity_arg(a0, &info.method_leaf, state, span)
            });
            let (rv, _) = self.eval_operand(receiver, state, span);
            if let Some(ptr) = &rv.ptr
                && ptr.region.index() < state.mir.regions.len()
            {
                let init_v = if is_cap {
                    MirVal::from_string("")
                } else {
                    arg_vals
                        .first()
                        .cloned()
                        .unwrap_or_else(|| MirVal::from_string(""))
                };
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
                self.write_dest(call, rv, state);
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
                self.write_dest(call, buf, state);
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
                    self.write_dest(call, found, state);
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
            if dest.is_some() {
                let mut out = path_v;
                out.ty = MirType::Str;
                out.ptr = self.alloc_obj_ptr(Some("Path"), span, state);
                self.write_dest(call, out, state);
            }
            return true;
        }
        if matches!(leaf.as_str(), "join" | "combine")
            && !arg_vals.is_empty()
            && (full.contains("path") || full.contains("file.") || lang == "rust")
        {
            if dest.is_some() {
                let mut doms: Vec<StrDomain> = Vec::with_capacity(arg_vals.len() * 2 + 1);
                if lang == "rust"
                    && let Callee::Method { receiver, .. } = callee
                {
                    let (rv, _) = self.eval_operand(receiver, state, span);
                    doms.push(rv.str_dom);
                    doms.push(StrDomain::constant("/"));
                }
                for (i, av) in arg_vals.iter().enumerate() {
                    if i > 0 {
                        doms.push(StrDomain::constant("/"));
                    }
                    doms.push(state.mir.resolve_str_domain(av));
                }
                let mut out = MirVal::unknown(MirType::Str);
                out.str_dom = StrDomain::concat(&doms);
                self.write_dest(call, out, state);
            }
            return true;
        }

        // 0g. Rust `Command::new(bin).arg(a).status()/.output()/.spawn()` execve builder chain!
        if lang == "rust" && leaf == "new" && {
            let norm = full.replace("::", ".");
            norm == "command.new" || norm.ends_with(".command.new")
        } {
            if dest.is_some() {
                let mut out = MirVal::unknown(MirType::Aggregate);
                if let Some(ptr) = self.alloc_obj_ptr(Some("Command"), span, state) {
                    if let Some(bin_v) = arg_vals.first() {
                        let iv = NumInterval::exact(0, i64_type());
                        state.mir.regions[ptr.region.index()].write_elem(&iv, bin_v.clone());
                    }
                    out.ptr = Some(ptr);
                }
                self.write_dest(call, out, state);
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
                self.write_dest(call, rv, state);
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
                self.write_dest(call, out, state);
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
            && dest.is_some()
        {
            let cls = match leaf.as_str() {
                "getwriter" => "PrintWriter",
                "getoutputstream" => "ServletOutputStream",
                "getsession" => "HttpSession",
                _ => "ServletContext",
            };
            let mut out = MirVal::unknown(MirType::Aggregate);
            out.ptr = self.alloc_obj_ptr(Some(cls), span, state);
            self.write_dest(call, out, state);
            return true;
        }

        // 0h3. Collection initial-capacity constructors (`new ArrayList(n)`, `new HashMap(n)`,
        //      `new List<T>(n)`, `Vec::with_capacity(n)`, Go `make([]T, n)`).
        let ctor_cls_low = if call.is_new {
            info.recv_class_hint
                .as_deref()
                .map(str::to_ascii_lowercase)
                .unwrap_or_else(|| leaf.split('<').next().unwrap_or(&leaf).trim().to_string())
        } else {
            String::new()
        };
        if call.is_new
            && has_tok(
                "arraylist hashmap hashset hashtable vector list dictionary linkedhashmap linkedhashset concurrenthashmap arraydeque priorityqueue stack queue sortedlist bitarray memorystream",
                &ctor_cls_low,
            )
        {
            if let Some(cap_v) = arg_vals.first() {
                if cap_v.ptr.is_some() && ctor_cls_low == "hashset" {
                    // Let `0j` copy compile-time string allowlists from `new HashSet(coll)`.
                } else {
                    self.check_collection_capacity_arg(cap_v, &info.method_leaf, state, span);
                    return true;
                }
            } else {
                return true;
            }
        }
        // 0h3b. OS file/network input stream constructors (`FileInputStream`, `FileReader`,
        //       `BufferedReader`, `InputStreamReader`, `StreamReader`, `DataInputStream`,
        //       `ObjectInputStream`, `Scanner`): check path/boundary sinks first, then tag stream.
        if call.is_new && is_os_input_stream_ctor(&ctor_cls_low) {
            self.exec_external_boundary_call(info, call, state);
            let arg_src = arg_vals.iter().fold(0u64, |acc, v| {
                acc | state.mir.resolve_str_domain(v).source_bits
            });
            let eff_src = if arg_src != 0 {
                arg_src
            } else {
                BIT_FILE_INPUT
            };
            let out = tainted_external(eff_src, info.full_callee.clone(), span);
            if let Callee::Method { receiver, .. } = callee {
                self.taint_receiver_stream(receiver, out.str_dom.clone(), state, span);
            }
            self.write_dest(call, out, state);
            return true;
        }
        // 0h3c. External IPC / database query result streams (`executeReader`, `executeQuery`,
        //       `executeScalar`, `fetchall`, `fetchone`, `fetchmany`, `queryRow`).
        if is_ipc_db_result_method(&leaf) {
            self.exec_external_boundary_call(info, call, state);
            if let Some(d) = dest {
                let mut out = tainted_external(BIT_IPC_NET, info.full_callee.clone(), span);
                out.num.sym = Some(format!("local_{}", d.0));
                self.write_dest(call, out, state);
            }
            return true;
        }
        if (leaf == "with_capacity" && !arg_vals.is_empty())
            || (lang == "go" && leaf == "make" && arg_vals.len() >= 2)
        {
            let idx = usize::from(leaf == "make");
            self.check_collection_capacity_arg(&arg_vals[idx], &info.method_leaf, state, span);
            if leaf == "make"
                && let Some(cap_v) = arg_vals.get(2)
            {
                self.check_collection_capacity_arg(cap_v, &info.method_leaf, state, span);
            }
            if dest.is_some()
                && let Some(ptr) = self.alloc_obj_ptr(None, span, state)
            {
                state.mir.regions[ptr.region.index()].init = InitState::Init;
                let mut out = MirVal::from_ptr(ptr, MirType::Aggregate);
                (out.may_be_null, out.definitely_null) = (false, false);
                self.write_dest(call, out, state);
            }
            return true;
        }

        // 0h4. Array / collection length calls (`arr.size()`, `arr.length()`, `len(arr)`) -> symbolic `region_length_val`.
        let len_ptr = if matches!(leaf.as_str(), "size" | "length")
            && args.is_empty()
            && let Callee::Method { receiver, .. } = callee
        {
            self.eval_operand(receiver, state, span).0.ptr
        } else if leaf == "len" && args.len() == 1 {
            arg_vals.first().and_then(|a| a.ptr.clone())
        } else {
            None
        };
        if let Some(ptr) = len_ptr
            && let Some(len_val) = state.mir.region_length_val(&ptr)
        {
            if let Some(d) = dest {
                if let Some(c) = len_val.num.exact_val() {
                    state.linear_exprs.insert(d, LinearExpr::from_const(c));
                } else if let Some(ref sym) = len_val.num.sym {
                    state
                        .linear_exprs
                        .insert(d, LinearExpr::from_var(SmtVar(sym.clone())));
                }
                self.write_dest(call, len_val, state);
            }
            return true;
        }

        // 0h5. Numeric `abs`/`fabs`/`Math.abs`/`Math.Abs` and `sqrt`/`Math.sqrt`/`Math.Sqrt`.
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
                let abs_flt = flt.abs();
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
                let mut v = MirVal::unknown(ty.clone());
                v.num = a0.num.abs(ty);
                v.str_dom = StrDomain::numeric_clean();
                v
            };
            if let Some(d) = dest {
                self.write_dest(call, ret, state);
                if let Some(arg_op) = args.first()
                    && let Some(orig_place) = unwrap_abs_target_place(arg_op, state, self.func)
                {
                    state.abs_of.insert(d, orig_place);
                }
            }
            return true;
        }
        if matches!(leaf.as_str(), "sqrt" | "sqrtf" | "sqrtl") && arg_vals.len() == 1 {
            let mut a0 = arg_vals[0].clone();
            if !a0.num.is_known
                && a0.flt.is_none()
                && let Some(path) = args.first().and_then(|op| self.operand_expr_path(op))
                && let Some(bound) = resolve_primitive_type_bound(&path)
            {
                a0 = primitive_bound_to_val(bound);
            }
            let (flt_res, num_res) = if let Some(ref flt) = a0.flt {
                flt.sqrt()
            } else if a0.num.is_known && a0.num.lo >= 0 {
                a0.num.sqrt()
            } else {
                let ext = a0.num.external || a0.flt.as_ref().is_some_and(|f| f.external);
                (
                    FloatState::range(0.0, f64::INFINITY, ext),
                    NumInterval::range(0, i64::MAX as i128, i64_type(), ext),
                )
            };
            let mut ret = MirVal::unknown(MirType::Float { bits: 64 });
            ret.flt = Some(flt_res);
            ret.num = num_res;
            ret.str_dom = StrDomain::numeric_clean();
            self.write_dest(call, ret, state);
            return true;
        }

        // 0h6. C++ `std::numeric_limits<T>::max()` / `min()` / `lowest()`.
        if matches!(lang, "c" | "cpp")
            && full.contains("numeric_limits")
            && matches!(leaf.as_str(), "max" | "min" | "lowest")
            && let Some(open) = full.find('<')
            && let Some(close) = full[open + 1..].find('>')
        {
            let inner_ty = MirType::from_type_str(lang, full[open + 1..open + 1 + close].trim());
            let bound_val = match inner_ty {
                MirType::Int { .. } => inner_ty.int_bounds().map(|(lo, hi)| {
                    MirVal::from_int(if leaf == "max" { hi } else { lo }, inner_ty.clone())
                }),
                MirType::Float { bits: 32 } => {
                    let f = match leaf.as_str() {
                        "max" => f64::from(f32::MAX),
                        "lowest" => f64::from(f32::MIN),
                        _ => f64::from(f32::MIN_POSITIVE),
                    };
                    Some(MirVal::from_float(f, inner_ty))
                }
                MirType::Float { bits: 64 } => {
                    let f = match leaf.as_str() {
                        "max" => f64::MAX,
                        "lowest" => f64::MIN,
                        _ => f64::MIN_POSITIVE,
                    };
                    Some(MirVal::from_float(f, inner_ty))
                }
                _ => None,
            };
            if let Some(bv) = bound_val {
                self.write_dest(call, bv, state);
                return true;
            }
        }

        // 0i. Small-string & Base64 micro-evaluator (`getBytes`, `new String(x)`, `charAt`, `substring`, Base64 encode/decode).
        if leaf == "getbytes"
            && !matches!(
                info.recv_type_lower.as_deref(),
                Some(t) if t.contains("rng") || t.contains("random")
            )
            && !full.contains("rng")
            && !full.contains("random")
            && let Callee::Method { receiver, .. } = callee
        {
            let (rv, _) = self.eval_operand(receiver, state, span);
            self.write_dest(call, rv, state);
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
            if dest.is_some() {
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
                self.write_dest(call, out, state);
            }
            return true;
        }
        if matches!(leaf.as_str(), "getencoder" | "getdecoder")
            && (full.contains("base64") || lang == "java")
        {
            if dest.is_some() {
                let cls = if leaf == "getencoder" {
                    "Base64Encoder"
                } else {
                    "Base64Decoder"
                };
                let mut out = MirVal::unknown(MirType::Aggregate);
                out.ptr = self.alloc_obj_ptr(Some(cls), span, state);
                self.write_dest(call, out, state);
            }
            return true;
        }
        if matches!(
            leaf.as_str(),
            "encodetostring" | "b64encode" | "base64_encode"
        ) && let Some(a0) = arg_vals.first()
        {
            if dest.is_some() {
                let out = match &a0.str_dom.exact_lit {
                    Some(lit) => MirVal::from_string(base64_encode_bytes(lit.as_bytes())),
                    None => a0.clone(),
                };
                self.write_dest(call, out, state);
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
            if dest.is_some() {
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
                self.write_dest(call, out, state);
            }
            return true;
        }

        // 0j. Standard collection literal factories (`array(...)`, `Arrays.asList(...)`, `List.of(...)`,
        //     `Set.of(...)`, `new Set(arr)`, `new HashSet(coll)`) & finite-set membership narrowing
        //     (`in_array($x, $arr)`, `arr.includes(x)`, `set.contains(x)`, `set.has(x)`).
        let is_const_coll_factory = (matches!(lang, "php" | "php_only")
            && leaf == "array"
            && matches!(callee, Callee::Direct(_)))
            || (matches!(lang, "java" | "kotlin")
                && ((leaf == "aslist" && full.contains("arrays"))
                    || (leaf == "of"
                        && (full.contains("list.")
                            || full.contains("set.")
                            || info
                                .recv_expr_lower
                                .as_deref()
                                .is_some_and(|r| matches!(r, "list" | "set"))))));
        if is_const_coll_factory {
            if dest.is_some()
                && let Some(rid) = state.mir.alloc_region(
                    AllocKind::Object,
                    1,
                    Some(NumInterval::exact(arg_vals.len() as i128, i64_type())),
                    None,
                    None,
                    span,
                )
            {
                for (i, av) in arg_vals.iter().enumerate() {
                    let iv = NumInterval::exact(i as i128, i64_type());
                    state.mir.regions[rid.index()].write_elem(&iv, av.clone());
                }
                let mut out = MirVal::from_ptr(PtrVal::new(rid), MirType::Aggregate);
                (out.may_be_null, out.definitely_null) = (false, false);
                self.write_dest(call, out, state);
            }
            return true;
        }
        if call.is_new
            && matches!(leaf.as_str(), "set" | "hashset" | "treeset")
            && let Callee::Method { receiver, .. } = callee
            && let Some(src_v) = arg_vals.first()
            && let Some(lits) = extract_const_string_allowlist(src_v, state)
        {
            let (rv, _) = self.eval_operand(receiver, state, span);
            if let Some(ptr) = &rv.ptr
                && ptr.region.index() < state.mir.regions.len()
            {
                for (i, lit) in lits.into_iter().enumerate() {
                    let iv = NumInterval::exact(i as i128, i64_type());
                    state.mir.regions[ptr.region.index()].write_elem(&iv, MirVal::from_string(lit));
                }
            }
            return true;
        }
        if leaf == "in_array" && args.len() >= 2 {
            let pred = arg_vals
                .get(1)
                .and_then(|hv| extract_const_string_allowlist(hv, state))
                .and_then(|lits| {
                    Some((
                        resolve_membership_needle_place(&args[0], &arg_vals[0], state)?,
                        lits,
                    ))
                });
            if dest.is_some() {
                self.write_dest(call, build_allowlist_pred_val(&arg_vals[0], pred), state);
            }
            return true;
        }
        if matches!(leaf.as_str(), "includes" | "contains" | "has")
            && !args.is_empty()
            && let Callee::Method { receiver, .. } = callee
        {
            let (rv, _) = self.eval_operand(receiver, state, span);
            if let Some(lits) = extract_const_string_allowlist(&rv, state)
                && let Some(needle_p) =
                    resolve_membership_needle_place(&args[0], &arg_vals[0], state)
            {
                if dest.is_some() {
                    let ret = build_allowlist_pred_val(&arg_vals[0], Some((needle_p, lits)));
                    self.write_dest(call, ret, state);
                }
                return true;
            }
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
                let narrowed_ty = match ty_str.to_ascii_lowercase().as_str() {
                    "int" | "integer" => Some(i64_type()),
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
            let mut ret = MirVal::unknown(MirType::Bool);
            ret.str_dom = StrDomain::numeric_clean();
            self.write_dest(call, ret, state);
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
            let out_tainted =
                tainted_external(BIT_FILE_INPUT | BIT_IPC_NET, info.full_callee.clone(), span);
            if matches!(lang, "php" | "php_only")
                && leaf == "exec"
                && let Some(out_op) = args.get(1)
            {
                self.write_out_arg(out_op, arg_vals.get(1), out_tainted.clone(), state, span);
            }
            self.write_dest(call, out_tainted, state);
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
                if dest.is_some() {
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
                    self.write_dest(call, ret, state);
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

        // 15a. Polyglot Go/JS/TS/Rust value, tuple-return, and typed-buffer ops.
        if self.try_exec_polyglot_op(info, call, state) {
            return true;
        }

        // 15b. Universal string splits, PHP `array_keys`/`array_values`, character-transducer `str_replace`, and PHP `filter_var`.
        if self.try_exec_str_transducer(&leaf, &full, call, state) {
            return true;
        }

        // 16. Generic string-replacement / regex-strip sanitizers (`replace`, `replaceAll`, `re.sub`, `preg_replace`, `gsub`).
        if let Some(res_val) =
            self.try_exec_string_replace(&leaf, &full, callee, arg_vals, state, span)
        {
            self.write_dest(call, res_val, state);
            return true;
        }

        // 17. Standard numeric parsers, C# `TryParse`, and random-number generators with exact
        //     bit-width types & external propagation (`Byte.parseByte`, `byte.Parse`, `int.TryParse`,
        //     `Integer.parseInt`, `Double.parseDouble`, `atoi`/`strtol`/`strtod`, `int`/`float`,
        //     `parseInt`/`parseFloat`/`Number`, `rand()`/`Random.Next`/`nextInt`).
        let raw_low = info
            .recv_raw_class
            .as_deref()
            .map(str::to_ascii_lowercase)
            .unwrap_or_default();
        let has_recv_tag = |needle: &str| {
            full.contains(needle)
                || raw_low.contains(needle)
                || info
                    .recv_type_lower
                    .as_deref()
                    .is_some_and(|t| t.contains(needle))
        };
        let is_secure_random = has_recv_tag("securerandom")
            || has_recv_tag("rngcrypto")
            || has_recv_tag("randomnumbergenerator");
        let is_random_recv = is_secure_random
            || has_recv_tag("random")
            || info
                .recv_expr_lower
                .as_deref()
                .is_some_and(|r| r.contains("random"));

        // 17a. C# `T.TryParse(str, out result)` -> write exact-width parsed value to out-param.
        if leaf == "tryparse"
            && args.len() >= 2
            && let Some((target_ty, _)) = resolve_numeric_parser_type(lang, "parse", &full, false)
        {
            let is_external = arg_vals
                .first()
                .is_some_and(|v| val_is_external_numeric(v, state));
            let parsed_val = build_parsed_numeric_val(
                target_ty,
                is_external,
                false,
                arg_vals.first(),
                state,
                None,
            );
            self.write_out_arg(&args[1], arg_vals.get(1), parsed_val, state, span);
            let mut ret = MirVal::unknown(MirType::Bool);
            ret.str_dom = StrDomain::numeric_clean();
            self.write_dest(call, ret, state);
            return true;
        }

        // 17b. Random-number generators (`rand()`, `Random.Next`, `Random.nextInt`, `SecureRandom.nextInt`, ...).
        if let Some(mut out) =
            self.try_eval_random_numeric(&leaf, is_random_recv, is_secure_random, info, call, state)
        {
            if let Some(d) = dest {
                out.num.sym.get_or_insert_with(|| format!("local_{}", d.0));
                self.write_dest(call, out, state);
            }
            return true;
        }

        if let Some((target_ty, inherently_external)) =
            resolve_numeric_parser_ext(lang, &leaf, &full, is_random_recv)
        {
            let recv_external = match callee {
                Callee::Method { receiver, .. } => {
                    let (rv, _) = self.eval_operand(receiver, state, span);
                    val_is_external_numeric(&rv, state)
                }
                _ => false,
            };
            let is_external = inherently_external
                || recv_external
                || arg_vals.iter().any(|v| val_is_external_numeric(v, state));
            // ISO C §7.22.1.4: `strtol`/`strtoul`/`strtoll`/`strtod(nptr, &endptr, ...)` always
            // writes a valid non-null pointer into `*endptr` when `endptr != NULL`.
            if has_tok(
                "strtol strtoul strtoll strtoull strtod strtof strtold strtoimax strtoumax",
                &leaf,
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
                let ret = build_parsed_numeric_val(
                    target_ty,
                    is_external,
                    inherently_external,
                    arg_vals.first(),
                    state,
                    Some(format!("local_{}", d.0)),
                );
                self.write_dest(call, ret, state);
            }
            return true;
        }

        // 18. OS stream-to-object load (`properties.load(fis)`, `loadFromXML`, `read`, `parse`)
        //     and primitive numeric extraction from tainted IPC/file streams (`dr.GetDouble(1)`, `rs.getInt(1)`).
        if let Callee::Method { receiver, .. } = callee {
            if matches!(leaf.as_str(), "load" | "loadfromxml" | "read" | "parse")
                && let Some(arg0) = arg_vals.first()
            {
                let a0_dom = state.mir.resolve_str_domain(arg0);
                let (rv, _) = self.eval_operand(receiver, state, span);
                if a0_dom.source_bits != 0 && (rv.ptr.is_some() || dest.is_none()) {
                    let s = a0_dom.origin_span.unwrap_or(span);
                    let ldom =
                        tainted_external(a0_dom.source_bits, info.full_callee.clone(), s).str_dom;
                    self.taint_receiver_stream(receiver, ldom, state, span);
                } else if a0_dom.source_bits == 0
                    && leaf == "read"
                    && let Some(ptr) = &arg0.ptr
                {
                    let rdom = state.mir.resolve_str_domain(&rv);
                    if rdom.source_bits != 0 {
                        let s = rdom.origin_span.unwrap_or(span);
                        let bdom =
                            tainted_external(rdom.source_bits, info.full_callee.clone(), s).str_dom;
                        state.mir.taint_region_str(ptr.region, bdom, false);
                    }
                }
            }
            if let Some(d) = dest
                && let Some(suf) = leaf
                    .strip_prefix("get")
                    .or_else(|| leaf.strip_prefix("read"))
                && let Some(prim_ty) = primitive_numeric_type(lang, suf)
                && state
                    .mir
                    .resolve_str_domain(&self.eval_operand(receiver, state, span).0)
                    .source_bits
                    != 0
            {
                let sym = Some(format!("local_{}", d.0));
                let ret = build_parsed_numeric_val(prim_ty, true, true, None, state, sym);
                self.write_dest(call, ret, state);
                return true;
            }
        }

        false
    }

    fn taint_receiver_stream(
        &self,
        receiver: &Operand,
        dom: StrDomain,
        state: &mut ExecState,
        span: (u32, u32),
    ) {
        let (mut rv, _) = self.eval_operand(receiver, state, span);
        if let Some(ptr) = &rv.ptr {
            state.mir.taint_region_str(ptr.region, dom.clone(), false);
        }
        if let Operand::Copy(rp) = receiver {
            rv.str_dom = dom;
            rv.num.external = true;
            let _ = state.mir.write_place(rp, rv, span, self.module);
        }
    }

    fn write_dest(&self, call: &CallCtx<'_>, val: MirVal, state: &mut ExecState) {
        if let Some(d) = call.dest {
            let _ = state
                .mir
                .write_place(&Place::Local(d), val, call.span, self.module);
        }
    }

    fn alloc_obj_ptr(
        &self,
        cls: Option<&str>,
        span: (u32, u32),
        state: &mut ExecState,
    ) -> Option<PtrVal> {
        state
            .mir
            .alloc_region(
                AllocKind::Object,
                1,
                None,
                None,
                cls.map(str::to_string),
                span,
            )
            .map(PtrVal::new)
    }

    fn check_collection_capacity_arg(
        &mut self,
        cap_v: &MirVal,
        label: &str,
        state: &ExecState,
        span: (u32, u32),
    ) -> bool {
        let is_num = cap_v.ptr.is_none()
            && !matches!(cap_v.ty, MirType::Str)
            && cap_v.str_dom.exact_lit.is_none()
            && (cap_v.ty.is_int() || cap_v.num.is_known || cap_v.num.external);
        if is_num {
            self.check_uncontrolled_alloc_count(cap_v, 4, Some(label), state, span);
        }
        is_num
    }

    fn try_eval_random_numeric(
        &mut self,
        leaf: &str,
        is_random_recv: bool,
        is_secure_random: bool,
        info: &ResolvedCalleeInfo,
        call: &CallCtx<'_>,
        state: &mut ExecState,
    ) -> Option<MirVal> {
        let lang = self.module.language;
        let i32_t = MirType::Int {
            bits: 32,
            signed: true,
        };
        let mk_int = |lo: i128, hi: i128, ty: MirType| {
            let mut v = MirVal::unknown(ty.clone());
            v.num = NumInterval::range(lo, hi, ty, true);
            v.str_dom = StrDomain::numeric_clean();
            v
        };
        let mk_flt = |bits: u8| {
            let mut v = MirVal::unknown(MirType::Float { bits });
            v.flt = Some(FloatState::range(0.0, 1.0, true));
            v.num.external = true;
            v.str_dom = StrDomain::numeric_clean();
            v
        };
        let res_arg = |idx: usize| -> Option<MirVal> {
            let v = call.arg_vals.get(idx)?;
            if !v.num.is_known
                && v.flt.is_none()
                && let Some(path) = call.args.get(idx).and_then(|o| self.operand_expr_path(o))
                && let Some(b) = resolve_primitive_type_bound(&path)
            {
                return Some(primitive_bound_to_val(b));
            }
            Some(v.clone())
        };
        let (min32, max32) = (i128::from(i32::MIN), i128::from(i32::MAX));
        let range_args = |default_lo: i128| -> (i128, i128) {
            match (res_arg(0), res_arg(1)) {
                (None, _) => (default_lo, max32),
                (Some(m), None) if m.num.is_known && m.num.hi > 0 => (0, m.num.hi - 1),
                (Some(a0), Some(a1))
                    if a0.num.is_known && a1.num.is_known && a0.num.lo == a1.num.hi =>
                {
                    (a0.num.lo, a0.num.lo)
                }
                (Some(a0), Some(a1)) => {
                    let lo = if a0.num.is_known { a0.num.lo } else { min32 };
                    let hi = if a1.num.is_known {
                        a1.num.hi.saturating_sub(1)
                    } else {
                        max32
                    };
                    if lo <= hi { (lo, hi) } else { (min32, max32) }
                }
                _ => (0, max32),
            }
        };

        let (val, run_boundary) = if matches!(lang, "c" | "cpp")
            && has_tok("rand random rand32 rand64 arc4random lrand48 mrand48", leaf)
            && matches!(call.callee, Callee::Direct(_))
        {
            let gen_bits = if leaf == "rand64" { 64 } else { 32 };
            let v = match call
                .dest
                .and_then(|d| immediate_int_cast_target(self.func, d, gen_bits))
            {
                Some(cast_ty) => MirVal::tainted_int(cast_ty, None),
                None => match leaf {
                    "rand64" => MirVal::tainted_int(i64_type(), None),
                    "rand32" | "mrand48" => MirVal::tainted_int(i32_t, None),
                    "arc4random" => MirVal::tainted_int(
                        primitive_numeric_type("c", "uint32").unwrap_or(i32_t),
                        None,
                    ),
                    _ => mk_int(0, i128::from(i32::MAX), i32_t),
                },
            };
            (v, matches!(leaf, "rand" | "random"))
        } else if is_random_recv {
            let v = match leaf {
                "next" | "getint32" if lang == "csharp" => {
                    if call.args.is_empty()
                        && let Some(cty) = call
                            .dest
                            .and_then(|d| immediate_int_cast_target(self.func, d, 32))
                    {
                        MirVal::tainted_int(cty, None)
                    } else {
                        let (lo, hi) = range_args(0);
                        mk_int(lo, hi, i32_t)
                    }
                }
                "nextint" => {
                    let (lo, hi) = range_args(i128::from(i32::MIN));
                    mk_int(lo, hi, i32_t)
                }
                "nextlong" | "nextint64" => match (res_arg(0), res_arg(1)) {
                    (Some(m), None) if m.num.is_known && m.num.hi > 0 => {
                        mk_int(0, m.num.hi - 1, i64_type())
                    }
                    (Some(a), Some(b))
                        if a.num.is_known && b.num.is_known && a.num.lo < b.num.hi =>
                    {
                        mk_int(a.num.lo, b.num.hi - 1, i64_type())
                    }
                    _ => MirVal::tainted_int(i64_type(), None),
                },
                "nextfloat" | "nextsingle" => mk_flt(32),
                "nextdouble" => mk_flt(64),
                "nextbytes" | "getbytes" | "getnonzerobytes" | "fill" => {
                    let elem = MirVal::tainted_int(
                        MirType::Int {
                            bits: 8,
                            signed: lang != "csharp",
                        },
                        None,
                    );
                    if let Some(ptr) = call.arg_vals.first().and_then(|a| a.ptr.as_ref())
                        && let Some(reg) = state.mir.regions.get_mut(ptr.region.index())
                    {
                        reg.elems.clear();
                        reg.any_elem = Some(Box::new(elem));
                        reg.init = InitState::Init;
                        MirVal::unknown(MirType::Void)
                    } else if leaf == "getbytes"
                        && let Some(ptr) = self.alloc_obj_ptr(None, call.span, state)
                    {
                        let reg = &mut state.mir.regions[ptr.region.index()];
                        (reg.any_elem, reg.init) = (Some(Box::new(elem)), InitState::Init);
                        let mut out = MirVal::from_ptr(ptr, MirType::Ptr { elem_bits: Some(8) });
                        (out.may_be_null, out.definitely_null) = (false, false);
                        out
                    } else {
                        MirVal::unknown(MirType::Void)
                    }
                }
                "create" if is_secure_random => {
                    let mut out = MirVal::unknown(MirType::Aggregate);
                    out.ptr = self.alloc_obj_ptr(Some("RandomNumberGenerator"), call.span, state);
                    out
                }
                _ => return None,
            };
            (v, !is_secure_random)
        } else {
            return None;
        };

        if run_boundary {
            self.exec_external_boundary_call(info, call, state);
        }
        Some(val)
    }
}

#[inline]
fn has_tok(list: &str, tok: &str) -> bool {
    list.split(' ').any(|t| t == tok)
}

fn tainted_external(src_bits: u64, origin: String, span: (u32, u32)) -> MirVal {
    let mut v = MirVal::tainted_str(src_bits, ALL_INJECTION_HAZ, Some(origin), Some(span));
    v.num.external = true;
    v
}

fn build_allowlist_pred_val(needle: &MirVal, pred: Option<(Place, Vec<String>)>) -> MirVal {
    let mut ret = if let Some((_, ref lits)) = pred
        && let Some(ref ex) = needle.str_dom.exact_lit
    {
        MirVal::from_bool(lits.contains(ex))
    } else {
        MirVal::unknown(MirType::Bool)
    };
    ret.str_dom = StrDomain::numeric_clean();
    if let Some((place, literals)) = pred {
        ret.pred_origin = Some(PredOrigin::StrInAllowlist {
            place,
            literals,
            negated: false,
        });
    }
    ret
}

fn join_region_elems(reg: &crate::state::MemoryRegion) -> Option<MirVal> {
    reg.elems
        .values()
        .chain(reg.any_elem.as_deref())
        .cloned()
        .reduce(|a, b| a.join(&b))
}

fn val_is_external_numeric(v: &MirVal, state: &ExecState) -> bool {
    state.mir.resolve_str_domain(v).source_bits != 0
        || v.num.external
        || v.flt.as_ref().is_some_and(|f| f.external)
        || v.ptr
            .as_ref()
            .and_then(|p| state.mir.regions.get(p.region.index()))
            .is_some_and(|r| r.any_elem.as_deref().is_some_and(|e| e.num.external))
}

/// Unwraps compiler-generated temporary locals (`_t*`) across cast/copy chains so
/// `Math.Abs((long)data)` attaches to `Place::Local(data)` while never jumping past a named local.
fn unwrap_abs_target_place(op: &Operand, state: &ExecState, func: &MirFn) -> Option<Place> {
    let Operand::Copy(mut place) = op.clone() else {
        return None;
    };
    for _ in 0..8 {
        let Place::Local(id) = &place else { break };
        if !func
            .locals
            .get(id.index())
            .is_some_and(|l| l.name.starts_with("_t"))
        {
            break;
        }
        let Some(orig) = state
            .cast_sources
            .get(id)
            .or_else(|| state.copy_aliases.get(id))
        else {
            break;
        };
        place = orig.clone();
    }
    Some(place)
}
