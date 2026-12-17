//! ISO C / C++ / POSIX memory allocation, deallocation, string-length,
//! socket/stream read, buffer copy/format, and printf builtins.

use ironoak_hir::BinOp;
use maple_abi::{ALL_INJECTION_HAZ, BIT_FILE_INPUT, BIT_IPC_NET};
use maple_dataflow::oracle::SinkGrammar;
use maple_value::smt::{CmpOp, LinearExpr, SmtAtom, SmtVar};

use crate::ir::{AllocKind, LocalId, MirType, Operand, Place};
use crate::state::memory::{extract_c_char_code, infer_alloc_target_meta};
use crate::state::val::{TS_CHAR_NARROW, TS_CHAR_WIDE};
use crate::state::{
    DeallocKind, FloatState, InitState, MemFault, MirVal, NumInterval, PtrVal, RegionLife,
    StrDomain, scale_or_div_linear,
};

use super::exec::{ExecState, FreeOrigin};
use super::helpers::{format_str_domain, u64_type, unwrap_value_place};
use super::{
    CallCtx, FnAnalyzer, MAX_SAFE_ALLOC_BYTES, MirTraceStep, RULE_FORMAT_STRING,
    RULE_UNCONTROLLED_ALLOC, ResolvedCalleeInfo, SinkCheckSpec,
};

impl<'a> FnAnalyzer<'a> {
    pub(super) fn try_exec_mem_builtin(
        &mut self,
        info: &ResolvedCalleeInfo,
        call: &CallCtx<'_>,
        state: &mut ExecState,
    ) -> bool {
        let CallCtx {
            dest,
            args,
            arg_vals,
            span,
            ..
        } = *call;
        let leaf = info.method_leaf.to_ascii_lowercase();
        let lang = self.module.language;

        // 0. ISO C `_Noreturn` process termination (`exit`, `_exit`, `_Exit`, `quick_exit`, `abort`)
        //    and `<assert.h>` `assert(cond)` path refinement.
        if matches!(lang, "c" | "cpp")
            && matches!(
                leaf.as_str(),
                "exit" | "_exit" | "quick_exit" | "abort" | "__assert_fail"
            )
        {
            // Push an unsatisfiable contradiction so any dead post-exit fallthrough state
            // is provably infeasible under `state.mir.is_fault_feasible(&[])`.
            state.mir.push_path_atom(SmtAtom::BoolPred {
                key: "__noreturn_exit__".to_string(),
                val: true,
            });
            state.mir.push_path_atom(SmtAtom::BoolPred {
                key: "__noreturn_exit__".to_string(),
                val: false,
            });
            return true;
        }
        if matches!(lang, "c" | "cpp") && leaf == "assert" {
            if let Some(cond_op) = args.first()
                && let Some(refined) = state.mir.refine_edge(cond_op, true, self.module)
            {
                state.mir = refined;
            }
            return true;
        }

        // 1. C/C++ heap/stack allocators (`malloc`, `calloc`, `realloc`, `alloca`, `strdup`, `strndup`, `wcsdup`).
        if matches!(lang, "c" | "cpp")
            && has_tok(
                "malloc calloc realloc alloca _alloca __builtin_alloca _malloca",
                &leaf,
            )
        {
            if leaf == "realloc"
                && let Some(old_ptr_val) = arg_vals.first()
                && !old_ptr_val.definitely_null
                && let Some(fault) = state.mir.free_region(old_ptr_val, DeallocKind::Free, span)
            {
                if let Some(ptr) = &old_ptr_val.ptr {
                    self.faulted_regions.insert(ptr.region);
                }
                self.emit_mem_fault(fault, span, state);
            }
            let arg_iv = |i: usize| {
                arg_vals
                    .get(i)
                    .map(|v| v.num.clone())
                    .unwrap_or_else(|| NumInterval::top(u64_type(), false))
            };
            let (kind, bytes_iv, is_zeroed) = match leaf.as_str() {
                "calloc" => {
                    let prod = match (arg_vals.first(), arg_vals.get(1)) {
                        (Some(a), Some(b)) => {
                            NumInterval::eval_binop(BinOp::Mul, &a.num, &b.num, u64_type()).0
                        }
                        _ => NumInterval::top(u64_type(), false),
                    };
                    (AllocKind::Malloc, prod, true)
                }
                "realloc" => (AllocKind::Malloc, arg_iv(1), false),
                "alloca" | "_alloca" | "__builtin_alloca" | "_malloca" => {
                    (AllocKind::Stack, arg_iv(0), false)
                }
                _ => (AllocKind::Malloc, arg_iv(0), false),
            };

            if kind == AllocKind::Malloc && bytes_iv.external && bytes_iv.hi > MAX_SAFE_ALLOC_BYTES
            {
                let extra = bytes_iv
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
                        RULE_UNCONTROLLED_ALLOC,
                        span,
                        format!("Unbounded external size passed to `{leaf}`."),
                        format!(
                            "allocation size upper bound {} exceeds safe limit",
                            bytes_iv.hi
                        ),
                        true,
                        vec![MirTraceStep {
                            file_id: self.module.file_id,
                            span,
                            label: format!("unbounded `{leaf}` allocation"),
                        }],
                    );
                } else {
                    self.refuted_count += 1;
                }
            }

            let size_op = match leaf.as_str() {
                "calloc" | "realloc" => args.get(1),
                _ => args.first(),
            };
            let (elem_bytes, opaque_rescale, is_wide_target) =
                infer_alloc_target_meta(self.func, dest, size_op);
            let cap_bytes = bytes_iv.is_known.then_some(bytes_iv);
            let cap_elems = cap_bytes.as_ref().map(|b| {
                NumInterval::range(
                    b.lo / i128::from(elem_bytes),
                    b.hi / i128::from(elem_bytes),
                    u64_type(),
                    b.external,
                )
            });

            if let Some(d) = dest {
                let mut ret = if let Some(rid) = state
                    .mir
                    .alloc_region(kind, elem_bytes, cap_elems, cap_bytes, None, span)
                {
                    let reg = &mut state.mir.regions[rid.index()];
                    if is_zeroed {
                        reg.init = InitState::Init;
                    }
                    reg.is_alloca = kind == AllocKind::Stack;
                    reg.is_wide_char = is_wide_target;
                    if opaque_rescale {
                        reg.rescale_opaque_struct_if_multiple(8);
                    }
                    let elem_bits = u8::try_from(reg.elem_bytes * 8).ok();
                    // Standard C allocators return a live pointer; keep `may_be_null = false`
                    // unless explicitly null-tested, so normal `p = malloc(n); *p = 1;` doesn't FP.
                    MirVal::from_ptr(PtrVal::new(rid), MirType::Ptr { elem_bits })
                } else {
                    MirVal::unknown(MirType::Ptr { elem_bits: None })
                };
                ret.num.sym = Some(format!("local_{}", d.0));
                let _ = state
                    .mir
                    .write_place(&Place::Local(d), ret, span, self.module);
            }
            return true;
        }

        // 1b. POSIX string duplicators (`strdup`, `strndup`, `wcsdup`) — heap `AllocKind::Malloc`.
        if matches!(lang, "c" | "cpp") && matches!(leaf.as_str(), "strdup" | "strndup" | "wcsdup") {
            let elem_bytes = if leaf == "wcsdup" { 4u32 } else { 1u32 };
            let src_dom = if let Some(src_v) = arg_vals.first() {
                self.check_ptr_underflow(src_v, &leaf, false, span, state);
                state.mir.resolve_str_domain(src_v)
            } else {
                StrDomain::unknown_clean()
            };
            let src_len = arg_vals
                .first()
                .and_then(|v| resolve_str_len_iv(v, &src_dom, &state.mir.regions));
            let eff_len = if leaf == "strndup"
                && let (Some(sl), Some(nv)) = (&src_len, arg_vals.get(1))
                && sl.is_known
                && nv.num.is_known
                && nv.num.lo >= 0
            {
                Some(NumInterval::range(
                    sl.lo.min(nv.num.lo),
                    sl.hi.min(nv.num.hi),
                    u64_type(),
                    sl.external || nv.num.external,
                ))
            } else {
                src_len
            };
            let cap_elems = eff_len.as_ref().filter(|iv| iv.is_known).map(|iv| {
                NumInterval::range(
                    iv.lo.saturating_add(1),
                    iv.hi.saturating_add(1),
                    u64_type(),
                    iv.external,
                )
            });
            let cap_bytes = cap_elems.as_ref().map(|ce| {
                NumInterval::range(
                    ce.lo.saturating_mul(i128::from(elem_bytes)),
                    ce.hi.saturating_mul(i128::from(elem_bytes)),
                    u64_type(),
                    ce.external,
                )
            });
            if let Some(d) = dest {
                let mut ret = if let Some(rid) = state.mir.alloc_region(
                    AllocKind::Malloc,
                    elem_bytes,
                    cap_elems,
                    cap_bytes,
                    None,
                    span,
                ) {
                    let reg = &mut state.mir.regions[rid.index()];
                    reg.init = InitState::Init;
                    reg.is_wide_char = leaf == "wcsdup";
                    reg.str_dom = src_dom.clone();
                    reg.str_len = eff_len;
                    let mut v = MirVal::from_ptr(
                        PtrVal::new(rid),
                        MirType::Ptr {
                            elem_bits: u8::try_from(elem_bytes * 8).ok(),
                        },
                    );
                    v.str_dom = src_dom;
                    v
                } else {
                    let mut v = MirVal::unknown(MirType::Ptr {
                        elem_bits: u8::try_from(elem_bytes * 8).ok(),
                    });
                    v.str_dom = src_dom;
                    v
                };
                ret.num.sym = Some(format!("local_{}", d.0));
                let _ = state
                    .mir
                    .write_place(&Place::Local(d), ret, span, self.module);
            }
            return true;
        }

        // 2. C/C++ deallocators (`free`, `delete`, `delete[]`) with exact `AllocKind` matching automaton.
        if matches!(lang, "c" | "cpp")
            && matches!(
                leaf.as_str(),
                "free" | "delete" | "delete[]" | "delete_array"
            )
        {
            let dk = match leaf.as_str() {
                "delete" => DeallocKind::DeleteScalar,
                "delete[]" | "delete_array" => DeallocKind::DeleteArray,
                _ => DeallocKind::Free,
            };
            if let Some(ptr_val) = arg_vals.first() {
                if ptr_val.definitely_null {
                    return true;
                }
                // Freeing a static string literal (`free("abc")`) is always invalid non-heap free (CWE-590).
                if ptr_val.ptr.is_none() && ptr_val.str_dom.exact_lit.is_some() {
                    self.emit_mem_fault(
                        MemFault::InvalidFree {
                            span,
                            kind: AllocKind::Static,
                        },
                        span,
                        state,
                    );
                    return true;
                }
                // C++ scalar `delete obj` on `new ClassName()` (`AllocKind::Object`) is valid;
                // `free(obj)` and `delete[] obj` remain exact CWE-762 mismatches.
                let is_valid_cpp_obj_delete = lang == "cpp"
                    && dk == DeallocKind::DeleteScalar
                    && ptr_val.ptr.as_ref().is_some_and(|p| {
                        state
                            .mir
                            .regions
                            .get(p.region.index())
                            .is_some_and(|r| r.alloc_kind == AllocKind::Object)
                    });
                let origin = FreeOrigin {
                    file_id: self.module.file_id,
                    callee_span: span,
                    call_span: span,
                };
                if is_valid_cpp_obj_delete
                    && let Some(ptr) = &ptr_val.ptr
                    && let Some(reg) = state.mir.regions.get_mut(ptr.region.index())
                {
                    let fault = if reg.life == RegionLife::Freed {
                        Some(MemFault::DoubleFree {
                            span,
                            free_span: reg.free_span,
                        })
                    } else if ptr.is_nonzero_offset() {
                        Some(MemFault::InvalidFree {
                            span,
                            kind: AllocKind::Object,
                        })
                    } else {
                        reg.life = RegionLife::Freed;
                        reg.free_span = Some(span);
                        state.region_free_origin.insert(ptr.region, origin);
                        None
                    };
                    if let Some(f) = fault {
                        self.faulted_regions.insert(ptr.region);
                        self.emit_mem_fault(f, span, state);
                    }
                    return true;
                }
                if let Some(fault) = state.mir.free_region(ptr_val, dk, span) {
                    if let Some(ptr) = &ptr_val.ptr {
                        self.faulted_regions.insert(ptr.region);
                    }
                    self.emit_mem_fault(fault, span, state);
                } else if let Some(ptr) = &ptr_val.ptr {
                    state.region_free_origin.insert(ptr.region, origin);
                }
            }
            return true;
        }

        // 3. `strlen` / `wcslen` / `mb_strlen` — exact ISO C99 `0 <= len < cap` + SMT atoms + width/underread checks.
        if matches!(leaf.as_str(), "strlen" | "wcslen" | "strnlen" | "mb_strlen") {
            let is_wide_len = leaf == "wcslen";
            let is_narrow_len = matches!(leaf.as_str(), "strlen" | "strnlen");
            let mut narrow_on_wide = false;
            let mut wide_on_narrow_buf = false;
            if let Some(arg0) = arg_vals.first() {
                self.check_ptr_underflow(arg0, &leaf, false, span, state);
                let orig_eb = self.orig_pointee_width(args.first(), state);
                let arg_ts = arg0.typestate | self.orig_local_typestate(args.first(), state);
                let reg_info = arg0
                    .ptr
                    .as_ref()
                    .and_then(|p| state.mir.regions.get(p.region.index()))
                    .map(|r| (r.elem_bytes, r.alloc_kind, r.is_wide_char));
                if matches!(lang, "c" | "cpp") {
                    if is_narrow_len
                        && ((arg_ts & TS_CHAR_WIDE) != 0
                            || orig_eb == Some(4)
                            || reg_info.is_some_and(|(e, _, w)| w || e >= 2))
                    {
                        narrow_on_wide = true;
                    } else if is_wide_len
                        && (arg_ts & TS_CHAR_WIDE) == 0
                        && !reg_info.is_some_and(|(_, _, w)| w)
                    {
                        let known_narrow = orig_eb == Some(1)
                            || reg_info.is_some_and(|(e, k, _)| e == 1 && k == AllocKind::Stack)
                            || (arg_ts & TS_CHAR_NARROW) != 0;
                        let narrow_lit = arg0.ptr.is_none() && arg0.str_dom.exact_lit.is_some();
                        if known_narrow || narrow_lit {
                            wide_on_narrow_buf = known_narrow;
                            if state.mir.is_fault_feasible(&[]) {
                                self.emit_mem_fault(
                                    MemFault::OobRead {
                                        span,
                                        desc:
                                            "`wcslen` reads wide elements from narrow `char` buffer"
                                                .to_string(),
                                    },
                                    span,
                                    state,
                                );
                            }
                        }
                    }
                    if (is_wide_len || is_narrow_len) && !narrow_on_wide && !wide_on_narrow_buf {
                        let bit = if is_wide_len {
                            TS_CHAR_WIDE
                        } else {
                            TS_CHAR_NARROW
                        };
                        self.stamp_char_width(args.first(), bit, state);
                        if is_wide_len
                            && let Some(ptr) = &arg0.ptr
                            && let Some(reg) = state.mir.regions.get_mut(ptr.region.index())
                            && reg.elem_bytes >= 2
                        {
                            reg.is_wide_char = true;
                        }
                    }
                }
                if let Some(ptr) = &arg0.ptr
                    && let Some(reg) = state.mir.regions.get(ptr.region.index())
                    && reg.life == RegionLife::Freed
                {
                    self.emit_mem_fault(
                        MemFault::UseAfterFree {
                            span,
                            free_span: reg.free_span,
                            desc: format!("`{leaf}` called on freed region #{}", reg.id.0),
                        },
                        span,
                        state,
                    );
                }
            }
            let sym_name = dest
                .map(|d| format!("local_{}", d.0))
                .unwrap_or_else(|| format!("__len_{}", span.0));
            let (len_iv, cap_opt) = if narrow_on_wide || wide_on_narrow_buf {
                let hi = if narrow_on_wide {
                    1
                } else {
                    arg_vals
                        .first()
                        .and_then(|a| a.str_dom.exact_lit.as_ref())
                        .map_or(1, |s| (s.len() / 4) as i128)
                };
                (
                    NumInterval::range(0, hi, u64_type(), false).with_sym(sym_name.clone()),
                    None,
                )
            } else if let Some(arg0) = arg_vals.first() {
                if let Some(ref lit) = arg0.str_dom.exact_lit {
                    (NumInterval::exact(lit.len() as i128, u64_type()), None)
                } else if let Some(ptr) = &arg0.ptr
                    && let Some(reg) = state.mir.regions.get(ptr.region.index())
                {
                    let iv = reg.strlen_interval(Some(sym_name.clone()));
                    let cap = reg.effective_cap_elems().and_then(|c| c.exact_val());
                    (iv, cap)
                } else {
                    (
                        NumInterval::range(
                            0,
                            i64::MAX as i128,
                            u64_type(),
                            arg0.str_dom.source_bits != 0,
                        )
                        .with_sym(sym_name.clone()),
                        None,
                    )
                }
            } else {
                (
                    NumInterval::range(0, i64::MAX as i128, u64_type(), false),
                    None,
                )
            };

            if let Some(d) = dest {
                let mut ret = MirVal::unknown(u64_type());
                ret.num = len_iv.clone();
                ret.num.sym = Some(sym_name.clone());
                ret.str_dom = StrDomain::numeric_clean();
                ret.ts_must_safe |= crate::state::TS_LINEAR_LEN;

                if let Some(exact) = len_iv.exact_val() {
                    state.linear_exprs.insert(d, LinearExpr::from_const(exact));
                    state.mir.push_path_atom(SmtAtom::LinearCmp {
                        lhs: LinearExpr::from_var(SmtVar(sym_name)),
                        op: CmpOp::Eq,
                        rhs: exact,
                    });
                } else {
                    state
                        .linear_exprs
                        .insert(d, LinearExpr::from_var(SmtVar(sym_name.clone())));
                    state.mir.push_path_atom(SmtAtom::LinearCmp {
                        lhs: LinearExpr::from_var(SmtVar(sym_name.clone())),
                        op: CmpOp::Ge,
                        rhs: 0,
                    });
                    if let Some(cap) = cap_opt
                        && cap >= 1
                    {
                        state.mir.push_path_atom(SmtAtom::LinearCmp {
                            lhs: LinearExpr::from_var(SmtVar(sym_name)),
                            op: CmpOp::Le,
                            rhs: cap - 1,
                        });
                    }
                }
                let _ = state
                    .mir
                    .write_place(&Place::Local(d), ret, span, self.module);
            }
            return true;
        }

        // 4. `recv` / `recvfrom` / `read` / `fread` — byte-capacity sound bounds + SMT `ret <= count_arg` + tainted buffer!
        if matches!(lang, "c" | "cpp")
            && matches!(leaf.as_str(), "recv" | "recvfrom" | "read" | "fread")
        {
            let is_fread = leaf == "fread";
            let (buf_idx, count_idx) = if is_fread { (0, 2) } else { (1, 2) };
            let count_val = arg_vals.get(count_idx);
            let count_expr = args
                .get(count_idx)
                .and_then(|op| state.operand_linear_expr(op, self.module));

            // Total byte count written: `size * nmemb` for `fread`, `len` bytes for `recv`/`recvfrom`/`read`.
            let (write_bytes_iv, write_bytes_expr) = if is_fread {
                let sz_v = arg_vals.get(1);
                let bytes_iv = match (sz_v, count_val) {
                    (Some(s), Some(c)) => {
                        Some(NumInterval::eval_binop(BinOp::Mul, &s.num, &c.num, u64_type()).0)
                    }
                    _ => None,
                };
                let bytes_expr = match (
                    sz_v.and_then(|s| s.num.exact_val()),
                    &count_expr,
                    count_val.and_then(|c| c.num.exact_val()),
                    args.get(1)
                        .and_then(|op| state.operand_linear_expr(op, self.module)),
                ) {
                    (Some(sz_c), Some(ce), _, _) => scale_or_div_linear(ce, BinOp::Mul, sz_c),
                    (_, _, Some(cnt_c), Some(se)) => scale_or_div_linear(&se, BinOp::Mul, cnt_c),
                    _ => None,
                };
                (bytes_iv, bytes_expr)
            } else {
                (count_val.map(|c| c.num.clone()), count_expr.clone())
            };

            // Mark destination buffer as tainted + initialized and check byte capacity + underwrite.
            if let Some(buf_v) = arg_vals.get(buf_idx) {
                self.check_ptr_underflow(buf_v, &leaf, true, span, state);
                let mut tainted_buf =
                    MirVal::tainted_str(BIT_IPC_NET, ALL_INJECTION_HAZ, None, Some(span));
                tainted_buf.num.external = true;
                if let Some(ptr) = &buf_v.ptr
                    && ptr.region.index() < state.mir.regions.len()
                {
                    // Check if byte count exceeds remaining byte capacity (`cap_elems * elem_bytes`).
                    let (elem_bytes, cap_bytes_opt) = {
                        let reg = &state.mir.regions[ptr.region.index()];
                        (reg.elem_bytes.max(1), reg.effective_cap_bytes())
                    };
                    if let Some(ref wb_iv) = write_bytes_iv
                        && let Some(cap_b) = cap_bytes_opt
                        && let Some(exact_cap_b) = cap_b.exact_val()
                    {
                        let base_elem_expr = ptr
                            .offset_elems
                            .exact_val()
                            .map(LinearExpr::from_const)
                            .or_else(|| {
                                ptr.offset_elems
                                    .sym
                                    .as_ref()
                                    .map(|s| LinearExpr::from_var(SmtVar(s.clone())))
                            })
                            .unwrap_or_else(LinearExpr::zero);
                        let base_byte_expr = scale_or_div_linear(
                            &base_elem_expr,
                            BinOp::Mul,
                            i128::from(elem_bytes),
                        )
                        .unwrap_or(base_elem_expr);
                        let rem_b = state.mir.regions[ptr.region.index()]
                            .remaining_cap_bytes(ptr)
                            .map(|r| r.hi)
                            .unwrap_or(exact_cap_b);
                        let over_atoms: Vec<SmtAtom> = write_bytes_expr
                            .as_ref()
                            .and_then(|wexpr| base_byte_expr.add(wexpr))
                            .map(|end_expr| {
                                vec![SmtAtom::LinearCmp {
                                    lhs: end_expr,
                                    op: CmpOp::Gt,
                                    rhs: exact_cap_b,
                                }]
                            })
                            .unwrap_or_default();
                        let exceeds = wb_iv.is_known
                            && wb_iv.lo > rem_b
                            && state.mir.is_fault_feasible(&over_atoms);
                        if exceeds {
                            self.emit_mem_fault(
                                MemFault::BufferOverflow {
                                    span,
                                    desc: format!(
                                        "`{leaf}` byte count [{}, {}] exceeds {exact_cap_b}-byte buffer capacity",
                                        wb_iv.lo, wb_iv.hi
                                    ),
                                },
                                span,
                                state,
                            );
                        }
                    }
                    let is_append = ptr.offset_elems.exact_val() != Some(0);
                    state
                        .mir
                        .taint_region_str(ptr.region, tainted_buf.str_dom.clone(), is_append);
                    let reg = &mut state.mir.regions[ptr.region.index()];
                    reg.init = InitState::Init;
                    reg.any_elem = Some(Box::new(match &reg.any_elem {
                        Some(prev) => prev.join(&tainted_buf),
                        None => tainted_buf.clone(),
                    }));
                }
                if let Some(buf_op) = args.get(buf_idx)
                    && let Operand::Copy(buf_place) = buf_op
                {
                    let (mut cur, _) = self.read_place_exec(buf_place, state, span);
                    cur.str_dom = buf_v
                        .ptr
                        .as_ref()
                        .and_then(|p| state.mir.regions.get(p.region.index()))
                        .map(|r| r.str_dom.clone())
                        .unwrap_or(tainted_buf.str_dom);
                    cur.init = InitState::Init;
                    let _ = state.mir.write_place(buf_place, cur, span, self.module);
                }
            }

            // Return value: `[0, nmemb_hi]` for `fread`, `[-1, count_hi]` for `recv`/`read`, with SMT `ret <= count_expr`.
            if let Some(d) = dest {
                let sym_name = format!("local_{}", d.0);
                let hi = count_val
                    .filter(|c| c.num.is_known && c.num.hi >= 0)
                    .map(|c| c.num.hi)
                    .unwrap_or(i64::MAX as i128);
                let (lo_bound, ret_ty) = if is_fread {
                    (0i128, u64_type())
                } else {
                    (
                        -1i128,
                        MirType::Int {
                            bits: 32,
                            signed: true,
                        },
                    )
                };
                let mut ret = MirVal::unknown(ret_ty.clone());
                ret.num = NumInterval::range(lo_bound, hi, ret_ty, true).with_sym(sym_name.clone());
                ret.str_dom = StrDomain::numeric_clean();

                state
                    .linear_exprs
                    .insert(d, LinearExpr::from_var(SmtVar(sym_name.clone())));
                state.mir.push_path_atom(SmtAtom::LinearCmp {
                    lhs: LinearExpr::from_var(SmtVar(sym_name.clone())),
                    op: CmpOp::Ge,
                    rhs: lo_bound,
                });
                if let Some(cexpr) = count_expr
                    && let Some(diff) = LinearExpr::from_var(SmtVar(sym_name)).sub(&cexpr)
                {
                    state.mir.push_path_atom(SmtAtom::LinearCmp {
                        lhs: diff,
                        op: CmpOp::Le,
                        rhs: 0,
                    });
                }
                let _ = state
                    .mir
                    .write_place(&Place::Local(d), ret, span, self.module);
            }
            return true;
        }

        // 5. `gets` (always unbounded BOF) and `fgets`/`fgetws`/`scanf`/`fscanf`/`sscanf`/`wscanf`/`fwscanf`/`swscanf`.
        if matches!(lang, "c" | "cpp")
            && has_tok(
                "gets fgets fgetws scanf fscanf sscanf wscanf fwscanf swscanf",
                &leaf,
            )
        {
            if leaf == "gets" && state.mir.is_fault_feasible(&[]) {
                self.emit_mem_fault(
                    MemFault::BufferOverflow {
                        span,
                        desc: "unbounded `gets()` call always risks stack/heap buffer overflow"
                            .to_string(),
                    },
                    span,
                    state,
                );
            }
            let tainted = MirVal::tainted_str(BIT_FILE_INPUT, ALL_INJECTION_HAZ, None, Some(span));
            match leaf.as_str() {
                "gets" | "fgets" | "fgetws" => {
                    if let Some(dst_v) = arg_vals.first() {
                        self.check_ptr_underflow(dst_v, &leaf, true, span, state);
                        if matches!(leaf.as_str(), "fgets" | "fgetws")
                            && let (Some(ptr), Some(cnt_v)) = (&dst_v.ptr, arg_vals.get(1))
                            && let Some(reg) = state.mir.regions.get(ptr.region.index())
                            && let Some(rem_e) = reg.remaining_cap_elems(ptr)
                            && rem_e.is_known
                            && ((cnt_v.num.is_known
                                && (cnt_v.num.lo < 0 || cnt_v.num.hi > rem_e.hi))
                                || (!cnt_v.num.is_known && cnt_v.num.external))
                            && state.mir.is_fault_feasible(&[])
                        {
                            self.emit_mem_fault(
                                MemFault::BufferOverflow {
                                    span,
                                    desc: format!(
                                        "`{leaf}` count [{}, {}] exceeds remaining buffer capacity {}",
                                        cnt_v.num.lo, cnt_v.num.hi, rem_e.hi
                                    ),
                                },
                                span,
                                state,
                            );
                        }
                    }
                    if let Some(arg0) = args.first() {
                        self.taint_buffer_arg(arg0, arg_vals.first(), &tainted, false, state, span);
                    }
                    if leaf == "fgetws"
                        && let Some(ptr) = arg_vals.first().and_then(|v| v.ptr.as_ref())
                        && let Some(reg) = state.mir.regions.get_mut(ptr.region.index())
                    {
                        reg.is_wide_char = true;
                    }
                    if let Some(d) = dest {
                        let mut ret = arg_vals.first().cloned().unwrap_or_else(|| tainted.clone());
                        ret.str_dom = tainted.str_dom;
                        let _ = state
                            .mir
                            .write_place(&Place::Local(d), ret, span, self.module);
                    }
                }
                "scanf" | "fscanf" | "sscanf" | "wscanf" | "fwscanf" | "swscanf" => {
                    let fmt_idx = if matches!(leaf.as_str(), "scanf" | "wscanf") {
                        0
                    } else {
                        1
                    };
                    let fmt_str = arg_vals
                        .get(fmt_idx)
                        .and_then(|v| state.mir.resolve_str_domain(v).exact_lit)
                        .unwrap_or_default();
                    let src_external = if matches!(leaf.as_str(), "sscanf" | "swscanf") {
                        arg_vals
                            .first()
                            .is_some_and(|v| state.mir.resolve_str_domain(v).source_bits != 0)
                    } else {
                        true
                    };
                    let num_ty = parse_scanf_numeric_type(&fmt_str);
                    for (idx, arg_op) in args.iter().enumerate().skip(fmt_idx + 1) {
                        let target_sym = arg_vals
                            .get(idx)
                            .and_then(|av| av.ptr.as_ref())
                            .and_then(|p| state.addr_aliases.get(&p.region))
                            .and_then(|pl| match pl {
                                Place::Local(id) => Some(format!("local_{}", id.0)),
                                _ => None,
                            });
                        let out_v = if let Some(ref ty) = num_ty {
                            if ty.is_float() {
                                let mut nv = MirVal::unknown(ty.clone());
                                nv.flt = Some(FloatState::top(src_external));
                                nv.num.external = src_external;
                                nv.num.sym = target_sym;
                                nv.str_dom = StrDomain::numeric_clean();
                                nv
                            } else if src_external {
                                MirVal::tainted_int(ty.clone(), target_sym)
                            } else {
                                let mut nv = MirVal::unknown(ty.clone());
                                nv.num.sym = target_sym;
                                nv.str_dom = StrDomain::numeric_clean();
                                nv
                            }
                        } else if src_external {
                            tainted.clone()
                        } else {
                            MirVal::unknown(MirType::Str)
                        };
                        self.write_out_arg(arg_op, arg_vals.get(idx), out_v, state, span);
                    }
                    write_numeric_i32_ret(dest, state, span, self.module);
                }
                _ => {}
            }
            return true;
        }

        // 6. ISO C/C++ buffer copy/format functions (`memcpy`, `memmove`, `wmemcpy`, `wmemmove`,
        //    `strcpy`, `strncpy`, `strcat`, `strncat`, `wcscpy`, `wcsncpy`, `wcscat`, `wcsncat`,
        //    `sprintf`, `snprintf`, `swprintf`, `snwprintf`, `memset`, `wmemset`).
        if matches!(lang, "c" | "cpp")
            && has_tok(
                "memcpy memmove wmemcpy wmemmove strcpy strncpy strcat strncat wcscpy wcsncpy wcscat wcsncat sprintf snprintf _snprintf swprintf snwprintf _snwprintf memset wmemset",
                &leaf,
            )
        {
            self.exec_c_buffer_op(&leaf, dest, args, arg_vals, state, span);
            return true;
        }

        // 7. `printf` / `fprintf` / `vprintf` format-string & negative-offset pointer read check.
        if matches!(lang, "c" | "cpp")
            && matches!(
                leaf.as_str(),
                "printf" | "fprintf" | "wprintf" | "fwprintf" | "vprintf" | "vfprintf" | "syslog"
            )
        {
            let fmt_idx = match leaf.as_str() {
                "fprintf" | "fwprintf" | "vfprintf" | "syslog" => 1,
                _ => 0,
            };
            for av in arg_vals.iter().skip(fmt_idx) {
                self.check_ptr_underflow(av, &leaf, false, span, state);
            }
            if let Some(fmt_v) = arg_vals.get(fmt_idx)
                && state.mir.resolve_str_domain(fmt_v).source_bits != 0
            {
                self.check_c_fmt_sink(fmt_v, span, state);
            }
            write_numeric_i32_ret(dest, state, span, self.module);
            return true;
        }

        false
    }

    /// SMT-verified check for negative pointer-offset underwrite (`is_write == true`, CWE-124)
    /// or underread (`is_write == false`, CWE-127) on C/C++ buffer pointers.
    pub(super) fn check_ptr_underflow(
        &mut self,
        ptr_val: &MirVal,
        op_name: &str,
        is_write: bool,
        span: (u32, u32),
        state: &ExecState,
    ) {
        let Some(ptr) = &ptr_val.ptr else {
            return;
        };
        if !ptr.may_be_negative() {
            return;
        }
        let extra = if ptr.is_definitely_negative() {
            Vec::new()
        } else {
            ptr.offset_elems
                .sym
                .as_ref()
                .map(|s| {
                    vec![SmtAtom::LinearCmp {
                        lhs: LinearExpr::from_var(SmtVar(s.clone())),
                        op: CmpOp::Lt,
                        rhs: 0,
                    }]
                })
                .unwrap_or_default()
        };
        if !state.mir.is_fault_feasible(&extra) {
            self.refuted_count += 1;
            return;
        }
        let verb = if is_write { "writes to" } else { "reads from" };
        let desc = format!(
            "`{op_name}` {verb} pointer at negative offset [{}, {}] before buffer start",
            ptr.offset_elems.lo, ptr.offset_elems.hi
        );
        let fault = if is_write {
            MemFault::BufferOverflow { span, desc }
        } else {
            MemFault::OobRead { span, desc }
        };
        self.emit_mem_fault(fault, span, state);
    }

    fn check_c_fmt_sink(&mut self, fmt_v: &MirVal, span: (u32, u32), state: &ExecState) {
        self.verify_and_emit_injection_sink(
            fmt_v,
            SinkCheckSpec {
                rule_id: RULE_FORMAT_STRING,
                hazard_mask: ALL_INJECTION_HAZ,
                grammar: Some(SinkGrammar::FormatString),
                recv_expr_lower: None,
                span,
                custom_trace: None,
            },
            state,
        );
    }

    pub(super) fn exec_c_buffer_op(
        &mut self,
        leaf: &str,
        dest: Option<LocalId>,
        args: &[Operand],
        arg_vals: &[MirVal],
        state: &mut ExecState,
        span: (u32, u32),
    ) {
        let Some(dst_v) = arg_vals.first() else {
            return;
        };

        // Check destination negative-offset underwrite (CWE-124) unconditionally.
        self.check_ptr_underflow(dst_v, leaf, true, span, state);

        // Check `sprintf(dst, fmt, ...)` / `snprintf(dst, n, fmt, ...)` / `swprintf` / `snwprintf` format string + capacity.
        if matches!(
            leaf,
            "sprintf" | "snprintf" | "_snprintf" | "swprintf" | "snwprintf" | "_snwprintf"
        ) {
            let fmt_idx = if leaf == "sprintf" { 1 } else { 2 };
            if fmt_idx == 2
                && let (Some(dst_ptr), Some(cnt_v)) = (&dst_v.ptr, arg_vals.get(1))
                && let Some(reg) = state.mir.regions.get(dst_ptr.region.index())
                && let Some(rem_e) = reg.remaining_cap_elems(dst_ptr)
                && rem_e.is_known
                && ((cnt_v.num.is_known && (cnt_v.num.lo < 0 || cnt_v.num.hi > rem_e.hi))
                    || (!cnt_v.num.is_known && cnt_v.num.external))
                && state.mir.is_fault_feasible(&[])
            {
                self.emit_mem_fault(
                    MemFault::BufferOverflow {
                        span,
                        desc: format!(
                            "`{leaf}` count [{}, {}] exceeds remaining buffer capacity {}",
                            cnt_v.num.lo, cnt_v.num.hi, rem_e.hi
                        ),
                    },
                    span,
                    state,
                );
            }
            if let Some(fmt_v) = arg_vals.get(fmt_idx) {
                self.check_ptr_underflow(fmt_v, leaf, false, span, state);
                let fmt_dom = state.mir.resolve_str_domain(fmt_v);
                if fmt_dom.source_bits != 0 {
                    self.check_c_fmt_sink(fmt_v, span, state);
                }
                let fmt_args = arg_vals.get(fmt_idx + 1..).unwrap_or(&[]);
                for av in fmt_args {
                    self.check_ptr_underflow(av, leaf, false, span, state);
                }
                let formatted = format_str_domain(&fmt_dom, fmt_args, &state.mir);
                let mut res = MirVal::unknown(MirType::Str);
                res.str_dom = formatted;
                if let Some(dst_op) = args.first() {
                    self.taint_buffer_arg(dst_op, Some(dst_v), &res, false, state, span);
                }
            }
            write_numeric_i32_ret(dest, state, span, self.module);
            return;
        }

        // Check `memset(dst, ch, count)` / `wmemset(dst, ch, count)`.
        if matches!(leaf, "memset" | "wmemset") {
            let is_wide = leaf == "wmemset";
            if let (Some(ptr), Some(cnt_v)) = (&dst_v.ptr, arg_vals.get(2))
                && ptr.region.index() < state.mir.regions.len()
            {
                let cap_check = {
                    let reg = &state.mir.regions[ptr.region.index()];
                    if is_wide {
                        reg.remaining_cap_elems(ptr)
                    } else {
                        reg.remaining_cap_bytes(ptr)
                    }
                };
                if let Some(cap) = cap_check
                    && cap.is_known
                    && ((cnt_v.num.is_known && (cnt_v.num.lo < 0 || cnt_v.num.hi > cap.hi))
                        || (!cnt_v.num.is_known && cnt_v.num.external))
                    && state.mir.is_fault_feasible(&[])
                {
                    self.emit_mem_fault(
                        MemFault::BufferOverflow {
                            span,
                            desc: format!(
                                "`{leaf}` count [{}, {}] exceeds destination {} capacity {}",
                                cnt_v.num.lo,
                                cnt_v.num.hi,
                                if is_wide { "element" } else { "byte" },
                                cap.hi
                            ),
                        },
                        span,
                        state,
                    );
                }
                let fill_val = arg_vals.get(1).and_then(extract_c_char_code);
                let at_base = ptr.offset_elems.exact_val() == Some(0);
                state.mir.regions[ptr.region.index()]
                    .record_memset(fill_val, &cnt_v.num, is_wide, at_base);
            }
            if let Some(Operand::Copy(place)) = args.first() {
                let (mut cur, _) = self.read_place_exec(place, state, span);
                cur.init = InitState::Init;
                let _ = state.mir.write_place(place, cur, span, self.module);
            }
            if let Some(d) = dest {
                let mut ret = dst_v.clone();
                ret.init = InitState::Init;
                let _ = state
                    .mir
                    .write_place(&Place::Local(d), ret, span, self.module);
            }
            return;
        }

        // `memcpy`, `memmove`, `wmemcpy`, `wmemmove`, `strcpy`, `strncpy`, `strcat`, `strncat`, `wcscpy`, `wcsncpy`, `wcscat`, `wcsncat`.
        let Some(src_v) = arg_vals.get(1) else {
            return;
        };
        // Check source negative-offset underread (CWE-127) unconditionally.
        self.check_ptr_underflow(src_v, leaf, false, span, state);

        let is_byte_counted = matches!(leaf, "memcpy" | "memmove");
        let is_wide_mem_counted = matches!(leaf, "wmemcpy" | "wmemmove");
        let is_wide_op = matches!(
            leaf,
            "wcscpy" | "wcsncpy" | "wcscat" | "wcsncat" | "wmemcpy" | "wmemmove"
        );
        let is_narrow_str = matches!(leaf, "strcpy" | "strncpy" | "strcat" | "strncat");
        let is_elem_counted = matches!(
            leaf,
            "strncpy" | "strncat" | "wcsncpy" | "wcsncat" | "wmemcpy" | "wmemmove"
        );
        let is_concat = matches!(leaf, "strcat" | "strncat" | "wcscat" | "wcsncat");

        // Wide/narrow string character-width consistency check (ISO C99 char vs wchar_t).
        let mut emitted_bof = false;
        if is_wide_op || is_narrow_str {
            let src_ts = src_v.typestate | self.orig_local_typestate(args.get(1), state);
            let src_reg_wide = src_v
                .ptr
                .as_ref()
                .and_then(|p| state.mir.regions.get(p.region.index()))
                .is_some_and(|r| r.is_wide_char);
            let src_eb = self.orig_pointee_width(args.get(1), state).or_else(|| {
                src_v
                    .ptr
                    .as_ref()
                    .and_then(|p| state.mir.regions.get(p.region.index()))
                    .filter(|r| r.alloc_kind == AllocKind::Stack)
                    .map(|r| r.elem_bytes)
            });
            let mismatch = (is_wide_op
                && !src_reg_wide
                && (src_ts & TS_CHAR_NARROW != 0 || src_eb == Some(1)))
                || (is_narrow_str
                    && (src_reg_wide || src_ts & TS_CHAR_WIDE != 0 || src_eb == Some(4)));
            if mismatch && state.mir.is_fault_feasible(&[]) {
                emitted_bof = true;
                self.emit_mem_fault(
                    MemFault::BufferOverflow {
                        span,
                        desc: format!(
                            "`{leaf}` copies string with mismatched wide/narrow character width"
                        ),
                    },
                    span,
                    state,
                );
            }
        }

        if let Some(dst_ptr) = &dst_v.ptr
            && dst_ptr.region.index() < state.mir.regions.len()
        {
            let dst_reg = &state.mir.regions[dst_ptr.region.index()];
            let dst_rem_bytes = min_remaining_cap(&state.mir.regions, dst_ptr, true);
            let dst_rem_elems = min_remaining_cap(&state.mir.regions, dst_ptr, false);
            let dst_cur_len = dst_reg
                .str_len
                .as_ref()
                .filter(|iv| iv.is_known)
                .map(|iv| iv.hi);

            if is_byte_counted && let Some(cnt_v) = arg_vals.get(2) {
                if let Some(cap_b) = &dst_rem_bytes
                    && cap_b.is_known
                    && ((cnt_v.num.is_known && (cnt_v.num.lo < 0 || cnt_v.num.hi > cap_b.hi))
                        || (!cnt_v.num.is_known && cnt_v.num.external))
                    && state.mir.is_fault_feasible(&[])
                {
                    self.emit_mem_fault(
                        MemFault::BufferOverflow {
                            span,
                            desc: format!(
                                "`{leaf}` copies [{}, {}] bytes into {}-byte remaining buffer",
                                cnt_v.num.lo, cnt_v.num.hi, cap_b.hi
                            ),
                        },
                        span,
                        state,
                    );
                }
                // Check source OOB read against remaining byte capacity.
                if let Some(src_ptr) = &src_v.ptr
                    && let Some(src_reg) = state.mir.regions.get(src_ptr.region.index())
                    && let Some(src_b) = src_reg.remaining_cap_bytes(src_ptr)
                    && src_b.is_known
                    && cnt_v.num.is_known
                    && cnt_v.num.hi > src_b.hi
                    && state.mir.is_fault_feasible(&[])
                {
                    self.emit_mem_fault(
                        MemFault::OobRead {
                            span,
                            desc: format!(
                                "`{leaf}` reads {} bytes from {}-byte remaining source buffer",
                                cnt_v.num.hi, src_b.hi
                            ),
                        },
                        span,
                        state,
                    );
                }
            } else if is_elem_counted && let Some(cnt_v) = arg_vals.get(2) {
                let over_elem = dst_rem_elems.as_ref().is_some_and(|cap_e| {
                    cap_e.is_known
                        && ((cnt_v.num.is_known && (cnt_v.num.lo < 0 || cnt_v.num.hi > cap_e.hi))
                            || (!cnt_v.num.is_known && cnt_v.num.external))
                });
                let over_wide_bytes = is_wide_op
                    && dst_rem_bytes.as_ref().is_some_and(|cap_b| {
                        cap_b.is_known
                            && cnt_v.num.is_known
                            && cnt_v.num.hi.saturating_mul(4) > cap_b.hi
                    });
                if !emitted_bof
                    && (over_elem || over_wide_bytes)
                    && state.mir.is_fault_feasible(&[])
                {
                    self.emit_mem_fault(
                        MemFault::BufferOverflow {
                            span,
                            desc: format!(
                                "`{leaf}` count [{}, {}] exceeds remaining buffer capacity",
                                cnt_v.num.lo, cnt_v.num.hi
                            ),
                        },
                        span,
                        state,
                    );
                }
                if is_wide_mem_counted
                    && let Some(src_ptr) = &src_v.ptr
                    && let Some(src_reg) = state.mir.regions.get(src_ptr.region.index())
                    && let Some(src_e) = src_reg.remaining_cap_elems(src_ptr)
                    && src_e.is_known
                    && cnt_v.num.is_known
                    && cnt_v.num.hi > src_e.hi
                    && state.mir.is_fault_feasible(&[])
                {
                    self.emit_mem_fault(
                        MemFault::OobRead {
                            span,
                            desc: format!(
                                "`{leaf}` reads {} elements from {}-element remaining source buffer",
                                cnt_v.num.hi, src_e.hi
                            ),
                        },
                        span,
                        state,
                    );
                }
            } else if !is_byte_counted && !is_elem_counted {
                // Unbounded `strcpy`/`strcat`/`wcscpy`/`wcscat`: check exact source len (+ dst len for concat) or taint!
                let resolved_src = state.mir.resolve_str_domain(src_v);
                let src_len =
                    resolve_str_len_iv(src_v, &resolved_src, &state.mir.regions).map(|iv| iv.hi);
                let base_len = if is_concat {
                    dst_cur_len.unwrap_or(0)
                } else {
                    0
                };
                let op_eb = if is_wide_op { 4i128 } else { 1i128 };
                let over_elem = dst_rem_elems.as_ref().is_some_and(|cap_e| {
                    cap_e.is_known
                        && match src_len {
                            Some(slen) => {
                                base_len.saturating_add(slen).saturating_add(1) > cap_e.hi
                            }
                            None => resolved_src.source_bits != 0,
                        }
                });
                let over_bytes = dst_rem_bytes.as_ref().is_some_and(|cap_b| {
                    cap_b.is_known
                        && src_len.is_some_and(|slen| {
                            base_len
                                .saturating_add(slen)
                                .saturating_add(1)
                                .saturating_mul(op_eb)
                                > cap_b.hi
                        })
                });
                if !emitted_bof && (over_elem || over_bytes) && state.mir.is_fault_feasible(&[]) {
                    self.emit_mem_fault(
                        MemFault::BufferOverflow {
                            span,
                            desc: format!("`{leaf}` may overflow remaining buffer capacity"),
                        },
                        span,
                        state,
                    );
                }
            }
        }

        // Propagate symbolic string domain, taint, and exact length onto destination buffer & region!
        let resolved_dst = state.mir.resolve_str_domain(dst_v);
        let resolved_src = state.mir.resolve_str_domain(src_v);
        let src_len_iv = resolve_str_len_iv(src_v, &resolved_src, &state.mir.regions);
        let dst_prev_len = dst_v
            .ptr
            .as_ref()
            .and_then(|p| state.mir.regions.get(p.region.index()))
            .and_then(|r| r.str_len.clone());

        let new_str_dom = if is_concat {
            if is_unpopulated_clean(&resolved_dst) {
                resolved_src.clone()
            } else {
                StrDomain::concat(&[resolved_dst, resolved_src.clone()])
            }
        } else {
            resolved_src.clone()
        };
        let mut updated = dst_v.clone();
        updated.str_dom = new_str_dom;
        updated.init = InitState::Init;
        let mut region_write_val = updated.clone();
        if is_concat {
            // `taint_buffer_arg(..., is_append = true)` appends `src_dom` onto the region's existing `str_dom`.
            region_write_val.str_dom = resolved_src;
        }
        if let Some(dst_op) = args.first() {
            self.taint_buffer_arg(
                dst_op,
                Some(dst_v),
                &region_write_val,
                is_concat,
                state,
                span,
            );
        }
        // Propagate known symbolic `str_len` and wide-char provenance onto destination region.
        if let Some(dst_ptr) = &dst_v.ptr
            && let Some(reg) = state.mir.regions.get_mut(dst_ptr.region.index())
        {
            if is_wide_op {
                reg.is_wide_char = true;
            }
            if is_concat {
                if let (Some(dl), Some(sl)) = (&dst_prev_len, &src_len_iv)
                    && dl.is_known
                    && sl.is_known
                {
                    let (sum, _) = NumInterval::eval_binop(BinOp::Add, dl, sl, u64_type());
                    reg.str_len = Some(sum);
                }
            } else if let Some(sl) = src_len_iv {
                if is_elem_counted
                    && let Some(cnt_v) = arg_vals.get(2)
                    && sl.is_known
                    && cnt_v.num.is_known
                    && cnt_v.num.lo >= 0
                {
                    reg.str_len = Some(NumInterval::range(
                        sl.lo.min(cnt_v.num.lo),
                        sl.hi.min(cnt_v.num.hi),
                        u64_type(),
                        sl.external || cnt_v.num.external,
                    ));
                } else {
                    reg.str_len = Some(sl);
                }
            }
        }
        if let Some(d) = dest {
            let _ = state
                .mir
                .write_place(&Place::Local(d), updated, span, self.module);
        }
    }

    pub(super) fn taint_buffer_arg(
        &self,
        buf_op: &Operand,
        buf_val: Option<&MirVal>,
        new_val: &MirVal,
        is_append: bool,
        state: &mut ExecState,
        span: (u32, u32),
    ) {
        let mut final_region_dom: Option<StrDomain> = None;
        if let Some(bv) = buf_val
            && let Some(ptr) = &bv.ptr
            && ptr.region.index() < state.mir.regions.len()
        {
            let append = is_append || ptr.offset_elems.exact_val() != Some(0);
            state
                .mir
                .taint_region_str(ptr.region, new_val.str_dom.clone(), append);
            let reg = &mut state.mir.regions[ptr.region.index()];
            reg.init = InitState::Init;
            if !append && let Some(ref lit) = new_val.str_dom.exact_lit {
                reg.set_const_string(lit);
            }
            // Update `any_elem` directly without calling `write_elem` so `StrDomain::join`
            // never destroys ordered template `pieces` built by `strcpy` + `strcat` / `sprintf`.
            let full_dom = reg.str_dom.clone();
            let mut elem_val = new_val.clone();
            elem_val.str_dom = full_dom.clone();
            reg.any_elem = Some(Box::new(match &reg.any_elem {
                Some(prev) => prev.join(&elem_val),
                None => elem_val,
            }));
            final_region_dom = Some(full_dom);
        }
        if let Operand::Copy(place) = buf_op {
            let (mut cur, _) = self.read_place_exec(place, state, span);
            cur.str_dom = if let Some(rdom) = final_region_dom {
                rdom
            } else if is_append {
                if is_unpopulated_clean(&cur.str_dom) {
                    new_val.str_dom.clone()
                } else {
                    StrDomain::concat(&[cur.str_dom, new_val.str_dom.clone()])
                }
            } else {
                new_val.str_dom.clone()
            };
            cur.init = InitState::Init;
            let _ = state.mir.write_place(place, cur, span, self.module);
        }
    }

    fn orig_pointee_width(&self, op: Option<&Operand>, state: &ExecState) -> Option<u32> {
        let Place::Local(id) = unwrap_value_place(op?, state)? else {
            return None;
        };
        self.func
            .locals
            .get(id.index())?
            .ty
            .pointee_type()
            .byte_width()
    }

    fn orig_local_typestate(&self, op: Option<&Operand>, state: &ExecState) -> u64 {
        let Some(Place::Local(id)) = op.and_then(|o| unwrap_value_place(o, state)) else {
            return 0;
        };
        state.mir.locals.get(id.index()).map_or(0, |v| v.typestate)
    }

    fn stamp_char_width(&self, op: Option<&Operand>, bit: u64, state: &mut ExecState) {
        if let Some(Place::Local(id)) = op.and_then(|o| unwrap_value_place(o, state))
            && let Some(lv) = state.mir.locals.get_mut(id.index())
        {
            lv.typestate |= bit;
        }
    }
}

fn write_numeric_i32_ret(
    dest: Option<LocalId>,
    state: &mut ExecState,
    span: (u32, u32),
    module: &crate::ir::MirModule,
) {
    if let Some(d) = dest {
        let mut ret = MirVal::unknown(MirType::Int {
            bits: 32,
            signed: true,
        });
        ret.str_dom = StrDomain::numeric_clean();
        let _ = state.mir.write_place(&Place::Local(d), ret, span, module);
    }
}

fn resolve_str_len_iv(
    val: &MirVal,
    dom: &StrDomain,
    regions: &[crate::state::MemoryRegion],
) -> Option<NumInterval> {
    dom.exact_lit
        .as_ref()
        .map(|s| NumInterval::exact(s.len() as i128, u64_type()))
        .or_else(|| {
            val.ptr
                .as_ref()
                .and_then(|p| regions.get(p.region.index()))
                .and_then(|r| r.str_len.clone())
        })
}

fn min_remaining_cap(
    regions: &[crate::state::MemoryRegion],
    ptr: &PtrVal,
    in_bytes: bool,
) -> Option<NumInterval> {
    ptr.all_regions()
        .filter_map(|rid| regions.get(rid.index()))
        .filter_map(|r| {
            if in_bytes {
                r.remaining_cap_bytes(ptr)
            } else {
                r.remaining_cap_elems(ptr)
            }
        })
        .reduce(|prev, c| {
            if prev.is_known && c.is_known {
                NumInterval::range(
                    prev.lo.min(c.lo),
                    prev.hi.min(c.hi),
                    prev.ty,
                    prev.external || c.external,
                )
            } else if prev.is_known {
                prev
            } else {
                c
            }
        })
}

#[inline]
fn is_unpopulated_clean(dom: &StrDomain) -> bool {
    dom.source_bits == 0
        && dom.exact_lit.is_none()
        && dom.allowlist.is_none()
        && dom.pieces.is_empty()
}

#[inline]
fn has_tok(list: &str, tok: &str) -> bool {
    list.split(' ').any(|t| t == tok)
}

/// Parses the target numeric [`MirType`] from a C `scanf`/`fscanf`/`sscanf` format string.
fn parse_scanf_numeric_type(fmt: &str) -> Option<MirType> {
    // `(specifiers, bits, kind)` where `kind`: `-1 = float`, `0 = unsigned`, `1 = signed`.
    const SPECS: &[(&str, u8, i8)] = &[
        ("%lf %lg %le", 64, -1),
        ("%f %g %e", 32, -1),
        ("%hhd %hhi %hc %c", 8, 1),
        ("%hhu", 8, 0),
        ("%hd %hi", 16, 1),
        ("%hu", 16, 0),
        ("%lld %lli %ld %li", 64, 1),
        ("%llu %lu %zu", 64, 0),
        ("%u", 32, 0),
        ("%d %i %x %X %lc", 32, 1),
    ];
    let (_, bits, kind) = SPECS
        .iter()
        .find(|(pats, _, _)| pats.split(' ').any(|p| fmt.contains(p)))?;
    Some(if *kind < 0 {
        MirType::Float { bits: *bits }
    } else {
        MirType::Int {
            bits: *bits,
            signed: *kind > 0,
        }
    })
}
