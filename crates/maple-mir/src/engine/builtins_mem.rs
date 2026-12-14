//! ISO C / C++ / POSIX memory allocation, deallocation, string-length,
//! socket/stream read, buffer copy/format, and printf builtins.

use ironoak_hir::BinOp;
use maple_abi::{ALL_INJECTION_HAZ, BIT_FILE_INPUT, BIT_IPC_NET};
use maple_vm::oracle::SinkGrammar;
use maple_vm::smt::{CmpOp, LinearExpr, SmtAtom, SmtVar};

use crate::ir::{AllocKind, LocalId, MirType, Operand, Place};
use crate::state::{
    DeallocKind, FloatState, InitState, MemFault, MirVal, NumInterval, PtrVal, StrDomain,
};

use super::exec::{ExecState, FreeOrigin};
use super::helpers::{format_str_domain, u64_type};
use super::{
    CallCtx, FnAnalyzer, MAX_SAFE_ALLOC_BYTES, MirTraceStep, RULE_FORMAT_STRING,
    RULE_RESOURCE_EXHAUSTION, ResolvedCalleeInfo, SinkCheckSpec,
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

        // 1. C/C++ heap/stack allocators (`malloc`, `calloc`, `realloc`, `alloca`).
        if matches!(lang, "c" | "cpp")
            && matches!(
                leaf.as_str(),
                "malloc" | "calloc" | "realloc" | "alloca" | "_alloca"
            )
        {
            let (kind, bytes_iv, is_zeroed) = match leaf.as_str() {
                "calloc" => {
                    let n = arg_vals.first().map(|v| &v.num);
                    let sz = arg_vals.get(1).map(|v| &v.num);
                    let prod = match (n, sz) {
                        (Some(a), Some(b)) => {
                            NumInterval::eval_binop(BinOp::Mul, a, b, u64_type()).0
                        }
                        _ => NumInterval::top(u64_type(), false),
                    };
                    (AllocKind::Malloc, prod, true)
                }
                "realloc" => {
                    let sz = arg_vals
                        .get(1)
                        .map(|v| v.num.clone())
                        .unwrap_or_else(|| NumInterval::top(u64_type(), false));
                    (AllocKind::Malloc, sz, false)
                }
                "alloca" | "_alloca" => {
                    let sz = arg_vals
                        .first()
                        .map(|v| v.num.clone())
                        .unwrap_or_else(|| NumInterval::top(u64_type(), false));
                    (AllocKind::Stack, sz, false)
                }
                _ => {
                    let sz = arg_vals
                        .first()
                        .map(|v| v.num.clone())
                        .unwrap_or_else(|| NumInterval::top(u64_type(), false));
                    (AllocKind::Malloc, sz, false)
                }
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
                        RULE_RESOURCE_EXHAUSTION,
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

            let elem_bytes = dest
                .and_then(|d| self.func.locals.get(d.index()))
                .and_then(|l| l.ty.pointee_type().byte_width())
                .unwrap_or(1)
                .max(1);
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
                    if is_zeroed {
                        state.mir.regions[rid.index()].init = InitState::Init;
                    }
                    // Standard C allocators return a live pointer; keep `may_be_null = false`
                    // unless explicitly null-tested, so normal `p = malloc(n); *p = 1;` doesn't FP.
                    MirVal::from_ptr(
                        PtrVal::new(rid),
                        MirType::Ptr {
                            elem_bits: u8::try_from(elem_bytes * 8).ok(),
                        },
                    )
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

        // 2. C/C++ deallocators (`free`, `delete`, `delete[]`).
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
                if let Some(fault) = state.mir.free_region(ptr_val, dk, span) {
                    if let Some(ptr) = &ptr_val.ptr {
                        self.faulted_regions.insert(ptr.region);
                    }
                    self.emit_mem_fault(fault, span, state);
                } else if let Some(ptr) = &ptr_val.ptr {
                    state.region_free_origin.insert(
                        ptr.region,
                        FreeOrigin {
                            file_id: self.module.file_id,
                            callee_span: span,
                            call_span: span,
                        },
                    );
                }
            }
            return true;
        }

        // 3. `strlen` / `wcslen` / `mb_strlen` — exact ISO C99 `0 <= len < cap` + SMT atoms!
        if matches!(leaf.as_str(), "strlen" | "wcslen" | "strnlen" | "mb_strlen") {
            let sym_name = dest
                .map(|d| format!("local_{}", d.0))
                .unwrap_or_else(|| format!("__len_{}", span.0));
            let (len_iv, cap_opt) = if let Some(arg0) = arg_vals.first() {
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

        // 4. `recv` / `recvfrom` / `read` / `fread` — exact bounded return + SMT `ret <= count_arg` + tainted buffer!
        if matches!(lang, "c" | "cpp")
            && matches!(leaf.as_str(), "recv" | "recvfrom" | "read" | "fread")
        {
            let (buf_idx, count_idx) = if leaf == "fread" { (0, 2) } else { (1, 2) };
            let count_val = arg_vals.get(count_idx);
            let count_expr = args
                .get(count_idx)
                .and_then(|op| state.operand_linear_expr(op, self.module));

            // Mark destination buffer as tainted + initialized and check write capacity.
            if let Some(buf_v) = arg_vals.get(buf_idx) {
                let mut tainted_buf =
                    MirVal::tainted_str(BIT_IPC_NET, ALL_INJECTION_HAZ, None, Some(span));
                tainted_buf.num.external = true;
                if let Some(ptr) = &buf_v.ptr
                    && ptr.region.index() < state.mir.regions.len()
                {
                    // Check if count definitely exceeds remaining buffer capacity.
                    if let Some(cv) = count_val
                        && let Some(cap) =
                            state.mir.regions[ptr.region.index()].effective_cap_elems()
                        && let Some(exact_cap) = cap.exact_val()
                        && let Some(ref cexpr) = count_expr
                    {
                        let base_off = ptr
                            .offset_elems
                            .exact_val()
                            .map(LinearExpr::from_const)
                            .unwrap_or_else(LinearExpr::zero);
                        if let Some(end_expr) = base_off.add(cexpr) {
                            let over_atom = SmtAtom::LinearCmp {
                                lhs: end_expr,
                                op: CmpOp::Gt,
                                rhs: exact_cap,
                            };
                            if state.mir.is_fault_feasible(&[over_atom]) && cv.num.lo > exact_cap {
                                self.emit_mem_fault(
                                    MemFault::BufferOverflow {
                                        span,
                                        desc: format!(
                                            "`{leaf}` count exceeds buffer capacity {exact_cap}"
                                        ),
                                    },
                                    span,
                                    state,
                                );
                            }
                        }
                    }
                    let is_append = ptr.offset_elems.exact_val() != Some(0);
                    state
                        .mir
                        .taint_region_str(ptr.region, tainted_buf.str_dom.clone(), is_append);
                    let reg = &mut state.mir.regions[ptr.region.index()];
                    reg.init = InitState::Init;
                    reg.write_elem(&NumInterval::unknown(), tainted_buf.clone());
                }
                if let Some(buf_op) = args.get(buf_idx)
                    && let Operand::Copy(buf_place) = buf_op
                {
                    let (mut cur, _) = self.read_place_exec(buf_place, state, span);
                    cur.str_dom = tainted_buf.str_dom;
                    let _ = state.mir.write_place(buf_place, cur, span, self.module);
                }
            }

            // Return value: `[-1, count_hi]` with SMT atom `ret <= count_expr`!
            if let Some(d) = dest {
                let sym_name = format!("local_{}", d.0);
                let hi = count_val
                    .filter(|c| c.num.is_known && c.num.hi >= 0)
                    .map(|c| c.num.hi)
                    .unwrap_or(i64::MAX as i128);
                let mut ret = MirVal::unknown(MirType::Int {
                    bits: 32,
                    signed: true,
                });
                ret.num =
                    NumInterval::range(-1, hi, ret.ty.clone(), true).with_sym(sym_name.clone());
                ret.str_dom = StrDomain::numeric_clean();

                state
                    .linear_exprs
                    .insert(d, LinearExpr::from_var(SmtVar(sym_name.clone())));
                state.mir.push_path_atom(SmtAtom::LinearCmp {
                    lhs: LinearExpr::from_var(SmtVar(sym_name.clone())),
                    op: CmpOp::Ge,
                    rhs: -1,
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

        // 5. `gets` (always unbounded BOF) and `fgets`/`fgetws`/`scanf`/`fscanf`/`sscanf`.
        if matches!(lang, "c" | "cpp")
            && matches!(
                leaf.as_str(),
                "gets" | "fgets" | "fgetws" | "scanf" | "fscanf" | "sscanf"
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
                    if let Some(arg0) = args.first() {
                        self.taint_buffer_arg(arg0, arg_vals.first(), &tainted, false, state, span);
                    }
                    if let Some(d) = dest {
                        let mut ret = arg_vals.first().cloned().unwrap_or_else(|| tainted.clone());
                        ret.str_dom = tainted.str_dom;
                        let _ = state
                            .mir
                            .write_place(&Place::Local(d), ret, span, self.module);
                    }
                }
                "scanf" | "fscanf" | "sscanf" => {
                    let fmt_idx = if leaf == "scanf" { 0 } else { 1 };
                    let fmt_str = arg_vals
                        .get(fmt_idx)
                        .and_then(|v| state.mir.resolve_str_domain(v).exact_lit)
                        .unwrap_or_default();
                    let src_external = if leaf == "sscanf" {
                        arg_vals
                            .first()
                            .is_some_and(|v| state.mir.resolve_str_domain(v).source_bits != 0)
                    } else {
                        true
                    };
                    let num_ty = parse_scanf_numeric_type(&fmt_str);
                    for (idx, arg_op) in args.iter().enumerate().skip(fmt_idx + 1) {
                        let out_v = if let Some(ref ty) = num_ty {
                            if ty.is_float() {
                                let mut nv = MirVal::unknown(ty.clone());
                                nv.flt = Some(FloatState::top(src_external));
                                nv.num.external = src_external;
                                nv.str_dom = StrDomain::numeric_clean();
                                nv
                            } else if src_external {
                                MirVal::tainted_int(ty.clone(), None)
                            } else {
                                let mut nv = MirVal::unknown(ty.clone());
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
                }
                _ => {}
            }
            return true;
        }

        // 6. ISO C/C++ buffer copy/format functions (`memcpy`, `memmove`, `strcpy`, `strncpy`, `strcat`,
        //    `strncat`, `wcscpy`, `wcsncpy`, `wcscat`, `wcsncat`, `sprintf`, `snprintf`, `swprintf`, `snwprintf`, `memset`, `wmemset`).
        if matches!(lang, "c" | "cpp")
            && matches!(
                leaf.as_str(),
                "memcpy"
                    | "memmove"
                    | "strcpy"
                    | "strncpy"
                    | "strcat"
                    | "strncat"
                    | "wcscpy"
                    | "wcsncpy"
                    | "wcscat"
                    | "wcsncat"
                    | "sprintf"
                    | "snprintf"
                    | "swprintf"
                    | "snwprintf"
                    | "memset"
                    | "wmemset"
            )
        {
            self.exec_c_buffer_op(&leaf, dest, args, arg_vals, state, span);
            return true;
        }

        // 7. `printf` / `fprintf` / `vprintf` format-string check.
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
            if let Some(fmt_v) = arg_vals.get(fmt_idx)
                && state.mir.resolve_str_domain(fmt_v).source_bits != 0
            {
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

        false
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

        // Check `sprintf(dst, fmt, ...)` / `snprintf(dst, n, fmt, ...)` / `swprintf` / `snwprintf` format string + capacity.
        if matches!(leaf, "sprintf" | "snprintf" | "swprintf" | "snwprintf") {
            let fmt_idx = if leaf == "sprintf" { 1 } else { 2 };
            if let Some(fmt_v) = arg_vals.get(fmt_idx) {
                let fmt_dom = state.mir.resolve_str_domain(fmt_v);
                if fmt_dom.source_bits != 0 {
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
                let fmt_args = arg_vals.get(fmt_idx + 1..).unwrap_or(&[]);
                let formatted = format_str_domain(&fmt_dom, fmt_args, &state.mir);
                let mut res = MirVal::unknown(MirType::Str);
                res.str_dom = formatted;
                if let Some(dst_op) = args.first() {
                    self.taint_buffer_arg(dst_op, Some(dst_v), &res, false, state, span);
                }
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
            return;
        }

        // Check `memset(dst, ch, count)` / `wmemset(dst, ch, count)`.
        if matches!(leaf, "memset" | "wmemset") {
            let is_wide = leaf == "wmemset";
            if let (Some(ptr), Some(cnt_v)) = (&dst_v.ptr, arg_vals.get(2))
                && ptr.region.index() < state.mir.regions.len()
            {
                let reg = &state.mir.regions[ptr.region.index()];
                let cap_check = if is_wide {
                    reg.effective_cap_elems()
                } else {
                    reg.cap_bytes.clone().or_else(|| reg.effective_cap_elems())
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
                                "`{leaf}` count [{}, {}] exceeds destination capacity {}",
                                cnt_v.num.lo, cnt_v.num.hi, cap.hi
                            ),
                        },
                        span,
                        state,
                    );
                }
                state.mir.regions[ptr.region.index()].init = InitState::Init;
                if cnt_v.num.is_known && cnt_v.num.lo >= 0 {
                    let fill_is_zero = arg_vals
                        .get(1)
                        .and_then(|v| v.num.exact_val())
                        .is_some_and(|ch| ch == 0);
                    state.mir.regions[ptr.region.index()].str_len = Some(if fill_is_zero {
                        NumInterval::exact(0, u64_type())
                    } else {
                        cnt_v.num.clone()
                    });
                }
            }
            if let Some(d) = dest {
                let _ = state
                    .mir
                    .write_place(&Place::Local(d), dst_v.clone(), span, self.module);
            }
            return;
        }

        // `memcpy`, `memmove`, `strcpy`, `strncpy`, `strcat`, `strncat`, `wcscpy`, `wcsncpy`, `wcscat`, `wcsncat`.
        let Some(src_v) = arg_vals.get(1) else {
            return;
        };
        let is_byte_counted = matches!(leaf, "memcpy" | "memmove");
        let is_elem_counted = matches!(leaf, "strncpy" | "strncat" | "wcsncpy" | "wcsncat");
        let is_concat = matches!(leaf, "strcat" | "strncat" | "wcscat" | "wcsncat");

        if let Some(dst_ptr) = &dst_v.ptr
            && dst_ptr.region.index() < state.mir.regions.len()
        {
            let dst_reg = &state.mir.regions[dst_ptr.region.index()];
            let dst_cap_bytes = dst_reg.cap_bytes.clone();
            let dst_cap_elems = dst_reg.effective_cap_elems();

            if is_byte_counted && let Some(cnt_v) = arg_vals.get(2) {
                if let Some(cap_b) = &dst_cap_bytes
                    && cap_b.is_known
                    && ((cnt_v.num.is_known && (cnt_v.num.lo < 0 || cnt_v.num.hi > cap_b.hi))
                        || (!cnt_v.num.is_known && cnt_v.num.external))
                    && state.mir.is_fault_feasible(&[])
                {
                    self.emit_mem_fault(
                        MemFault::BufferOverflow {
                            span,
                            desc: format!(
                                "`{leaf}` copies [{}, {}] bytes into {}-byte buffer",
                                cnt_v.num.lo, cnt_v.num.hi, cap_b.hi
                            ),
                        },
                        span,
                        state,
                    );
                }
                // Also check source OOB read!
                if let Some(src_ptr) = &src_v.ptr
                    && let Some(src_reg) = state.mir.regions.get(src_ptr.region.index())
                    && let Some(src_b) = &src_reg.cap_bytes
                    && src_b.is_known
                    && cnt_v.num.is_known
                    && cnt_v.num.hi > src_b.hi
                    && state.mir.is_fault_feasible(&[])
                {
                    self.emit_mem_fault(
                        MemFault::OobRead {
                            span,
                            desc: format!(
                                "`{leaf}` reads {} bytes from {}-byte source buffer",
                                cnt_v.num.hi, src_b.hi
                            ),
                        },
                        span,
                        state,
                    );
                }
            } else if is_elem_counted
                && let Some(cnt_v) = arg_vals.get(2)
                && let Some(cap_e) = &dst_cap_elems
                && cap_e.is_known
                && ((cnt_v.num.is_known && (cnt_v.num.lo < 0 || cnt_v.num.hi > cap_e.hi))
                    || (!cnt_v.num.is_known && cnt_v.num.external))
                && state.mir.is_fault_feasible(&[])
            {
                self.emit_mem_fault(
                    MemFault::BufferOverflow {
                        span,
                        desc: format!(
                            "`{leaf}` count [{}, {}] exceeds buffer capacity {}",
                            cnt_v.num.lo, cnt_v.num.hi, cap_e.hi
                        ),
                    },
                    span,
                    state,
                );
            } else if !is_byte_counted && !is_elem_counted {
                // Unbounded `strcpy`/`strcat`/`wcscpy`/`wcscat`: check exact source len or taint!
                let resolved_src = state.mir.resolve_str_domain(src_v);
                let src_len = resolved_src
                    .exact_lit
                    .as_ref()
                    .map(|s| s.len() as i128)
                    .or_else(|| {
                        src_v
                            .ptr
                            .as_ref()
                            .and_then(|p| state.mir.regions.get(p.region.index()))
                            .and_then(|r| r.str_len.as_ref())
                            .map(|iv| iv.hi)
                    });
                if let Some(cap_e) = &dst_cap_elems
                    && cap_e.is_known
                {
                    let overflows = match src_len {
                        Some(slen) => slen + 1 > cap_e.hi,
                        None => resolved_src.source_bits != 0,
                    };
                    if overflows && state.mir.is_fault_feasible(&[]) {
                        self.emit_mem_fault(
                            MemFault::BufferOverflow {
                                span,
                                desc: format!(
                                    "`{leaf}` may overflow buffer of capacity {}",
                                    cap_e.hi
                                ),
                            },
                            span,
                            state,
                        );
                    }
                }
            }
        }

        // Propagate string domain & taint into destination buffer (and its backing MemoryRegion!).
        let resolved_dst = state.mir.resolve_str_domain(dst_v);
        let resolved_src = state.mir.resolve_str_domain(src_v);
        let new_str_dom = if is_concat {
            StrDomain::concat(&[resolved_dst, resolved_src.clone()])
        } else {
            resolved_src.clone()
        };
        let mut updated = dst_v.clone();
        updated.str_dom = new_str_dom;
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
            reg.write_elem(&NumInterval::unknown(), new_val.clone());
        }
        if let Operand::Copy(place) = buf_op {
            let (mut cur, _) = self.read_place_exec(place, state, span);
            cur.str_dom = if is_append {
                StrDomain::concat(&[cur.str_dom, new_val.str_dom.clone()])
            } else {
                new_val.str_dom.clone()
            };
            cur.init = InitState::Init;
            let _ = state.mir.write_place(place, cur, span, self.module);
        }
    }
}

/// Parses the target numeric [`MirType`] from a C `scanf`/`fscanf`/`sscanf` format string.
fn parse_scanf_numeric_type(fmt: &str) -> Option<MirType> {
    if fmt.contains("%lf") || fmt.contains("%lg") || fmt.contains("%le") {
        return Some(MirType::Float { bits: 64 });
    }
    if fmt.contains("%f") || fmt.contains("%g") || fmt.contains("%e") {
        return Some(MirType::Float { bits: 32 });
    }
    if fmt.contains("%hhd") || fmt.contains("%hhi") {
        return Some(MirType::Int {
            bits: 8,
            signed: true,
        });
    }
    if fmt.contains("%hhu") {
        return Some(MirType::Int {
            bits: 8,
            signed: false,
        });
    }
    if fmt.contains("%hd") || fmt.contains("%hi") {
        return Some(MirType::Int {
            bits: 16,
            signed: true,
        });
    }
    if fmt.contains("%hu") {
        return Some(MirType::Int {
            bits: 16,
            signed: false,
        });
    }
    if fmt.contains("%lld") || fmt.contains("%lli") || fmt.contains("%ld") || fmt.contains("%li") {
        return Some(MirType::Int {
            bits: 64,
            signed: true,
        });
    }
    if fmt.contains("%llu") || fmt.contains("%lu") || fmt.contains("%zu") {
        return Some(MirType::Int {
            bits: 64,
            signed: false,
        });
    }
    if fmt.contains("%u") {
        return Some(MirType::Int {
            bits: 32,
            signed: false,
        });
    }
    if fmt.contains("%d") || fmt.contains("%i") || fmt.contains("%x") || fmt.contains("%X") {
        return Some(MirType::Int {
            bits: 32,
            signed: true,
        });
    }
    None
}
