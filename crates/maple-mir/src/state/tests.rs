use std::collections::{HashMap, HashSet};

use ironoak_hir::BinOp;
use maple_abi::{
    ALL_INJECTION_HAZ, BIT_HTTP_PARAM, HAZ_CMDI, HAZ_PATH, HAZ_SQLI, HAZ_XSS, TS_MAYBE_NULL,
};
use maple_value::smt::{CmpOp, LinearExpr, SmtAtom, SmtVar};

use super::*;
use crate::ir::{AllocKind, LocalId, MirModule, MirType, Operand, Place};

fn test_module(language: &'static str) -> MirModule {
    MirModule {
        file_id: 0,
        path: "test".to_string(),
        language,
        imports: Vec::new(),
        globals: Vec::new(),
        unions: HashSet::new(),
        classes: Vec::new(),
        functions: Vec::new(),
        defines: HashMap::new(),
    }
}

#[test]
fn union_offset_zero_aliasing_preserves_taint_and_value() {
    let module = test_module("c");
    let mut state = MirState::new(2);
    let u_local = Place::Local(LocalId(0));
    let u_alias = Place::UnionAlias(Box::new(u_local));

    let tainted = MirVal::tainted_str(
        BIT_HTTP_PARAM,
        HAZ_SQLI | HAZ_CMDI,
        Some("input".into()),
        Some((10, 20)),
    );
    assert!(
        state
            .write_place(&u_alias, tainted.clone(), (10, 20), &module)
            .is_none()
    );

    let (read_back, fault) = state.read_place(&u_alias, &module);
    assert!(fault.is_none());
    assert_eq!(read_back.str_dom.source_bits, BIT_HTTP_PARAM);
    assert_eq!(read_back.str_dom.hazards, HAZ_SQLI | HAZ_CMDI);
    assert!(!read_back.str_dom.is_provably_safe_for_hazard(HAZ_SQLI));
}

#[test]
fn de_morgan_allowlist_guard_and_join_proves_cmdi_safe() {
    // Models:
    //   if (x != "/bin/echo" && x != "/bin/cat") { x = "/bin/echo"; }
    //   // join point: x in {"/bin/echo", "/bin/cat"} -> safe for HAZ_CMDI!
    let module = test_module("c");
    let mut state = MirState::new(2);
    let x_place = Place::Local(LocalId(0));
    let cond_place = Place::Local(LocalId(1));

    state.locals[0] = MirVal::tainted_str(BIT_HTTP_PARAM, HAZ_CMDI, Some("x".into()), None);
    let pred = PredOrigin::And(
        Box::new(PredOrigin::StrEq {
            place: x_place.clone(),
            literal: "/bin/echo".into(),
            negated: true,
        }),
        Box::new(PredOrigin::StrEq {
            place: x_place.clone(),
            literal: "/bin/cat".into(),
            negated: true,
        }),
    );
    state.locals[1] = MirVal::unknown(MirType::Bool).with_pred(pred);

    let mut then_state = state
        .refine_edge(&Operand::Copy(cond_place.clone()), true, &module)
        .expect("then edge feasible");
    assert!(
        then_state
            .write_place(&x_place, MirVal::from_string("/bin/echo"), (1, 2), &module)
            .is_none()
    );

    let else_state = state
        .refine_edge(&Operand::Copy(cond_place), false, &module)
        .expect("else edge feasible via De Morgan");
    let joined = then_state.join(&else_state);

    let allow = joined.locals[0]
        .str_dom
        .allowlist
        .as_ref()
        .expect("joined x must have finite allowlist");
    assert_eq!(allow.len(), 2);
    assert!(allow.contains(&"/bin/echo".to_string()));
    assert!(allow.contains(&"/bin/cat".to_string()));
    assert!(
        joined.locals[0]
            .str_dom
            .is_provably_safe_for_hazard(HAZ_CMDI)
    );
}

#[test]
fn regex_match_guard_and_fallback_join_proves_path_safe() {
    // Models:
    //   if (regexec("^(asc|desc)$", x) != 0) { x = "asc"; }
    let module = test_module("c");
    let mut state = MirState::new(2);
    let x_place = Place::Local(LocalId(0));
    let cond_place = Place::Local(LocalId(1));

    state.locals[0] = MirVal::tainted_str(BIT_HTTP_PARAM, HAZ_PATH, Some("x".into()), None);
    let pred = PredOrigin::RegexMatch {
        place: x_place.clone(),
        pattern: "^(asc|desc)$".into(),
        negated: true,
    };
    state.locals[1] = MirVal::unknown(MirType::Bool).with_pred(pred);

    let mut then_state = state
        .refine_edge(&Operand::Copy(cond_place.clone()), true, &module)
        .expect("non-match branch feasible");
    assert!(
        then_state
            .write_place(&x_place, MirVal::from_string("asc"), (1, 2), &module)
            .is_none()
    );

    let else_state = state
        .refine_edge(&Operand::Copy(cond_place), false, &module)
        .expect("match branch feasible");
    let joined = then_state.join(&else_state);

    assert!(
        joined.locals[0]
            .str_dom
            .is_provably_safe_for_hazard(HAZ_PATH)
    );
    assert!(!joined.locals[0].str_dom.charset.contains_byte(b'/'));
    assert!(!joined.locals[0].str_dom.charset.contains_byte(b'\\'));
}

#[test]
fn excluded_substring_fallthrough_proves_path_safe() {
    // Models:
    //   if (".." in x) return;
    //   // fallthrough: ".." excluded from x -> safe for HAZ_PATH
    let module = test_module("python");
    let mut state = MirState::new(2);
    let x_place = Place::Local(LocalId(0));
    let cond_place = Place::Local(LocalId(1));

    state.locals[0] = MirVal::tainted_str(BIT_HTTP_PARAM, HAZ_PATH, Some("x".into()), None);
    state.locals[1] = MirVal::unknown(MirType::Bool).with_pred(PredOrigin::StrContains {
        place: x_place,
        needle: "..".into(),
        negated: false,
    });

    let fallthrough = state
        .refine_edge(&Operand::Copy(cond_place), false, &module)
        .expect("fallthrough feasible");

    assert!(
        fallthrough.locals[0]
            .str_dom
            .excluded_substrings
            .contains(&"..".to_string())
    );
    assert!(
        fallthrough.locals[0]
            .str_dom
            .is_provably_safe_for_hazard(HAZ_PATH)
    );
}

#[test]
fn compound_interval_guard_refines_bounds_and_rejects_empty() {
    // Models: if (n >= 0 && n <= 5)
    let module = test_module("c");
    let mut state = MirState::new(2);
    let n_place = Place::Local(LocalId(0));
    let cond_place = Place::Local(LocalId(1));

    let i32_ty = MirType::Int {
        bits: 32,
        signed: true,
    };
    state.locals[0] = MirVal::tainted_int(i32_ty, Some("n".into()));
    state.locals[1] = MirVal::unknown(MirType::Bool).with_pred(PredOrigin::And(
        Box::new(PredOrigin::Cmp {
            op: BinOp::Ge,
            lhs: Some(n_place.clone()),
            rhs_const: Some(0),
            rhs_place: None,
            rhs_str: None,
        }),
        Box::new(PredOrigin::Cmp {
            op: BinOp::Le,
            lhs: Some(n_place.clone()),
            rhs_const: Some(5),
            rhs_place: None,
            rhs_str: None,
        }),
    ));

    let refined = state
        .refine_edge(&Operand::Copy(cond_place), true, &module)
        .expect("0 <= n <= 5 is feasible");
    assert_eq!(refined.locals[0].num.lo, 0);
    assert_eq!(refined.locals[0].num.hi, 5);
    assert!(refined.locals[0].num.is_known);

    // Further imposing `n > 10` must be UNSAT.
    assert!(refined.locals[0].num.refine_cmp(BinOp::Gt, 10).is_none());
}

#[test]
fn numeric_cast_clears_all_injection_hazards_and_catches_double_to_byte_narrowing() {
    // 1. Universal type theorem: casting tainted string/value to int clears all injection hazards.
    let tainted = MirVal::tainted_str(BIT_HTTP_PARAM, ALL_INJECTION_HAZ, Some("id".into()), None);
    let i32_ty = MirType::Int {
        bits: 32,
        signed: true,
    };
    let (as_int, _) = tainted.cast_to(i32_ty);
    assert_eq!(as_int.str_dom.hazards, 0);
    assert_eq!(as_int.str_dom.source_bits, 0);
    assert!(as_int.str_dom.is_provably_safe_for_hazard(HAZ_SQLI));
    assert!(as_int.str_dom.is_provably_safe_for_hazard(HAZ_CMDI));
    assert!(as_int.str_dom.is_provably_safe_for_hazard(HAZ_XSS));

    // 2. Narrowing truncation: double -> byte (i8 / u8) catches out-of-range truncation.
    let mut dbl = MirVal::from_float(1024.75, MirType::Float { bits: 64 });
    dbl.flt.as_mut().expect("float state").external = true;
    let i8_ty = MirType::Int {
        bits: 8,
        signed: true,
    };
    let (as_byte, fault) = dbl.cast_to(i8_ty.clone());
    assert_eq!(
        fault,
        Some(NumericFault::NarrowingTruncation {
            src_lo: 1024,
            src_hi: 1024,
            dst_ty: i8_ty,
        })
    );
    assert_eq!(as_byte.str_dom.hazards, 0);
}

#[test]
fn correlated_branches_flag_and_not_flag_proved_infeasible_via_smt() {
    let module = test_module("c");
    let mut state = MirState::new(1);
    let flag_place = Place::Local(LocalId(0));
    state.locals[0] = MirVal::unknown(MirType::Bool);

    let true_state = state
        .refine_edge(&Operand::Copy(flag_place.clone()), true, &module)
        .expect("flag == true is feasible");

    // Taking the correlated `false` edge for the same flag must be UNSAT.
    assert!(
        true_state
            .refine_edge(&Operand::Copy(flag_place), false, &module)
            .is_none()
    );
}

#[test]
fn strlen_invariant_plus_recv_bound_proves_buffer_index_in_bounds_via_smt() {
    // Models:
    //   char buf[100];
    //   size_t len = strlen(buf);                // ISO C99 invariant: 0 <= len <= 99
    //   ssize_t r = recv(fd, buf+len, 99-len);   // 0 <= r && len + r <= 99
    //   buf[len + r] = '\0';                     // PROVEN IN BOUNDS via SMT!
    let module = test_module("c");
    let mut state = MirState::new(3);
    let size_ty = MirType::Int {
        bits: 64,
        signed: false,
    };
    let cap = NumInterval::exact(100, size_ty.clone());
    let rid = state
        .alloc_region(
            AllocKind::Stack,
            1,
            Some(cap.clone()),
            Some(cap),
            None,
            (0, 10),
        )
        .expect("alloc buf");
    state.locals[0] = MirVal::from_ptr(PtrVal::new(rid), MirType::Ptr { elem_bits: Some(8) });

    // ISO C99 strlen invariant: 0 <= len <= cap - 1 = 99
    let len_iv = state.regions[rid.index()].strlen_interval(Some("len".into()));
    assert_eq!(len_iv.lo, 0);
    assert_eq!(len_iv.hi, 99);

    let recv_iv = NumInterval::range(0, 99, size_ty.clone(), true).with_sym("recv");
    let (mut sum_iv, _) = NumInterval::eval_binop(BinOp::Add, &len_iv, &recv_iv, size_ty);
    // Non-relational interval sum [0, 198] exceeds 99, so only SMT can prove safety!
    assert_eq!(sum_iv.lo, 0);
    assert_eq!(sum_iv.hi, 198);
    sum_iv.sym = Some("idx".into());
    state.locals[1] = MirVal {
        num: sum_iv,
        ..MirVal::unknown(MirType::Int {
            bits: 64,
            signed: true,
        })
    };

    // Add LIA relational constraints:
    //   0 <= len <= 99, 0 <= recv, len + recv <= 99, idx - len - recv == 0
    let v_len = LinearExpr::from_var(SmtVar("len".into()));
    let v_recv = LinearExpr::from_var(SmtVar("recv".into()));
    let v_idx = LinearExpr::from_var(SmtVar("idx".into()));
    let sum_expr = v_len.add(&v_recv).expect("len + recv");
    let eq_expr = v_idx.sub(&sum_expr).expect("idx - (len + recv)");

    state.push_path_atom(SmtAtom::LinearCmp {
        lhs: v_len.clone(),
        op: CmpOp::Ge,
        rhs: 0,
    });
    state.push_path_atom(SmtAtom::LinearCmp {
        lhs: v_len,
        op: CmpOp::Le,
        rhs: 99,
    });
    state.push_path_atom(SmtAtom::LinearCmp {
        lhs: v_recv,
        op: CmpOp::Ge,
        rhs: 0,
    });
    state.push_path_atom(SmtAtom::LinearCmp {
        lhs: sum_expr,
        op: CmpOp::Le,
        rhs: 99,
    });
    state.push_path_atom(SmtAtom::LinearCmp {
        lhs: eq_expr,
        op: CmpOp::Eq,
        rhs: 0,
    });

    let write_place = Place::Index {
        base: Box::new(Place::Local(LocalId(0))),
        index: Box::new(Operand::Copy(Place::Local(LocalId(1)))),
    };
    let fault = state.write_place(
        &write_place,
        MirVal::from_int(
            0,
            MirType::Int {
                bits: 8,
                signed: true,
            },
        ),
        (50, 65),
        &module,
    );
    assert!(
        fault.is_none(),
        "buf[len + recv] must be proven in bounds via SMT, got {fault:?}"
    );

    // Off-by-one check: if the bound is relaxed to `len + recv <= 100`, index 100 is
    // reachable and MUST still be flagged as a BufferOverflow (zero false UNSAT).
    let mut oob_state = state.clone();
    oob_state.path_atoms.retain(|a| {
        !matches!(
            a,
            SmtAtom::LinearCmp {
                op: CmpOp::Le,
                rhs: 99,
                lhs,
            } if lhs.terms.len() == 2
        )
    });
    let sum_expr_oob = LinearExpr::from_var(SmtVar("len".into()))
        .add(&LinearExpr::from_var(SmtVar("recv".into())))
        .expect("len + recv");
    oob_state.push_path_atom(SmtAtom::LinearCmp {
        lhs: sum_expr_oob,
        op: CmpOp::Le,
        rhs: 100,
    });
    let oob_fault = oob_state.write_place(
        &write_place,
        MirVal::from_int(
            0,
            MirType::Int {
                bits: 8,
                signed: true,
            },
        ),
        (70, 85),
        &module,
    );
    assert!(matches!(oob_fault, Some(MemFault::BufferOverflow { .. })));
}

#[test]
fn allocation_provenance_catches_invalid_free_and_double_free() {
    let module = test_module("cpp");
    let mut state = MirState::new(3);

    // 1. free(&stack_var) -> InvalidFree { kind: AllocKind::Stack }
    state.locals[0] = MirVal::from_int(
        42,
        MirType::Int {
            bits: 32,
            signed: true,
        },
    );
    let stack_ptr = state.addr_of_place(&Place::Local(LocalId(0)), (1, 10), &module);
    assert_eq!(
        state.free_region(&stack_ptr, DeallocKind::Free, (20, 30)),
        Some(MemFault::InvalidFree {
            span: (20, 30),
            kind: AllocKind::Stack,
        })
    );

    // 2. delete malloc_ptr -> InvalidFree { kind: AllocKind::Malloc }
    let m_rid = state
        .alloc_region(AllocKind::Malloc, 4, None, None, None, (31, 40))
        .expect("malloc region");
    let m_ptr = MirVal::from_ptr(
        PtrVal::new(m_rid),
        MirType::Ptr {
            elem_bits: Some(32),
        },
    );
    assert_eq!(
        state.free_region(&m_ptr, DeallocKind::DeleteScalar, (41, 50)),
        Some(MemFault::InvalidFree {
            span: (41, 50),
            kind: AllocKind::Malloc,
        })
    );

    // 3. Matching free(malloc_ptr) succeeds, then second free triggers DoubleFree.
    assert!(
        state
            .free_region(&m_ptr, DeallocKind::Free, (51, 60))
            .is_none()
    );
    assert_eq!(
        state.free_region(&m_ptr, DeallocKind::Free, (61, 70)),
        Some(MemFault::DoubleFree {
            span: (61, 70),
            free_span: Some((51, 60)),
        })
    );

    // 4. delete on new T[] -> InvalidFree { kind: AllocKind::NewArray }
    let arr_rid = state
        .alloc_region(AllocKind::NewArray, 4, None, None, None, (71, 80))
        .expect("new[] region");
    let arr_ptr = MirVal::from_ptr(
        PtrVal::new(arr_rid),
        MirType::Ptr {
            elem_bits: Some(32),
        },
    );
    assert_eq!(
        state.free_region(&arr_ptr, DeallocKind::DeleteScalar, (81, 90)),
        Some(MemFault::InvalidFree {
            span: (81, 90),
            kind: AllocKind::NewArray,
        })
    );
}

#[test]
fn exact_arithmetic_detects_overflow_underflow_div_zero_and_shift_ub() {
    let i32_ty = MirType::Int {
        bits: 32,
        signed: true,
    };
    let u32_ty = MirType::Int {
        bits: 32,
        signed: false,
    };

    // Signed overflow: i32::MAX + 1
    let max_i32 = NumInterval::exact(i32::MAX as i128, i32_ty.clone());
    let one = NumInterval::exact(1, i32_ty.clone());
    let (_, ovf) = NumInterval::eval_binop(BinOp::Add, &max_i32, &one, i32_ty.clone());
    assert!(matches!(ovf, Some(NumericFault::IntOverflow { .. })));

    // Unsigned underflow: 0u32 - 1u32
    let zero_u = NumInterval::exact(0, u32_ty.clone());
    let one_u = NumInterval::exact(1, u32_ty.clone());
    let (_, udf) = NumInterval::eval_binop(BinOp::Sub, &zero_u, &one_u, u32_ty);
    assert!(matches!(udf, Some(NumericFault::IntUnderflow { .. })));

    // Integer & float divide by zero
    let zero_i = NumInterval::exact(0, i32_ty.clone());
    let (_, dz_i) = NumInterval::eval_binop(BinOp::Div, &one, &zero_i, i32_ty.clone());
    assert_eq!(dz_i, Some(NumericFault::DivByZero { is_float: false }));

    let f_one = FloatState::exact(1.0);
    let f_zero = FloatState::range(-1.0, 1.0, true);
    let (_, dz_f) = FloatState::eval_binop(BinOp::Div, &f_one, &f_zero);
    assert_eq!(dz_f, Some(NumericFault::DivByZero { is_float: true }));

    // Invalid shift: 1 << 32 on 32-bit int
    let shift32 = NumInterval::exact(32, i32_ty.clone());
    let (_, sh) = NumInterval::eval_binop(BinOp::Shl, &one, &shift32, i32_ty);
    assert_eq!(
        sh,
        Some(NumericFault::InvalidShift {
            shift_lo: 32,
            shift_hi: 32,
            width_bits: 32,
        })
    );
}

#[test]
fn null_check_guard_clears_null_deref_on_non_null_branch() {
    let module = test_module("c");
    let mut state = MirState::new(2);
    let p_place = Place::Local(LocalId(0));
    let cond_place = Place::Local(LocalId(1));

    let rid = state
        .alloc_region(AllocKind::Malloc, 4, None, None, None, (0, 5))
        .expect("alloc");
    state.regions[rid.index()].life = RegionLife::MaybeNull;
    state.regions[rid.index()].write_field(
        "x".into(),
        MirVal::from_int(
            7,
            MirType::Int {
                bits: 32,
                signed: true,
            },
        ),
    );

    let mut p_val = MirVal::from_ptr(
        PtrVal::new(rid),
        MirType::Ptr {
            elem_bits: Some(32),
        },
    );
    p_val.may_be_null = true;
    p_val.typestate |= TS_MAYBE_NULL;
    state.locals[0] = p_val;
    state.locals[1] = MirVal::unknown(MirType::Bool).with_pred(PredOrigin::NullCheck {
        place: p_place.clone(),
        is_not_null: true,
    });

    let field_place = Place::Field {
        base: Box::new(p_place),
        field: "x".into(),
    };

    // Unchecked dereference reports NullDeref.
    let (_, unchecked_fault) = state.read_place(&field_place, &module);
    assert!(matches!(unchecked_fault, Some(MemFault::NullDeref { .. })));

    // Non-null branch clears may_be_null and reads field cleanly.
    let non_null_state = state
        .refine_edge(&Operand::Copy(cond_place), true, &module)
        .expect("non-null branch feasible");
    let (val, checked_fault) = non_null_state.read_place(&field_place, &module);
    assert!(checked_fault.is_none());
    assert_eq!(val.num.exact_val(), Some(7));
}

#[test]
fn byte_capacity_catches_cwe131_element_vs_byte_mismatch() {
    // Models: int *p = malloc(10); p[3] = 1; (10 bytes fits only 2 ints -> index 3 is OOB!)
    let module = test_module("c");
    let mut state = MirState::new(1);
    let size_ty = MirType::Int {
        bits: 64,
        signed: false,
    };
    let rid = state
        .alloc_region(
            AllocKind::Malloc,
            4,
            None,
            Some(NumInterval::exact(10, size_ty)),
            None,
            (0, 15),
        )
        .expect("alloc");
    state.locals[0] = MirVal::from_ptr(
        PtrVal::new(rid),
        MirType::Ptr {
            elem_bits: Some(32),
        },
    );

    let ok_place = Place::Index {
        base: Box::new(Place::Local(LocalId(0))),
        index: Box::new(Operand::ConstInt(
            1,
            MirType::Int {
                bits: 32,
                signed: true,
            },
        )),
    };
    assert!(
        state
            .write_place(
                &ok_place,
                MirVal::from_int(
                    9,
                    MirType::Int {
                        bits: 32,
                        signed: true
                    }
                ),
                (20, 30),
                &module,
            )
            .is_none()
    );

    let oob_place = Place::Index {
        base: Box::new(Place::Local(LocalId(0))),
        index: Box::new(Operand::ConstInt(
            3,
            MirType::Int {
                bits: 32,
                signed: true,
            },
        )),
    };
    let fault = state.write_place(
        &oob_place,
        MirVal::from_int(
            9,
            MirType::Int {
                bits: 32,
                signed: true,
            },
        ),
        (31, 40),
        &module,
    );
    assert!(matches!(fault, Some(MemFault::BufferOverflow { .. })));
}

#[test]
fn region_str_taint_propagation_append_and_guard_refinement() {
    let module = test_module("c");
    let mut state = MirState::new(3);
    let size_ty = MirType::Int {
        bits: 64,
        signed: false,
    };
    let cap = NumInterval::exact(128, size_ty);
    let rid = state
        .alloc_region(
            AllocKind::Stack,
            1,
            Some(cap.clone()),
            Some(cap),
            None,
            (0, 10),
        )
        .expect("alloc buf");

    let buf_ptr = MirVal::from_ptr(PtrVal::new(rid), MirType::Ptr { elem_bits: Some(8) });
    state.locals[0] = buf_ptr.clone();

    // 1. Constant prefix + tainted append populates `reg.str_dom` and marks `InitState::Init`.
    state.regions[rid.index()].set_const_string("SELECT * FROM ");
    assert_eq!(
        state
            .resolve_str_domain(&state.locals[0])
            .exact_lit
            .as_deref(),
        Some("SELECT * FROM ")
    );

    let tainted = StrDomain::tainted(BIT_HTTP_PARAM, HAZ_SQLI | HAZ_PATH, Some("t".into()), None);
    state.taint_region_str(rid, tainted.clone(), true);
    assert_eq!(state.regions[rid.index()].init, InitState::Init);

    let resolved = state.resolve_str_domain(&state.locals[0]);
    assert!(resolved.is_tainted());
    assert_eq!(resolved.source_bits, BIT_HTTP_PARAM);
    assert!(!resolved.is_provably_safe_for_hazard(HAZ_SQLI));
    assert_eq!(resolved.pieces.len(), 2);
    assert!(matches!(&resolved.pieces[0], StrPiece::Lit(s) if s == "SELECT * FROM "));
    assert!(matches!(&resolved.pieces[1], StrPiece::Hole { .. }));

    // 2. Pointer local refined by a regex guard preserves charset refinement over `reg.str_dom`.
    state.locals[1] = MirVal::unknown(MirType::Bool).with_pred(PredOrigin::RegexMatch {
        place: Place::Local(LocalId(0)),
        pattern: "^[a-zA-Z0-9_]+$".into(),
        negated: false,
    });
    let guarded = state
        .refine_edge(&Operand::Copy(Place::Local(LocalId(1))), true, &module)
        .expect("regex guard feasible");
    let guarded_dom = guarded.resolve_str_domain(&guarded.locals[0]);
    assert!(guarded_dom.is_provably_safe_for_hazard(HAZ_SQLI));
    assert!(guarded_dom.is_provably_safe_for_hazard(HAZ_PATH));

    // 3. Overwrite (`append = false`) replaces prior region content cleanly.
    state.taint_region_str(rid, StrDomain::constant("clean_table"), false);
    let overwritten = state.resolve_str_domain(&state.locals[0]);
    assert!(!overwritten.is_tainted());
    assert_eq!(overwritten.exact_lit.as_deref(), Some("clean_table"));

    // 4. `any_elem` taint inheritance when `reg.str_dom` is not itself tainted.
    let arr_rid = state
        .alloc_region(AllocKind::Object, 8, None, None, None, (20, 30))
        .expect("alloc array");
    state.regions[arr_rid.index()].any_elem = Some(Box::new(MirVal::tainted_str(
        BIT_HTTP_PARAM,
        HAZ_XSS,
        Some("elem".into()),
        None,
    )));
    let arr_ptr = MirVal::from_ptr(PtrVal::new(arr_rid), MirType::Aggregate);
    let elem_resolved = state.resolve_str_domain(&arr_ptr);
    assert!(elem_resolved.is_tainted());
    assert!(!elem_resolved.is_provably_safe_for_hazard(HAZ_XSS));
}

#[test]
fn region_length_val_and_symbolic_array_bounds_narrowing() {
    let module = test_module("java");
    let i32_ty = MirType::Int {
        bits: 32,
        signed: true,
    };

    // Part A: Concrete array length (`new int[10]`).
    let mut state = MirState::new(4);
    let cap10 = NumInterval::exact(10, i32_ty.clone());
    let r0 = state
        .alloc_region(AllocKind::NewArray, 4, Some(cap10), None, None, (0, 10))
        .expect("alloc r0");
    assert_eq!(
        state.regions[r0.index()]
            .cap_elems
            .as_ref()
            .and_then(|c| c.sym.as_deref()),
        Some("__cap__r0")
    );

    let ptr0 = PtrVal::new(r0);
    let len0 = state
        .region_length_val(&ptr0)
        .expect("region_length_val must resolve");
    assert_eq!(len0.ty, i32_ty);
    assert_eq!(len0.init, InitState::Init);
    assert_eq!(len0.num.exact_val(), Some(10));
    assert_eq!(len0.num.sym.as_deref(), Some("__cap__r0"));
    assert_eq!(len0.str_dom, StrDomain::numeric_clean());

    state.locals[0] = MirVal::from_ptr(
        ptr0,
        MirType::Ptr {
            elem_bits: Some(32),
        },
    );
    state.locals[1] = MirVal::tainted_int(i32_ty.clone(), Some("idx".into()));
    state.locals[2] = len0;
    state.locals[3] = MirVal::unknown(MirType::Bool).with_pred(PredOrigin::And(
        Box::new(PredOrigin::Cmp {
            op: BinOp::Ge,
            lhs: Some(Place::Local(LocalId(1))),
            rhs_const: Some(0),
            rhs_place: None,
            rhs_str: None,
        }),
        Box::new(PredOrigin::Cmp {
            op: BinOp::Lt,
            lhs: Some(Place::Local(LocalId(1))),
            rhs_const: None,
            rhs_place: Some(Place::Local(LocalId(2))),
            rhs_str: None,
        }),
    ));

    let guarded = state
        .refine_edge(&Operand::Copy(Place::Local(LocalId(3))), true, &module)
        .expect("0 <= idx < arr.length feasible");
    assert_eq!(guarded.locals[1].num.lo, 0);
    assert_eq!(guarded.locals[1].num.hi, 9);
    assert!(guarded.path_atoms.iter().any(|a| {
        matches!(
            a,
            SmtAtom::LinearCmp {
                op: CmpOp::Lt,
                rhs: 0,
                lhs,
            } if lhs.terms.get(&SmtVar("idx".into())) == Some(&1)
                && lhs.terms.get(&SmtVar("__cap__r0".into())) == Some(&-1)
        )
    }));
    assert!(guarded.path_atoms.iter().any(|a| {
        matches!(
            a,
            SmtAtom::LinearCmp {
                op: CmpOp::Lt,
                rhs: 10,
                lhs,
            } if lhs.terms.get(&SmtVar("idx".into())) == Some(&1) && lhs.terms.len() == 1
        )
    }));

    let idx_place = Place::Index {
        base: Box::new(Place::Local(LocalId(0))),
        index: Box::new(Operand::Copy(Place::Local(LocalId(1)))),
    };
    let (_, read_fault) = guarded.read_place(&idx_place, &module);
    assert!(read_fault.is_none());

    // Part B: Symbolic array length (`new int[n]`, cap in [1, 100]).
    let mut sym_state = MirState::new(4);
    let sym_cap = NumInterval::range(1, 100, i32_ty.clone(), true);
    let rs = sym_state
        .alloc_region(AllocKind::NewArray, 4, Some(sym_cap), None, None, (0, 10))
        .expect("alloc symbolic r0");
    let ptr_s = PtrVal::new(rs);
    let len_s = sym_state.region_length_val(&ptr_s).expect("sym len");
    assert_eq!(len_s.num.sym.as_deref(), Some("__cap__r0"));

    sym_state.locals[0] = MirVal::from_ptr(
        ptr_s,
        MirType::Ptr {
            elem_bits: Some(32),
        },
    );
    sym_state.locals[1] = MirVal::tainted_int(i32_ty, Some("k".into()));
    sym_state.locals[2] = len_s;
    sym_state.locals[3] = MirVal::unknown(MirType::Bool).with_pred(PredOrigin::And(
        Box::new(PredOrigin::Cmp {
            op: BinOp::Ge,
            lhs: Some(Place::Local(LocalId(1))),
            rhs_const: Some(0),
            rhs_place: None,
            rhs_str: None,
        }),
        Box::new(PredOrigin::Cmp {
            op: BinOp::Lt,
            lhs: Some(Place::Local(LocalId(1))),
            rhs_const: None,
            rhs_place: Some(Place::Local(LocalId(2))),
            rhs_str: None,
        }),
    ));

    let sym_guarded = sym_state
        .refine_edge(&Operand::Copy(Place::Local(LocalId(3))), true, &module)
        .expect("0 <= k < sym_arr.length feasible");
    assert_eq!(sym_guarded.locals[1].num.lo, 0);
    assert_eq!(sym_guarded.locals[1].num.hi, 99);
    let (_, sym_fault) = sym_guarded.read_place(&idx_place, &module);
    assert!(
        sym_fault.is_none(),
        "0 <= k < __cap__r0 must be proven in bounds via SMT, got {sym_fault:?}"
    );
}

#[test]
fn abs_cmp_float_and_cmp_nonzero_clear_float_div_by_zero() {
    let module = test_module("java");
    let mut state = MirState::new(3);
    let f64_ty = MirType::Float { bits: 64 };
    let data_place = Place::Local(LocalId(0));

    let mut data = MirVal::unknown(f64_ty);
    data.flt = Some(FloatState::top(true));
    state.locals[0] = data;

    // Unguarded division flags float DivByZero.
    let (_, unguarded_fault) = FloatState::eval_binop(
        BinOp::Div,
        &FloatState::exact(100.0),
        state.locals[0].flt.as_ref().expect("flt"),
    );
    assert_eq!(
        unguarded_fault,
        Some(NumericFault::DivByZero { is_float: true })
    );

    // 1. `if (Math.abs(data) > 0.000001)` clears `flt.may_be_zero`.
    state.locals[1] = MirVal::unknown(MirType::Bool).with_pred(PredOrigin::AbsCmp {
        place: data_place.clone(),
        op: BinOp::Gt,
        rhs: 0.000001,
    });
    let abs_guarded = state
        .refine_edge(&Operand::Copy(Place::Local(LocalId(1))), true, &module)
        .expect("Math.abs(data) > 0.000001 feasible");
    let flt_after = abs_guarded.locals[0].flt.as_ref().expect("flt");
    assert!(!flt_after.may_be_zero);
    let (_, guarded_fault) =
        FloatState::eval_binop(BinOp::Div, &FloatState::exact(100.0), flt_after);
    assert!(guarded_fault.is_none());

    // 2. False branch of `if (Math.abs(data) <= 0.000001)` negates to `Gt 0.000001`.
    state.locals[1] = MirVal::unknown(MirType::Bool).with_pred(PredOrigin::AbsCmp {
        place: data_place.clone(),
        op: BinOp::Le,
        rhs: 0.000001,
    });
    let abs_fallthrough = state
        .refine_edge(&Operand::Copy(Place::Local(LocalId(1))), false, &module)
        .expect("!(Math.abs(data) <= 0.000001) feasible");
    assert!(
        !abs_fallthrough.locals[0]
            .flt
            .as_ref()
            .expect("flt")
            .may_be_zero
    );

    // 3. `if (data != 0)` on a float clears `flt.may_be_zero`.
    state.locals[2] = MirVal::unknown(MirType::Bool).with_pred(PredOrigin::Cmp {
        op: BinOp::Ne,
        lhs: Some(data_place),
        rhs_const: Some(0),
        rhs_place: None,
        rhs_str: None,
    });
    let ne_guarded = state
        .refine_edge(&Operand::Copy(Place::Local(LocalId(2))), true, &module)
        .expect("data != 0 feasible");
    assert!(!ne_guarded.locals[0].flt.as_ref().expect("flt").may_be_zero);
}

#[test]
fn abs_cmp_int_narrows_symmetric_interval_preventing_mul_overflow() {
    let module = test_module("java");
    let mut state = MirState::new(3);
    let i32_ty = MirType::Int {
        bits: 32,
        signed: true,
    };
    let data_place = Place::Local(LocalId(0));

    state.locals[0] = MirVal::tainted_int(i32_ty.clone(), Some("data".into()));

    // Unguarded `data * data` overflows i32.
    let (_, raw_ovf) = NumInterval::eval_binop(
        BinOp::Mul,
        &state.locals[0].num,
        &state.locals[0].num,
        i32_ty.clone(),
    );
    assert!(matches!(raw_ovf, Some(NumericFault::IntOverflow { .. })));

    // `if (Math.abs(data) <= 46340)` narrows to `[-46340, 46340]` -> `data * data` fits i32!
    state.locals[1] = MirVal::unknown(MirType::Bool).with_pred(PredOrigin::AbsCmp {
        place: data_place.clone(),
        op: BinOp::Le,
        rhs: 46340.0,
    });
    let le_guarded = state
        .refine_edge(&Operand::Copy(Place::Local(LocalId(1))), true, &module)
        .expect("Math.abs(data) <= 46340 feasible");
    assert_eq!(le_guarded.locals[0].num.lo, -46340);
    assert_eq!(le_guarded.locals[0].num.hi, 46340);
    let (_, safe_mul) = NumInterval::eval_binop(
        BinOp::Mul,
        &le_guarded.locals[0].num,
        &le_guarded.locals[0].num,
        i32_ty,
    );
    assert!(
        safe_mul.is_none(),
        "46340^2 fits in signed 32-bit int, got {safe_mul:?}"
    );

    // `if (abs(data) < 100)` narrows strictly to `[-99, 99]`.
    state.locals[2] = MirVal::unknown(MirType::Bool).with_pred(PredOrigin::AbsCmp {
        place: data_place,
        op: BinOp::Lt,
        rhs: 100.0,
    });
    let lt_guarded = state
        .refine_edge(&Operand::Copy(Place::Local(LocalId(2))), true, &module)
        .expect("abs(data) < 100 feasible");
    assert_eq!(lt_guarded.locals[0].num.lo, -99);
    assert_eq!(lt_guarded.locals[0].num.hi, 99);
}

#[test]
fn php_pcre_delimiter_stripping_and_pred_cmp_unwrapping() {
    // 1. Delimiter stripping helper.
    assert_eq!(
        strip_regex_delimiters("/^[a-zA-Z]*$/i", "php"),
        "^[a-zA-Z]*$"
    );
    assert_eq!(strip_regex_delimiters("#^[0-9]+$#uD", "php"), "^[0-9]+$");
    assert_eq!(
        strip_regex_delimiters("~^(asc|desc)$~im", "php"),
        "^(asc|desc)$"
    );
    assert_eq!(strip_regex_delimiters(";^[a-z]+$;", "php"), "^[a-z]+$");
    assert_eq!(strip_regex_delimiters("^[a-zA-Z]*$", "php"), "^[a-zA-Z]*$");
    assert_eq!(strip_regex_delimiters("/etc/passwd", "php"), "/etc/passwd");
    assert_eq!(strip_regex_delimiters("/foo\\/", "php"), "/foo\\/");

    // 2. General predicate-result comparison unwrapping.
    let x_place = Place::Local(LocalId(0));
    let rx_pred = PredOrigin::RegexMatch {
        place: x_place.clone(),
        pattern: "/^[a-zA-Z]*$/".into(),
        negated: false,
    };
    assert_eq!(
        rx_pred.unwrap_cmp_with_const(BinOp::Eq, Some(1), None, false),
        Some(rx_pred.clone())
    );
    assert_eq!(
        unwrap_pred_cmp(&rx_pred, BinOp::Eq, Some(0), None, false),
        Some(rx_pred.negate())
    );
    assert_eq!(
        unwrap_pred_cmp(&rx_pred, BinOp::Eq, None, Some(false), false),
        Some(rx_pred.negate())
    );
    assert_eq!(
        unwrap_pred_cmp(&rx_pred, BinOp::Ne, Some(0), None, false),
        Some(rx_pred.clone())
    );
    assert_eq!(
        unwrap_pred_cmp(&rx_pred, BinOp::Gt, Some(0), None, false),
        Some(rx_pred.clone())
    );
    assert_eq!(
        unwrap_pred_cmp(&rx_pred, BinOp::Ge, Some(1), None, false),
        Some(rx_pred.clone())
    );
    // C-style `regexec(...) == 0` / `strcmp(...) != 0` (`zero_means_true = true`).
    assert_eq!(
        unwrap_pred_cmp(&rx_pred, BinOp::Eq, Some(0), None, true),
        Some(rx_pred.clone())
    );
    assert_eq!(
        unwrap_pred_cmp(&rx_pred, BinOp::Ne, Some(0), None, true),
        Some(rx_pred.negate())
    );

    // 3. End-to-end PHP `preg_match("/^[a-zA-Z]*$/", x) == 1` refinement clears SQLi/Path/XSS.
    let php_mod = test_module("php");
    let mut state = MirState::new(3);
    state.locals[0] = MirVal::tainted_str(
        BIT_HTTP_PARAM,
        HAZ_SQLI | HAZ_PATH | HAZ_XSS,
        Some("x".into()),
        None,
    );
    let unwrapped =
        unwrap_pred_cmp(&rx_pred, BinOp::Eq, Some(1), None, false).expect("unwrap == 1");
    state.locals[1] = MirVal::unknown(MirType::Bool).with_pred(unwrapped);

    let matched = state
        .refine_edge(&Operand::Copy(Place::Local(LocalId(1))), true, &php_mod)
        .expect("preg_match == 1 feasible");
    assert!(
        matched.locals[0]
            .str_dom
            .is_provably_safe_for_hazard(HAZ_SQLI)
    );
    assert!(
        matched.locals[0]
            .str_dom
            .is_provably_safe_for_hazard(HAZ_PATH)
    );
    assert!(
        matched.locals[0]
            .str_dom
            .is_provably_safe_for_hazard(HAZ_XSS)
    );

    // 4. `zero_means_true = true` in `refine_edge`: `if (regexec(...))` false branch proves match!
    state.locals[2] = MirVal::unknown(MirType::Int {
        bits: 32,
        signed: true,
    })
    .with_pred(PredOrigin::RegexMatch {
        place: x_place,
        pattern: ";^[a-zA-Z]*$;".into(),
        negated: false,
    })
    .with_zero_means_true(true);
    let zero_branch = state
        .refine_edge(&Operand::Copy(Place::Local(LocalId(2))), false, &php_mod)
        .expect("regexec == 0 feasible");
    assert!(
        zero_branch.locals[0]
            .str_dom
            .is_provably_safe_for_hazard(HAZ_SQLI)
    );
}

#[test]
fn float_and_int_cast_narrowing_truncation_and_guarded_safe_cast() {
    let module = test_module("java");
    let i8_ty = MirType::Int {
        bits: 8,
        signed: true,
    };
    let u8_ty = MirType::Int {
        bits: 8,
        signed: false,
    };
    let i64_ty = MirType::Int {
        bits: 64,
        signed: true,
    };
    let f64_ty = MirType::Float { bits: 64 };

    // 1. Unbounded external `double -> byte` triggers `NarrowingTruncation` & numeric cleanliness.
    let mut ext_dbl = MirVal::unknown(f64_ty);
    ext_dbl.flt = Some(FloatState::top(true));
    let (cast_bad, fault_bad) = ext_dbl.cast_to(i8_ty.clone());
    assert!(matches!(
        fault_bad,
        Some(NumericFault::NarrowingTruncation { .. })
    ));
    assert_eq!(cast_bad.str_dom, StrDomain::numeric_clean());

    // 2. Dominated by `if (d >= -128 && d <= 127)`: `double -> byte` is SAFE (no fault)!
    let mut state = MirState::new(3);
    state.locals[0] = ext_dbl.clone();
    state.locals[1] = MirVal::unknown(MirType::Bool).with_pred(PredOrigin::And(
        Box::new(PredOrigin::Cmp {
            op: BinOp::Ge,
            lhs: Some(Place::Local(LocalId(0))),
            rhs_const: Some(-128),
            rhs_place: None,
            rhs_str: None,
        }),
        Box::new(PredOrigin::Cmp {
            op: BinOp::Le,
            lhs: Some(Place::Local(LocalId(0))),
            rhs_const: Some(127),
            rhs_place: None,
            rhs_str: None,
        }),
    ));
    let guarded_dbl = state
        .refine_edge(&Operand::Copy(Place::Local(LocalId(1))), true, &module)
        .expect("guarded double feasible");
    let (cast_safe, fault_safe) = guarded_dbl.locals[0].cast_to(i8_ty.clone());
    assert!(
        fault_safe.is_none(),
        "guarded [-128, 127] double -> i8 must not truncate, got {fault_safe:?}"
    );
    assert_eq!(cast_safe.str_dom, StrDomain::numeric_clean());

    // 3. Dominated by `if (Math.abs(d) <= 127)`: `double -> byte` is SAFE!
    state.locals[2] = MirVal::unknown(MirType::Bool).with_pred(PredOrigin::AbsCmp {
        place: Place::Local(LocalId(0)),
        op: BinOp::Le,
        rhs: 127.0,
    });
    let abs_dbl = state
        .refine_edge(&Operand::Copy(Place::Local(LocalId(2))), true, &module)
        .expect("abs-guarded double feasible");
    assert!(abs_dbl.locals[0].cast_to(i8_ty).1.is_none());

    // 4. Wider integer `i64 -> u8`: unguarded truncates, guarded `[0, 255]` is SAFE.
    let ext_i64 = MirVal::tainted_int(i64_ty, Some("n".into()));
    assert!(matches!(
        ext_i64.cast_to(u8_ty.clone()).1,
        Some(NumericFault::NarrowingTruncation { .. })
    ));
    let mut int_state = MirState::new(2);
    int_state.locals[0] = ext_i64;
    int_state.locals[1] = MirVal::unknown(MirType::Bool).with_pred(PredOrigin::And(
        Box::new(PredOrigin::Cmp {
            op: BinOp::Ge,
            lhs: Some(Place::Local(LocalId(0))),
            rhs_const: Some(0),
            rhs_place: None,
            rhs_str: None,
        }),
        Box::new(PredOrigin::Cmp {
            op: BinOp::Le,
            lhs: Some(Place::Local(LocalId(0))),
            rhs_const: Some(255),
            rhs_place: None,
            rhs_str: None,
        }),
    ));
    let guarded_i64 = int_state
        .refine_edge(&Operand::Copy(Place::Local(LocalId(1))), true, &module)
        .expect("0 <= n <= 255 feasible");
    assert!(guarded_i64.locals[0].cast_to(u8_ty).1.is_none());
}

#[test]
fn scale_or_div_linear_preserves_unit_division_for_smt_bounds() {
    let v_len = LinearExpr::from_var(SmtVar("dataLen".into()));
    let v_recv = LinearExpr::from_var(SmtVar("recvResult".into()));

    // `recvResult / sizeof(char)` (`rhs == 1`) stays exact `LinearExpr`.
    let div1 = scale_or_div_linear(&v_recv, BinOp::Div, 1).expect("div by 1");
    assert_eq!(div1, v_recv);
    assert_eq!(
        scale_or_div_linear(&v_recv, BinOp::Div, -1),
        v_recv.scale(-1)
    );
    assert_eq!(
        scale_or_div_linear(&v_recv, BinOp::Mul, 1),
        Some(v_recv.clone())
    );
    assert_eq!(scale_or_div_linear(&v_recv, BinOp::Mul, 4), v_recv.scale(4));
    assert!(scale_or_div_linear(&v_recv, BinOp::Div, 2).is_none());
    assert!(scale_or_div_linear(&v_recv, BinOp::Div, 0).is_none());

    // `dataLen + recvResult / 1` remains an exact LinearExpr for `check_index_bounds_smt`.
    let idx_expr = v_len.add(&div1).expect("dataLen + recvResult / 1");
    let mut state = MirState::new(0);
    state.push_path_atom(SmtAtom::LinearCmp {
        lhs: v_len.clone(),
        op: CmpOp::Ge,
        rhs: 0,
    });
    state.push_path_atom(SmtAtom::LinearCmp {
        lhs: v_len,
        op: CmpOp::Le,
        rhs: 99,
    });
    state.push_path_atom(SmtAtom::LinearCmp {
        lhs: v_recv,
        op: CmpOp::Ge,
        rhs: 0,
    });
    state.push_path_atom(SmtAtom::LinearCmp {
        lhs: idx_expr.clone(),
        op: CmpOp::Le,
        rhs: 99,
    });
    assert!(
        state
            .check_index_bounds_smt(&idx_expr, 100, true, (10, 25))
            .is_none(),
        "buf[dataLen + recvResult / 1] must be proven in bounds via SMT"
    );
}

#[test]
fn constant_boundary_overflow_underflow_and_narrowing_truncation() {
    let i8_ty = MirType::Int {
        bits: 8,
        signed: true,
    };
    let u8_ty = MirType::Int {
        bits: 8,
        signed: false,
    };
    let i16_ty = MirType::Int {
        bits: 16,
        signed: true,
    };
    let i32_ty = MirType::Int {
        bits: 32,
        signed: true,
    };
    let i128_ty = MirType::Int {
        bits: 128,
        signed: true,
    };

    // 1. Java/C pattern: `byte data = Byte.MAX_VALUE; byte r = (byte)(data + 1);`
    //    `127 + 1 = 128` in `i32` (non-external), then cast to `i8` -> definite NarrowingTruncation.
    let byte_max = NumInterval::exact(i8::MAX as i128, i8_ty.clone());
    let one_i32 = NumInterval::exact(1, i32_ty.clone());
    let (sum_i32, sum_fault) =
        NumInterval::eval_binop(BinOp::Add, &byte_max, &one_i32, i32_ty.clone());
    assert!(sum_fault.is_none());
    assert_eq!(sum_i32.exact_val(), Some(128));
    assert!(!sum_i32.external);

    let (cast_i8, cast_fault) = NumInterval::eval_cast(&sum_i32, i8_ty.clone());
    assert_eq!(cast_i8.exact_val(), Some(-128));
    let nf = cast_fault.expect("128 -> i8 must emit NarrowingTruncation");
    assert_eq!(
        nf,
        NumericFault::NarrowingTruncation {
            src_lo: 128,
            src_hi: 128,
            dst_ty: i8_ty.clone(),
        }
    );
    assert!(nf.is_definite());

    // 2. C# unsigned byte overflow cast: `(byte)(255 + 1)` -> `256 > 255` definite truncation.
    let u8_sum = NumInterval::exact(256, i32_ty.clone());
    let (cast_u8, u8_fault) = NumInterval::eval_cast(&u8_sum, u8_ty.clone());
    assert_eq!(cast_u8.exact_val(), Some(0));
    let u8_nf = u8_fault.expect("256 -> u8 must emit NarrowingTruncation");
    assert!(u8_nf.is_definite());

    // 3. Direct fixed-width constant-boundary overflow & underflow (`data++` / `data--`).
    let (ovf_i8, ovf_fault) = NumInterval::eval_binop(
        BinOp::Add,
        &byte_max,
        &NumInterval::exact(1, i8_ty.clone()),
        i8_ty.clone(),
    );
    assert_eq!(ovf_i8.exact_val(), Some(-128));
    let ovf = ovf_fault.expect("127i8 + 1i8 must emit IntOverflow");
    assert!(matches!(
        ovf,
        NumericFault::IntOverflow {
            min: 128,
            max: 128,
            ty_min: -128,
            ty_max: 127,
            ..
        }
    ));
    assert!(ovf.is_definite());

    let short_min = NumInterval::exact(i16::MIN as i128, i16_ty.clone());
    let (udf_i16, udf_fault) = NumInterval::eval_binop(
        BinOp::Sub,
        &short_min,
        &NumInterval::exact(1, i16_ty.clone()),
        i16_ty,
    );
    assert_eq!(udf_i16.exact_val(), Some(i16::MAX as i128));
    let udf = udf_fault.expect("Short.MIN_VALUE - 1 must emit IntUnderflow");
    assert!(matches!(
        udf,
        NumericFault::IntUnderflow {
            min: -32769,
            max: -32769,
            ty_min: -32768,
            ty_max: 32767,
            ..
        }
    ));
    assert!(udf.is_definite());

    // 4. 128-bit boundary overflow is detected even when saturating arithmetic hits `i128::MAX`.
    let (_, i128_ovf) = NumInterval::eval_binop(
        BinOp::Add,
        &NumInterval::exact(i128::MAX, i128_ty.clone()),
        &NumInterval::exact(1, i128_ty.clone()),
        i128_ty,
    );
    assert!(matches!(i128_ovf, Some(NumericFault::IntOverflow { .. })));

    // 5. Safe in-range casts (`(byte)42`, `(byte)-1` in signed `i8`) emit zero faults.
    let (safe_42, fault_42) =
        NumInterval::eval_cast(&NumInterval::exact(42, i32_ty.clone()), i8_ty.clone());
    assert!(fault_42.is_none());
    assert_eq!(safe_42.exact_val(), Some(42));

    let (safe_neg1, fault_neg1) = NumInterval::eval_cast(&NumInterval::exact(-1, i32_ty), i8_ty);
    assert!(fault_neg1.is_none());
    assert_eq!(safe_neg1.exact_val(), Some(-1));
}

#[test]
fn clean_with_lit_and_quote_tolerant_location_header_prefix() {
    // 1. `StrDomain::clean_with_lit` preserves exact literal, singleton allowlist, and zero taint.
    let lit = StrDomain::clean_with_lit("Location: https://example.com");
    assert!(!lit.is_tainted());
    assert_eq!(
        lit.exact_lit.as_deref(),
        Some("Location: https://example.com")
    );
    assert_eq!(
        lit.allowlist.as_deref(),
        Some(&["Location: https://example.com".to_string()][..])
    );

    // 2. Quote-tolerant `is_location_header_prefix` and `strip_location_header_prefix`.
    assert!(is_location_header_prefix("Location: "));
    assert!(is_location_header_prefix("location: /home"));
    assert!(is_location_header_prefix("  LOCATION: https://example.com"));
    assert!(is_location_header_prefix("'Location: "));
    assert!(is_location_header_prefix("\"Location: "));
    assert!(is_location_header_prefix("  ' Location: /next'"));
    assert!(string::is_location_header_prefix("\"lOcAtIoN:/login\""));

    assert_eq!(
        strip_location_header_prefix("Location: /home"),
        Some("/home")
    );
    assert_eq!(strip_location_header_prefix("'Location: "), Some(""));
    assert_eq!(
        strip_location_header_prefix("  \"Location: https://example.com\""),
        Some("https://example.com\"")
    );

    // Non-matching inputs and multi-byte UTF-8 prefixes never match or panic.
    assert!(!is_location_header_prefix("Content-Type: text/html"));
    assert!(!is_location_header_prefix("Location"));
    assert!(!is_location_header_prefix("X-Location: /foo"));
    assert!(!is_location_header_prefix(""));
    assert!(!is_location_header_prefix("'"));
    assert!(!is_location_header_prefix("éééééLocation: /foo"));
    assert_eq!(
        strip_location_header_prefix("Content-Type: text/plain"),
        None
    );
}
