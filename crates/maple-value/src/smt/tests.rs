use std::collections::{BTreeMap, HashMap};

use super::*;

fn var(name: &str) -> SmtVar {
    SmtVar(name.to_string())
}

fn lin_var(name: &str) -> LinearExpr {
    LinearExpr::from_var(var(name))
}

fn ascii_charset(chars: &[u8]) -> [bool; 128] {
    let mut allowed = [false; 128];
    for &b in chars {
        if (b as usize) < 128 {
            allowed[b as usize] = true;
        }
    }
    allowed
}

#[test]
fn test_cmp_op_negate_involution() {
    let all = [
        CmpOp::Eq,
        CmpOp::Ne,
        CmpOp::Lt,
        CmpOp::Le,
        CmpOp::Gt,
        CmpOp::Ge,
    ];
    for op in all {
        assert_eq!(op.negate().negate(), op);
        for a in -2..=2 {
            for b in -2..=2 {
                assert_eq!(op.eval(a, b), !op.negate().eval(a, b));
            }
        }
    }
}

#[test]
fn test_linear_expr_checked_ops_and_canonicalization() {
    let a = lin_var("a");
    let b = lin_var("b");
    let a_plus_b = a.add(&b).unwrap();
    let back_to_a = a_plus_b.sub(&b).unwrap();
    assert_eq!(back_to_a, a);
    assert!(!back_to_a.terms.contains_key(&var("b")));

    assert_eq!(
        LinearExpr::from_const(i128::MIN).scale(0),
        Some(LinearExpr::zero())
    );
    assert_eq!(LinearExpr::from_const(i128::MIN).negate(), None);
    assert_eq!(
        LinearExpr::from_const(i128::MAX).add(&LinearExpr::from_const(1)),
        None
    );
    assert_eq!(
        LinearExpr::from_const(i128::MIN).sub(&LinearExpr::from_const(1)),
        None
    );
}

#[test]
fn test_coupled_linear_equalities_sat() {
    // a > 10 && a < 20 && b == a + 5 && a + b == 31  =>  a == 13, b == 18
    let a = lin_var("a");
    let b = lin_var("b");
    let b_minus_a = b.sub(&a).unwrap();
    let a_plus_b = a.add(&b).unwrap();

    let atoms = vec![
        SmtAtom::LinearCmp {
            lhs: a.clone(),
            op: CmpOp::Gt,
            rhs: 10,
        },
        SmtAtom::LinearCmp {
            lhs: a,
            op: CmpOp::Lt,
            rhs: 20,
        },
        SmtAtom::LinearCmp {
            lhs: b_minus_a,
            op: CmpOp::Eq,
            rhs: 5,
        },
        SmtAtom::LinearCmp {
            lhs: a_plus_b,
            op: CmpOp::Eq,
            rhs: 31,
        },
    ];

    match solve_conjunction(&atoms) {
        SmtResult::Sat(model) => {
            assert_eq!(model.ints.get(&var("a")), Some(&13));
            assert_eq!(model.ints.get(&var("b")), Some(&18));
        }
        other => panic!("expected Sat(a=13, b=18), got {other:?}"),
    }
}

#[test]
fn test_non_unit_coupled_equalities_via_row_reduction() {
    // 2*x + 3*y == 7 && 4*x + 5*y == 13  =>  x == 2, y == 1
    let x = lin_var("x");
    let y = lin_var("y");
    let eq1 = x.scale(2).unwrap().add(&y.scale(3).unwrap()).unwrap();
    let eq2 = x.scale(4).unwrap().add(&y.scale(5).unwrap()).unwrap();
    let atoms = vec![
        SmtAtom::LinearCmp {
            lhs: eq1,
            op: CmpOp::Eq,
            rhs: 7,
        },
        SmtAtom::LinearCmp {
            lhs: eq2,
            op: CmpOp::Eq,
            rhs: 13,
        },
    ];
    match solve_conjunction(&atoms) {
        SmtResult::Sat(model) => {
            assert_eq!(model.ints.get(&var("x")), Some(&2));
            assert_eq!(model.ints.get(&var("y")), Some(&1));
        }
        other => panic!("expected Sat(x=2, y=1), got {other:?}"),
    }
}

#[test]
fn test_integer_parity_unsat() {
    // 2*x == 3 is UNSAT over Z
    let two_x = lin_var("x").scale(2).unwrap();
    let atoms = vec![SmtAtom::LinearCmp {
        lhs: two_x,
        op: CmpOp::Eq,
        rhs: 3,
    }];
    assert!(is_unsat(&atoms), "2*x == 3 must be exact integer UNSAT");

    // 2*x + 4*y == 5 is also UNSAT over Z
    let lhs = lin_var("x")
        .scale(2)
        .unwrap()
        .add(&lin_var("y").scale(4).unwrap())
        .unwrap();
    assert!(is_unsat(&[SmtAtom::LinearCmp {
        lhs,
        op: CmpOp::Eq,
        rhs: 5,
    }]));
}

#[test]
fn test_transitive_dbm_negative_cycle_unsat() {
    // x < y && y < z && z < x  =>  UNSAT
    let x = lin_var("x");
    let y = lin_var("y");
    let z = lin_var("z");
    let atoms = vec![
        SmtAtom::LinearCmp {
            lhs: x.sub(&y).unwrap(),
            op: CmpOp::Lt,
            rhs: 0,
        },
        SmtAtom::LinearCmp {
            lhs: y.sub(&z).unwrap(),
            op: CmpOp::Lt,
            rhs: 0,
        },
        SmtAtom::LinearCmp {
            lhs: z.sub(&x).unwrap(),
            op: CmpOp::Lt,
            rhs: 0,
        },
    ];
    assert!(is_unsat(&atoms), "x < y && y < z && z < x must be UNSAT");

    // Satisfiable strict chain x < y && y < z => Sat
    let sat_atoms = &atoms[..2];
    match solve_conjunction(sat_atoms) {
        SmtResult::Sat(model) => {
            let xv = model.ints[&var("x")];
            let yv = model.ints[&var("y")];
            let zv = model.ints[&var("z")];
            assert!(xv < yv && yv < zv);
        }
        other => panic!("expected Sat for x < y < z, got {other:?}"),
    }
}

#[test]
fn test_correlated_interval_unsat() {
    // x > 10 && x < 5 => UNSAT
    let x = lin_var("x");
    assert!(is_unsat(&[
        SmtAtom::LinearCmp {
            lhs: x.clone(),
            op: CmpOp::Gt,
            rhs: 10,
        },
        SmtAtom::LinearCmp {
            lhs: x.clone(),
            op: CmpOp::Lt,
            rhs: 5,
        },
    ]));

    // x >= 1 && x <= 9 && x < 0 => UNSAT
    assert!(is_unsat(&[
        SmtAtom::LinearCmp {
            lhs: x.clone(),
            op: CmpOp::Ge,
            rhs: 1,
        },
        SmtAtom::LinearCmp {
            lhs: x.clone(),
            op: CmpOp::Le,
            rhs: 9,
        },
        SmtAtom::LinearCmp {
            lhs: x,
            op: CmpOp::Lt,
            rhs: 0,
        },
    ]));
}

#[test]
fn test_disequality_unsat() {
    let x = lin_var("x");
    // x == 5 && x != 5 => UNSAT
    assert!(is_unsat(&[
        SmtAtom::LinearCmp {
            lhs: x.clone(),
            op: CmpOp::Eq,
            rhs: 5,
        },
        SmtAtom::LinearCmp {
            lhs: x.clone(),
            op: CmpOp::Ne,
            rhs: 5,
        },
    ]));

    // x >= 5 && x <= 5 && x != 5 => UNSAT
    assert!(is_unsat(&[
        SmtAtom::LinearCmp {
            lhs: x.clone(),
            op: CmpOp::Ge,
            rhs: 5,
        },
        SmtAtom::LinearCmp {
            lhs: x.clone(),
            op: CmpOp::Le,
            rhs: 5,
        },
        SmtAtom::LinearCmp {
            lhs: x.clone(),
            op: CmpOp::Ne,
            rhs: 5,
        },
    ]));

    // x >= 5 && x <= 6 && x != 5 && x != 6 => UNSAT via boundary tightening
    assert!(is_unsat(&[
        SmtAtom::LinearCmp {
            lhs: x.clone(),
            op: CmpOp::Ge,
            rhs: 5,
        },
        SmtAtom::LinearCmp {
            lhs: x.clone(),
            op: CmpOp::Le,
            rhs: 6,
        },
        SmtAtom::LinearCmp {
            lhs: x.clone(),
            op: CmpOp::Ne,
            rhs: 5,
        },
        SmtAtom::LinearCmp {
            lhs: x,
            op: CmpOp::Ne,
            rhs: 6,
        },
    ]));
}

#[test]
fn test_string_length_prefix_suffix_charset_sat() {
    let s = var("s");
    let allowed = ascii_charset(b"tok_end0123456789abc");
    let atoms = vec![
        SmtAtom::StrLenCmp {
            var: s.clone(),
            op: CmpOp::Ge,
            rhs: 8,
        },
        SmtAtom::StrPrefix(s.clone(), "tok_".to_string()),
        SmtAtom::StrSuffix(s.clone(), "_end".to_string()),
        SmtAtom::StrCharset {
            var: s.clone(),
            allowed,
        },
    ];

    match solve_conjunction(&atoms) {
        SmtResult::Sat(model) => {
            let sv = model.strs.get(&s).expect("string model for s");
            assert!(sv.len() >= 8, "len >= 8, got {sv:?}");
            assert!(sv.starts_with("tok_"), "starts_with tok_, got {sv:?}");
            assert!(sv.ends_with("_end"), "ends_with _end, got {sv:?}");
            assert!(sv.bytes().all(|b| allowed[b as usize]));
        }
        other => panic!("expected Sat for string constraints, got {other:?}"),
    }

    // Overlapping prefix/suffix at exact length 7 ("tok_end"):
    let overlap_atoms = vec![
        SmtAtom::StrLenCmp {
            var: s.clone(),
            op: CmpOp::Eq,
            rhs: 7,
        },
        SmtAtom::StrPrefix(s.clone(), "tok_".to_string()),
        SmtAtom::StrSuffix(s.clone(), "_end".to_string()),
    ];
    match solve_conjunction(&overlap_atoms) {
        SmtResult::Sat(model) => {
            assert_eq!(model.strs.get(&s).map(String::as_str), Some("tok_end"));
        }
        other => panic!("expected Sat(\"tok_end\"), got {other:?}"),
    }
}

#[test]
fn test_string_unsat_cases() {
    let s = var("s");

    // Incompatible prefixes: prefix("http://") && prefix("https://")
    assert!(is_unsat(&[
        SmtAtom::StrPrefix(s.clone(), "http://".to_string()),
        SmtAtom::StrPrefix(s.clone(), "https://".to_string()),
    ]));

    // Incompatible suffixes: suffix("xy") && suffix("zy")
    assert!(is_unsat(&[
        SmtAtom::StrSuffix(s.clone(), "xy".to_string()),
        SmtAtom::StrSuffix(s.clone(), "zy".to_string()),
    ]));

    // Prefix length exceeds StrLen upper bound: prefix("abcdef") && len <= 3
    assert!(is_unsat(&[
        SmtAtom::StrPrefix(s.clone(), "abcdef".to_string()),
        SmtAtom::StrLenCmp {
            var: s.clone(),
            op: CmpOp::Le,
            rhs: 3,
        },
    ]));

    // StrEq && StrNe contradiction
    assert!(is_unsat(&[
        SmtAtom::StrEq(s.clone(), "a".to_string()),
        SmtAtom::StrNe(s.clone(), "a".to_string()),
    ]));

    // Charset rejects required prefix character
    let digits = ascii_charset(b"0123456789");
    assert!(is_unsat(&[
        SmtAtom::StrPrefix(s.clone(), "abc".to_string()),
        SmtAtom::StrCharset {
            var: s.clone(),
            allowed: digits,
        },
    ]));

    // StrVarEq links length bounds across two variables: a == b && len(a) >= 10 && len(b) <= 5
    assert!(is_unsat(&[
        SmtAtom::StrVarEq(var("a"), var("b")),
        SmtAtom::StrLenCmp {
            var: var("a"),
            op: CmpOp::Ge,
            rhs: 10,
        },
        SmtAtom::StrLenCmp {
            var: var("b"),
            op: CmpOp::Le,
            rhs: 5,
        },
    ]));
}

#[test]
fn test_euf_and_nullability_unsat() {
    // BoolPred contradiction
    assert!(is_unsat(&[
        SmtAtom::BoolPred {
            key: "cond".to_string(),
            val: true,
        },
        SmtAtom::BoolPred {
            key: "cond".to_string(),
            val: false,
        },
    ]));

    // VarAlias + conflicting IsNull
    assert!(is_unsat(&[
        SmtAtom::VarAlias {
            a: var("p"),
            b: var("q"),
        },
        SmtAtom::IsNull {
            var: var("p"),
            is_null: true,
        },
        SmtAtom::IsNull {
            var: var("q"),
            is_null: false,
        },
    ]));

    // Transitive VarAlias + VarNotAlias
    assert!(is_unsat(&[
        SmtAtom::VarAlias {
            a: var("p"),
            b: var("q"),
        },
        SmtAtom::VarAlias {
            a: var("q"),
            b: var("r"),
        },
        SmtAtom::VarNotAlias {
            a: var("p"),
            b: var("r"),
        },
    ]));
}

#[test]
fn test_extreme_i128_overflow_safety_no_panic_no_false_unsat() {
    let x = lin_var("x");

    // x > i128::MAX overflows `rhs + 1`: must NEVER panic and NEVER emit false Unsat.
    let r1 = solve_conjunction(&[SmtAtom::LinearCmp {
        lhs: x.clone(),
        op: CmpOp::Gt,
        rhs: i128::MAX,
    }]);
    assert!(
        !matches!(r1, SmtResult::Unsat(_)),
        "must not emit false Unsat, got {r1:?}"
    );

    // x < i128::MIN overflows `rhs - 1`: must NEVER panic and NEVER emit false Unsat.
    let r2 = solve_conjunction(&[SmtAtom::LinearCmp {
        lhs: x.clone(),
        op: CmpOp::Lt,
        rhs: i128::MIN,
    }]);
    assert!(
        !matches!(r2, SmtResult::Unsat(_)),
        "must not emit false Unsat, got {r2:?}"
    );

    // x == i128::MAX is SAT with x = i128::MAX (must NOT be clamped to i64::MAX!).
    let r3 = solve_conjunction(&[SmtAtom::LinearCmp {
        lhs: x.clone(),
        op: CmpOp::Eq,
        rhs: i128::MAX,
    }]);
    assert_eq!(
        r3,
        SmtResult::Sat(SmtModel {
            ints: HashMap::from([(var("x"), i128::MAX)]),
            strs: HashMap::new(),
            bools: HashMap::new(),
        })
    );

    // x == i128::MIN is SAT with x = i128::MIN.
    let r4 = solve_conjunction(&[SmtAtom::LinearCmp {
        lhs: x.clone(),
        op: CmpOp::Eq,
        rhs: i128::MIN,
    }]);
    assert_eq!(
        r4,
        SmtResult::Sat(SmtModel {
            ints: HashMap::from([(var("x"), i128::MIN)]),
            strs: HashMap::new(),
            bools: HashMap::new(),
        })
    );

    // Large constant difference `x + i128::MAX <= i128::MIN`: must not panic or false Unsat.
    let huge = LinearExpr {
        terms: BTreeMap::from([(var("x"), 1)]),
        constant: i128::MAX,
    };
    let r5 = solve_conjunction(&[SmtAtom::LinearCmp {
        lhs: huge,
        op: CmpOp::Le,
        rhs: i128::MIN,
    }]);
    assert!(
        !matches!(r5, SmtResult::Unsat(_)),
        "must not emit false Unsat, got {r5:?}"
    );

    // Extreme huge string length request must not OOM and must not false Unsat.
    let r6 = solve_conjunction(&[SmtAtom::StrLenCmp {
        var: var("big"),
        op: CmpOp::Ge,
        rhs: 1_000_000_000,
    }]);
    assert_eq!(r6, SmtResult::Unknown);

    // `-1 * x != i128::MIN` must not panic on `i128::MIN % -1`!
    let neg_x = x.negate().unwrap();
    let r7 = solve_conjunction(&[SmtAtom::LinearCmp {
        lhs: neg_x,
        op: CmpOp::Ne,
        rhs: i128::MIN,
    }]);
    assert!(
        matches!(r7, SmtResult::Sat(_)),
        "expected Sat for -x != i128::MIN, got {r7:?}"
    );
}

#[test]
fn test_cross_theory_length_linking_and_forced_overlap_unsat() {
    // StrVarEq merges prefixes across distinct variables -> UNSAT
    assert!(is_unsat(&[
        SmtAtom::StrVarEq(var("s1"), var("s2")),
        SmtAtom::StrPrefix(var("s1"), "http://".to_string()),
        SmtAtom::StrPrefix(var("s2"), "https://".to_string()),
    ]));

    // Forced-overlap exact-length contradiction: prefix("aba") && suffix("aba") && len == 4
    // (overlap of 2 requires "ba" == "ab", impossible!)
    assert!(is_unsat(&[
        SmtAtom::StrPrefix(var("s"), "aba".to_string()),
        SmtAtom::StrSuffix(var("s"), "aba".to_string()),
        SmtAtom::StrLenCmp {
            var: var("s"),
            op: CmpOp::Eq,
            rhs: 4,
        },
    ]));

    // LinearCmp coupled to `__len__s` via equality: `__len__s == a && a == 5 && prefix(s, "abcdef")` => UNSAT
    let len_s = lin_var("__len__s");
    let a = lin_var("a");
    assert!(is_unsat(&[
        SmtAtom::LinearCmp {
            lhs: len_s.sub(&a).unwrap(),
            op: CmpOp::Eq,
            rhs: 0,
        },
        SmtAtom::LinearCmp {
            lhs: a.clone(),
            op: CmpOp::Eq,
            rhs: 5,
        },
        SmtAtom::StrPrefix(var("s"), "abcdef".to_string()),
    ]));

    // Multi-var equality + disequality: `x + y == 10 && x + y != 10` => UNSAT
    let x_plus_y = lin_var("x").add(&lin_var("y")).unwrap();
    assert!(is_unsat(&[
        SmtAtom::LinearCmp {
            lhs: x_plus_y.clone(),
            op: CmpOp::Eq,
            rhs: 10,
        },
        SmtAtom::LinearCmp {
            lhs: x_plus_y,
            op: CmpOp::Ne,
            rhs: 10,
        },
    ]));
}

#[test]
fn test_str_ne_and_str_var_ne_perturbation_sat() {
    // prefix(s, "a") && s != "a" => synthesizes length 2 string like "aa"
    let s = var("s");
    let atoms = vec![
        SmtAtom::StrPrefix(s.clone(), "a".to_string()),
        SmtAtom::StrNe(s.clone(), "a".to_string()),
    ];
    match solve_conjunction(&atoms) {
        SmtResult::Sat(model) => {
            let sv = &model.strs[&s];
            assert!(sv.starts_with('a') && sv != "a");
        }
        other => panic!("expected Sat for prefix+StrNe, got {other:?}"),
    }

    // a != b with same length 2 and prefix "x"
    let atoms2 = vec![
        SmtAtom::StrPrefix(var("a"), "x".to_string()),
        SmtAtom::StrPrefix(var("b"), "x".to_string()),
        SmtAtom::StrLenCmp {
            var: var("a"),
            op: CmpOp::Eq,
            rhs: 2,
        },
        SmtAtom::StrLenCmp {
            var: var("b"),
            op: CmpOp::Eq,
            rhs: 2,
        },
        SmtAtom::StrVarNe(var("a"), var("b")),
    ];
    match solve_conjunction(&atoms2) {
        SmtResult::Sat(model) => {
            assert_ne!(model.strs[&var("a")], model.strs[&var("b")]);
        }
        other => panic!("expected Sat for StrVarNe perturbation, got {other:?}"),
    }
}
