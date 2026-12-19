//! Step 2A integration tests for `maple-oracle`'s independent PC-indexed flat HIR stepper.
//!
//! Verifies:
//! 1. Forward `goto` skipping NULL deref (0 findings) vs jumping TO `cleanup: *p = 1;` (1 NullDeref)
//!    and unresolved `goto` failing closed.
//! 2. Backward `goto` loop reaching `arr[4] = 1` (1 BufferOverflow) and infinite backward `goto`
//!    terminating cleanly within `MAX_STEPS` with 0 findings.
//! 3. C `switch` fallthrough (`case 1: case 2: *p = 1; break;`) -> NullDeref,
//!    Rust/Python non-fallthrough `match` does NOT fall through, and range patterns match concretely.
//! 4. Go `defer` LIFO ordering on `return` (`defer 10/d` then `defer d=0` -> DivisionByZero;
//!    reversed order -> 0 findings) and `go` (`Spawn`) remaining fail-closed.
//! 5. Python `with` (`ScopedResource`) and Java `try (AutoCloseable r = ...)` (`Try.resources`)
//!    execute cleanly through to concrete faults / P1 observations.
//! 6. `HirExpr::Range` (`for i in 0..5` in Rust), `HirExpr::Slice` (`s[0:4]` in Python), and
//!    `HirExpr::Await` (`async def` + `await` in Python) execute concretely.

use maple::{
    ConcreteVal, EntryKind, EntryPoint, GraphConfig, ProofObject, ViolationKind, build_from_memory,
    scan_memory, verify_proof,
};

fn mk_proof(
    file: &str,
    fn_name: &str,
    class_name: Option<&str>,
    entry_line: u32,
    target_line: u32,
    claimed_violation: ViolationKind,
    inputs: Vec<(String, ConcreteVal)>,
) -> ProofObject {
    ProofObject {
        file_id: 0,
        entry: EntryPoint {
            file: file.to_string(),
            function: fn_name.to_string(),
            kind: EntryKind::CEntryPoint,
            source_expr: "entry".to_string(),
            line: entry_line,
        },
        fn_name: fn_name.to_string(),
        class_name: class_name.map(str::to_string),
        local_fn: None,
        inputs,
        attack_inputs: None,
        fail_alloc_at: None,
        pp_env: vec![],
        target_line,
        claimed_violation,
    }
}

#[test]
fn forward_goto_skips_or_hits_null_deref_and_missing_label_halts() {
    let src = r#"
#include <stdlib.h>

void safe_skip_null(void) {
    int *p = NULL;
    goto cleanup;
    *p = 1;
cleanup:
    return;
}

void bad_jump_to_null(void) {
    int *p = NULL;
    goto cleanup;
    p = (int *)malloc(sizeof(int));
cleanup:
    *p = 1;
}

void missing_label_goto(void) {
    int *p = NULL;
    goto nonexistent;
    *p = 1;
}
"#;
    let graph = build_from_memory(
        vec![("goto_fwd.c".to_string(), "c", src.to_string())],
        &GraphConfig::default(),
    );

    // 1. Forward goto skips `*p = 1;` at line 7 -> rejected.
    let skip_proof = mk_proof(
        "goto_fwd.c",
        "safe_skip_null",
        None,
        4,
        7,
        ViolationKind::NullDeref,
        vec![],
    );
    assert!(
        verify_proof(&graph, &skip_proof).is_none(),
        "forward goto must skip `*p = 1` at line 7"
    );

    // 2. Forward goto skips `p = malloc(...)` and lands on `cleanup: *p = 1;` at line 17 -> NullDeref!
    let hit_proof = mk_proof(
        "goto_fwd.c",
        "bad_jump_to_null",
        None,
        12,
        17,
        ViolationKind::NullDeref,
        vec![],
    );
    assert!(
        verify_proof(&graph, &hit_proof).is_some(),
        "forward goto to `cleanup: *p = 1;` must trigger NullDeref at line 17"
    );

    // 3. Unresolved `goto nonexistent;` must fail closed and reject `*p = 1;` at line 23.
    let missing_proof = mk_proof(
        "goto_fwd.c",
        "missing_label_goto",
        None,
        20,
        23,
        ViolationKind::NullDeref,
        vec![],
    );
    assert!(
        verify_proof(&graph, &missing_proof).is_none(),
        "unresolved goto label must halt fail-closed"
    );
}

#[test]
fn backward_goto_loop_reaches_oob_and_infinite_goto_terminates_cleanly() {
    let src = r#"
void bad_goto_loop(void) {
    int arr[4];
    int i = 0;
again:
    arr[i] = 1;
    i = i + 1;
    if (i <= 4) {
        goto again;
    }
}

void infinite_goto(void) {
    int x = 0;
spin:
    x = x + 1;
    goto spin;
    int *p = 0;
    *p = 1;
}
"#;
    let graph = build_from_memory(
        vec![("goto_back.c".to_string(), "c", src.to_string())],
        &GraphConfig::default(),
    );

    // Backward goto increments i = 0,1,2,3,4 -> arr[4] = 1 at line 6 triggers BufferOverflow!
    let oob_proof = mk_proof(
        "goto_back.c",
        "bad_goto_loop",
        None,
        2,
        6,
        ViolationKind::BufferOverflow,
        vec![],
    );
    assert!(
        verify_proof(&graph, &oob_proof).is_some(),
        "backward goto loop must reach arr[4] = 1 BufferOverflow at line 6"
    );

    // Infinite backward goto must halt cleanly within MAX_STEPS and never reach `*p = 1`.
    let inf_proof = mk_proof(
        "goto_back.c",
        "infinite_goto",
        None,
        13,
        19,
        ViolationKind::NullDeref,
        vec![],
    );
    assert!(
        verify_proof(&graph, &inf_proof).is_none(),
        "infinite backward goto must terminate via MAX_STEPS with 0 findings"
    );

    let inf_rep = scan_memory(
        vec![(
            "inf_only.c".to_string(),
            "c",
            r#"
void infinite_goto_only(void) {
    int x = 0;
spin:
    x = x + 1;
    goto spin;
}
"#
            .to_string(),
        )],
        &GraphConfig::default(),
    );
    assert!(
        inf_rep.findings.is_empty(),
        "expected 0 findings on infinite backward goto loop, got: {:?}",
        inf_rep
            .findings
            .iter()
            .map(|f| (f.line, f.violation()))
            .collect::<Vec<_>>()
    );
}

#[test]
fn c_switch_falls_through_while_rust_and_python_match_do_not_and_range_matches() {
    // 1. C switch fallthrough: `case 1: case 2: *p = 1; break;` with x = 1, p = NULL -> NullDeref!
    let c_src = r#"
#include <stdlib.h>

void c_fallthrough(int x) {
    int *p = NULL;
    switch (x) {
        case 1:
        case 2:
            *p = 1;
            break;
        default:
            break;
    }
}
"#;
    let c_graph = build_from_memory(
        vec![("sw.c".to_string(), "c", c_src.to_string())],
        &GraphConfig::default(),
    );
    let c_proof = mk_proof(
        "sw.c",
        "c_fallthrough",
        None,
        4,
        9,
        ViolationKind::NullDeref,
        vec![("x".to_string(), ConcreteVal::Int(1))],
    );
    assert!(
        verify_proof(&c_graph, &c_proof).is_some(),
        "C switch case 1 must fall through into case 2 (`*p = 1;` at line 9)"
    );

    // 2. C switch range pattern (`case 10 ... 20:`) matches `x = 15` concretely and does not match `x = 25`.
    let c_range_src = r#"
#include <stdlib.h>

void c_range_switch(int x) {
    int *p = NULL;
    switch (x) {
        case 10 ... 20:
            *p = 1;
            break;
        default:
            break;
    }
}
"#;
    let c_range_graph = build_from_memory(
        vec![("sw_rng.c".to_string(), "c", c_range_src.to_string())],
        &GraphConfig::default(),
    );
    let c_range_hit = mk_proof(
        "sw_rng.c",
        "c_range_switch",
        None,
        4,
        8,
        ViolationKind::NullDeref,
        vec![("x".to_string(), ConcreteVal::Int(15))],
    );
    assert!(
        verify_proof(&c_range_graph, &c_range_hit).is_some(),
        "C switch range `case 10 ... 20:` must match x = 15 and trigger NullDeref at line 8"
    );
    let c_range_miss = mk_proof(
        "sw_rng.c",
        "c_range_switch",
        None,
        4,
        8,
        ViolationKind::NullDeref,
        vec![("x".to_string(), ConcreteVal::Int(25))],
    );
    assert!(
        verify_proof(&c_range_graph, &c_range_miss).is_none(),
        "C switch range `case 10 ... 20:` must NOT match x = 25"
    );

    // 3. Rust `match` MUST NOT fall through from arm 1 into arm 2!
    let rs_src = r#"
pub fn rs_match(x: i32) -> i32 {
    match x {
        1 => {
            let ok = 10 / 2;
            ok
        }
        2 => {
            let boom = 10 / 0;
            boom
        }
        _ => 0,
    }
}
"#;
    let rs_graph = build_from_memory(
        vec![("sw.rs".to_string(), "rust", rs_src.to_string())],
        &GraphConfig::default(),
    );
    // x = 1 must NOT fall through into arm 2 (`10 / 0` at line 9)!
    let rs_no_ft = mk_proof(
        "sw.rs",
        "rs_match",
        None,
        2,
        9,
        ViolationKind::DivisionByZero,
        vec![("x".to_string(), ConcreteVal::Int(1))],
    );
    assert!(
        verify_proof(&rs_graph, &rs_no_ft).is_none(),
        "Rust match arm 1 must NOT fall through into arm 2"
    );
    // x = 2 MUST hit arm 2 (`10 / 0` at line 9)!
    let rs_hit = mk_proof(
        "sw.rs",
        "rs_match",
        None,
        2,
        9,
        ViolationKind::DivisionByZero,
        vec![("x".to_string(), ConcreteVal::Int(2))],
    );
    assert!(
        verify_proof(&rs_graph, &rs_hit).is_some(),
        "Rust match arm 2 must execute `10 / 0` at line 9"
    );

    // 3. Python `match` MUST NOT fall through from case 1 into case 2.
    let py_src = r#"
def py_match(x):
    match x:
        case 1:
            y = 10 / 2
        case 2:
            y = 10 / 0
    return y
"#;
    let py_graph = build_from_memory(
        vec![("sw.py".to_string(), "python", py_src.to_string())],
        &GraphConfig::default(),
    );
    let py_no_ft = mk_proof(
        "sw.py",
        "py_match",
        None,
        2,
        7,
        ViolationKind::DivisionByZero,
        vec![("x".to_string(), ConcreteVal::Int(1))],
    );
    assert!(
        verify_proof(&py_graph, &py_no_ft).is_none(),
        "Python match case 1 must NOT fall through into case 2"
    );
    let py_hit = mk_proof(
        "sw.py",
        "py_match",
        None,
        2,
        7,
        ViolationKind::DivisionByZero,
        vec![("x".to_string(), ConcreteVal::Int(2))],
    );
    assert!(
        verify_proof(&py_graph, &py_hit).is_some(),
        "Python match case 2 must execute `10 / 0` at line 7"
    );
}

#[test]
fn go_defer_executes_lifo_on_return_and_spawn_fails_closed() {
    let go_src = r#"
package main

func bad_defer_lifo() int {
    d := 1
    defer func() {
        r := 10 / d
        _ = r
    }()
    defer func() {
        d = 0
    }()
    return 0
}

func safe_defer_lifo() int {
    d := 1
    defer func() {
        d = 0
    }()
    defer func() {
        r := 10 / d
        _ = r
    }()
    return 0
}

func spawn_halts() int {
    go func() {
        _ = 1
    }()
    return 10 / 0
}
"#;
    let graph = build_from_memory(
        vec![("defer.go".to_string(), "go", go_src.to_string())],
        &GraphConfig::default(),
    );

    // In `bad_defer_lifo`: 2nd defer sets `d = 0`, then 1st defer executes `10 / d` (line 7) -> DivisionByZero!
    let bad_proof = mk_proof(
        "defer.go",
        "bad_defer_lifo",
        None,
        4,
        7,
        ViolationKind::DivisionByZero,
        vec![],
    );
    assert!(
        verify_proof(&graph, &bad_proof).is_some(),
        "LIFO defer order must execute `d = 0` before `10 / d` at line 7"
    );

    // In `safe_defer_lifo`: 2nd defer runs `10 / d` while `d == 1` (line 22), then 1st defer sets `d = 0` -> 0 findings!
    let safe_proof = mk_proof(
        "defer.go",
        "safe_defer_lifo",
        None,
        16,
        22,
        ViolationKind::DivisionByZero,
        vec![],
    );
    assert!(
        verify_proof(&graph, &safe_proof).is_none(),
        "reversed LIFO defer order must run `10 / d` while `d == 1` (no DivisionByZero)"
    );

    // `go ...` (`HirStmt::Spawn`) must remain strictly fail-closed and reject `10 / 0` at line 32.
    let spawn_proof = mk_proof(
        "defer.go",
        "spawn_halts",
        None,
        28,
        32,
        ViolationKind::DivisionByZero,
        vec![],
    );
    assert!(
        verify_proof(&graph, &spawn_proof).is_none(),
        "HirStmt::Spawn must remain fail-closed"
    );
}

#[test]
fn python_with_scoped_resource_and_java_try_resources_execute_cleanly() {
    // 1. Python `with` (`HirStmt::ScopedResource`) reaches both DivisionByZero and P1 SQLi.
    let py_src = r#"
def with_div_zero(d):
    with open_ctx() as ctx:
        res = 100 / d
    return res

def with_sql(req):
    with open_db() as db:
        q = req.params["q"]
        db.run(f"SELECT id FROM users WHERE name = '{q}'")
"#;
    let py_graph = build_from_memory(
        vec![("res.py".to_string(), "python", py_src.to_string())],
        &GraphConfig::default(),
    );
    let py_div = mk_proof(
        "res.py",
        "with_div_zero",
        None,
        2,
        4,
        ViolationKind::DivisionByZero,
        vec![("d".to_string(), ConcreteVal::Int(0))],
    );
    assert!(
        verify_proof(&py_graph, &py_div).is_some(),
        "Python `with` block must execute cleanly and trigger DivisionByZero at line 4"
    );

    let mut py_sqli = mk_proof(
        "res.py",
        "with_sql",
        None,
        7,
        10,
        ViolationKind::SqlInjection,
        vec![(
            "req".to_string(),
            ConcreteVal::Record(Box::new(ConcreteVal::Str("alice".to_string()))),
        )],
    );
    py_sqli.attack_inputs = Some(vec![(
        "req".to_string(),
        ConcreteVal::Record(Box::new(ConcreteVal::Str("' OR 1=1 --".to_string()))),
    )]);
    assert!(
        verify_proof(&py_graph, &py_sqli).is_some(),
        "Python `with` block must execute cleanly and verify P1 SQLi at line 10"
    );

    // 2. Java `try (AutoCloseable r = open()) { ... }` (`HirStmt::Try.resources`).
    let java_src = r#"
class Demo {
    static int tryWithRes(int d) {
        try (AutoCloseable r = open()) {
            return 100 / d;
        }
    }
}
"#;
    let java_graph = build_from_memory(
        vec![("Demo.java".to_string(), "java", java_src.to_string())],
        &GraphConfig::default(),
    );
    let java_div = mk_proof(
        "Demo.java",
        "tryWithRes",
        Some("Demo"),
        3,
        5,
        ViolationKind::DivisionByZero,
        vec![("d".to_string(), ConcreteVal::Int(0))],
    );
    assert!(
        verify_proof(&java_graph, &java_div).is_some(),
        "Java try-with-resources must execute resources and body to trigger DivisionByZero at line 5"
    );
}

#[test]
fn range_slice_and_await_execute_concretely() {
    // 1. Rust `HirExpr::Range` (`for i in 0..5` and inclusive `0..=4`) accumulating concrete ints.
    let rs_src = r#"
pub fn range_loop(sum: i32) -> i32 {
    for i in 0..5 {
        sum = sum + i;
    }
    let denom = sum - 10;
    100 / denom
}

pub fn range_inclusive(sum: i32) -> i32 {
    for i in 1..=4 {
        sum = sum + i;
    }
    let denom = sum - 10;
    100 / denom
}
"#;
    let rs_graph = build_from_memory(
        vec![("rng.rs".to_string(), "rust", rs_src.to_string())],
        &GraphConfig::default(),
    );
    // 0 + 1 + 2 + 3 + 4 = 10 -> denom = 0 -> `100 / denom` at line 7!
    let rs_proof = mk_proof(
        "rng.rs",
        "range_loop",
        None,
        2,
        7,
        ViolationKind::DivisionByZero,
        vec![("sum".to_string(), ConcreteVal::Int(0))],
    );
    assert!(
        verify_proof(&rs_graph, &rs_proof).is_some(),
        "Rust `for i in 0..5` must concretely iterate 0..5 (sum=10) and trigger DivisionByZero at line 7"
    );

    // 1 + 2 + 3 + 4 = 10 -> denom = 0 -> `100 / denom` at line 15!
    let rs_inc_proof = mk_proof(
        "rng.rs",
        "range_inclusive",
        None,
        10,
        15,
        ViolationKind::DivisionByZero,
        vec![("sum".to_string(), ConcreteVal::Int(0))],
    );
    assert!(
        verify_proof(&rs_graph, &rs_inc_proof).is_some(),
        "Rust `for i in 1..=4` must concretely iterate 1..=4 (sum=10) and trigger DivisionByZero at line 15"
    );

    // 2. Python `HirExpr::Slice` (`s[0:4]`, `s[-2:]`, `nums[1:4:2]`) + `HirExpr::Await`.
    let py_src = r#"
async def helper(x):
    return x

async def slice_and_await():
    s = "abcdef"
    prefix = s[0:4]
    suffix = s[-2:]
    if prefix == "abcd" and suffix == "ef":
        nums = [10, 0, 20, 30]
        sub = nums[1:4:2]
        denom = await helper(sub[0])
        return 100 / denom
    return 1
"#;
    let py_graph = build_from_memory(
        vec![("sl.py".to_string(), "python", py_src.to_string())],
        &GraphConfig::default(),
    );
    let py_proof = mk_proof(
        "sl.py",
        "slice_and_await",
        None,
        5,
        13,
        ViolationKind::DivisionByZero,
        vec![],
    );
    assert!(
        verify_proof(&py_graph, &py_proof).is_some(),
        "Python string slice `s[0:4]`/`s[-2:]`, list slice `nums[1:4:2]`, and `await helper(...)` must reach `100 / 0` at line 13"
    );
}

#[test]
fn goto_unwinds_nested_loops_and_try_finally_cleanly() {
    let c_src = r#"
#include <stdlib.h>

void goto_out_of_loop(void) {
    int *p = NULL;
    int i = 0;
    while (i < 5) {
        if (i == 2) {
            goto out;
        }
        i = i + 1;
    }
    p = (int *)malloc(sizeof(int));
out:
    *p = 1;
}
"#;
    let c_graph = build_from_memory(
        vec![("unwind.c".to_string(), "c", c_src.to_string())],
        &GraphConfig::default(),
    );
    let c_proof = mk_proof(
        "unwind.c",
        "goto_out_of_loop",
        None,
        4,
        15,
        ViolationKind::NullDeref,
        vec![],
    );
    assert!(
        verify_proof(&c_graph, &c_proof).is_some(),
        "goto jumping out of a while loop must unwind loop frame and reach `*p = 1` at line 15"
    );

    // Python `try ... finally` runs `finally` even on `return` / `break`!
    let py_src = r#"
def finally_on_break():
    d = 1
    for i in [0, 1, 2]:
        try:
            if i == 1:
                break
        finally:
            d = d - 1
    return 10 / d
"#;
    let py_graph = build_from_memory(
        vec![("fin.py".to_string(), "python", py_src.to_string())],
        &GraphConfig::default(),
    );
    // Iter 0: finally sets d = 0. Iter 1: break unwinds through finally setting d = -1 (NOT 0).
    let no_div_zero = mk_proof(
        "fin.py",
        "finally_on_break",
        None,
        2,
        10,
        ViolationKind::DivisionByZero,
        vec![],
    );
    assert!(
        verify_proof(&py_graph, &no_div_zero).is_none(),
        "finally must execute on break (d becomes -1, not 0)"
    );

    let py_div_src = r#"
def finally_triggers_zero():
    d = 2
    for i in [0, 1, 2]:
        try:
            if i == 1:
                break
        finally:
            d = d - 1
    return 10 / d
"#;
    let py_div_graph = build_from_memory(
        vec![("fin_zero.py".to_string(), "python", py_div_src.to_string())],
        &GraphConfig::default(),
    );
    // Iter 0: finally sets d = 1. Iter 1: break unwinds through finally setting d = 0 -> 10 / 0 at line 10!
    let hit_div_zero = mk_proof(
        "fin_zero.py",
        "finally_triggers_zero",
        None,
        2,
        10,
        ViolationKind::DivisionByZero,
        vec![],
    );
    assert!(
        verify_proof(&py_div_graph, &hit_div_zero).is_some(),
        "finally must execute on break (d becomes 0 -> DivisionByZero at line 10)"
    );
}
