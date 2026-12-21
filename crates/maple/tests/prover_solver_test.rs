//! Integration tests for Step 3: Zero-Dependency Interval + Affine + DBM
//! Constraint Solver, Target-Goal Witness Synthesis, Relational UNSAT Pruning,
//! Inter-Procedural `has_null_def`, and External-Global Probing.

use maple::{GraphConfig, ViolationKind, build_from_memory, scan_memory};
use maple_prover::cfg::ProverCfg;

#[test]
fn interval_intersection_proves_buffer_overflow() {
    let src = r#"
void f(int x) {
    int a[8];
    if (x > 7 && x < 10) {
        a[x] = 1;
    }
}
"#;
    let rep = scan_memory(
        vec![("interval_oob.c".to_string(), "c", src.to_string())],
        &GraphConfig::default(),
    );
    assert!(
        rep.findings
            .iter()
            .any(|f| f.violation() == ViolationKind::BufferOverflow),
        "expected BufferOverflow for x > 7 && x < 10 interval narrowing, got: {:?}",
        rep.findings
            .iter()
            .map(|f| (f.line, f.violation()))
            .collect::<Vec<_>>()
    );
}

#[test]
fn affine_linear_equation_substitution_proves_buffer_overflow() {
    let src = r#"
void f(int x) {
    int y = 2 * x + 1;
    if (y == 11) {
        int a[5];
        a[x] = 1;
    }
}
"#;
    let rep = scan_memory(
        vec![("affine_eq.c".to_string(), "c", src.to_string())],
        &GraphConfig::default(),
    );
    assert!(
        rep.findings
            .iter()
            .any(|f| f.violation() == ViolationKind::BufferOverflow),
        "expected BufferOverflow via affine substitution 2*x + 1 == 11 -> x = 5, got: {:?}",
        rep.findings
            .iter()
            .map(|f| (f.line, f.violation()))
            .collect::<Vec<_>>()
    );
}

#[test]
fn dbm_multi_variable_relational_constraints_prove_buffer_overflow() {
    let src = r#"
void f(int x, int y) {
    if (x > y && y > 6 && x < 10) {
        int a[8];
        a[x] = 1;
    }
}
"#;
    let rep = scan_memory(
        vec![("dbm_rel.c".to_string(), "c", src.to_string())],
        &GraphConfig::default(),
    );
    assert!(
        rep.findings
            .iter()
            .any(|f| f.violation() == ViolationKind::BufferOverflow),
        "expected BufferOverflow via DBM solving x > y && y > 6 && x < 10, got: {:?}",
        rep.findings
            .iter()
            .map(|f| (f.line, f.violation()))
            .collect::<Vec<_>>()
    );
}

#[test]
fn target_goal_combined_with_path_guard_proves_division_by_zero() {
    let src = r#"
void f(int x) {
    if (x > 2 && x < 6) {
        int r = 100 / (x - 4);
    }
}
"#;
    let rep = scan_memory(
        vec![("goal_div0.c".to_string(), "c", src.to_string())],
        &GraphConfig::default(),
    );
    assert!(
        rep.findings
            .iter()
            .any(|f| f.violation() == ViolationKind::DivisionByZero),
        "expected DivisionByZero via (x in [3, 5]) && (x - 4 == 0) -> x = 4, got: {:?}",
        rep.findings
            .iter()
            .map(|f| (f.line, f.violation()))
            .collect::<Vec<_>>()
    );
}

#[test]
fn relational_unsat_negative_cycle_prunes_infeasible_path() {
    let src = r#"
void f(int x, int y) {
    if (x > y && y > x) {
        int a[4];
        a[x] = 1;
    }
}
"#;
    let rep = scan_memory(
        vec![("unsat_cycle.c".to_string(), "c", src.to_string())],
        &GraphConfig::default(),
    );
    assert!(
        rep.findings.is_empty(),
        "expected 0 findings on relational UNSAT path x > y && y > x, got: {:?}",
        rep.findings
            .iter()
            .map(|f| (f.line, f.violation()))
            .collect::<Vec<_>>()
    );
    assert_eq!(
        rep.candidates_checked, 0,
        "expected DBM UNSAT pruning to submit 0 candidates, got {}",
        rep.candidates_checked
    );
}

#[test]
fn interprocedural_has_null_def_proves_null_deref() {
    let src = r#"
#include <stddef.h>
void inner(void) {
    int *p = NULL;
    *p = 1;
}
int main(void) {
    inner();
    return 0;
}
"#;
    let rep = scan_memory(
        vec![("interproc_null.c".to_string(), "c", src.to_string())],
        &GraphConfig::default(),
    );
    assert!(
        rep.findings
            .iter()
            .any(|f| f.violation() == ViolationKind::NullDeref),
        "expected NullDeref via inter-procedural has_null_def from inner(), got: {:?}",
        rep.findings
            .iter()
            .map(|f| (f.line, f.violation()))
            .collect::<Vec<_>>()
    );
}

#[test]
fn two_variable_affine_sum_proves_buffer_overflow() {
    let src = r#"
void f(int x, int y) {
    if (x + y == 10 && x > 3) {
        int a[10];
        a[x + y] = 1;
    }
}
"#;
    let rep = scan_memory(
        vec![("affine_sum.c".to_string(), "c", src.to_string())],
        &GraphConfig::default(),
    );
    assert!(
        rep.findings
            .iter()
            .any(|f| f.violation() == ViolationKind::BufferOverflow),
        "expected BufferOverflow via x + y == 10 && x > 3, got: {:?}",
        rep.findings
            .iter()
            .map(|f| (f.line, f.violation()))
            .collect::<Vec<_>>()
    );
}

#[test]
fn external_globals_collected_for_flask_and_php_without_polluting_module_calls() {
    let py_src = r#"
from flask import request
import html

@app.route("/test")
def post():
    raw = request.cookies.get("session")
    safe = html.escape(raw)
    db.execute("SELECT * FROM t WHERE x = '" + raw + "'")
"#;
    let py_graph = build_from_memory(
        vec![("app.py".to_string(), "python", py_src.to_string())],
        &GraphConfig::default(),
    );
    let post_fn = &py_graph.files[0].hir.functions[0];
    let py_cfg = ProverCfg::build_with_params(&py_graph, 0, &[], &post_fn.body);
    assert!(
        py_cfg.external_globals.contains(&"request".to_string()),
        "expected imported Flask `request` in external_globals, got: {:?}",
        py_cfg.external_globals
    );
    assert!(
        !py_cfg.external_globals.contains(&"html".to_string()),
        "utility module `html` called with non-literal arg must not be probed as external global: {:?}",
        py_cfg.external_globals
    );

    let php_src = r#"<?php
$id = $_GET['id'];
$sql = "SELECT * FROM users WHERE id = '" . $id . "'";
mysqli_query($conn, $sql);
?>"#;
    let php_graph = build_from_memory(
        vec![("index.php".to_string(), "php", php_src.to_string())],
        &GraphConfig::default(),
    );
    let php_cfg =
        ProverCfg::build_with_params(&php_graph, 0, &[], &php_graph.files[0].hir.top_stmts);
    assert!(
        !php_cfg.external_globals.is_empty(),
        "expected PHP superglobal in external_globals, got empty"
    );
}

#[test]
fn python_solver_guided_division_by_zero_proves_div_zero() {
    let py_src = r#"
def compute(x):
    if x > 2 and x < 6:
        return 100 / (x - 4)
    return 1
"#;
    let rep = scan_memory(
        vec![("py_div.py".to_string(), "python", py_src.to_string())],
        &GraphConfig::default(),
    );
    assert!(
        rep.findings
            .iter()
            .any(|f| f.violation() == ViolationKind::DivisionByZero),
        "expected solver-guided Python DivisionByZero for x in (2, 6) and 100 / (x - 4), got: {:?}",
        rep.findings
            .iter()
            .map(|f| (f.line, f.violation()))
            .collect::<Vec<_>>()
    );
}
