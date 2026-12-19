//! Integration tests for Step 2B: Prover-Side Normalized Post-HIR CFG,
//! Dead-Code Pruning, Bounded Backward Slicing, Preprocessor `pp_env`, and
//! Path-Condition Witness Synthesis.

use maple::{GraphConfig, ViolationKind, scan_memory};

#[test]
fn branch_guarded_c_oob_proves_buffer_overflow() {
    let src = r#"
void f(int x) {
    int a[8];
    if (x == 9) {
        a[x] = 1;
    }
}
"#;
    let rep = scan_memory(
        vec![("branch_oob.c".to_string(), "c", src.to_string())],
        &GraphConfig::default(),
    );
    assert!(
        rep.findings
            .iter()
            .any(|f| f.violation() == ViolationKind::BufferOverflow),
        "expected BufferOverflow for x == 9 branch-guarded OOB, got: {:?}",
        rep.findings
            .iter()
            .map(|f| (f.line, f.violation()))
            .collect::<Vec<_>>()
    );
}

#[test]
fn switch_guarded_c_div_by_zero_proves_division_by_zero() {
    let src = r#"
void f(int mode, int d) {
    switch (mode) {
    case 7: {
        int r = 10 / d;
    } break;
    }
}
"#;
    let rep = scan_memory(
        vec![("switch_div.c".to_string(), "c", src.to_string())],
        &GraphConfig::default(),
    );
    assert!(
        rep.findings
            .iter()
            .any(|f| f.violation() == ViolationKind::DivisionByZero),
        "expected DivisionByZero for switch case 7 guarded div, got: {:?}",
        rep.findings
            .iter()
            .map(|f| (f.line, f.violation()))
            .collect::<Vec<_>>()
    );
}

#[test]
fn range_guarded_c_oob_proves_buffer_overflow() {
    let src = r#"
void f(int n) {
    int a[10];
    if (n > 9 && n < 15) {
        a[n] = 1;
    }
}
"#;
    let rep = scan_memory(
        vec![("range_oob.c".to_string(), "c", src.to_string())],
        &GraphConfig::default(),
    );
    assert!(
        rep.findings
            .iter()
            .any(|f| f.violation() == ViolationKind::BufferOverflow),
        "expected BufferOverflow for n > 9 && n < 15 range-guarded OOB, got: {:?}",
        rep.findings
            .iter()
            .map(|f| (f.line, f.violation()))
            .collect::<Vec<_>>()
    );
}

#[test]
fn pointer_param_null_deref_proven_and_guarded_safe_has_zero_findings() {
    // 1. Inverted NULL check (`if (p == NULL) { *p = 1; }`): program explicitly admits NULL -> proven NullDeref.
    let vuln_src = r#"
#include <stddef.h>
void f(int *p) {
    if (p == NULL) {
        *p = 1;
    }
}
"#;
    let vuln_rep = scan_memory(
        vec![("null_param.c".to_string(), "c", vuln_src.to_string())],
        &GraphConfig::default(),
    );
    assert!(
        vuln_rep
            .findings
            .iter()
            .any(|f| f.violation() == ViolationKind::NullDeref),
        "expected NullDeref for inverted NULL-check pointer param, got: {:?}",
        vuln_rep
            .findings
            .iter()
            .map(|f| (f.line, f.violation()))
            .collect::<Vec<_>>()
    );

    // 2. Explicit local NULL assignment (`int *p = NULL; *p = 1;`) -> proven NullDeref.
    let local_null_src = r#"
#include <stddef.h>
void local_null(void) {
    int *p = NULL;
    *p = 1;
}
"#;
    let local_null_rep = scan_memory(
        vec![("local_null.c".to_string(), "c", local_null_src.to_string())],
        &GraphConfig::default(),
    );
    assert!(
        local_null_rep
            .findings
            .iter()
            .any(|f| f.violation() == ViolationKind::NullDeref),
        "expected NullDeref for explicit local NULL assignment, got: {:?}",
        local_null_rep
            .findings
            .iter()
            .map(|f| (f.line, f.violation()))
            .collect::<Vec<_>>()
    );

    // 3. Safe `main(argc, argv)` and non-null C API pointer params must NOT fabricate NULL preconditions!
    let safe_src = r#"
#include <stddef.h>
void safe(int *p) {
    if (p != NULL) {
        *p = 1;
    }
}
void api_nonnull(int *ctx) {
    *ctx = 42;
}
int main(int argc, char **argv) {
    if (argc > 1) {
        return argv[1][0];
    }
    return 0;
}
"#;
    let safe_rep = scan_memory(
        vec![("safe_null_param.c".to_string(), "c", safe_src.to_string())],
        &GraphConfig::default(),
    );
    assert!(
        safe_rep.findings.is_empty(),
        "expected 0 findings on safe C API pointer param & main(argc, argv), got: {:?}",
        safe_rep
            .findings
            .iter()
            .map(|f| (f.line, f.violation()))
            .collect::<Vec<_>>()
    );
}

#[test]
fn dead_code_after_return_and_exit_is_pruned() {
    let src = r#"
void dead(void) {
    return;
    int a[4];
    a[10] = 1;
}
"#;
    let rep = scan_memory(
        vec![("dead.c".to_string(), "c", src.to_string())],
        &GraphConfig::default(),
    );
    assert_eq!(
        rep.candidates_checked, 0,
        "expected dead code after return to be pruned (0 candidates checked), got {}",
        rep.candidates_checked
    );
    assert!(rep.findings.is_empty());

    let exit_src = r#"
#include <stdlib.h>
void dead_exit(void) {
    exit(-1);
    int a[4];
    a[10] = 1;
}
"#;
    let exit_rep = scan_memory(
        vec![("dead_exit.c".to_string(), "c", exit_src.to_string())],
        &GraphConfig::default(),
    );
    assert_eq!(
        exit_rep.candidates_checked, 0,
        "expected dead code after exit(-1) to be pruned (0 candidates checked), got {}",
        exit_rep.candidates_checked
    );
    assert!(exit_rep.findings.is_empty());
}

#[test]
fn ifdef_preprocessor_branch_synthesis_proves_buffer_overflow() {
    let top_ifdef_src = r#"
#ifdef FEATURE_X
void f(void) {
    int a[4];
    a[4] = 1;
}
#endif
"#;
    let top_rep = scan_memory(
        vec![("top_ifdef.c".to_string(), "c", top_ifdef_src.to_string())],
        &GraphConfig::default(),
    );
    assert!(
        top_rep
            .findings
            .iter()
            .any(|f| f.violation() == ViolationKind::BufferOverflow),
        "expected BufferOverflow inside top-level #ifdef FEATURE_X, got: {:?}",
        top_rep
            .findings
            .iter()
            .map(|f| (f.line, f.violation()))
            .collect::<Vec<_>>()
    );

    let body_ifdef_src = r#"
void g(void) {
    int a[4];
#ifdef OTHER_MODE
    return;
#else
    a[4] = 1;
#endif
}
"#;
    let body_rep = scan_memory(
        vec![("body_ifdef.c".to_string(), "c", body_ifdef_src.to_string())],
        &GraphConfig::default(),
    );
    assert!(
        body_rep
            .findings
            .iter()
            .any(|f| f.violation() == ViolationKind::BufferOverflow),
        "expected BufferOverflow inside #else arm of body #ifdef, got: {:?}",
        body_rep
            .findings
            .iter()
            .map(|f| (f.line, f.violation()))
            .collect::<Vec<_>>()
    );
}

#[test]
fn string_guarded_python_sqli_proves_sql_injection() {
    let src = r#"
def handle(action, name):
    if action == "lookup":
        db.exec("SELECT * FROM users WHERE name = '" + name + "'")
"#;
    let rep = scan_memory(
        vec![("handler.py".to_string(), "python", src.to_string())],
        &GraphConfig::default(),
    );
    assert!(
        rep.findings
            .iter()
            .any(|f| f.violation() == ViolationKind::SqlInjection),
        "expected SqlInjection for string-guarded Python handler, got: {:?}",
        rep.findings
            .iter()
            .map(|f| (f.line, f.violation()))
            .collect::<Vec<_>>()
    );
}

#[test]
fn backward_slice_copy_alias_proves_buffer_overflow() {
    let src = r#"
void f(int x) {
    int k = x;
    if (k == 42) {
        int a[4];
        a[k] = 1;
    }
}
"#;
    let rep = scan_memory(
        vec![("copy_alias.c".to_string(), "c", src.to_string())],
        &GraphConfig::default(),
    );
    assert!(
        rep.findings
            .iter()
            .any(|f| f.violation() == ViolationKind::BufferOverflow),
        "expected BufferOverflow via copy-alias k = x, got: {:?}",
        rep.findings
            .iter()
            .map(|f| (f.line, f.violation()))
            .collect::<Vec<_>>()
    );
}

#[test]
fn bool_and_size_t_params_and_negated_reversed_guard_prove_buffer_overflow() {
    let bool_size_src = r#"
#include <stdbool.h>
#include <stddef.h>
void f(bool enable, size_t idx) {
    int a[8];
    if (enable && idx == 12) {
        a[idx] = 1;
    }
}
"#;
    let rep = scan_memory(
        vec![("bool_size.c".to_string(), "c", bool_size_src.to_string())],
        &GraphConfig::default(),
    );
    assert!(
        rep.findings
            .iter()
            .any(|f| f.violation() == ViolationKind::BufferOverflow),
        "expected BufferOverflow for bool + size_t guarded OOB, got: {:?}",
        rep.findings
            .iter()
            .map(|f| (f.line, f.violation()))
            .collect::<Vec<_>>()
    );

    let rev_guard_src = r#"
void g(int x) {
    int a[8];
    if (9 != x) return;
    a[x] = 1;
}
"#;
    let rep2 = scan_memory(
        vec![("rev_guard.c".to_string(), "c", rev_guard_src.to_string())],
        &GraphConfig::default(),
    );
    assert!(
        rep2.findings
            .iter()
            .any(|f| f.violation() == ViolationKind::BufferOverflow),
        "expected BufferOverflow after reversed guard `if (9 != x) return;`, got: {:?}",
        rep2.findings
            .iter()
            .map(|f| (f.line, f.violation()))
            .collect::<Vec<_>>()
    );
}

#[test]
fn interprocedural_guarded_callee_and_cfg_goto_and_diamond_bounds() {
    let interproc_src = r#"
static void write_at(int idx) {
    int a[8];
    a[idx] = 1;
}

void dispatch(int mode, int idx) {
    if (mode == 5) {
        write_at(idx);
    }
}
"#;
    let rep = scan_memory(
        vec![("interproc.c".to_string(), "c", interproc_src.to_string())],
        &GraphConfig::default(),
    );
    assert!(
        rep.findings
            .iter()
            .any(|f| f.violation() == ViolationKind::BufferOverflow),
        "expected BufferOverflow through guarded inter-procedural callee, got: {:?}",
        rep.findings
            .iter()
            .map(|f| (f.line, f.violation()))
            .collect::<Vec<_>>()
    );

    // Direct ProverCfg unit check: forward goto to label after return + diamond slice bound.
    let goto_src = r#"
void f(int x) {
    int k = x;
    if (k == 11) goto sink;
    return;
sink:
    {
        int a[4];
        a[k] = 1;
    }
}
"#;
    let graph = maple::build_from_memory(
        vec![("goto_cfg.c".to_string(), "c", goto_src.to_string())],
        &GraphConfig::default(),
    );
    let hir_fn = &graph.files[0].hir.functions[0];
    let cfg = maple_prover::cfg::ProverCfg::build(&graph, 0, &hir_fn.body);
    let writes = cfg.reachable_sites(maple_prover::cfg::HazardKind::IndexWrite);
    assert_eq!(
        writes.len(),
        1,
        "goto label after return must stay reachable"
    );
    let hints = cfg.extract_path_hints(writes[0].bb);
    assert!(
        hints.int_hints.get("x").is_some_and(|v| v.contains(&11)),
        "expected copy-aliased goto hint x=11, got: {hints:?}"
    );

    // Deep diamond chain must stay strictly bounded without exponential blowup.
    let mut diamond_src = String::from("void deep(int a, int b) {\n    int buf[4];\n");
    for i in 0..20 {
        diamond_src.push_str(&format!(
            "    if (a == {i}) {{ b = b + 1; }} else {{ b = b + 2; }}\n"
        ));
    }
    diamond_src.push_str("    if (a == 99) { buf[a] = 1; }\n}\n");
    let dgraph = maple::build_from_memory(
        vec![("diamond.c".to_string(), "c", diamond_src)],
        &GraphConfig::default(),
    );
    let dfn = &dgraph.files[0].hir.functions[0];
    let dcfg = maple_prover::cfg::ProverCfg::build(&dgraph, 0, &dfn.body);
    let dwrites = dcfg.reachable_sites(maple_prover::cfg::HazardKind::IndexWrite);
    assert_eq!(dwrites.len(), 1);
    let dhints = dcfg.extract_path_hints(dwrites[0].bb);
    assert!(
        dhints.int_hints.get("a").is_some_and(|v| v.contains(&99)),
        "expected bounded backward slice to recover a=99 through 20 diamonds, got: {dhints:?}"
    );
}
