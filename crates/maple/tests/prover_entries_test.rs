//! Integration tests for Step 1 Entries & Prover fixes:
//! - Filtering internally-called non-`static` C/C++ helpers via `WorkspaceIr::resolved_callers`
//! - Preserving uncalled recursive C/C++ functions as `EntryKind::CEntryPoint`
//! - Tagging C++ class methods as `EntryKind::CEntryPoint` (never `HttpHandler`)
//! - 0-arg C/C++ P2/P3 proofs (`BufferOverflow`, `DivisionByZero`, `UninitRead`, `SignedIntOverflow`)

use maple::{EntryKind, GraphConfig, ViolationKind, build_from_memory, scan_memory};

#[test]
fn c_internally_called_non_static_helper_is_not_standalone_entry() {
    let src = r#"
void helper(int *p) {
    *p = 1;
}

void caller(void) {
    int x = 0;
    helper(&x);
}
"#;
    let graph = build_from_memory(
        vec![("helper.c".to_string(), "c", src.to_string())],
        &GraphConfig::default(),
    );
    let entry_names: Vec<(&str, EntryKind)> = graph
        .entries
        .iter()
        .map(|e| (e.entry.function.as_str(), e.entry.kind))
        .collect();
    assert_eq!(
        entry_names,
        vec![("caller", EntryKind::CEntryPoint)],
        "expected only `caller` as CEntryPoint (not internally-called `helper`), got: {entry_names:?}"
    );

    let rep = scan_memory(
        vec![("helper.c".to_string(), "c", src.to_string())],
        &GraphConfig::default(),
    );
    assert!(
        rep.findings.is_empty(),
        "expected 0 findings on safe caller->helper, got: {:?}",
        rep.findings
            .iter()
            .map(|f| (f.line, f.violation()))
            .collect::<Vec<_>>()
    );
}

#[test]
fn c_recursive_uncalled_function_remains_c_entry_point() {
    let src = r#"
int rec(int n) {
    return n > 0 ? rec(n - 1) : 0;
}
"#;
    let graph = build_from_memory(
        vec![("rec.c".to_string(), "c", src.to_string())],
        &GraphConfig::default(),
    );
    assert!(
        graph
            .entries
            .iter()
            .any(|e| e.entry.function == "rec" && e.entry.kind == EntryKind::CEntryPoint),
        "expected recursive `rec` to remain a CEntryPoint, got: {:?}",
        graph
            .entries
            .iter()
            .map(|e| (&e.entry.function, e.entry.kind))
            .collect::<Vec<_>>()
    );
}

#[test]
fn cpp_class_method_is_c_entry_point_not_http_handler() {
    let src = r#"
class Worker {
public:
    void bad() {
        int a[4];
        a[4] = 1;
    }
};
"#;
    let graph = build_from_memory(
        vec![("worker.cpp".to_string(), "cpp", src.to_string())],
        &GraphConfig::default(),
    );
    assert!(
        graph
            .entries
            .iter()
            .any(|e| e.entry.function == "Worker.bad" && e.entry.kind == EntryKind::CEntryPoint),
        "expected `Worker.bad` as CEntryPoint, got: {:?}",
        graph
            .entries
            .iter()
            .map(|e| (&e.entry.function, e.entry.kind))
            .collect::<Vec<_>>()
    );
    assert!(
        graph
            .entries
            .iter()
            .all(|e| e.entry.kind != EntryKind::HttpHandler),
        "C++ class methods must NEVER be tagged as HttpHandler"
    );

    let rep = scan_memory(
        vec![("worker.cpp".to_string(), "cpp", src.to_string())],
        &GraphConfig::default(),
    );
    assert!(
        rep.findings
            .iter()
            .any(|f| f.violation() == ViolationKind::BufferOverflow),
        "expected verified BufferOverflow on 0-arg C++ class method, got: {:?}",
        rep.findings
            .iter()
            .map(|f| (f.line, f.violation()))
            .collect::<Vec<_>>()
    );
}

#[test]
fn zero_arg_c_local_stack_oob_produces_buffer_overflow() {
    let src = r#"
void bad(void) {
    int a[4];
    a[4] = 1;
}
"#;
    let rep = scan_memory(
        vec![("oob.c".to_string(), "c", src.to_string())],
        &GraphConfig::default(),
    );
    assert!(
        rep.findings
            .iter()
            .any(|f| f.violation() == ViolationKind::BufferOverflow),
        "expected BufferOverflow on 0-arg local stack OOB, got: {:?}",
        rep.findings
            .iter()
            .map(|f| (f.line, f.violation()))
            .collect::<Vec<_>>()
    );
}

#[test]
fn zero_arg_c_local_div_by_zero_produces_division_by_zero() {
    let src = r#"
void bad(void) {
    int x = 0;
    int y = 10 / x;
}
"#;
    let rep = scan_memory(
        vec![("div0.c".to_string(), "c", src.to_string())],
        &GraphConfig::default(),
    );
    assert!(
        rep.findings
            .iter()
            .any(|f| f.violation() == ViolationKind::DivisionByZero),
        "expected DivisionByZero on 0-arg local div-by-zero, got: {:?}",
        rep.findings
            .iter()
            .map(|f| (f.line, f.violation()))
            .collect::<Vec<_>>()
    );
}

#[test]
fn zero_arg_c_local_uninit_scalar_read_produces_uninit_read() {
    let src = r#"
void bad(void) {
    int x;
    int y = x + 1;
}
"#;
    let rep = scan_memory(
        vec![("uninit.c".to_string(), "c", src.to_string())],
        &GraphConfig::default(),
    );
    assert!(
        rep.findings
            .iter()
            .any(|f| f.violation() == ViolationKind::UninitRead),
        "expected UninitRead on 0-arg uninitialized scalar read, got: {:?}",
        rep.findings
            .iter()
            .map(|f| (f.line, f.violation()))
            .collect::<Vec<_>>()
    );
}

#[test]
fn zero_arg_c_local_signed_overflow_produces_signed_int_overflow() {
    let src = r#"
void bad(void) {
    int x = 2147483647;
    int y = x + 1;
}
"#;
    let rep = scan_memory(
        vec![("ovf.c".to_string(), "c", src.to_string())],
        &GraphConfig::default(),
    );
    assert!(
        rep.findings
            .iter()
            .any(|f| f.violation() == ViolationKind::SignedIntOverflow),
        "expected SignedIntOverflow on 0-arg signed int overflow, got: {:?}",
        rep.findings
            .iter()
            .map(|f| (f.line, f.violation()))
            .collect::<Vec<_>>()
    );
}
