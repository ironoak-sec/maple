//! Oracle Soundness Seal integration tests (`maple-oracle` Hard Gate 1).
//!
//! Verifies:
//! 1. `malloc(N * sizeof(T))` exact byte-capacity vs element-stride indexing (zero `.unwrap_or(64)`).
//! 2. `sizeof(type)` / `sizeof(expr)` / `sizeof(*p)` / `alignof(type)` evaluation via `ironoak_hir::parse_type`.
//! 3. Unknown allocation size (`malloc(unknown_n)`) never fabricates OOB while preserving UAF/DoubleFree/NullDeref.
//! 4. C++ `ByMutRef` / `ByRef` / `Out` parameter aliasing across calls.
//! 5. Fail-closed `HirStmt::Goto` (halts & rejects rather than silently falling through).
//! 6. `HirStmt::Label` executes its inner statement rather than skipping it.
//! 7. C++ `HirExpr::Delete` (`delete p; delete p;` -> DoubleFree, `delete p; *p;` -> UseAfterFree)
//!    and `HirExpr::Comma` sequential evaluation.

use maple::{
    EntryKind, EntryPoint, GraphConfig, ProofObject, ViolationKind, build_from_memory, scan_memory,
    verify_proof,
};

#[test]
fn malloc_char_sizeof_bounds_exact() {
    let safe_src = r#"
#include <stdlib.h>

void safe_char_buf(void) {
    char *data = (char *)malloc(100 * sizeof(char));
    if (data == NULL) return;
    data[99] = 'a';
    free(data);
}
"#;
    let safe_rep = scan_memory(
        vec![("safe_char.c".to_string(), "c", safe_src.to_string())],
        &GraphConfig::default(),
    );
    assert!(
        safe_rep.findings.is_empty(),
        "expected 0 findings for malloc(100 * sizeof(char)) with data[99], got: {:?}",
        safe_rep
            .findings
            .iter()
            .map(|f| (f.line, f.violation(), f.witness.proof().summary.as_str()))
            .collect::<Vec<_>>()
    );

    let bad_src = r#"
#include <stdlib.h>

void bad_char_buf(void) {
    char *data = (char *)malloc(50 * sizeof(char));
    if (data == NULL) return;
    data[50] = 'a';
    free(data);
}
"#;
    let bad_rep = scan_memory(
        vec![("bad_char.c".to_string(), "c", bad_src.to_string())],
        &GraphConfig::default(),
    );
    let kinds: Vec<ViolationKind> = bad_rep.findings.iter().map(|f| f.violation()).collect();
    assert_eq!(
        kinds,
        vec![ViolationKind::BufferOverflow],
        "expected 1 BufferOverflow for malloc(50 * sizeof(char)) with data[50], got: {kinds:?}"
    );
}

#[test]
fn malloc_int_sizeof_and_byte_stride_bounds_exact() {
    let safe_src = r#"
#include <stdlib.h>

void safe_int_buf(void) {
    int *p = (int *)malloc(10 * sizeof(int));
    if (p == NULL) return;
    p[9] = 1;
    free(p);
}

void safe_int_arr(void) {
    int arr[10];
    arr[9] = 1;
}
"#;
    let safe_rep = scan_memory(
        vec![("safe_int.c".to_string(), "c", safe_src.to_string())],
        &GraphConfig::default(),
    );
    assert!(
        safe_rep.findings.is_empty(),
        "expected 0 findings for in-bounds int* and int[10], got: {:?}",
        safe_rep
            .findings
            .iter()
            .map(|f| (f.line, f.violation(), f.witness.proof().summary.as_str()))
            .collect::<Vec<_>>()
    );

    let bad_src = r#"
#include <stdlib.h>

void bad_int_buf(void) {
    int *p = (int *)malloc(10 * sizeof(int));
    if (p == NULL) return;
    p[10] = 1;
    free(p);
}
"#;
    let bad_rep = scan_memory(
        vec![("bad_int.c".to_string(), "c", bad_src.to_string())],
        &GraphConfig::default(),
    );
    let kinds: Vec<ViolationKind> = bad_rep.findings.iter().map(|f| f.violation()).collect();
    assert_eq!(
        kinds,
        vec![ViolationKind::BufferOverflow],
        "expected 1 BufferOverflow for malloc(10 * sizeof(int)) with p[10], got: {kinds:?}"
    );

    // Byte-capacity vs element-stride: 10 bytes holds only 2 ints, so p[3] (bytes 12..16) is OOB!
    let undersized_src = r#"
#include <stdlib.h>

void undersized_int_buf(void) {
    int *p = (int *)malloc(10);
    if (p == NULL) return;
    p[3] = 1;
    free(p);
}
"#;
    let undersized_rep = scan_memory(
        vec![("undersized.c".to_string(), "c", undersized_src.to_string())],
        &GraphConfig::default(),
    );
    let u_kinds: Vec<ViolationKind> = undersized_rep
        .findings
        .iter()
        .map(|f| f.violation())
        .collect();
    assert_eq!(
        u_kinds,
        vec![ViolationKind::BufferOverflow],
        "expected 1 BufferOverflow for int *p = malloc(10); p[3] = 1, got: {u_kinds:?}"
    );

    // `sizeof(*p)` and `sizeof(arr)` expression forms (both in-bounds and exact OOB boundary!)
    let sizeof_expr_src = r#"
#include <stdlib.h>

void safe_sizeof_expr(void) {
    int arr[10];
    int *p = (int *)malloc(sizeof(arr));
    if (p == NULL) return;
    p[9] = 1;
    free(p);

    int *q = (int *)malloc(5 * sizeof(*q));
    if (q == NULL) return;
    q[4] = 2;
    free(q);
}
"#;
    let sizeof_expr_rep = scan_memory(
        vec![(
            "sizeof_expr.c".to_string(),
            "c",
            sizeof_expr_src.to_string(),
        )],
        &GraphConfig::default(),
    );
    assert!(
        sizeof_expr_rep.findings.is_empty(),
        "expected 0 findings for sizeof(arr) and sizeof(*q), got: {:?}",
        sizeof_expr_rep
            .findings
            .iter()
            .map(|f| (f.line, f.violation(), f.witness.proof().summary.as_str()))
            .collect::<Vec<_>>()
    );

    let sizeof_expr_oob_src = r#"
#include <stdlib.h>

void oob_sizeof_arr(void) {
    int arr[10];
    int *p = (int *)malloc(sizeof(arr));
    if (p == NULL) return;
    p[10] = 1;
    free(p);
}

void oob_sizeof_deref(void) {
    int *q = (int *)malloc(5 * sizeof(*q));
    if (q == NULL) return;
    q[5] = 2;
    free(q);
}
"#;
    let sizeof_oob_rep = scan_memory(
        vec![(
            "sizeof_oob.c".to_string(),
            "c",
            sizeof_expr_oob_src.to_string(),
        )],
        &GraphConfig::default(),
    );
    let oob_kinds: Vec<(u32, ViolationKind)> = sizeof_oob_rep
        .findings
        .iter()
        .map(|f| (f.line, f.violation()))
        .collect();
    assert_eq!(
        oob_kinds,
        vec![
            (8, ViolationKind::BufferOverflow),
            (15, ViolationKind::BufferOverflow),
        ],
        "expected exact OOB at p[10] (sizeof(arr)=40) and q[5] (5*sizeof(*q)=20), got: {oob_kinds:?}"
    );
}

#[test]
fn malloc_unknown_size_never_fabricates_oob_but_preserves_lifecycle() {
    let safe_unknown_src = r#"
#include <stdlib.h>

void safe_unknown_malloc(void) {
    size_t n = external_len();
    int *p = (int *)malloc(n);
    if (p == NULL) return;
    p[99] = 1;
    free(p);
}
"#;
    let safe_rep = scan_memory(
        vec![(
            "unknown_sz.c".to_string(),
            "c",
            safe_unknown_src.to_string(),
        )],
        &GraphConfig::default(),
    );
    assert!(
        safe_rep.findings.is_empty(),
        "expected 0 findings when malloc size is unknown (no fake 64-byte cap), got: {:?}",
        safe_rep
            .findings
            .iter()
            .map(|f| (f.line, f.violation(), f.witness.proof().summary.as_str()))
            .collect::<Vec<_>>()
    );

    let uaf_unknown_src = r#"
#include <stdlib.h>

void uaf_unknown_malloc(void) {
    size_t n = external_len();
    int *p = (int *)malloc(n);
    if (p == NULL) return;
    free(p);
    *p = 1;
}
"#;
    let uaf_rep = scan_memory(
        vec![(
            "unknown_uaf.c".to_string(),
            "c",
            uaf_unknown_src.to_string(),
        )],
        &GraphConfig::default(),
    );
    let kinds: Vec<ViolationKind> = uaf_rep.findings.iter().map(|f| f.violation()).collect();
    assert_eq!(
        kinds,
        vec![ViolationKind::UseAfterFree],
        "expected 1 UseAfterFree on malloc(unknown_n) + free(p) + *p, got: {kinds:?}"
    );

    // Unknown pointee element size (typedef struct) must also fail closed and never fabricate OOB.
    let struct_ptr_src = r#"
#include <stdlib.h>

void safe_opaque_struct_ptr(void) {
    OpaqueItem *items = (OpaqueItem *)malloc(16);
    if (items == NULL) return;
    items[10] = external_item();
    free(items);
}
"#;
    let struct_rep = scan_memory(
        vec![("opaque.c".to_string(), "c", struct_ptr_src.to_string())],
        &GraphConfig::default(),
    );
    assert!(
        struct_rep.findings.is_empty(),
        "expected 0 findings for unknown-size struct pointer indexing, got: {:?}",
        struct_rep
            .findings
            .iter()
            .map(|f| (f.line, f.violation(), f.witness.proof().summary.as_str()))
            .collect::<Vec<_>>()
    );
}

#[test]
fn cpp_by_mut_ref_aliases_caller_cell() {
    let cpp_src = r#"
#include <stdlib.h>

static void init(int *&data) {
    data = (int *)malloc(sizeof(int));
}

void safe(void) {
    int *data = NULL;
    init(data);
    if (data != NULL) {
        *data = 1;
    }
    free(data);
}
"#;
    let rep = scan_memory(
        vec![("ref_init.cpp".to_string(), "cpp", cpp_src.to_string())],
        &GraphConfig::default(),
    );
    assert!(
        rep.findings.is_empty(),
        "expected 0 findings for C++ ByMutRef initialization, got: {:?}",
        rep.findings
            .iter()
            .map(|f| (f.line, f.violation(), f.witness.proof().summary.as_str()))
            .collect::<Vec<_>>()
    );

    // Verify the reverse too: mutating caller pointer to NULL via `int *&` IS observed by caller!
    let bad_cpp_src = r#"
#include <stdlib.h>

static void clear_ptr(int *&data) {
    free(data);
    data = NULL;
}

void bad_null_after_ref(void) {
    int *data = (int *)malloc(sizeof(int));
    if (data == NULL) return;
    clear_ptr(data);
    *data = 1;
}
"#;
    let graph = build_from_memory(
        vec![("ref_null.cpp".to_string(), "cpp", bad_cpp_src.to_string())],
        &GraphConfig::default(),
    );
    let proof = ProofObject {
        file_id: 0,
        entry: EntryPoint {
            file: "ref_null.cpp".to_string(),
            function: "bad_null_after_ref".to_string(),
            kind: EntryKind::CEntryPoint,
            source_expr: "entry".to_string(),
            line: 9,
        },
        fn_name: "bad_null_after_ref".to_string(),
        class_name: None,
        local_fn: None,
        inputs: vec![],
        attack_inputs: None,
        fail_alloc_at: None,
        pp_env: vec![],
        target_line: 13,
        claimed_violation: ViolationKind::NullDeref,
    };
    assert!(
        verify_proof(&graph, &proof).is_some(),
        "expected NullDeref witness after ByMutRef callee set data = NULL"
    );

    // Method ByMutRef (`1b`): mutating caller pointer through a class method reference param.
    let method_cpp_src = r#"
#include <stdlib.h>

class Allocator {
public:
    void init(int *&data) {
        data = (int *)malloc(sizeof(int));
    }
};

void safe_method_ref(void) {
    Allocator a;
    int *data = NULL;
    a.init(data);
    if (data != NULL) {
        *data = 1;
    }
    free(data);
}
"#;
    let method_rep = scan_memory(
        vec![(
            "method_ref.cpp".to_string(),
            "cpp",
            method_cpp_src.to_string(),
        )],
        &GraphConfig::default(),
    );
    assert!(
        method_rep.findings.is_empty(),
        "expected 0 findings for C++ method ByMutRef initialization, got: {:?}",
        method_rep
            .findings
            .iter()
            .map(|f| (f.line, f.violation(), f.witness.proof().summary.as_str()))
            .collect::<Vec<_>>()
    );
}

#[test]
fn goto_fails_closed_and_label_executes_inner_stmt() {
    let goto_src = r#"
#include <stdlib.h>

void safe_goto(void) {
    int *p = NULL;
    goto cleanup;
    *p = 1;
cleanup:
    return;
}
"#;
    let goto_rep = scan_memory(
        vec![("goto_safe.c".to_string(), "c", goto_src.to_string())],
        &GraphConfig::default(),
    );
    assert!(
        goto_rep.findings.is_empty(),
        "expected 0 findings because goto must halt/reject rather than fall through, got: {:?}",
        goto_rep
            .findings
            .iter()
            .map(|f| (f.line, f.violation(), f.witness.proof().summary.as_str()))
            .collect::<Vec<_>>()
    );

    // Also verify a forged ProofObject targeting `*p = 1;` after `goto` is rejected directly.
    let goto_graph = build_from_memory(
        vec![("goto_safe.c".to_string(), "c", goto_src.to_string())],
        &GraphConfig::default(),
    );
    let forged = ProofObject {
        file_id: 0,
        entry: EntryPoint {
            file: "goto_safe.c".to_string(),
            function: "safe_goto".to_string(),
            kind: EntryKind::CEntryPoint,
            source_expr: "entry".to_string(),
            line: 4,
        },
        fn_name: "safe_goto".to_string(),
        class_name: None,
        local_fn: None,
        inputs: vec![],
        attack_inputs: None,
        fail_alloc_at: None,
        pp_env: vec![],
        target_line: 7,
        claimed_violation: ViolationKind::NullDeref,
    };
    assert!(
        verify_proof(&goto_graph, &forged).is_none(),
        "forged NullDeref past goto must be rejected"
    );

    // Labeled statement MUST execute its inner statement (not skip `p = malloc(...)`).
    let label_src = r#"
#include <stdlib.h>

void safe_label(void) {
    int *p = NULL;
lbl: p = (int *)malloc(sizeof(int));
    if (p == NULL) return;
    *p = 1;
    free(p);
}
"#;
    let label_rep = scan_memory(
        vec![("label_safe.c".to_string(), "c", label_src.to_string())],
        &GraphConfig::default(),
    );
    assert!(
        label_rep.findings.is_empty(),
        "expected 0 findings because lbl: p = malloc(...) must execute, got: {:?}",
        label_rep
            .findings
            .iter()
            .map(|f| (f.line, f.violation(), f.witness.proof().summary.as_str()))
            .collect::<Vec<_>>()
    );

    // Confirm a forged NullDeref at `*p = 1` without alloc failure is rejected (proving `p` is non-NULL).
    let label_graph = build_from_memory(
        vec![("label_safe.c".to_string(), "c", label_src.to_string())],
        &GraphConfig::default(),
    );
    let forged_label = ProofObject {
        file_id: 0,
        entry: EntryPoint {
            file: "label_safe.c".to_string(),
            function: "safe_label".to_string(),
            kind: EntryKind::CEntryPoint,
            source_expr: "entry".to_string(),
            line: 4,
        },
        fn_name: "safe_label".to_string(),
        class_name: None,
        local_fn: None,
        inputs: vec![],
        attack_inputs: None,
        fail_alloc_at: None,
        pp_env: vec![],
        target_line: 8,
        claimed_violation: ViolationKind::NullDeref,
    };
    assert!(
        verify_proof(&label_graph, &forged_label).is_none(),
        "labeled malloc must have executed, making p non-NULL"
    );
}

#[test]
fn cpp_delete_double_free_uaf_and_comma_expr() {
    let cpp_src = r#"
#include <stdlib.h>

void bad_delete_df(void) {
    int *p = (int *)malloc(sizeof(int));
    if (p == NULL) return;
    delete p;
    delete p;
}

void bad_delete_uaf(void) {
    int *p = (int *)malloc(sizeof(int));
    if (p == NULL) return;
    delete p;
    *p = 42;
}

void bad_comma_oob(void) {
    int arr[4];
    int idx = (1, 2, 4);
    arr[idx] = 7;
}
"#;
    let graph = build_from_memory(
        vec![("del.cpp".to_string(), "cpp", cpp_src.to_string())],
        &GraphConfig::default(),
    );

    let df_proof = ProofObject {
        file_id: 0,
        entry: EntryPoint {
            file: "del.cpp".to_string(),
            function: "bad_delete_df".to_string(),
            kind: EntryKind::CEntryPoint,
            source_expr: "entry".to_string(),
            line: 4,
        },
        fn_name: "bad_delete_df".to_string(),
        class_name: None,
        local_fn: None,
        inputs: vec![],
        attack_inputs: None,
        fail_alloc_at: None,
        pp_env: vec![],
        target_line: 8,
        claimed_violation: ViolationKind::DoubleFree,
    };
    assert!(
        verify_proof(&graph, &df_proof).is_some(),
        "expected DoubleFree witness for `delete p; delete p;`"
    );

    let uaf_proof = ProofObject {
        file_id: 0,
        entry: EntryPoint {
            file: "del.cpp".to_string(),
            function: "bad_delete_uaf".to_string(),
            kind: EntryKind::CEntryPoint,
            source_expr: "entry".to_string(),
            line: 11,
        },
        fn_name: "bad_delete_uaf".to_string(),
        class_name: None,
        local_fn: None,
        inputs: vec![],
        attack_inputs: None,
        fail_alloc_at: None,
        pp_env: vec![],
        target_line: 15,
        claimed_violation: ViolationKind::UseAfterFree,
    };
    assert!(
        verify_proof(&graph, &uaf_proof).is_some(),
        "expected UseAfterFree witness for `delete p; *p = 42;`"
    );

    let comma_proof = ProofObject {
        file_id: 0,
        entry: EntryPoint {
            file: "del.cpp".to_string(),
            function: "bad_comma_oob".to_string(),
            kind: EntryKind::CEntryPoint,
            source_expr: "entry".to_string(),
            line: 18,
        },
        fn_name: "bad_comma_oob".to_string(),
        class_name: None,
        local_fn: None,
        inputs: vec![],
        attack_inputs: None,
        fail_alloc_at: None,
        pp_env: vec![],
        target_line: 21,
        claimed_violation: ViolationKind::BufferOverflow,
    };
    assert!(
        verify_proof(&graph, &comma_proof).is_some(),
        "expected BufferOverflow witness for comma expression `(1, 2, 4)` indexing `arr[4]`"
    );
}

#[test]
fn c_switch_multi_statement_null_guard_refutes_false_positive() {
    let safe_src = r#"
#include <stdlib.h>

void safe_switch_guard(void) {
    int *data = (int *)malloc(sizeof(int));
    switch (6) {
        case 6:
            if (data == NULL) {
                exit(-1);
            }
            *data = 42;
            break;
        default:
            break;
    }
    free(data);
}
"#;
    let safe_rep = scan_memory(
        vec![("switch_safe.c".to_string(), "c", safe_src.to_string())],
        &GraphConfig::default(),
    );
    assert!(
        safe_rep.findings.is_empty(),
        "expected 0 findings when C switch case arm guards NULL before deref, got: {:?}",
        safe_rep
            .findings
            .iter()
            .map(|f| (f.line, f.violation(), f.witness.proof().summary.as_str()))
            .collect::<Vec<_>>()
    );

    let bad_src = r#"
#include <stdlib.h>

void bad_switch_unguarded(void) {
    int *data = (int *)malloc(sizeof(int));
    switch (6) {
        case 6:
            *data = 42;
            break;
        default:
            break;
    }
    free(data);
}
"#;
    let bad_rep = scan_memory(
        vec![("switch_bad.c".to_string(), "c", bad_src.to_string())],
        &GraphConfig::default(),
    );
    let kinds: Vec<ViolationKind> = bad_rep.findings.iter().map(|f| f.violation()).collect();
    assert_eq!(
        kinds,
        vec![ViolationKind::NullDeref],
        "expected 1 NullDeref when C switch case arm lacks NULL guard, got: {kinds:?}"
    );
}

#[test]
fn cpp_local_reference_and_c_do_while_and_macro_out_arg_are_sound() {
    // 1. C++ local reference binding (`int &dataRef = data;`) aliases `data` without reading it uninitialized.
    let cpp_ref_src = r#"
void safe_local_ref() {
    int data;
    int &dataRef = data;
    data = 7;
    int buf[10];
    buf[dataRef] = 1;
}
"#;
    let cpp_ref_rep = scan_memory(
        vec![("local_ref.cpp".to_string(), "cpp", cpp_ref_src.to_string())],
        &GraphConfig::default(),
    );
    assert!(
        cpp_ref_rep.findings.is_empty(),
        "expected 0 findings for C++ local reference binding before init, got: {:?}",
        cpp_ref_rep
            .findings
            .iter()
            .map(|f| (f.line, f.violation(), f.witness.proof().summary.as_str()))
            .collect::<Vec<_>>()
    );

    // 2. ISO C `do { ... } while (cond);` executes body before evaluating loop condition.
    let do_while_src = r#"
void safe_do_while(void) {
    int length;
    do {
        scanf("%9d", &length);
    } while (length < 8);
}
"#;
    let do_while_rep = scan_memory(
        vec![("dowhile.c".to_string(), "c", do_while_src.to_string())],
        &GraphConfig::default(),
    );
    assert!(
        do_while_rep.findings.is_empty(),
        "expected 0 findings when do-while initializes variable before checking cond, got: {:?}",
        do_while_rep
            .findings
            .iter()
            .map(|f| (f.line, f.violation(), f.witness.proof().summary.as_str()))
            .collect::<Vec<_>>()
    );

    // 3. Unknown C external call/macro taking bare uninit ident (`spin_lock_irqsave(&lock, flags)`).
    let macro_src = r#"
void safe_macro_out(int *lock) {
    unsigned long flags;
    ext_lock_irqsave(lock, flags);
    ext_unlock_irqrestore(lock, flags);
}
"#;
    let macro_rep = scan_memory(
        vec![("macro_out.c".to_string(), "c", macro_src.to_string())],
        &GraphConfig::default(),
    );
    assert!(
        macro_rep.findings.is_empty(),
        "expected 0 findings for bare uninit ident passed to unknown C macro/call, got: {:?}",
        macro_rep
            .findings
            .iter()
            .map(|f| (f.line, f.violation(), f.witness.proof().summary.as_str()))
            .collect::<Vec<_>>()
    );
}
