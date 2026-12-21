//! Integration tests for Wall 1 (External-Global & Script Boundaries) and
//! Wall 2 (Core-Language Semantics: membership/identity/null-coalesce, ISO C
//! eager bitwise ops on booleans, concrete array/heap element tracking, and
//! chained pointer-to-pointer dereferences).

use maple::{
    ConcreteVal, EntryKind, EntryPoint, GraphConfig, ProofObject, ViolationKind, build_from_memory,
    scan_memory, verify_proof,
};

fn mk_proof(
    file: &str,
    fn_name: &str,
    kind: EntryKind,
    lines: (u32, u32),
    claimed_violation: ViolationKind,
    inputs: Vec<(String, ConcreteVal)>,
    attack_inputs: Option<Vec<(String, ConcreteVal)>>,
) -> ProofObject {
    ProofObject {
        file_id: 0,
        entry: EntryPoint {
            file: file.to_string(),
            function: fn_name.to_string(),
            kind,
            source_expr: "entry".to_string(),
            line: lines.0,
        },
        fn_name: fn_name.to_string(),
        class_name: None,
        local_fn: None,
        inputs,
        attack_inputs,
        fail_alloc_at: None,
        pp_env: vec![],
        target_line: lines.1,
        claimed_violation,
    }
}

#[test]
fn python_membership_identity_and_js_null_coalesce() {
    let py_src = r#"
def in_branch_sqli(bar):
    if "should" in bar:
        db.exec(f"SELECT * FROM t WHERE x = '{bar}'")

def safe_in_guard(bar):
    if "'" in bar or "../" in bar:
        return
    db.exec(f"SELECT * FROM t WHERE x = '{bar}'")

def is_none_branch(x):
    if x is None:
        return 100 / 0
    return 1

def is_not_none_branch(x):
    if x is not None:
        return 100 / 0
    return 1

def list_and_map_in(k):
    allowed = ["ok", "good"]
    cfg = {"admin": 1}
    if k in allowed and "admin" in cfg and "bad" not in allowed:
        return 100 / 0
    return 1
"#;
    let py_graph = build_from_memory(
        vec![("ops.py".to_string(), "python", py_src.to_string())],
        &GraphConfig::default(),
    );

    // 1. `'should' in bar` executes true branch -> SQLi proven!
    let in_sqli = mk_proof(
        "ops.py",
        "in_branch_sqli",
        EntryKind::HttpHandler,
        (2, 4),
        ViolationKind::SqlInjection,
        vec![("bar".to_string(), ConcreteVal::Str("should_ok".to_string()))],
        Some(vec![(
            "bar".to_string(),
            ConcreteVal::Str("should' OR 1=1 --".to_string()),
        )]),
    );
    assert!(
        verify_proof(&py_graph, &in_sqli).is_some(),
        "expected `'should' in bar` to execute true branch and verify SQLi"
    );

    // 2. Safe guard `if "'" in bar or "../" in bar: return` refutes SQLi attack!
    let guarded_sqli = mk_proof(
        "ops.py",
        "safe_in_guard",
        EntryKind::HttpHandler,
        (6, 9),
        ViolationKind::SqlInjection,
        vec![("bar".to_string(), ConcreteVal::Str("alice".to_string()))],
        Some(vec![(
            "bar".to_string(),
            ConcreteVal::Str("' OR 1=1 --".to_string()),
        )]),
    );
    assert!(
        verify_proof(&py_graph, &guarded_sqli).is_none(),
        "expected `' in bar` guard to refute SQLi attack"
    );

    // 3. `is None` / `is not None`
    let is_none_hit = mk_proof(
        "ops.py",
        "is_none_branch",
        EntryKind::HttpHandler,
        (11, 13),
        ViolationKind::DivisionByZero,
        vec![("x".to_string(), ConcreteVal::Null)],
        None,
    );
    assert!(
        verify_proof(&py_graph, &is_none_hit).is_some(),
        "expected `x is None` to match Null"
    );
    let is_none_miss = mk_proof(
        "ops.py",
        "is_none_branch",
        EntryKind::HttpHandler,
        (11, 13),
        ViolationKind::DivisionByZero,
        vec![("x".to_string(), ConcreteVal::Int(1))],
        None,
    );
    assert!(
        verify_proof(&py_graph, &is_none_miss).is_none(),
        "expected `x is None` to skip when x = 1"
    );

    let is_not_none_hit = mk_proof(
        "ops.py",
        "is_not_none_branch",
        EntryKind::HttpHandler,
        (16, 18),
        ViolationKind::DivisionByZero,
        vec![("x".to_string(), ConcreteVal::Str("v".to_string()))],
        None,
    );
    assert!(
        verify_proof(&py_graph, &is_not_none_hit).is_some(),
        "expected `x is not None` to match non-null"
    );

    // 4. List & Map `in` / `not in`
    let list_map_hit = mk_proof(
        "ops.py",
        "list_and_map_in",
        EntryKind::HttpHandler,
        (21, 25),
        ViolationKind::DivisionByZero,
        vec![("k".to_string(), ConcreteVal::Str("ok".to_string()))],
        None,
    );
    assert!(
        verify_proof(&py_graph, &list_map_hit).is_some(),
        "expected list/map `in` and `not in` to evaluate concretely"
    );

    // 5. Null coalesce `??` in JS
    let js_src = r#"
function coalesceSql(raw) {
    const v = raw ?? "guest";
    db.run("SELECT * FROM u WHERE id = '" + v + "'");
}
"#;
    let js_graph = build_from_memory(
        vec![("nc.js".to_string(), "javascript", js_src.to_string())],
        &GraphConfig::default(),
    );
    // When `raw` is non-null string, `raw ?? "guest"` evaluates to `raw` -> SQLi proven!
    let nc_sqli = mk_proof(
        "nc.js",
        "coalesceSql",
        EntryKind::HttpHandler,
        (2, 4),
        ViolationKind::SqlInjection,
        vec![("raw".to_string(), ConcreteVal::Str("alice".to_string()))],
        Some(vec![(
            "raw".to_string(),
            ConcreteVal::Str("' OR 1=1 --".to_string()),
        )]),
    );
    assert!(
        verify_proof(&js_graph, &nc_sqli).is_some(),
        "expected non-null `raw ?? \"guest\"` to pass `raw` through"
    );
    // When `raw` is Null, `raw ?? "guest"` falls back to `"guest"` -> safe (no differential mutation)!
    let nc_null_safe = mk_proof(
        "nc.js",
        "coalesceSql",
        EntryKind::HttpHandler,
        (2, 4),
        ViolationKind::SqlInjection,
        vec![("raw".to_string(), ConcreteVal::Null)],
        Some(vec![("raw".to_string(), ConcreteVal::Null)]),
    );
    assert!(
        verify_proof(&js_graph, &nc_null_safe).is_none(),
        "expected null `raw ?? \"guest\"` to fall back to constant \"guest\""
    );
}

#[test]
fn iso_c_eager_bitwise_and_triggers_null_deref_while_logical_and_short_circuits() {
    let c_src = r#"
#include <stdlib.h>

struct Box { int x; };

void eager_bitand_null(void) {
    struct Box *p = NULL;
    if ((p != NULL) & (p->x == 5)) {
        return;
    }
}

void short_circuit_and_safe(void) {
    struct Box *p = NULL;
    if ((p != NULL) && (p->x == 5)) {
        return;
    }
}

void bitwise_bool_branch_oob(int a, int b) {
    int buf[4];
    if ((a == 1) & (b == 2)) {
        buf[4] = 1;
    }
}
"#;
    let graph = build_from_memory(
        vec![("bit.c".to_string(), "c", c_src.to_string())],
        &GraphConfig::default(),
    );

    // `(p != NULL) & (p->x == 5)` eagerly evaluates `p->x` even when `p == NULL` -> NullDeref at line 8!
    let eager_proof = mk_proof(
        "bit.c",
        "eager_bitand_null",
        EntryKind::CEntryPoint,
        (6, 8),
        ViolationKind::NullDeref,
        vec![],
        None,
    );
    assert!(
        verify_proof(&graph, &eager_proof).is_some(),
        "expected eager C `&` to evaluate `p->x` and trigger NullDeref at line 8"
    );

    // `(p != NULL) && (p->x == 5)` short-circuits -> 0 findings!
    let short_circuit_proof = mk_proof(
        "bit.c",
        "short_circuit_and_safe",
        EntryKind::CEntryPoint,
        (13, 15),
        ViolationKind::NullDeref,
        vec![],
        None,
    );
    assert!(
        verify_proof(&graph, &short_circuit_proof).is_none(),
        "expected short-circuit `&&` to skip `p->x` when p == NULL"
    );

    // `(a == 1) & (b == 2)` applies bitwise `&` to C booleans `1 & 1 == 1` -> enters branch -> BufferOverflow at line 23!
    let bool_bitand_proof = mk_proof(
        "bit.c",
        "bitwise_bool_branch_oob",
        EntryKind::CEntryPoint,
        (20, 23),
        ViolationKind::BufferOverflow,
        vec![
            ("a".to_string(), ConcreteVal::Int(1)),
            ("b".to_string(), ConcreteVal::Int(2)),
        ],
        None,
    );
    assert!(
        verify_proof(&graph, &bool_bitand_proof).is_some(),
        "expected ISO C `(a == 1) & (b == 2)` to evaluate `1 & 1` and reach OOB at line 23"
    );
}

#[test]
fn c_array_heap_element_tracking_and_chained_pointer_derefs() {
    let c_src = r#"
#include <stdlib.h>

void array_init_oob(void) {
    int a[4] = {0, 0, 0, 5};
    int idx = a[3];
    a[idx] = 1;
}

void heap_elem_and_deref_oob(void) {
    int *p = (int *)malloc(4 * sizeof(int));
    if (p == NULL) return;
    *p = 5;
    p[2] = *p;
    int a[4];
    a[p[2]] = 1;
    free(p);
}

void double_ptr_null_write(void) {
    int *p = NULL;
    int **pp = &p;
    *(*pp) = 1;
}

void double_ptr_null_read(void) {
    int *p = NULL;
    int **pp = &p;
    int v = **pp;
}

void double_ptr_safe(void) {
    int x = 1;
    int *p = &x;
    int **pp = &p;
    *(*pp) = 2;
}
"#;
    let graph = build_from_memory(
        vec![("mem_track.c".to_string(), "c", c_src.to_string())],
        &GraphConfig::default(),
    );

    let arr_oob = mk_proof(
        "mem_track.c",
        "array_init_oob",
        EntryKind::CEntryPoint,
        (4, 7),
        ViolationKind::BufferOverflow,
        vec![],
        None,
    );
    assert!(
        verify_proof(&graph, &arr_oob).is_some(),
        "expected `int a[4] = {{0, 0, 0, 5}}; int idx = a[3]; a[idx] = 1;` to trigger BufferOverflow at line 7"
    );

    let heap_oob = mk_proof(
        "mem_track.c",
        "heap_elem_and_deref_oob",
        EntryKind::CEntryPoint,
        (10, 16),
        ViolationKind::BufferOverflow,
        vec![],
        None,
    );
    assert!(
        verify_proof(&graph, &heap_oob).is_some(),
        "expected `*p = 5; p[2] = *p; a[p[2]] = 1;` to trigger BufferOverflow at line 16"
    );

    let dp_write = mk_proof(
        "mem_track.c",
        "double_ptr_null_write",
        EntryKind::CEntryPoint,
        (20, 23),
        ViolationKind::NullDeref,
        vec![],
        None,
    );
    assert!(
        verify_proof(&graph, &dp_write).is_some(),
        "expected `int *p = NULL; int **pp = &p; *(*pp) = 1;` to trigger NullDeref at line 23"
    );

    let dp_read = mk_proof(
        "mem_track.c",
        "double_ptr_null_read",
        EntryKind::CEntryPoint,
        (26, 29),
        ViolationKind::NullDeref,
        vec![],
        None,
    );
    assert!(
        verify_proof(&graph, &dp_read).is_some(),
        "expected `int *p = NULL; int **pp = &p; int v = **pp;` to trigger NullDeref at line 29"
    );

    let safe_rep = scan_memory(
        vec![(
            "safe_dp.c".to_string(),
            "c",
            r#"
void double_ptr_safe(void) {
    int x = 1;
    int *p = &x;
    int **pp = &p;
    *(*pp) = 2;
}
"#
            .to_string(),
        )],
        &GraphConfig::default(),
    );
    assert!(
        safe_rep.findings.is_empty(),
        "expected 0 findings on safe double pointer write, got: {:?}",
        safe_rep
            .findings
            .iter()
            .map(|f| (f.line, f.violation()))
            .collect::<Vec<_>>()
    );
}

#[test]
fn decorated_zero_param_python_handler_with_external_global_and_sanitizer_refutation() {
    let py_src = r#"
from extweb import req

@app.route('/x')
def view():
    v = req.cookies.get('id')
    db.exec(f"SELECT * FROM u WHERE id = '{v}'")

@app.route('/safe')
def safe_view():
    v = req.cookies.get('id')
    v = ext_sanitizer.clean(v)
    db.exec(f"SELECT * FROM u WHERE id = '{v}'")

def _private_or_zero_arg_helper():
    return 1

def factory():
    @app.route('/nested')
    def nested_view():
        v = req.cookies.get('id')
        db.exec(f"SELECT * FROM u WHERE id = '{v}'")
    return nested_view
"#;
    let graph = build_from_memory(
        vec![("routes.py".to_string(), "python", py_src.to_string())],
        &GraphConfig::default(),
    );

    // 1. Decorated 0-param handlers (both top-level and nested) must be discovered,
    //    while undecorated 0-param helper functions must NOT be emitted as entries!
    assert!(
        graph
            .entries
            .iter()
            .any(|e| e.fn_name == "view" && e.entry.kind == EntryKind::HttpHandler),
        "expected decorated 0-param `view` to be discovered, got: {:?}",
        graph
            .entries
            .iter()
            .map(|e| (&e.fn_name, &e.local_fn, e.entry.kind))
            .collect::<Vec<_>>()
    );
    assert!(
        graph
            .entries
            .iter()
            .any(|e| e.fn_name == "safe_view" && e.entry.kind == EntryKind::HttpHandler),
        "expected decorated 0-param `safe_view` to be discovered"
    );
    assert!(
        graph.entries.iter().any(|e| {
            e.fn_name == "factory"
                && e.local_fn.as_deref() == Some("nested_view")
                && e.entry.kind == EntryKind::HttpHandler
        }),
        "expected nested decorated 0-param `nested_view` to be discovered"
    );
    assert!(
        !graph.entries.iter().any(|e| {
            e.local_fn.is_none()
                && (e.fn_name == "_private_or_zero_arg_helper" || e.fn_name == "factory")
        }),
        "expected undecorated 0-param helpers not to be emitted as entries"
    );

    // 2. External global `req` bound via `proof.inputs` verifies SQLi on `view`!
    let sqli_proof = mk_proof(
        "routes.py",
        "view",
        EntryKind::HttpHandler,
        (5, 7),
        ViolationKind::SqlInjection,
        vec![(
            "req".to_string(),
            ConcreteVal::Record(Box::new(ConcreteVal::Str("alice".to_string()))),
        )],
        Some(vec![(
            "req".to_string(),
            ConcreteVal::Record(Box::new(ConcreteVal::Str("' OR 1=1 --".to_string()))),
        )]),
    );
    assert!(
        verify_proof(&graph, &sqli_proof).is_some(),
        "expected SQLi proof on decorated 0-param handler with external global `req`"
    );

    // 3. Passing through unknown `ext_sanitizer.clean(v)` returns Unknown -> REFUTED!
    let safe_proof = mk_proof(
        "routes.py",
        "safe_view",
        EntryKind::HttpHandler,
        (10, 13),
        ViolationKind::SqlInjection,
        vec![(
            "req".to_string(),
            ConcreteVal::Record(Box::new(ConcreteVal::Str("alice".to_string()))),
        )],
        Some(vec![(
            "req".to_string(),
            ConcreteVal::Record(Box::new(ConcreteVal::Str("' OR 1=1 --".to_string()))),
        )]),
    );
    assert!(
        verify_proof(&graph, &safe_proof).is_none(),
        "expected `ext_sanitizer.clean(v)` to return Unknown and refute SQLi"
    );
}

#[test]
fn top_level_php_script_entry_discovery_and_sqli_proof() {
    let php_src = r#"<?php
$x = $_GET['id'];
db_query("SELECT * FROM u WHERE id = '" . $x . "'");
"#;
    let graph = build_from_memory(
        vec![("index.php".to_string(), "php", php_src.to_string())],
        &GraphConfig::default(),
    );

    assert!(
        graph
            .entries
            .iter()
            .any(|e| e.fn_name.is_empty() && e.entry.kind == EntryKind::HttpHandler),
        "expected top-level PHP script entry (`fn_name == \"\"`), got: {:?}",
        graph
            .entries
            .iter()
            .map(|e| (&e.fn_name, e.entry.kind, e.entry.line))
            .collect::<Vec<_>>()
    );

    let php_proof = mk_proof(
        "index.php",
        "",
        EntryKind::HttpHandler,
        (2, 3),
        ViolationKind::SqlInjection,
        vec![(
            "$_GET".to_string(),
            ConcreteVal::Record(Box::new(ConcreteVal::Str("alice".to_string()))),
        )],
        Some(vec![(
            "$_GET".to_string(),
            ConcreteVal::Record(Box::new(ConcreteVal::Str("' OR 1=1 --".to_string()))),
        )]),
    );
    assert!(
        verify_proof(&graph, &php_proof).is_some(),
        "expected top-level PHP script SQLi proof to verify with `$_GET` bound in `proof.inputs`, HIR top_stmts: {:?}",
        graph.files[0].hir.top_stmts
    );

    // Non-executable top-level declarations (docstring / literal constant) must NOT emit a script entry.
    let py_decl_only = r#"
"""Module docstring."""
LIMIT = 42

def handler(req):
    return req
"#;
    let decl_graph = build_from_memory(
        vec![("decl.py".to_string(), "python", py_decl_only.to_string())],
        &GraphConfig::default(),
    );
    assert!(
        !decl_graph.entries.iter().any(|e| e.fn_name.is_empty()),
        "declaration-only Python file must not emit a top-level script entry, got: {:?}",
        decl_graph
            .entries
            .iter()
            .map(|e| (&e.fn_name, e.entry.kind))
            .collect::<Vec<_>>()
    );
}

#[test]
fn c99_for_loop_oob_and_null_deref_proven_end_to_end() {
    let oob_src = r#"
#include <stdio.h>
int main(void) {
    int array[5] = {1, 2, 3, 4, 5};
    for (int i = 0; i <= 5; i++) {
        printf("%d\n", array[i]);
    }
    return 0;
}
"#;
    let oob_rep = scan_memory(
        vec![("for_oob.c".to_string(), "c", oob_src.to_string())],
        &GraphConfig::default(),
    );
    assert!(
        oob_rep
            .findings
            .iter()
            .any(|f| f.violation() == ViolationKind::OutOfBoundsRead),
        "expected OutOfBoundsRead on C99 for-loop off-by-one, got: {:?}",
        oob_rep
            .findings
            .iter()
            .map(|f| (f.line, f.violation()))
            .collect::<Vec<_>>()
    );

    let null_src = r#"
#include <stdlib.h>
int main(void) {
    int *a = (int *)malloc(sizeof(int) * 10);
    for (int i = 1; i <= 4; i++) {
        a[i] = i;
    }
    free(a);
    return 0;
}
"#;
    let null_rep = scan_memory(
        vec![("for_null.c".to_string(), "c", null_src.to_string())],
        &GraphConfig::default(),
    );
    assert!(
        null_rep
            .findings
            .iter()
            .any(|f| f.violation() == ViolationKind::NullDeref),
        "expected NullDeref on unguarded malloc in C99 for-loop, got: {:?}",
        null_rep
            .findings
            .iter()
            .map(|f| (f.line, f.violation()))
            .collect::<Vec<_>>()
    );
}

#[test]
fn php_numeric_casts_and_numeric_plus_refute_xss() {
    let safe_php = r#"<?php
$a = (int) $_GET['id'];
$b = (float) $_GET['score'];
$c = $_GET['n'] + 0;
$d = $_GET['m'];
$d += 0;
echo "<div>" . $a . $b . $c . $d . "</div>";
?>"#;
    let rep = scan_memory(
        vec![("safe_cast.php".to_string(), "php", safe_php.to_string())],
        &GraphConfig::default(),
    );
    assert!(
        rep.findings.is_empty(),
        "expected 0 findings after PHP numeric cast & `+ 0` coercion, got: {:?}",
        rep.findings
            .iter()
            .map(|f| (f.line, f.violation(), f.witness.proof().summary.as_str()))
            .collect::<Vec<_>>()
    );
}
