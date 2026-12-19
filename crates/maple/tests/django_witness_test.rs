//! Clean Constructive Witness `(E, pi, x)` integration tests with ZERO stdlib shims.
//!
//! Verifies pure core semantics across P1 (grammar-inferred SQLi/XSS + RFC 9110 redirect),
//! P2 (C UAF, Double-Free, Null-Deref), P3 (C fixed-array OOB, int32 overflow, DivZero),
//! and cross-file OOP dispatch — with ZERO false positives on guarded/safe code.

use maple::{GraphConfig, Primitive, ViolationKind, WitnessInput, scan_memory};

#[test]
fn proves_p1_sql_xss_redirect_and_cross_file_oop_without_shims() {
    let py_helpers = r#"
def build_user_query(term):
    return f"SELECT id, username FROM auth_user WHERE username = '{term}'"

def set_redirect_header(url):
    headers = {}
    headers["Location"] = url
    return headers
"#;
    let py_views = r#"
def search_users(request):
    q = request.GET["q"]
    sql = build_user_query(q)
    db.execute(sql)

def greet_user(request):
    name = request.GET["name"]
    return reply(f"<h1>Hello {name}</h1>")

def jump_next(request):
    nxt = request.GET["next"]
    return set_redirect_header(nxt)

def safe_parameterized_sql(request):
    q = request.GET["q"]
    db.execute("SELECT * FROM users WHERE name = %s", [q])

def safe_guarded_redirect(request):
    nxt = request.GET["next"]
    if not validate_origin(nxt):
        return set_redirect_header("/")
    return set_redirect_header(nxt)
"#;

    let report = scan_memory(
        vec![
            ("helpers.py".to_string(), "python", py_helpers.to_string()),
            ("views.py".to_string(), "python", py_views.to_string()),
        ],
        &GraphConfig::default(),
    );

    let violations: Vec<ViolationKind> = report.findings.iter().map(|f| f.violation()).collect();
    assert_eq!(violations.len(), 3, "got: {violations:?}");
    assert!(violations.contains(&ViolationKind::SqlInjection));
    assert!(violations.contains(&ViolationKind::CrossSiteScripting));
    assert!(violations.contains(&ViolationKind::OpenRedirect));

    for f in &report.findings {
        assert_eq!(f.primitive(), Primitive::P1DataflowGrammar);
        assert!(matches!(
            f.witness.input(),
            WitnessInput::Differential { .. }
        ));
    }

    // Cross-file Java OOP dispatch (zero framework names, zero stdlib shims!)
    let java_entry = r#"
public class Endpoint extends ExternalBase {
    public void handle(ExternalReq req) {
        String raw = req.getParam("id");
        DbHelper helper = new DbHelper();
        helper.runQuery(raw);
    }
}
"#;
    let java_helper = r#"
public class DbHelper {
    public void runQuery(String val) {
        String sql = "SELECT * FROM users WHERE name = '" + val + "'";
        extDb.execute(sql);
    }
}
"#;
    let jrep = scan_memory(
        vec![
            ("Endpoint.java".to_string(), "java", java_entry.to_string()),
            ("DbHelper.java".to_string(), "java", java_helper.to_string()),
        ],
        &GraphConfig::default(),
    );
    assert_eq!(jrep.findings.len(), 1);
    assert_eq!(jrep.findings[0].violation(), ViolationKind::SqlInjection);
}

#[test]
fn proves_c_p2_typestate_and_p3_bounds_and_python_div_zero() {
    let c_src = r#"
#include <stdlib.h>

void vuln_uaf(void) {
    char *p = (char *)malloc(16);
    if (!p) return;
    free(p);
    p[0] = 'x';
}

void vuln_df(void) {
    char *p = (char *)malloc(16);
    if (!p) return;
    free(p);
    free(p);
}

void vuln_null(void) {
    char *p = (char *)malloc(16);
    p[0] = 'x';
    free(p);
}

void vuln_oob(int idx) {
    char buf[8];
    buf[idx] = 'A';
}

int vuln_overflow(int n) {
    return n + 1;
}

void safe_c(int idx) {
    char *p = (char *)malloc(16);
    if (!p) return;
    free(p);
    char buf[8];
    if (idx < 0 || idx >= 8) return;
    buf[idx] = 'A';
}
"#;
    let rep = scan_memory(
        vec![("mem.c".to_string(), "c", c_src.to_string())],
        &GraphConfig::default(),
    );
    let kinds: Vec<ViolationKind> = rep.findings.iter().map(|f| f.violation()).collect();
    assert!(
        kinds.contains(&ViolationKind::UseAfterFree),
        "got {kinds:?}"
    );
    assert!(kinds.contains(&ViolationKind::DoubleFree), "got {kinds:?}");
    assert!(kinds.contains(&ViolationKind::NullDeref), "got {kinds:?}");
    assert!(
        kinds.contains(&ViolationKind::BufferOverflow),
        "got {kinds:?}"
    );
    assert!(
        kinds.contains(&ViolationKind::SignedIntOverflow),
        "got {kinds:?}"
    );
    assert_eq!(
        kinds.len(),
        5,
        "expected 5 C witnesses and 0 FPs on safe_c, got {kinds:?}"
    );

    let py_div = r#"
def vuln_ratio(d):
    return 100 / d

def safe_ratio_guard(d):
    if d == 0:
        return 0
    return 100 / d

def safe_ratio_try(d):
    try:
        return 100 / d
    except Exception:
        return 0
"#;
    let drep = scan_memory(
        vec![("math_ops.py".to_string(), "python", py_div.to_string())],
        &GraphConfig::default(),
    );
    assert_eq!(drep.findings.len(), 1);
    assert_eq!(drep.findings[0].violation(), ViolationKind::DivisionByZero);
}
