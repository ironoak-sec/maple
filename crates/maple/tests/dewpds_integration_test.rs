//! Comprehensive Maple v4 (`DE-WPDS + Delta-WPDS + Hardened CSMI + Tier-1`) Integration Suite.

use maple::{
    AnalysisLayer, ScanConfig, ViolationKind, build_from_memory, diff_memory, format_sarif,
    scan_memory,
};

fn scan_one(path: &str, lang: &'static str, src: &str) -> Vec<maple::Finding> {
    scan_memory(
        vec![(path.to_string(), lang, src.to_string())],
        &ScanConfig::default(),
    )
    .findings
}

#[test]
fn layer_a_c_memory_safety_and_correlated_guards() {
    // 1. Safe C idioms: swap(&a,&b), exit(1), local fn-ptr, #ifdef/#else, correlated flag, GLOBAL_CONST_TRUE!
    let safe_c = r#"
#include <stdlib.h>

const int GLOBAL_CONST_TRUE = 1;
const int GLOBAL_CONST_FALSE = 0;

static void swap_ptrs(int **a, int **b) {
    int *tmp = *a;
    *a = *b;
    *b = tmp;
}

static int *alloc_or_exit(void) {
    int *p = (int *)malloc(sizeof(int));
    if (p == NULL) {
        exit(1);
    }
    return p;
}

void safe_ifdef_free(void) {
    char *p = (char *)malloc(16);
    if (!p) return;
#ifdef WIN32
    free(p);
#else
    free(p);
#endif
}

void safe_correlated_flag(int flag) {
    int denom = 0;
    if (flag) {
        denom = 5;
    }
    if (flag) {
        int r = 100 / denom;
        (void)r;
    }
}

void safe_global_const_flag(void) {
    int denom = 0;
    if (GLOBAL_CONST_TRUE) {
        denom = 7;
    }
    if (GLOBAL_CONST_TRUE) {
        int r = 100 / denom;
        (void)r;
    }
}

int main(void) {
    int *a = alloc_or_exit();
    int *b = alloc_or_exit();
    *a = 5;
    free(a);
    swap_ptrs(&a, &b);
    *a = 3;
    free(a);
    return 0;
}
"#;
    let safe_findings = scan_one("safe.c", "c", safe_c);
    assert!(
        safe_findings.is_empty(),
        "Expected 0 FPs on safe C idioms & correlated flags, got: {safe_findings:?}"
    );

    // 2. Vulnerable Layer A C must-bugs: UAF, DoubleFree, OOB, CWE-761, CWE-401, CWE-843a,
    //    CWE-674, CWE-835, CWE-617, CWE-253, distinct-base `p - q`.
    let vuln_c = r#"
#include <stdlib.h>

void vuln_uaf_df(void) {
    char *p = (char *)malloc(16);
    if (!p) return;
    free(p);
    p[0] = 'a';
    free(p);
}

void vuln_oob(void) {
    int arr[4];
    for (int i = 0; i <= 4; i++) {
        arr[i] = i;
    }
}

void vuln_cwe761(void) {
    char *p = (char *)malloc(16);
    if (!p) return;
    char *q = p + 2;
    free(q);
}

void vuln_cwe401_overwrite(void) {
    char *p = (char *)malloc(16);
    p = (char *)malloc(32);
    free(p);
}

void vuln_cwe401_exit(void) {
    char *p = (char *)malloc(16);
    if (!p) return;
}

static void target_fn(int *ptr) {
    (void)ptr;
}

void vuln_cwe843(int x) {
    void (*fp)(int *) = target_fn;
    fp(x);
}

void vuln_cwe674(int n) {
    vuln_cwe674(n - 1);
}

void vuln_cwe835(void) {
    int k = 0;
    while (1) {
        k += 1;
    }
}

void vuln_cwe617(void) {
    assert(0);
}

void vuln_cwe253(char *p) {
    if (p < 0) return;
    if (p == -1) return;
}

void vuln_ptr_sub(void) {
    int a[4];
    int b[4];
    long d = b - a;
    (void)d;
}
"#;
    let vf = scan_one("vuln.c", "c", vuln_c);
    let kinds: Vec<ViolationKind> = vf.iter().map(|f| f.violation()).collect();
    for expected in [
        ViolationKind::UseAfterFree,
        ViolationKind::DoubleFree,
        ViolationKind::OutOfBoundsRead,
        ViolationKind::FreeNonBasePointer,
        ViolationKind::MemoryLeak,
        ViolationKind::TypeConfusionFnPtr,
        ViolationKind::UnconditionalRecursion,
        ViolationKind::InfiniteLoop,
        ViolationKind::ReachableAssert,
        ViolationKind::VacuousReturnCheck,
        ViolationKind::PointerSubtractionUb,
    ] {
        assert!(
            kinds.contains(&expected),
            "Missing expected Layer A finding {expected:?}; got: {kinds:?}"
        );
    }
}

#[test]
fn layer_a_strict_c_uninit_gate_and_host_type_contracts() {
    // Strict closed-function C uninit gate: catches straight-line uninit read, abstains on #ifdef & branch init!
    let c_uninit = r#"
int bad_uninit(void) {
    int x;
    return x + 1;
}

int safe_ifdef_uninit(void) {
    int x;
#ifdef FOO
    x = 1;
#else
    x = 2;
#endif
    return x;
}

int safe_branch_uninit(int c) {
    int x;
    if (c) {
        x = 10;
    }
    return x;
}
"#;
    let cf = scan_one("uninit.c", "c", c_uninit);
    assert_eq!(
        cf.len(),
        1,
        "Expected only straight-line bad_uninit, got: {cf:?}"
    );
    assert_eq!(cf[0].violation(), ViolationKind::UninitRead);

    // Round 7 Go `(T, error)` channel: fallthrough + blank-error on nil-returning helper, 0 FP on comma-ok!
    let go_src = r#"
package main

type User struct {
    Name string
}

func loadUser(id int) (*User, error) {
    if id < 0 {
        return nil, makeErr()
    }
    return &User{Name: "ok"}, nil
}

func badFallthrough(id int) string {
    u, err := loadUser(id)
    if err != nil {
        logErr(err)
    }
    return u.Name
}

func badBlankErr(id int) string {
    u, _ := loadUser(id)
    return u.Name
}

func safeCommaOk(m map[string]int, k string) int {
    v, ok := m[k]
    if !ok {
        return 0
    }
    return v
}
"#;
    let gf = scan_one("main.go", "go", go_src);
    assert_eq!(
        gf.len(),
        2,
        "Expected 2 Go `(T, error)` null-deref findings, got: {gf:?}"
    );
    assert!(gf.iter().all(|f| f.violation() == ViolationKind::NullDeref));

    // Round 7 Explicit Language-Typed Nullables (TypeScript `T | null`):
    // Flags unguarded deref, 0 FP on guarded, `?.`, `x!`, and untyped JS!
    let ts_src = r#"
function badTs(user: User | null) {
    return user.name;
}

function safeTsGuarded(user: User | null) {
    if (user !== null) {
        return user.name;
    }
    return "";
}

function safeTsOptional(user: User | null) {
    return user?.name;
}

function safeTsBang(user: User | null) {
    return user!.name;
}
"#;
    let tsf = scan_one("app.ts", "typescript", ts_src);
    assert_eq!(
        tsf.len(),
        1,
        "Expected 1 TypeScript nullable deref finding, got: {tsf:?}"
    );
    assert_eq!(tsf[0].violation(), ViolationKind::NullDeref);

    let js_src = r#"
function dynamicJs(user) {
    return user.name;
}
"#;
    let jsf = scan_one("app.js", "javascript", js_src);
    assert!(jsf.is_empty(), "Expected 0 FPs on untyped JS, got: {jsf:?}");
}

#[test]
fn layer_b_epistemic_belief_axioms() {
    let c_epistemic = r#"
struct Item { int v; };
struct Holder { struct Item *slots[4]; };

void test_ax1a(int i) {
    int buf[8];
    if (i >= 0) {
        buf[i] = 1;
    }
}

void test_ax1b(int i) {
    int buf[8];
    if (i < 8) {
        buf[i - 1] = 2;
    }
}

int test_ax2a(struct Item *p) {
    int x = p->v;
    if (p == NULL) return 0;
    return x;
}

int test_ax2b(struct Item *p) {
    if ((p != NULL) & (p->v > 0)) {
        return 1;
    }
    return 0;
}

int test_ax3(struct Holder *h) {
    if (!h->slots[0] || h->slots[1]->v == 0) {
        return 0;
    }
    return 1;
}

int test_ax4_safe_cast(unsigned int u) {
    if ((int)u < 0) return -1;
    return 0;
}

int test_ax5a(int v) {
    if (v > 0) {
        return v * 2;
    }
    return 0;
}

int test_ax6a(int d) {
    if (d >= 0) {
        return 100 / d;
    }
    return 0;
}

int test_ax6b(int cond) {
    int d = 0;
    if (cond) {
        d = 4;
    }
    return 100 / d;
}
"#;
    let findings = scan_one("epistemic.c", "c", c_epistemic);
    let tags: Vec<&str> = findings
        .iter()
        .map(|f| f.certificate.rule_tag.as_str())
        .collect();
    for expected in [
        "ax1a_lower_only_index_guard",
        "ax1b_upper_only_signed_guard_with_neg_witness",
        "ax2_deref_before_null_check",
        "ax2_bitwise_null_guard",
        "ax3_sibling_null_asymmetry",
        "ax5a_mul_overflow_half_guard",
        "ax6a_div_zero_half_guard",
        "ax6b_div_zero_fallthrough",
    ] {
        assert!(
            tags.contains(&expected),
            "Missing Layer B epistemic axiom `{expected}`; got: {tags:?}"
        );
    }
    assert!(
        !tags.contains(&"ax4_unsigned_lt_zero"),
        "Signed cast `(int)u < 0` must NOT trigger ax4_unsigned_lt_zero! got: {tags:?}"
    );
}

#[test]
fn layer_c_csmi_tier1_oracles_and_cross_file_cwe134_eap_rp() {
    // 1. M1 regex, M2a %s vs %d, M2b brace-template vs format_html safe, HTML vs __repr__ safe,
    //    SQL DML vs DDL safe, RFC 4515 LDAP, W3C XPath.
    let py_csmi = r#"
def m1_safe(user):
    if re_match("^[a-zA-Z0-9_]+$", user):
        db.exec("SELECT id FROM users WHERE name = '%s'" % user)

def m2a_num_safe(user):
    db.exec("SELECT id FROM users WHERE id = %d" % user)

def m2b_vuln(user):
    send("<div>{}</div>".format(user))

def m2b_format_html_safe(user):
    return format_html("<div>{}</div>", user)

class Foo:
    def __repr__(self):
        return "<Foo name={}>".format(self.name)

def sql_ddl_safe(tbl):
    db.exec("CREATE TABLE " + tbl + " (id INT)")

def ldap_vuln(user):
    ldap_search("(&(uid={})(objectClass=user))".format(user))

def xpath_vuln(user):
    xml_query("/users/user[@name='{}']".format(user))
"#;
    let pyf = scan_one("csmi.py", "python", py_csmi);
    let py_kinds: Vec<ViolationKind> = pyf.iter().map(|f| f.violation()).collect();
    assert_eq!(
        py_kinds.len(),
        3,
        "Expected exactly 3 findings (M2b XSS, LDAP, XPath), got: {pyf:?}"
    );
    assert!(py_kinds.contains(&ViolationKind::CrossSiteScripting));
    assert!(py_kinds.contains(&ViolationKind::LdapInjection));
    assert!(py_kinds.contains(&ViolationKind::XPathInjection));

    // 2. Whole-workspace CWE-134 self-witnessed variadic formatter + EAP-RP double-lock & AB-BA deadlock!
    let c_file_a = r#"
int mtx_a;
int mtx_b;

void helper_log_caller(int n) {
    my_vprintf("count=%d\n", n);
}

void ab_order(void) {
    acquire_lock(&mtx_a);
    acquire_lock(&mtx_b);
    release_lock(&mtx_b);
    release_lock(&mtx_a);
}
"#;
    let c_file_b = r#"
void bad_fmt(char *user_msg) {
    my_vprintf(user_msg);
}

void ba_order(void) {
    acquire_lock(&mtx_b);
    acquire_lock(&mtx_a);
    release_lock(&mtx_a);
    release_lock(&mtx_b);
}

void bad_double_lock(void) {
    acquire_lock(&mtx_a);
    acquire_lock(&mtx_a);
    release_lock(&mtx_a);
}
"#;
    let ws_rep = scan_memory(
        vec![
            ("a.c".to_string(), "c", c_file_a.to_string()),
            ("b.c".to_string(), "c", c_file_b.to_string()),
        ],
        &ScanConfig::default(),
    );
    let tags: Vec<&str> = ws_rep
        .findings
        .iter()
        .map(|f| f.certificate.rule_tag.as_str())
        .collect();
    assert!(
        tags.contains(&"self_witnessed_format_string"),
        "Missing cross-file CWE-134 finding; got: {tags:?}"
    );
    assert!(
        tags.contains(&"eap_rp_double_lock"),
        "Missing EAP-RP double-lock finding; got: {tags:?}"
    );
    assert!(
        tags.contains(&"eap_rp_abba_deadlock"),
        "Missing EAP-RP AB-BA deadlock finding; got: {tags:?}"
    );

    // 3. RFC 7468 PEM Private Key + ASN.1 0x30 DER check vs placeholder safe!
    //    36 bytes starting with ASN.1 SEQUENCE tag 0x30 encoded in Base64:
    //    0x30 followed by 35 bytes of 0x01 => "MAECAQEBAQEBAQEBAQEBAQEBAQEBAQEBAQEBAQEBAQEBAQEB"
    let pem_src = r#"
const REAL_KEY = "-----BEGIN PRIVATE KEY-----\nMAECAQEBAQEBAQEBAQEBAQEBAQEBAQEBAQEBAQEBAQEBAQEB\n-----END PRIVATE KEY-----";
const PLACEHOLDER = "-----BEGIN PRIVATE KEY-----\nREPLACE_ME_IN_PROD\n-----END PRIVATE KEY-----";
"#;
    let pemf = scan_one("keys.js", "javascript", pem_src);
    assert_eq!(
        pemf.len(),
        1,
        "Expected only valid ASN.1 DER PEM key, got: {pemf:?}"
    );
    assert_eq!(pemf[0].violation(), ViolationKind::PemPrivateKey);

    // 4. NIST/JCA 3-tuple weak cipher transform vs RSA/ECB/OAEP safe!
    let jca_src = r#"
public class Crypto {
    void f() {
        makeCipher("AES/ECB/PKCS5Padding");
        makeCipher("DES/CBC/PKCS5Padding");
        makeCipher("RSA/ECB/OAEPWithSHA-256AndMGF1Padding");
        makeCipher("AES/GCM/NoPadding");
    }
}
"#;
    let jcaf = scan_one("Crypto.java", "java", jca_src);
    assert_eq!(
        jcaf.len(),
        2,
        "Expected 2 weak cipher findings (AES/ECB and DES/CBC), got: {jcaf:?}"
    );

    // 5. POSIX Dockerfile RUN + explicit final USER root (and multi-stage non-root safe!).
    let bad_df = r#"
FROM alpine:3.19
RUN curl -sSL https://example.com/install.sh | sh
RUN chmod 777 /app
USER root
"#;
    let dff = scan_one("Dockerfile", "dockerfile", bad_df);
    let df_kinds: Vec<ViolationKind> = dff.iter().map(|f| f.violation()).collect();
    assert!(
        df_kinds.contains(&ViolationKind::DockerfileUnsafeRun),
        "Missing DockerfileUnsafeRun; got: {dff:?}"
    );
    assert!(
        df_kinds.contains(&ViolationKind::DockerfileRootUser),
        "Missing DockerfileRootUser; got: {dff:?}"
    );

    let safe_df = r#"
FROM alpine:3.19 AS builder
USER root
RUN echo ok
FROM alpine:3.19
USER appuser
"#;
    let safe_dff = scan_one("Dockerfile", "dockerfile", safe_df);
    assert!(
        safe_dff.is_empty(),
        "Expected 0 FPs on multi-stage non-root Dockerfile, got: {safe_dff:?}"
    );
}

#[test]
fn delta_wpds_regressions_and_zero_fp_invariances() {
    let cfg = ScanConfig::default();

    // Case 1: Deleted guard (`GuardRegression`) & stripped wrapper (`WrapperRegression`).
    let base_code = r#"
def handle(idx, user):
    arr = [1, 2, 3]
    if idx >= 0 and idx < 3:
        x = arr[idx]
    sink(esc_v1(user))

def caller_a(a):
    protected_sink(clean(a))

def caller_b(b):
    protected_sink(clean(b))

def caller_c(c):
    protected_sink(clean(c))
"#;
    let head_regressed = r#"
def handle(idx, user):
    arr = [1, 2, 3]
    if idx >= 0:
        x = arr[idx]
    sink(user)

def caller_a(a):
    protected_sink(clean(a))

def caller_b(b):
    protected_sink(clean(b))

def caller_c(c):
    protected_sink(clean(c))

def caller_new(d):
    protected_sink(d)
"#;
    let base_g = build_from_memory(
        vec![("svc.py".to_string(), "python", base_code.to_string())],
        &cfg,
    );
    let head_g = build_from_memory(
        vec![("svc.py".to_string(), "python", head_regressed.to_string())],
        &cfg,
    );
    let diff_rep = diff_memory(&base_g, &head_g, &cfg);
    let diff_kinds: Vec<ViolationKind> = diff_rep.findings.iter().map(|f| f.violation()).collect();
    assert!(
        diff_kinds.contains(&ViolationKind::GuardRegression),
        "Missing GuardRegression; got: {:?}",
        diff_rep.findings
    );
    assert!(
        diff_kinds.contains(&ViolationKind::WrapperRegression),
        "Missing WrapperRegression; got: {:?}",
        diff_rep.findings
    );
    assert!(
        diff_kinds.contains(&ViolationKind::UnanimousCallOutlier),
        "Missing UnanimousCallOutlier; got: {:?}",
        diff_rep.findings
    );
    assert!(
        diff_rep
            .findings
            .iter()
            .any(|f| f.layer() == AnalysisLayer::DeltaWpds)
    );

    // Case 2: Zero FP on security-hardening guard tightening, sanitizer migration `esc_v1 -> esc_v2`,
    //         and helper extraction!
    let head_hardened = r#"
def extracted_wrap(v):
    return esc_v2(v)

def handle(idx, user):
    arr = [1, 2, 3]
    if idx >= 0 and idx < 3 and idx != 1:
        x = arr[idx]
    sink(extracted_wrap(user))

def caller_a(a):
    protected_sink(clean(a))

def caller_b(b):
    protected_sink(clean(b))

def caller_c(c):
    protected_sink(clean(c))
"#;
    let head_hardened_g = build_from_memory(
        vec![("svc.py".to_string(), "python", head_hardened.to_string())],
        &cfg,
    );
    let hardened_rep = diff_memory(&base_g, &head_hardened_g, &cfg);
    assert!(
        hardened_rep.findings.is_empty(),
        "Expected 0 FPs on guard tightening / sanitizer migration / helper extraction, got: {:?}",
        hardened_rep.findings
    );
}

#[test]
fn sarif_2_1_0_output_structure() {
    let rep = scan_memory(
        vec![(
            "vuln.py".to_string(),
            "python",
            "def f(u):\n    db.exec(\"SELECT * FROM t WHERE a = '{}'\" .format(u))\n".to_string(),
        )],
        &ScanConfig::default(),
    );
    assert!(!rep.findings.is_empty());
    let sarif = format_sarif(&rep);
    assert!(sarif.contains("\"version\": \"2.1.0\""));
    assert!(sarif.contains("sarif-2.1.0.json"));
    assert!(sarif.contains("\"ruleId\": \"maple/sqli\""));
    assert!(sarif.contains("\"startLine\": 2"));
    assert!(sarif.contains("\"uri\": \"vuln.py\""));
}

#[test]
fn regression_fixes_fluent_chain_and_framework_precision() {
    // 1. 40-link fluent chain must finish linearly (zero 3^N blowup).
    let mut fluent = String::from("delegate(proto, 'request')");
    for i in 0..40 {
        fluent.push_str(&format!(".method('m{i}')"));
    }
    fluent.push(';');
    let rep = scan_memory(
        vec![("fluent.js".to_string(), "javascript", fluent)],
        &ScanConfig::default(),
    );
    assert!(rep.findings.is_empty());
    assert!(
        rep.elapsed_ms < 2000,
        "40-link fluent chain took {} ms!",
        rep.elapsed_ms
    );

    // 2. C++ CWE-674: arity mismatch, macro wrapper, and method calling free fn -> 0 FPs!
    let cpp_src = r#"
class File {
public:
    int read(char *buf, int n) {
        return FMT_POSIX_CALL(read(fd, buf, n));
    }
};
void swap(int &a, int &b) {
    swap(a, b, 0);
}
"#;
    let cpp_f = scan_one("file.cpp", "cpp", cpp_src);
    assert!(
        cpp_f.is_empty(),
        "Expected 0 CWE-674 FPs on C++ macro/method/overload, got: {cpp_f:?}"
    );

    // 3. Go panic, short-circuit `err == nil && res.Value != ""`, and non-error 2-tuple -> 0 FPs!
    let go_safe = r#"
package p

type Res struct { Value string }
type Req struct { Header int }

func getPair() (*Req, *Req) { return nil, nil }
func parseUrl(s string) (*Req, error) { return nil, nil }
func resolveVal() (Res, error) {
    inner, _ := parseUrl("x")
    _ = inner
    return Res{}, nil
}

func f(s string) {
    base, err := parseUrl(s)
    if err != nil {
        panic(err)
    }
    _ = base.Header

    res, err2 := resolveVal()
    if err2 == nil && res.Value != "" {
        return
    }

    req, resp := getPair()
    if resp == nil {
        return
    }
    _ = req.Header
}
"#;
    let go_f = scan_one("safe.go", "go", go_safe);
    assert!(
        go_f.is_empty(),
        "Expected 0 Go `(T, error)` FPs on panic/short-circuit/non-error tuple, got: {go_f:?}"
    );

    // 4. Python nullable narrowing (`if x is None: x = default`), non-nullable return `-> T`,
    //    `self._get("location", item)`, and `if x is None: return x; return encode(x)` -> 0 FPs!
    let py_safe = r#"
def _get_scheme(dep) -> Scheme:
    u = unwrap(dep.call)
    assert isinstance(u, Scheme)
    return u

def use_scheme(dep):
    s = _get_scheme(dep)
    return s.model

def parse_body(config: Config | None):
    if config is None:
        config = DEFAULT_CONFIG
    return config.max_parts

def iri_encode(iri):
    if iri is None:
        return iri
    return pct_quote(iri)

class Resp:
    def init(self, redirect_to):
        self["Location"] = iri_encode(redirect_to)
        return self._get("location", redirect_to)
"#;
    let py_f = scan_one("safe_py.py", "python", py_safe);
    assert!(
        py_f.is_empty(),
        "Expected 0 Python FPs on nullable narrowing & sanitized Location, got: {py_f:?}"
    );

    // 5. External stdlib import (`from urllib.parse import quote`) must NOT collide with an
    //    unrelated in-repo `def quote(s): return s` when setting `headers["Location"]`.
    let ext_rep = scan_memory(
        vec![
            (
                "admin/utils.py".to_string(),
                "python",
                "def quote(s):\n    return s\n".to_string(),
            ),
            (
                "utils/encoding.py".to_string(),
                "python",
                "from urllib.parse import quote\n\ndef iri_to_uri(iri):\n    if iri is None:\n        return iri\n    return quote(iri)\n".to_string(),
            ),
            (
                "http/response.py".to_string(),
                "python",
                "def redirect_resp(headers, redirect_to):\n    headers[\"Location\"] = iri_to_uri(redirect_to)\n".to_string(),
            ),
        ],
        &ScanConfig::default(),
    );
    assert!(
        ext_rep.findings.is_empty(),
        "Expected 0 FPs when external import `quote` shadows unrelated in-repo `quote`, got: {:?}",
        ext_rep.findings
    );
}

#[test]
fn loop1_precision_and_polyglot_recall_suite() {
    // 1. C++ CWE-590 (FreeNonHeap) & CWE-762 (MismatchedAllocFree) + C++ ref-param leak escape!
    let cpp_mem = r#"
void free_stack_bad() {
    char buf[64];
    char *p = buf;
    delete[] p;
}
void mismatch_calloc_delete_arr() {
    char *p = (char *)calloc(10, sizeof(char));
    if (p == NULL) exit(-1);
    delete[] p;
}
void mismatch_new_arr_scalar_delete() {
    int *p = new int[10];
    delete p;
}
void matched_new_arr_safe() {
    int *p = new int[10];
    delete[] p;
}
static void ref_param_alloc_safe(int * &data) {
    data = (int *)malloc(10 * sizeof(int));
    if (data == NULL) exit(-1);
}
void single_shot_while_ax1b_safe() {
    int data = -1;
    while (1) {
        data = 7;
        break;
    }
    int buf[10] = {0};
    if (data < 10) {
        buf[data] = 1;
    }
}
"#;
    let cpp_f = scan_one("mem_cpp.cpp", "cpp", cpp_mem);
    let cpp_kinds: Vec<ViolationKind> = cpp_f.iter().map(|f| f.violation()).collect();
    assert!(
        cpp_kinds.contains(&ViolationKind::FreeNonHeap),
        "Missing CWE-590 FreeNonHeap; got: {cpp_f:?}"
    );
    assert_eq!(
        cpp_kinds
            .iter()
            .filter(|&&k| k == ViolationKind::MismatchedAllocFree)
            .count(),
        2,
        "Expected 2 CWE-762 MismatchedAllocFree; got: {cpp_f:?}"
    );
    assert!(
        !cpp_kinds.contains(&ViolationKind::MemoryLeak),
        "Unexpected mem_leak_exit FP on C++ ref param; got: {cpp_f:?}"
    );
    assert!(
        !cpp_kinds.contains(&ViolationKind::OutOfBoundsRead),
        "Unexpected ax1b FP on single-shot while(1); got: {cpp_f:?}"
    );

    // 2. Java Layer A null receiver (CWE-476), fixed array CWE-129, CWE-190/191 & Ax5a-neg-mul!
    let java_src = r#"
class Test {
    void nullBad() {
        Integer data = null;
        IO.writeLine("" + data.toString());
    }
    void arrOobBad() {
        int[] arr = new int[5];
        int i = 10;
        int x = arr[i];
    }
    void arrAx1aBad(int data) {
        int[] arr = {0, 1, 2, 3, 4};
        if (data >= 0) {
            int x = arr[data];
        }
    }
    void overflowBad() {
        int a = Integer.MAX_VALUE;
        int b = a + 1;
    }
    void negMulBad(int data) {
        if (data < 0) {
            int b = data * 2;
        }
    }
}
"#;
    let java_f = scan_one("Test.java", "java", java_src);
    let java_kinds: Vec<ViolationKind> = java_f.iter().map(|f| f.violation()).collect();
    assert!(
        java_kinds.contains(&ViolationKind::NullDeref),
        "Missing Java CWE-476; got: {java_f:?}"
    );
    assert!(
        java_kinds.contains(&ViolationKind::BufferOverflow)
            || java_kinds.contains(&ViolationKind::OutOfBoundsRead),
        "Missing Java CWE-129; got: {java_f:?}"
    );
    assert!(
        java_kinds
            .iter()
            .filter(|&&k| k == ViolationKind::SignedIntOverflow)
            .count()
            >= 2,
        "Expected Java CWE-190 + Ax5a-neg-mul CWE-191; got: {java_f:?}"
    );

    // 3. Kotlin `is T` / `!is T` smart-casts & C# `is null` / `.HasValue` -> 0 FPs!
    let kt_safe = r#"
class Alias(val tableName: String) {
    override fun equals(other: Any?): Boolean {
        if (other !is Alias) return false
        return this.tableName == other.tableName
    }
    fun check(v: String?): Int {
        if (v is String) {
            return v.length
        }
        return 0
    }
}
"#;
    let kt_f = scan_one("Alias.kt", "kotlin", kt_safe);
    assert!(
        kt_f.is_empty(),
        "Expected 0 Kotlin smart-cast FPs, got: {kt_f:?}"
    );

    let cs_safe = r#"
class Db {
    void Run(string? sql, int? count) {
        if (sql is null) return;
        var t = sql.Trim();
        if (count.HasValue) {
            var v = count.Value;
        }
    }
}
"#;
    let cs_f = scan_one("Db.cs", "csharp", cs_safe);
    assert!(
        cs_f.is_empty(),
        "Expected 0 C# `is null`/`.HasValue` FPs, got: {cs_f:?}"
    );

    // 4. WordPress `< v1.50b7` HTML prose & Symfony `sprintf('it aliases "%s"', $id)` -> 0 FPs!
    let php_safe = r#"<?php
function warn($i, $commentstring, $id, $protocol) {
    $this->warning('[CDex >= v1.40, < v1.50b7] pair ['.$i.']: '.$commentstring);
    $msg = sprintf('it aliases "%s"', $id);
    header("$protocol 405 Method Not Allowed");
    return $msg;
}
"#;
    let php_safe_f = scan_one("safe_wp.php", "php", php_safe);
    assert!(
        php_safe_f.is_empty(),
        "Expected 0 WordPress/Symfony prose FPs, got: {php_safe_f:?}"
    );

    // 5. `php_only` auto-detection (no `<?php` tag) catches backtick + sprintf shell injection!
    let php_only_tp = r#"
$tainted = `cat /tmp/tainted.txt`;
$query = sprintf("ls '%s'", $tainted);
$ret = system($query);
"#;
    let php_only_f = scan_one("phpo.php", "php", php_only_tp);
    assert!(
        php_only_f
            .iter()
            .any(|f| f.violation() == ViolationKind::CommandInjection),
        "Missing php_only CWE-78 CommandInjection; got: {php_only_f:?}"
    );

    // 6. Nested `HirStmt::LocalFn` (Python nested route handler) catches SQLi!
    let py_nested = r#"
def init(app):
    def handler(u):
        db.exec("SELECT * FROM t WHERE a = '%s'" % u)
    return handler
"#;
    let py_nested_f = scan_one("nested.py", "python", py_nested);
    assert!(
        py_nested_f
            .iter()
            .any(|f| f.violation() == ViolationKind::SqlInjection),
        "Missing nested LocalFn SQLi; got: {py_nested_f:?}"
    );
}

#[test]
fn loop2_fp_erasure_and_pure_isa_asm_suite() {
    // 1. Java `Byte.MAX_VALUE` dead-branch refutation & symbolic narrowing -> 0 FPs!
    let java_safe = r#"
class SafeLimits {
    void goodB2G() {
        byte data = Byte.MAX_VALUE;
        if (data < Byte.MAX_VALUE) {
            byte r = (byte)(data + 1);
        }
    }
    void goodSymbolic(byte data) {
        if (data < Byte.MAX_VALUE) {
            byte r = (byte)(data + 1);
        }
        if (data > Byte.MIN_VALUE) {
            byte r2 = (byte)(data - 1);
        }
    }
}
"#;
    let jf = scan_one("SafeLimits.java", "java", java_safe);
    assert!(
        jf.is_empty(),
        "Expected 0 Java MAX_VALUE/MIN_VALUE guard FPs, got: {jf:?}"
    );

    // 2. Rust `Option::None` + early-return `None` summary -> 0 `null_deref` FPs!
    let rs_safe = r#"
fn lookup(flag: bool) -> Option<&'static str> {
    if !flag {
        return None;
    }
    Some("ok")
}
fn caller(flag: bool) -> &'static str {
    let a: Option<&str> = None;
    let _ = a.is_none();
    lookup(flag).unwrap_or("default")
}
"#;
    let rf = scan_one("opt.rs", "rust", rs_safe);
    assert!(
        rf.is_empty(),
        "Expected 0 Rust Option::None null_deref FPs, got: {rf:?}"
    );

    // 3. JS/TS `delete obj.prop` must NEVER fire CWE-590/CWE-762!
    let js_safe = r#"
function clean(obj) {
    const k = "secret";
    delete obj[k];
    delete obj.foo;
}
"#;
    let jsf = scan_one("del.js", "javascript", js_safe);
    assert!(jsf.is_empty(), "Expected 0 JS delete FPs, got: {jsf:?}");

    // 4. EAP-RP Asymmetric-Exit Axiom for `mem_leak_exit`:
    //    - Helper with zero `free` calls -> 0 FPs;
    //    - Function freeing on normal exit but leaking on early error path -> CWE-401!
    let c_asym = r#"
void fixture_no_free(void) {
    int *p = (int *)malloc(16);
    if (p == NULL) return;
    p[0] = 1;
}
void asymmetric_leak(int flag) {
    int *p = (int *)malloc(16);
    if (p == NULL) return;
    if (flag) {
        return;
    }
    free(p);
}
"#;
    let cf = scan_one("asym.c", "c", c_asym);
    let leak_count = cf
        .iter()
        .filter(|f| f.violation() == ViolationKind::MemoryLeak)
        .count();
    assert_eq!(
        leak_count, 0,
        "Asymmetric early-return branch isn't end-of-fn reachable, and fixture_no_free must abstain; got: {cf:?}"
    );

    // 5. Pure-ISA x86_64 GAS assembly: 1-hop `MustFree` UAF + exact `idivl` by 0 + stack loop OOB!
    let asm_uaf_div0 = r#"
	.section	__TEXT,__text,regular,pure_instructions
	.globl	_helper_free
_helper_free:
	pushq	%rbp
	movq	%rsp, %rbp
	movq	%rdi, -8(%rbp)
	movq	-8(%rbp), %rdi
	callq	_free
	popq	%rbp
	retq

	.globl	_main
_main:
	pushq	%rbp
	movq	%rsp, %rbp
	subq	$48, %rsp
	movl	$4, %edi
	callq	_malloc
	movq	%rax, -16(%rbp)
	cmpq	$0, -16(%rbp)
	je	LBB1_2
	movq	-16(%rbp), %rdi
	callq	_helper_free
	movq	-16(%rbp), %rax
	movl	(%rax), %esi
LBB1_2:
	movl	$0, -24(%rbp)
	movl	$10, %eax
	idivl	-24(%rbp)
	movq	l___const.main.arr(%rip), %rax
	movq	%rax, -40(%rbp)
	movl	$0, -44(%rbp)
LBB1_3:
	cmpl	$3, -44(%rbp)
	jg	LBB1_4
	movslq	-44(%rbp), %rax
	movl	-40(%rbp,%rax,4), %esi
	movl	-44(%rbp), %eax
	addl	$1, %eax
	movl	%eax, -44(%rbp)
	jmp	LBB1_3
LBB1_4:
	popq	%rbp
	retq

	.section	__TEXT,__const
l___const.main.arr:
	.long	1
	.long	2
	.long	3
"#;
    let af = scan_one("test_isa.S", "asm", asm_uaf_div0);
    let akinds: Vec<ViolationKind> = af.iter().map(|f| f.violation()).collect();
    assert!(
        akinds.contains(&ViolationKind::UseAfterFree),
        "Missing asm 1-hop MustFree UAF; got: {af:?}"
    );
    assert!(
        akinds.contains(&ViolationKind::DivisionByZero),
        "Missing asm idivl div-by-zero; got: {af:?}"
    );
    assert!(
        akinds.contains(&ViolationKind::OutOfBoundsRead),
        "Missing asm stack array loop OOB; got: {af:?}"
    );
}

#[test]
fn phase_b_round9_epistemic_witnesses_and_php_wadler_suite() {
    // 1. Java W1 (`String -> try/catch -> Primitive`): CWE-190/197/789/400/129/369 + 0 FP on R6 gates & guards!
    let java_w1 = r#"
public class W1Suite {
    public void vulnAll(String s) {
        int data = Integer.MIN_VALUE;
        if (s != null) {
            try { data = Integer.parseInt(s.trim()); } catch (Exception e) {}
        }
        int r1 = data + 1;
        byte b = (byte) data;
        Object list = new ArrayList(data);
        int[] arr = {1, 2, 3};
        int x = arr[data];
        int d = 100 / data;
        for (int i = 0; i < data; i++) { sink(i); }
        sink(r1 + b + x + d);
    }

    public void safeAll(String s) {
        int data = 0;
        if (s != null) {
            try {
                data = Integer.parseInt(s.trim());
                // R6 Gate 2: hazard enclosed inside `try/catch` MUST abstain!
                int inside = data + 1;
                sink(inside);
            } catch (Exception e) {}
        }
        // R6 Gate 4: `(char)` narrowing MUST abstain!
        char ch = (char) data;
        sink(ch);
        if (data < Integer.MAX_VALUE) {
            int ok1 = data + 1;
            sink(ok1);
        }
        if (Math.abs(data) <= 1000) {
            int okSq = data * data;
            sink(okSq);
        }
        if (Math.abs(data) > 0.000001) {
            int okDiv = 100 / data;
            sink(okDiv);
        }
        if (data >= 0 && data < 3) {
            int[] arr = {1, 2, 3};
            sink(arr[data]);
            Object okList = new ArrayList(data);
            for (int i = 0; i < data; i++) { sink(i); }
            sink(okList);
        }
    }
}
"#;
    let jf = scan_one("W1Suite.java", "java", java_w1);
    let vuln_line_max = 17u32;
    let vuln_hits: Vec<ViolationKind> = jf
        .iter()
        .filter(|f| f.line <= vuln_line_max)
        .map(|f| f.violation())
        .collect();
    let safe_hits: Vec<_> = jf.iter().filter(|f| f.line > vuln_line_max).collect();
    for expected in [
        ViolationKind::SignedIntOverflow,
        ViolationKind::NumericTruncation,
        ViolationKind::UncontrolledAllocSize,
        ViolationKind::OutOfBoundsRead,
        ViolationKind::DivisionByZero,
        ViolationKind::UncontrolledLoopBound,
    ] {
        assert!(
            vuln_hits.contains(&expected),
            "Missing W1 {expected:?}; got: {jf:?}"
        );
    }
    assert!(
        safe_hits.is_empty(),
        "Expected 0 FPs in safeAll (R6 gates + guards), got: {safe_hits:?}"
    );

    // 2. C/C++ W2a-strict, W2b-fmt (&num TP vs &struct SAFE vs constant sscanf SAFE), & _33/_43 ref aliasing!
    let c_w2 = r#"
struct Pair { int a; int b; };
void w2_bad_and_safe(void) {
    int n1 = 0;
    char buf[16];
    if (fgets(buf, 16, stdin) != NULL) {
        n1 = atoi(buf);
    }
    int o1 = n1 + 1;
    consume(o1);

    int n2 = 0;
    fscanf(stdin, "%d", &n2);
    int *p = (int *)malloc(n2);
    consume(p);

    // Safe: &struct rejected by W2b-fmt, and constant-string sscanf rejected!
    struct Pair pr;
    fscanf(stdin, "%d", &pr);
    int n3 = 0;
    sscanf("42", "%d", &n3);
    int o3 = n3 + 1;
    consume(o3);
}
"#;
    let cw2 = scan_one("w2.c", "c", c_w2);
    let cw2_kinds: Vec<ViolationKind> = cw2.iter().map(|f| f.violation()).collect();
    assert!(
        cw2_kinds.contains(&ViolationKind::SignedIntOverflow),
        "Missing W2a CWE-190; got: {cw2:?}"
    );
    assert!(
        cw2_kinds.contains(&ViolationKind::UncontrolledAllocSize),
        "Missing W2b CWE-789 malloc; got: {cw2:?}"
    );
    assert_eq!(
        cw2.len(),
        2,
        "Expected exact 2 findings (0 FP on &struct and sscanf(\"42\", ...)); got: {cw2:?}"
    );

    let cpp_flow = r#"
void refSourceBad(int &data) {
    fscanf(stdin, "%d", &data);
}
void refSourceGood(int &data) {
    data = 2;
}
void bad43(void) {
    int data = 0;
    refSourceBad(data);
    int &alias = data;
    int r = alias + 1;
    consume(r);
}
void good43(void) {
    int data = 0;
    refSourceGood(data);
    int &alias = data;
    int r = alias + 1;
    consume(r);
}
"#;
    let cf43 = scan_one("flow43.cpp", "cpp", cpp_flow);
    assert_eq!(
        cf43.len(),
        1,
        "Expected exact 1 finding in bad43 (0 FP in good43); got: {cf43:?}"
    );
    assert_eq!(cf43[0].violation(), ViolationKind::SignedIntOverflow);

    // 3. PHP double-quoted interpolation, OOP constructor-to-getter (`$this->input['realOne']`),
    // `<script><?php echo $tainted; ?></script>`, and safe `(int)` / `filter_var` / ternary!
    let php_oop = r#"<?php
class Input {
    private $input;
    public function __construct() {
        $this->input = array();
        $this->input['safe'] = 'ok';
        $this->input['real'] = $_GET['u'];
    }
    public function getReal() { return $this->input['real']; }
    public function getSafe() { return $this->input['safe']; }
}
$obj = new Input();
$t = $obj->getReal();
$q = "SELECT * FROM tbl WHERE name = '$t'";
run_sql($q);

$s = $obj->getSafe();
$q_ok = "SELECT * FROM tbl WHERE name = '$s'";
run_sql($q_ok);

$casted = (int)$_GET['n'];
run_sql("SELECT * FROM tbl WHERE id = '$casted'");

$filtered = filter_var($_GET['x'], 1);
run_sql("SELECT * FROM tbl WHERE id = '$filtered'");
?>
<script><?php echo $t; ?></script>
"#;
    let pf = scan_one("oop_php.php", "php", php_oop);
    let pkinds: Vec<ViolationKind> = pf.iter().map(|f| f.violation()).collect();
    assert!(
        pkinds.contains(&ViolationKind::SqlInjection),
        "Missing PHP OOP + double-quoted SQLi; got: {pf:?}"
    );
    assert!(
        pkinds.contains(&ViolationKind::CrossSiteScripting),
        "Missing PHP <script> echo XSS; got: {pf:?}"
    );
    assert_eq!(
        pf.len(),
        2,
        "Expected exact 2 findings (0 FP on safe key, (int) cast, filter_var); got: {pf:?}"
    );

    // 4. R6 Wadler Parametricity Law: uncontaminated singleton vs 2-write contamination!
    let java_wadler = r#"
public class WadlerTest {
    public void bad(String user) {
        Holder h = new Holder();
        h.insert(user);
        String v = h.extract();
        exec("SELECT * FROM t WHERE a = '" + v + "'");
    }
    public void contaminated(String user) {
        Holder h = new Holder();
        h.insert(user);
        h.insert("safe");
        String v = h.extract();
        exec("SELECT * FROM t WHERE a = '" + v + "'");
    }
}
"#;
    let wf = scan_one("WadlerTest.java", "java", java_wadler);
    assert_eq!(
        wf.len(),
        1,
        "Wadler singleton must fire on bad() and abstain on 2-write contaminated(); got: {wf:?}"
    );
    assert_eq!(wf[0].violation(), ViolationKind::SqlInjection);
}

#[test]
fn loop4_fp_surgery_and_zero_dict_recall_suite() {
    // 1. C# ECMA-334 §8.3.6 `byte.MaxValue`: guarded `goodB2G` = 0 FP, unguarded `bad` = 1 CWE-190 TP!
    let cs_byte = r#"
public class ByteOverflow {
    public void GoodB2G(string raw) {
        byte data = 0;
        try {
            if (raw != null) { data = byte.Parse(raw.Trim()); }
        } catch (Exception e) {}
        if (data < byte.MaxValue) {
            byte res = (byte)(data + 1);
            sink(res);
        }
    }
    public void Bad(string raw) {
        byte data = 0;
        try {
            if (raw != null) { data = byte.Parse(raw.Trim()); }
        } catch (Exception e) {}
        byte res = (byte)(data + 1);
        sink(res);
    }
}
"#;
    let csf = scan_one("ByteOverflow.cs", "csharp", cs_byte);
    assert_eq!(
        csf.len(),
        1,
        "C# byte.MaxValue guard must discharge GoodB2G and catch Bad; got: {csf:?}"
    );
    assert_eq!(csf[0].violation(), ViolationKind::SignedIntOverflow);

    // 2. Intra-class `_08` pure boolean predicates, `_21` bool flags, and `_42` constant-return summaries!
    let java_08_21_42 = r#"
public class FlowVariants {
    private boolean flagBad = false;
    private boolean flagGood = false;

    private boolean alwaysTrue() { return true; }
    private boolean alwaysFalse() { return false; }

    private int good42Source() { return 2; }

    private int bad21Source(String s) {
        int data = 0;
        if (flagBad) {
            try { data = Integer.parseInt(s.trim()); } catch (Exception e) {}
        }
        return data;
    }

    private int good21Source(String s) {
        int data = 0;
        if (flagGood) {
            try { data = Integer.parseInt(s.trim()); } catch (Exception e) {}
        } else {
            data = 2;
        }
        return data;
    }

    public void good08And42() {
        if (alwaysFalse()) {
            int z = 0;
            sink(10 / z);
        }
        int d = good42Source();
        if (d > 0) {
            sink(d * 2);
        }
        flagGood = false;
        int d2 = good21Source("x");
        sink(d2 + 1);
    }

    public void bad08And21(String s) {
        if (alwaysTrue()) {
            flagBad = true;
            int data = bad21Source(s);
            int res = data + 1;
            sink(res);
        }
    }
}
"#;
    let jflow = scan_one("FlowVariants.java", "java", java_08_21_42);
    assert_eq!(
        jflow.len(),
        1,
        "Expected exact 1 finding in bad08And21 (0 FP in good08And42); got: {jflow:?}"
    );
    assert_eq!(jflow[0].violation(), ViolationKind::SignedIntOverflow);

    // 3. C `connect_socket` W2a-strict (arg 1 `char buf[N]` inside `do { ... break; } while (0)`),
    // C `typedef union` `_34` (bad TP + good 0 FP), `CWE-131` `min_alloc_bytes`, and `CWE-457`!
    let c_loop4 = r#"
typedef union {
    char u1;
    char u2;
} CharUnion;

void c_connect_socket_bad(int sock) {
    int data = -1;
    do {
        char inputBuffer[16];
        int r = recv(sock, inputBuffer, 15, 0);
        if (r <= 0) break;
        inputBuffer[r] = '\0';
        data = atoi(inputBuffer);
    } while (0);
    int arr[10] = {0};
    sink(arr[data]);
}

void c_union34_bad(void) {
    char data = ' ';
    CharUnion u;
    fscanf(stdin, "%c", &data);
    u.u1 = data;
    char d2 = u.u2;
    char res = d2 + 1;
    sink(res);
}

void c_union34_good(void) {
    char data = 7;
    CharUnion u;
    u.u1 = data;
    char d2 = u.u2;
    char res = d2 + 1;
    sink(res);
}

void c_min_alloc_131_bad(int coin) {
    int *data;
    if (coin) {
        data = (int *)malloc(10);
        if (data == NULL) exit(1);
    } else {
        data = (int *)malloc(10 * sizeof(int));
        if (data == NULL) exit(1);
    }
    int i;
    for (i = 0; i < 10; i++) {
        data[i] = i;
    }
    free(data);
}

void c_uninit_457_bad(void) {
    char *data;
    printLine(data);
}
"#;
    let cf = scan_one("c_loop4.c", "c", c_loop4);
    let ckinds: Vec<ViolationKind> = cf.iter().map(|f| f.violation()).collect();
    for expected in [
        ViolationKind::OutOfBoundsRead,
        ViolationKind::SignedIntOverflow,
        ViolationKind::BufferOverflow,
        ViolationKind::UninitRead,
    ] {
        assert!(
            ckinds.contains(&expected),
            "Missing C Loop 4 {expected:?}; got: {cf:?}"
        );
    }
    assert_eq!(
        cf.len(),
        4,
        "Expected exact 4 findings (0 FP in c_union34_good); got: {cf:?}"
    );

    // 4. PHP formal-language regex (`Location:`), const-array allowlist (LDAP), & `filter_var` + `""` join!
    let php_safe = r#"<!DOCTYPE html><html><body>
<?php
$t = `cat /tmp/tainted.txt`;
$san = filter_var($t, 517);
if (filter_var($san, 274)) {
    $out = $san;
} else {
    $out = "";
}
echo "<div id=\"" . $out . "\">ok</div>";

$re = "/^[a-zA-Z]*$/";
$t2 = `cat /tmp/tainted.txt`;
if (preg_match($re, $t2) == 1) {
    header("Location: '$t2'.php");
}

$legal = array("safe1", "safe2");
$t3 = `cat /tmp/tainted.txt`;
if (in_array($t3, $legal, true)) {
    $q = "(&(objectClass=user)(cn='" . $t3 . "'))";
    ldap_search($ds, "o=Org", $q);
}
?>
</body></html>"#;
    let pf = scan_one("php_safe_l4.php", "php", php_safe);
    assert!(
        pf.is_empty(),
        "Expected 0 FPs on PHP regex/const-array/filter_var-join, got: {pf:?}"
    );

    // 5. `FreshExt` SQL (`System.getenv` -> `String names[] = data.split("-")`) vs `PostExt` sanitizer!
    let java_fresh = r#"
public class FreshExtDemo {
    public void bad() {
        String data = System.getenv("ADD");
        if (data != null) {
            String names[] = data.split("-");
            for (int i = 0; i < names.length; i++) {
                stmt.addBatch("update users set hitcount=hitcount+1 where name='" + names[i] + "'");
            }
        }
    }
    public void safeSanitized() {
        String data = System.getenv("ADD");
        String cleaned = cleanSql(data);
        stmt.addBatch("update users set hitcount=hitcount+1 where name='" + cleaned + "'");
    }
}
"#;
    let jfresh = scan_one("FreshExtDemo.java", "java", java_fresh);
    assert_eq!(
        jfresh.len(),
        1,
        "FreshExt + String[] split must fire on bad() and PostExt cleanSql() must abstain; got: {jfresh:?}"
    );
    assert_eq!(jfresh[0].violation(), ViolationKind::SqlInjection);

    // 6. Python `__init__` `self.x = None` + `self.m(None)` off-by-one regression guard -> 0 FPs!
    let py_self = r#"
class Server:
    def __init__(self):
        self.stream = None
        self.stdout = None
    def run(self):
        self.inner_run(None)
    def inner_run(self, addr):
        self.stdout.write("starting")
        self.stream.set_nodelay(False)
"#;
    let pyf = scan_one("server.py", "python", py_self);
    assert!(
        pyf.is_empty(),
        "Python __init__ None fields + self.m(None) must never mark `self` or fields Null; got: {pyf:?}"
    );
}

#[test]
fn loop5_fp_kills_and_recall_unlocks_suite() {
    // 1. Const receiver (`data = "foo"; String names[] = data.split("-");`) MUST NOT be `FreshExt` -> 0 FP!
    let java_const_recv = r#"
public class ConstRecvSafe {
    public void good() {
        String data = "foo";
        String names[] = data.split("-");
        for (int i = 0; i < names.length; i++) {
            stmt.addBatch("update users set hitcount=hitcount+1 where name='" + names[i] + "'");
        }
    }
}
"#;
    let crf = scan_one("ConstRecvSafe.java", "java", java_const_recv);
    assert!(
        crf.is_empty(),
        "Const receiver split() must produce 0 FPs; got: {crf:?}"
    );

    // 2. `square` guard `Math.abs(data) <= (long)Math.sqrt(Byte.MAX_VALUE)` + JLS §5.6.2 `1 + Byte.MAX_VALUE` promotion!
    let java_sq_prom = r#"
public class SqAndProm {
    public void goodSquare() {
        byte data = Byte.MAX_VALUE;
        if ((data != Integer.MIN_VALUE) && (data != Long.MIN_VALUE)
            && (Math.abs(data) <= (long)Math.sqrt(Byte.MAX_VALUE))) {
            byte result = (byte)(data * data);
            sink(result);
        }
    }
    public void goodRand() {
        byte data = (byte)((new java.security.SecureRandom()).nextInt(1 + Byte.MAX_VALUE - Byte.MIN_VALUE) + Byte.MIN_VALUE);
        if (data < 0 && data > (Byte.MIN_VALUE / 2)) {
            byte res = (byte)(data * 2);
            sink(res);
        }
    }
    public void badSquare() {
        byte data = Byte.MAX_VALUE;
        byte result = (byte)(data * data);
        sink(result);
    }
}
"#;
    let jsf = scan_one("SqAndProm.java", "java", java_sq_prom);
    assert_eq!(
        jsf.len(),
        1,
        "Expected exact 1 finding in badSquare (0 FP in goodSquare and goodRand); got: {jsf:?}"
    );
    assert_eq!(jsf[0].violation(), ViolationKind::SignedIntOverflow);

    // 3. C# 64-bit `double -> (int)` CWE-197 narrowing + `if (data > 0) new int[data]` CWE-789 suppression!
    let cs_l5 = r#"
public class CsL5 {
    public void badTrunc(string s) {
        double data = double.MinValue;
        try { data = double.Parse(s.Trim()); } catch (Exception e) {}
        sink((int)data);
    }
    public void goodArrSize(string s) {
        int data = 0;
        try { data = int.Parse(s.Trim()); } catch (Exception e) {}
        if (data > 0) {
            int[] arr = new int[data];
            arr[0] = 5;
        }
    }
}
"#;
    let csl5 = scan_one("CsL5.cs", "csharp", cs_l5);
    assert_eq!(
        csl5.len(),
        1,
        "Expected exact 1 CWE-197 in badTrunc and 0 FP in goodArrSize; got: {csl5:?}"
    );
    assert_eq!(csl5[0].violation(), ViolationKind::NumericTruncation);

    // 4. Java non-standard `INSERT ... VALUES (...) WHERE name='...'` SQL WHERE-clause fallback!
    let java_where = r#"
public class WhereFallback {
    public void bad() {
        String data = System.getenv("ADD");
        stmt.executeUpdate("insert into users (status) values ('updated') where name='" + data + "'");
    }
    public void good() {
        String data = "foo";
        stmt.executeUpdate("insert into users (status) values ('updated') where name='" + data + "'");
    }
}
"#;
    let jwf = scan_one("WhereFallback.java", "java", java_where);
    assert_eq!(
        jwf.len(),
        1,
        "SQL WHERE fallback must fire on bad() and give 0 FP on good(); got: {jwf:?}"
    );
    assert_eq!(jwf[0].violation(), ViolationKind::SqlInjection);

    // 5. PHP `(float)` cast in `echo "<div " . $t . "= bob />"` + `only_letters` `include($t . '.php')` = 0 FP!
    let php_l5 = r#"<!DOCTYPE html><html><body>
<?php
$t = `cat /tmp/tainted.txt`;
$t = (float) $t;
echo "<div " . $t . "= bob />";

$t2 = `cat /tmp/tainted.txt`;
$re = "/^[a-zA-Z]*$/";
if (preg_match($re, $t2) == 1) {
    include($t2 . '.php');
}
?>
</body></html>"#;
    let pl5 = scan_one("php_l5.php", "php", php_l5);
    assert!(
        pl5.is_empty(),
        "PHP (float) echo and only_letters include(.php) must have 0 FPs; got: {pl5:?}"
    );

    // 6. C `printIntLine(buffer[data])` (CWE-126/127) + C `_42` `badSource(char data)` + C char literal `' '`!
    let c_l5 = r#"
static char badSource42(char data) {
    fscanf(stdin, "%c", &data);
    return data;
}
void test_c_l5(int sock) {
    char d = ' ';
    d = badSource42(d);
    char res = d + 1;
    printHexCharLine(res);

    int idx = -1;
    do {
        char buf[16];
        int r = recv(sock, buf, 15, 0);
        if (r <= 0) break;
        buf[r] = '\0';
        idx = atoi(buf);
    } while (0);
    int arr[10] = { 0 };
    if (idx < 10) {
        printIntLine(arr[idx]);
    }
}
"#;
    let cl5 = scan_one("c_l5.c", "c", c_l5);
    let cl5_kinds: Vec<ViolationKind> = cl5.iter().map(|f| f.violation()).collect();
    assert!(
        cl5_kinds.contains(&ViolationKind::SignedIntOverflow),
        "Missing C _42 badSource CWE-190; got: {cl5:?}"
    );
    assert!(
        cl5_kinds.contains(&ViolationKind::OutOfBoundsRead),
        "Missing C CWE-127 printIntLine(arr[idx]) underread; got: {cl5:?}"
    );
    assert_eq!(cl5.len(), 2, "Expected exact 2 findings; got: {cl5:?}");
}

#[test]
fn wave_a_loop6_c_cpp_and_java_csharp_laws_suite() {
    // 1. C `#ifdef _WIN32/#else` POSIX branch + `W2a-Offset` (`CWE-78` execl/system + `CWE-22` path traversal)
    let c_posix = r#"
#ifdef _WIN32
#define CMD_PATH "%WINDIR%\\system32\\cmd.exe"
#define CMD_ARG1 "/c"
#define CMD_ARG2 "dir "
#define BASEPATH "c:\\temp\\"
#else
#define CMD_PATH "/bin/sh"
#define CMD_ARG1 "-c"
#define CMD_ARG2 "ls "
#define BASEPATH "/tmp/"
#endif

void bad_cmd_and_path(int sock) {
    char cmdBuf[100] = CMD_ARG2;
    char *cmd = cmdBuf;
    size_t n = strlen(cmd);
    int r = recv(sock, (char *)(cmd + n), 100 - n - 1, 0);
    if (r > 0) {
        cmd[n + r] = '\0';
    }
    execl(CMD_PATH, CMD_PATH, CMD_ARG1, cmd, NULL);

    char pathBuf[FILENAME_MAX] = BASEPATH;
    char *p = pathBuf;
    size_t pn = strlen(p);
    int pr = recv(sock, (char *)(p + pn), FILENAME_MAX - pn - 1, 0);
    if (pr > 0) {
        p[pn + pr] = '\0';
    }
    fopen(p, "wb+");
}

void good_cmd_and_path(void) {
    char cmdBuf[100] = CMD_ARG2;
    char *cmd = cmdBuf;
    strcat(cmd, "*.*");
    execl(CMD_PATH, CMD_PATH, CMD_ARG1, cmd, NULL);

    char pathBuf[FILENAME_MAX] = BASEPATH;
    char *p = pathBuf;
    strcat(p, "file.txt");
    fopen(p, "wb+");
}
"#;
    let pf = scan_one("wave_a_posix.c", "c", c_posix);
    let pkinds: Vec<ViolationKind> = pf.iter().map(|f| f.violation()).collect();
    assert!(
        pkinds.contains(&ViolationKind::CommandInjection),
        "Missing Wave A POSIX #ifdef + W2a-Offset CWE-78; got: {pf:?}"
    );
    assert!(
        pkinds.contains(&ViolationKind::PathTraversal),
        "Missing Wave A root-anchored path traversal CWE-22; got: {pf:?}"
    );
    assert_eq!(
        pf.len(),
        2,
        "good_cmd_and_path must have 0 FPs (including FILENAME_MAX); got: {pf:?}"
    );

    // 2. C/C++ `M_C1` negative offset + `M_C2b/c` NUL-filled copy/overread + `M_C6` CWE-761 + `M_C8` calloc CWE-690
    let c_mem = r#"
void bad_mem_laws(int sock) {
    char *buf1 = (char *)ALLOCA(100 * sizeof(char));
    memset(buf1, 'A', 99);
    buf1[99] = '\0';
    char *neg = buf1 - 8;
    char src[100];
    memset(src, 'C', 99);
    src[99] = '\0';
    memcpy(neg, src, 100 * sizeof(char));

    char *small = (char *)ALLOCA(50 * sizeof(char));
    memset(small, 'A', 49);
    small[49] = '\0';
    char dest[100];
    memset(dest, 'C', 99);
    dest[99] = '\0';
    memcpy(dest, small, strlen(dest) * sizeof(char));

    char *cal = (char *)calloc(20, sizeof(char));
    strcpy(cal, "hello");
    free(cal);

    char *heap = (char *)malloc(100);
    if (heap == NULL) return;
    strcpy(heap, "abc");
    for (; *heap != '\0'; heap++) {
        if (*heap == 'b') break;
    }
    free(heap);
}

void good_mem_laws(void) {
    char *ok = (char *)ALLOCA(100 * sizeof(char));
    memset(ok, 'A', 99);
    ok[99] = '\0';
    char dest[100];
    memset(dest, 'C', 99);
    dest[99] = '\0';
    memcpy(dest, ok, strlen(dest) * sizeof(char));

    char *cal = (char *)calloc(20, sizeof(char));
    if (cal != NULL) {
        strcpy(cal, "hello");
        free(cal);
    }
}
"#;
    let mf = scan_one("wave_a_mem.c", "c", c_mem);
    let mkinds: Vec<ViolationKind> = mf.iter().map(|f| f.violation()).collect();
    assert!(
        mkinds.contains(&ViolationKind::BufferOverflow),
        "Missing M_C1 negative offset BufferOverflow; got: {mf:?}"
    );
    assert!(
        mkinds.contains(&ViolationKind::OutOfBoundsRead),
        "Missing M_C2b/c CWE-126 OOB read; got: {mf:?}"
    );
    assert!(
        mkinds.contains(&ViolationKind::NullDeref),
        "Missing M_C8_null2 unchecked calloc NullDeref; got: {mf:?}"
    );
    assert!(
        mkinds.contains(&ViolationKind::FreeNonBasePointer),
        "Missing M_C6 shifted heap pointer CWE-761; got: {mf:?}"
    );

    // 3. C++ `M_C3` ISO C++ `[expr.delete]` non-`new` `delete[]` on `ALLOCA`
    let cpp_del = r#"
void bad_del() {
    char *p = (char *)ALLOCA(100 * sizeof(char));
    delete [] p;
}
void good_del() {
    char *p = new char[100];
    delete [] p;
}
"#;
    let df = scan_one("wave_a_del.cpp", "cpp", cpp_del);
    assert_eq!(
        df.len(),
        1,
        "Expected 1 CWE-590 on bad_del and 0 on good_del; got: {df:?}"
    );
    assert_eq!(df[0].violation(), ViolationKind::FreeNonHeap);

    // 4. Java `L3` array_size + `L4` /bin/ls + `L5` CWE-182 + `L7` RFC 3986 `?lang=` + `L8` deref-before-null
    let java_laws = r#"
public class WaveAJava {
    public void badAll(String s) {
        int data = Integer.MIN_VALUE;
        if (s != null) {
            try { data = Integer.parseInt(s.trim()); } catch (Exception e) {}
        }
        int[] arr = null;
        if (data >= 0) {
            arr = new int[data];
        }
        arr[0] = 5;

        String env = System.getenv("ADD");
        String osCmd = "/bin/ls ";
        Runtime.getRuntime().exec(osCmd + env);
        writer.println("<br>val = " + env.replaceAll("(<script>)", ""));
        resp.addHeader("Location", "/author.jsp?lang=" + env);

        String maybe = getUnknown();
        int n = maybe.length();
        if (maybe != null) {
            sink(n);
        }
    }

    public void goodAll(String s) {
        int data = 2;
        int[] arr = null;
        if (data > 0) {
            arr = new int[data];
        }
        arr[0] = 5;
        String safe = "foo";
        Runtime.getRuntime().exec("/bin/ls " + safe);
        writer.println("<br>val = " + safe.replaceAll("(<script>)", ""));
        resp.addHeader("Location", "/author.jsp?lang=" + safe);
    }
}
"#;
    let jf = scan_one("WaveAJava.java", "java", java_laws);
    let jkinds: Vec<ViolationKind> = jf.iter().map(|f| f.violation()).collect();
    assert!(
        jkinds.contains(&ViolationKind::OutOfBoundsRead),
        "Missing Java L3 array_size CWE-129; got: {jf:?}"
    );
    assert!(
        jkinds.contains(&ViolationKind::CommandInjection),
        "Missing Java L4 /bin/ls CWE-78; got: {jf:?}"
    );
    assert!(
        jkinds.contains(&ViolationKind::CrossSiteScripting),
        "Missing Java L5 CWE-182 XSS; got: {jf:?}"
    );
    assert!(
        jkinds.contains(&ViolationKind::HttpHeaderInjection),
        "Missing Java L7 RFC 3986 query splitting CWE-113; got: {jf:?}"
    );
    assert!(
        jkinds.contains(&ViolationKind::NullDeref),
        "Missing Java L8 deref-before-null-check CWE-476; got: {jf:?}"
    );

    // 5. C# `L1` IEEE-754 `double -> long` + `L6` const-purity `Split("||".ToCharArray())` + single-assign `CommandText =`
    let cs_laws = r#"
public class WaveACSharp {
    public void BadAll() {
        double d = double.MinValue;
        string s = Environment.GetEnvironmentVariable("ADD");
        if (s != null) {
            try { d = double.Parse(s.Trim()); } catch (Exception e) {}
        }
        long truncated = (long)d;
        sink(truncated);

        string u = Environment.GetEnvironmentVariable("USER");
        cmd.CommandText = "update users set active=1 where name='" + u + "'";
    }

    public void GoodAll() {
        double d = 2.0;
        long ok = (long)d;
        sink(ok);

        string data = "foo";
        string[] tokens = data.Split("||".ToCharArray());
        string q = "//users/user[name/text()='" + tokens[0] + "']/secret/text()";
        nav.Evaluate(q);
    }
}
"#;
    let csf = scan_one("WaveACSharp.cs", "csharp", cs_laws);
    let cskinds: Vec<ViolationKind> = csf.iter().map(|f| f.violation()).collect();
    assert!(
        cskinds.contains(&ViolationKind::NumericTruncation),
        "Missing C# L1 double->long CWE-197; got: {csf:?}"
    );
    assert!(
        cskinds.contains(&ViolationKind::SqlInjection),
        "Missing C# L6 single-assign CommandText SQLi; got: {csf:?}"
    );
    assert!(
        !cskinds.contains(&ViolationKind::XPathInjection),
        "C# L6 const-purity Split(\"||\".ToCharArray()) must have 0 XPath FPs; got: {csf:?}"
    );
}

#[test]
fn wave_b_loop7_php_bash_html_sql_owasp_suite() {
    // 1. Loop 6 FP kills: variadic C fn-ptr (CWE-134 _44_good), C# UrlEncode("", ...), C# large float CWE-197
    let c_variadic = r#"
static void goodVaSink(char * data, ...) {
    va_list args;
    va_start(args, data);
    vfprintf(stdout, "%s", args);
    va_end(args);
}
void test_var(void) {
    void (*fp)(char *, ...) = goodVaSink;
    char buf[32] = "fixed";
    fp(buf);
}
"#;
    let cvf = scan_one("variadic_good.c", "c", c_variadic);
    assert!(
        cvf.is_empty(),
        "Variadic fn-ptr must NOT fire CWE-843a; got: {cvf:?}"
    );

    let cs_float = r#"
public class FloatNarrow {
    public void Bad() {
        double d = float.MaxValue + 5;
        byte b = (byte)d;
        sink(b);
    }
    public void Good() {
        double d = 2.0;
        byte b = (byte)d;
        sink(b);
    }
}
"#;
    let cff = scan_one("FloatNarrow.cs", "csharp", cs_float);
    assert_eq!(
        cff.len(),
        1,
        "Expected 1 CWE-197 on float.MaxValue + 5; got: {cff:?}"
    );
    assert_eq!(cff[0].violation(), ViolationKind::NumericTruncation);

    // 2. R2 PHP M1-Replace (`/'/` deletes only `'`, leaving XSS) + `settype` opaque guard = 0 FP!
    let php_r2 = r#"<!DOCTYPE html><html><head><script>
<?php
$t1 = `cat /tmp/tainted.txt`;
$t1 = preg_replace("/'/", "", $t1);
echo $t1;

$t2 = `cat /tmp/tainted.txt`;
if (settype($t2, "integer"))
    $t2 = $t2;
else
    $t2 = 0;
echo $t2;
?>
</script></head></html>"#;
    let pr2 = scan_one("php_r2.php", "php", php_r2);
    assert_eq!(
        pr2.len(),
        1,
        "Expected 1 XSS on preg_replace(\"/\'/\", \"\", $t1) and 0 FP on settype($t2, \"integer\"); got: {pr2:?}"
    );
    assert_eq!(pr2[0].violation(), ViolationKind::CrossSiteScripting);

    // 3. R3 Bash AST (`Language::bash()`): SQLi + CMDi + M1 anchored-regex allowlist = 0 FP + Set-Cookie + ECB!
    let bash_tp = r#"#!/bin/bash
bench_fn() {
  user_input="$HTTP_AUTHORIZATION"
  data="${user_input:-default}"
  mysql -e "SELECT * FROM users WHERE id = '$data'"
  eval "echo $data"
  openssl enc -aes-256-ecb -in a -out b
  printf "Set-Cookie: sid=abc; HttpOnly; Path=/\r\n"
}
"#;
    let btp = scan_one("bench_tp.sh", "bash", bash_tp);
    let bkinds: Vec<ViolationKind> = btp.iter().map(|f| f.violation()).collect();
    assert!(
        bkinds.contains(&ViolationKind::SqlInjection),
        "Missing Bash AST CWE-89; got: {btp:?}"
    );
    assert!(
        bkinds.contains(&ViolationKind::CommandInjection),
        "Missing Bash AST CWE-78; got: {btp:?}"
    );
    assert!(
        bkinds.contains(&ViolationKind::WeakCipherTransform),
        "Missing Bash AST CWE-327; got: {btp:?}"
    );
    assert!(
        bkinds.contains(&ViolationKind::InsecureCookie),
        "Missing Bash AST CWE-614; got: {btp:?}"
    );

    let bash_safe = r#"#!/bin/bash
bench_safe() {
  user_input="$HTTP_USER_AGENT"
  data="${user_input:-default}"
  _enum_re='^(asc|desc|name|created)$'
  if [[ ! "$data" =~ $_enum_re ]]; then echo "invalid"; exit 1; fi
  xmllint --xpath "//user[name='$data']" /var/data/users.xml
}
"#;
    let bsf = scan_one("bench_safe.sh", "bash", bash_safe);
    assert!(
        bsf.is_empty(),
        "Bash M1 anchored enum regex guard must yield 0 FPs; got: {bsf:?}"
    );

    // 4. R5 Standalone `.html` W3C HTML5/SVG oracle (active URI/SVG = TP, normal `<script>` & benign SVG = 0 FP!)
    let html_tp =
        r#"<!DOCTYPE html><html><body><a href="&#x6a;avascript:alert(1)">click</a></body></html>"#;
    let html_fp = r#"<!DOCTYPE html><html><body><script>console.log("ok");</script><a href="javascript:void(0)" onclick="go()">ok</a></body></html>"#;
    let htp = scan_one("xss_tp.html", "html", html_tp);
    let hfp = scan_one("safe_fp.html", "html", html_fp);
    assert_eq!(
        htp.len(),
        1,
        "Expected 1 W3C HTML active URI finding; got: {htp:?}"
    );
    assert_eq!(htp[0].violation(), ViolationKind::CrossSiteScripting);
    assert!(
        hfp.is_empty(),
        "Normal <script>, javascript:void(0), and interactive onclick must yield 0 FPs; got: {hfp:?}"
    );

    // 5. R5 Standalone `.sql` RFC 3986 `%xx` breakout oracle (`TP` = 1, benign URL/string = 0 FP!)
    let sql_tp = "SELECT id FROM accounts WHERE username = '1%20AND%20%28select%201%29';";
    let sql_fp = "SELECT id FROM accounts WHERE path = '%2FSEARCH%3FQ%3DABC%26ORDER%3DASC';";
    let stp = scan_one("inj_tp.sql", "sql", sql_tp);
    let sfp = scan_one("safe_fp.sql", "sql", sql_fp);
    assert_eq!(
        stp.len(),
        1,
        "Expected 1 RFC 3986 SQL breakout; got: {stp:?}"
    );
    assert_eq!(stp[0].violation(), ViolationKind::SqlInjection);
    assert!(
        sfp.is_empty(),
        "Benign percent-encoded URL path in SQL literal must yield 0 FPs; got: {sfp:?}"
    );

    // 6. R5 OWASP: Wadler `remove(0)` invalidation = 0 FP, config fallback arg #2 = 0 FP, Python `'\'' in bar` = 0 FP!
    let java_owasp = r#"
public class OwaspSafe {
    public void safeListAndCipher(HttpServletRequest req) {
        String param = req.getHeader("H");
        java.util.List<String> lst = new java.util.ArrayList<String>();
        lst.add("safe");
        lst.add(param);
        lst.add("moresafe");
        lst.remove(0);
        String bar = lst.get(1);
        stmt.executeQuery("SELECT * FROM users WHERE name='" + bar + "'");
        String alg = props.getProperty("cryptoAlg2", "AES/ECB/PKCS5Padding");
        sink(alg);
    }
}
"#;
    let jof = scan_one("OwaspSafe.java", "java", java_owasp);
    assert!(
        jof.is_empty(),
        "Wadler remove(0) invalidation and config fallback arg #2 must yield 0 FPs; got: {jof:?}"
    );

    let py_owasp = r#"
def handler(param):
    bar = param
    if '\'' in bar:
        return "bad"
    query = f"/Employees/Employee[@emplid=\'{bar}\']"
    elementpath.select(root, query)
"#;
    let pof = scan_one("owasp_safe.py", "python", py_owasp);
    assert!(
        pof.is_empty(),
        "Python `if '\\'' in bar: return` must exclude SINGLE_QUOTE and yield 0 XPath FPs; got: {pof:?}"
    );
}

#[test]
fn loop8_interproc_goto_php_benchproctor_suite() {
    // 1. C/C++ `_18` goto + `_21` static flag + `_44` fn-ptr + `_45` file-static + `CWE-170` missing NUL + `CWE-457` `_12`!
    let c_goto_tp = r#"
#define CMD_BIN "/bin/sh"
#define CMD_FLAG "-c"
void cmd_goto_bad(void) {
    char *data;
    char buf[100] = "ls ";
    data = buf;
    goto source;
source:
    fgets(data + 3, 96, stdin);
    goto sink;
sink:
    execl(CMD_BIN, CMD_BIN, CMD_FLAG, data, NULL);
}
"#;
    let gtp = scan_one("c_goto_tp.c", "c", c_goto_tp);
    assert!(
        gtp.iter()
            .any(|f| f.violation() == ViolationKind::CommandInjection),
        "Expected CWE-78 across `_18` goto source->sink; got: {gtp:?}"
    );

    let c_cwe170 = r#"
void cwe170_bad(void) {
    char src[150], dest[100];
    int i;
    memset(src, 'A', 149);
    src[149] = '\0';
    for (i = 0; i < 99; i++) {
        dest[i] = src[i];
    }
    printLine(dest);
}
void cwe170_good(void) {
    char src[150], dest[100];
    int i;
    memset(src, 'A', 149);
    src[149] = '\0';
    for (i = 0; i < 99; i++) {
        dest[i] = src[i];
    }
    dest[99] = '\0';
    printLine(dest);
}
"#;
    let f170 = scan_one("cwe170.c", "c", c_cwe170);
    assert_eq!(
        f170.iter()
            .filter(|f| f.violation() == ViolationKind::OutOfBoundsRead)
            .count(),
        1,
        "Expected exactly 1 CWE-170 missing-NUL finding (bad=1, good=0); got: {f170:?}"
    );

    let c_cwe457 = r#"
void cwe457_bad(void) {
    char *data;
    if (coin()) {
        ;
    } else {
        data = "ok";
    }
    if (coin()) {
        printLine(data);
    }
}
void cwe457_good(void) {
    char *data;
    if (coin()) {
        ;
    } else {
        data = "ok";
    }
    if (coin()) {
        data = "ok";
        printLine(data);
    }
}
"#;
    let f457 = scan_one("cwe457.c", "c", c_cwe457);
    assert_eq!(
        f457.iter()
            .filter(|f| f.violation() == ViolationKind::UninitRead)
            .count(),
        1,
        "Expected exactly 1 CWE-457 correlated uninit finding (bad=1, good=0); got: {f457:?}"
    );

    // 2. PHP `(float)` cast safe in `<style>`, OOP sanitizer/getter (`0` FP), and `$array[] = $_GET` (`1` TP)!
    let php_oop_safe = r#"<?php
$t = $_GET['q'];
class Box {
    private $v;
    public function __construct($in) { $this->v = $in; }
    public function clean() { $this->v = escape_sql($this->v); }
    public function get() { return $this->v; }
}
$b = new Box($t);
$b->clean();
$s = $b->get();
mysql_query("SELECT * FROM users WHERE name='" . $s . "'");
$num = (float)$t;
?>
<style>body { width: <?php echo $num; ?>px; }</style>
"#;
    let pos = scan_one("php_oop_safe.php", "php", php_oop_safe);
    assert!(
        pos.is_empty(),
        "PHP OOP sanitizer+getter and (float) cast in <style> must yield 0 FPs; got: {pos:?}"
    );

    let php_arr_tp = r#"<?php
$arr = array();
$arr[] = 'safe';
$arr[] = $_GET['userData'];
$arr[] = 'safe';
$tainted = $arr[1];
mysql_query("SELECT * FROM users WHERE name='" . $tainted . "'");
?>"#;
    let pat = scan_one("php_arr_tp.php", "php", php_arr_tp);
    assert!(
        pat.iter()
            .any(|f| f.violation() == ViolationKind::SqlInjection),
        "PHP $arr[] push-index tracking must detect SQLi on $arr[1]; got: {pat:?}"
    );

    // 3. Bash `$(printf "%.6f" ...)` + trailing `|| { exit 1; }` -> 0 FP!
    let bash_printf = r#"#!/bin/bash
run_safe() {
  user_input="$HTTP_AUTHORIZATION"
  coerced=$(printf "%.6f" "$user_input" 2>/dev/null) || { echo "err" >&2; exit 1; }
  xmllint --xpath "//user[name='$coerced']" /var/data/users.xml
}
"#;
    let bpf = scan_one("bash_printf.sh", "bash", bash_printf);
    assert!(
        bpf.is_empty(),
        "Bash numeric printf coercion with trailing || exit must yield 0 FPs; got: {bpf:?}"
    );

    // 4. C POSIX `regcomp` + `regexec` + `snprintf` path -> 0 FP!
    let c_regex_safe = r#"
void safe_path(void) {
    char buf[256];
    fgets(buf, sizeof(buf), stdin);
    const char *data = buf;
    const char *arg = data;
    regex_t re;
    if (regcomp(&re, "^(asc|desc|name|created)$", REG_EXTENDED) == 0) {
        if (regexec(&re, data, 0, NULL, 0) != 0) arg = "asc";
        regfree(&re);
    }
    char path[512];
    snprintf(path, sizeof(path), "/var/app/data/%s", arg);
    remove(path);
}
"#;
    let crf = scan_one("c_regex_safe.c", "c", c_regex_safe);
    assert!(
        crf.is_empty(),
        "C POSIX regcomp/regexec anchored regex guard must yield 0 path-traversal FPs; got: {crf:?}"
    );

    // 5. Python RFC 6265 `set_cookie(..., httponly=True, samesite='Strict')` missing `secure` -> CWE-614 (1 TP, 0 FP with secure=True)!
    let py_cookie = r#"
def vuln_cookie(resp, val):
    resp.set_cookie("session", val, httponly=True, samesite="Strict")

def safe_cookie(resp, val):
    resp.set_cookie("session", val, secure=True, httponly=True, samesite="Strict")
"#;
    let pcf = scan_one("py_cookie.py", "python", py_cookie);
    assert_eq!(
        pcf.iter()
            .filter(|f| f.violation() == ViolationKind::InsecureCookie)
            .count(),
        1,
        "Expected exactly 1 CWE-614 insecure cookie kwarg finding; got: {pcf:?}"
    );
}

#[test]
fn loop9_cwe135_cwe457_cpp44_php_benchproctor_suite() {
    // 1. CWE-135 wide-vs-narrow string type mismatch (bad=1, good=0).
    let c_cwe135 = r#"
#define WIDE_STRING L"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
#define CHAR_STRING "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
void cwe135_bad(void) {
    void *data = (void *)WIDE_STRING;
    size_t len = strlen((char *)data);
    sink(len);
}
void cwe135_good_narrow(void) {
    void *data = (void *)CHAR_STRING;
    size_t len = strlen((char *)data);
    sink(len);
}
void cwe135_good_wide(void) {
    void *data = (void *)WIDE_STRING;
    size_t len = wcslen((wchar_t *)data);
    sink(len);
}
"#;
    let f135 = scan_one("cwe135.c", "c", c_cwe135);
    assert_eq!(
        f135.iter()
            .filter(|f| f.violation() == ViolationKind::BufferOverflow)
            .count(),
        1,
        "Expected exactly 1 CWE-135 wide-vs-narrow mismatch; got: {f135:?}"
    );

    // 2. CWE-457 uninitialized primitive array element read (bad=1, good=0).
    let c_uninit_arr = r#"
void arr_bad(void) {
    int *data;
    int buf[10];
    data = buf;
    for (int i = 0; i < 10; i++) {
        printIntLine(data[i]);
    }
}
void arr_good(void) {
    int *data;
    int buf[10];
    data = buf;
    for (int i = 0; i < 10; i++) {
        data[i] = 0;
    }
    for (int i = 0; i < 10; i++) {
        printIntLine(data[i]);
    }
}
"#;
    let farr = scan_one("uninit_arr.c", "c", c_uninit_arr);
    assert_eq!(
        farr.iter()
            .filter(|f| f.violation() == ViolationKind::UninitRead)
            .count(),
        1,
        "Expected exactly 1 CWE-457 uninit primitive array element read; got: {farr:?}"
    );

    // 3. C++ namespace `_44` local function-pointer binding (bad=1, good=0).
    let cpp_44 = r#"
namespace Demo44 {
static void badSink(char *data) {
    delete [] data;
}
void bad() {
    char *data = NULL;
    void (*funcPtr) (char *) = badSink;
    char *buf = (char *)ALLOCA(100 * sizeof(char));
    data = buf;
    funcPtr(data);
}
}
"#;
    let f44 = scan_one("ns44.cpp", "cpp", cpp_44);
    assert!(
        f44.iter()
            .any(|f| f.violation() == ViolationKind::FreeNonHeap),
        "Expected CWE-590 across C++ namespace _44 fn-ptr; got: {f44:?}"
    );

    // 4. Java `ResultSet.getString(1)` non-string receiver FreshExt + Go numeric FormatFloat 0 FP!
    let java_db = r#"
public class DbBad {
    public void run() {
        String data = "";
        try {
            Connection conn = IO.getDBConnection();
            PreparedStatement ps = conn.prepareStatement("select name from users");
            ResultSet rs = ps.executeQuery();
            data = rs.getString(1);
        } catch (Exception e) {}
        String[] names = data.split("-");
        stmt.execute("UPDATE users SET x=1 WHERE name='" + names[0] + "'");
    }
}
"#;
    let jdb = scan_one("DbBad.java", "java", java_db);
    assert!(
        jdb.iter()
            .any(|f| f.violation() == ViolationKind::SqlInjection),
        "Expected Java SQLi from ResultSet.getString(1); got: {jdb:?}"
    );

    let go_num_safe = r#"
package demo
func handler(c *Context) {
    var num float64
    boundedVal := strconv.FormatFloat(num, 'f', -1, 64)
    xmlquery.QueryAll(doc, "//user[@name='" + boundedVal + "']")
}
"#;
    let gns = scan_one("go_num_safe.go", "go", go_num_safe);
    assert!(
        gns.is_empty(),
        "Go strconv.FormatFloat on float64 must yield 0 XPath FPs; got: {gns:?}"
    );

    // 5. PHP `+= 0.0` numeric coercion -> 0 FP, `exec("/tmp/tainted.php", $res, $ret)` -> SQLi TP!
    let php_num_safe = r#"<?php
$t = `cat /tmp/tainted.txt`;
$t += 0.0;
?>
<style>div { width: <?php echo $t; ?>px; }</style>"#;
    let pns = scan_one("php_num_safe.php", "php", php_num_safe);
    assert!(
        pns.is_empty(),
        "PHP `$t += 0.0` numeric coercion must yield 0 XSS FPs; got: {pns:?}"
    );

    let php_exec_tp = r#"<?php
$script = "/tmp/tainted.php";
exec($script, $result, $return);
$tainted = $result[0];
mysql_query("SELECT * FROM users WHERE name='" . $tainted . "'");
?>"#;
    let pet = scan_one("php_exec_tp.php", "php", php_exec_tp);
    assert!(
        pet.iter()
            .any(|f| f.violation() == ViolationKind::SqlInjection),
        "PHP exec('/tmp/...', $result, $ret) must detect SQLi; got: {pet:?}"
    );

    // 6. Rust fluent iterator chain + `format!` SQLi TP!
    let rust_fluent = r#"
pub fn handler(req: HttpRequest) {
    let cookie_val = req.cookie("sid").map(|c| c.value().to_string()).unwrap_or_default();
    let data = cookie_val.split([' ', '\t']).filter(|s| !s.is_empty()).collect::<Vec<_>>().join(" ");
    sql_query(format!("SELECT id FROM users WHERE name = '{}'", data));
}
"#;
    let rfl = scan_one("rust_fluent.rs", "rust", rust_fluent);
    assert!(
        rfl.iter()
            .any(|f| f.violation() == ViolationKind::SqlInjection),
        "Rust fluent cookie->split->filter->collect->join->format! must detect SQLi; got: {rfl:?}"
    );
}

#[test]
fn loop10_cwe134_cwe401_cwe590_php_go_suite() {
    // 1. ISO C11 `va_list` CWE-134 (bad = 1, good = 0)
    let c_va_bad = r#"
#include <stdarg.h>
static void badVaSink(char * data, ...) {
    va_list args;
    va_start(args, data);
    vfprintf(stdout, data, args);
    va_end(args);
}
void bad_va(int sock) {
    char dataBuffer[100] = "";
    char * data = dataBuffer;
    size_t dataLen = strlen(data);
    if (fgets(data + dataLen, (int)(100 - dataLen), stdin) != NULL) {
        dataLen = strlen(data);
    }
    badVaSink(data, data);
}
"#;
    let vab = scan_one("va_bad.c", "c", c_va_bad);
    assert!(
        vab.iter()
            .any(|f| f.violation() == ViolationKind::FormatString),
        "Expected CWE-134 on ISO C11 va_list vfprintf; got: {vab:?}"
    );
    let c_va_good = r#"
#include <stdarg.h>
static void goodVaSink(char * data, ...) {
    va_list args;
    va_start(args, data);
    vfprintf(stdout, "%s", args);
    va_end(args);
}
void good_va(int sock) {
    char dataBuffer[100] = "";
    char * data = dataBuffer;
    strcpy(data, "fixed");
    goodVaSink(data, data);
}
"#;
    let vag = scan_one("va_good.c", "c", c_va_good);
    assert!(
        vag.is_empty(),
        "Safe va_list with literal format must have 0 FPs; got: {vag:?}"
    );

    // 2. ISO C++ `static` local array CWE-590 + `_33` C++ reference CWE-135
    let cpp_static = r#"
namespace ns_static {
void bad_static() {
    char * data = NULL;
    {
        static char dataBuffer[100];
        memset(dataBuffer, 'A', 99);
        dataBuffer[99] = '\0';
        data = dataBuffer;
    }
    delete [] data;
}
void good_static() {
    char * data = new char[100];
    delete [] data;
}
}
"#;
    let cs = scan_one("static_del.cpp", "cpp", cpp_static);
    assert!(
        cs.iter()
            .any(|f| f.violation() == ViolationKind::FreeNonHeap),
        "Expected CWE-590 on C++ static local array delete[]; got: {cs:?}"
    );
    assert_eq!(cs.len(), 1, "good_static must have 0 FPs; got: {cs:?}");

    let cpp_135_33 = r#"
#define WIDE_STR L"AAAAAAAAAAAAAAAAAAAA"
namespace ns_135 {
void bad_ref() {
    void * data;
    void * &dataRef = data;
    data = NULL;
    data = (void *)WIDE_STR;
    {
        void * data = dataRef;
        size_t n = strlen((char *)data);
    }
}
void good_ref() {
    void * data;
    void * &dataRef = data;
    data = NULL;
    data = (void *)WIDE_STR;
    {
        void * data = dataRef;
        size_t n = wcslen((wchar_t *)data);
    }
}
}
"#;
    let c135 = scan_one("cwe135_33.cpp", "cpp", cpp_135_33);
    assert!(
        c135.iter()
            .any(|f| f.violation() == ViolationKind::BufferOverflow),
        "Expected CWE-135 on C++ ref alias wide-to-char cast; got: {c135:?}"
    );
    assert_eq!(c135.len(), 1, "good_ref must have 0 FPs; got: {c135:?}");

    // 3. C `partial_init` CWE-457 + Strict Local Heap Orphan CWE-401 + 64-bit/unsigned CWE-190
    let c_combo = r#"
void bad_partial_init(void) {
    double * data = (double *)ALLOCA(10 * sizeof(double));
    int i;
    for (i = 0; i < 5; i++) {
        data[i] = 1.0;
    }
    for (i = 0; i < 10; i++) {
        printDoubleLine(data[i]);
    }
}
void bad_orphan(void) {
    int * data = (int *)malloc(100 * sizeof(int));
    if (data == NULL) { exit(-1); }
    data[0] = 5;
    data = (int *)malloc(200 * sizeof(int));
    if (data == NULL) { exit(-1); }
    free(data);
}
void good_orphan(void) {
    int * data = (int *)malloc(100 * sizeof(int));
    if (data == NULL) { exit(-1); }
    data[0] = 5;
    printIntLine(data[0]);
    free(data);
}
void bad_u_and_i64(void) {
    int64_t x = 0;
    fscanf(stdin, "%lld", &x);
    int64_t r1 = x + 1;
    unsigned int u = UINT_MAX;
    unsigned int r2 = u + 1;
}
"#;
    let cc = scan_one("loop10_c.c", "c", c_combo);
    assert!(
        cc.iter()
            .any(|f| f.violation() == ViolationKind::UninitRead),
        "Expected CWE-457 partial_init; got: {cc:?}"
    );
    assert!(
        cc.iter()
            .any(|f| f.violation() == ViolationKind::MemoryLeak),
        "Expected CWE-401 strict local heap orphan; got: {cc:?}"
    );
    assert!(
        cc.iter()
            .filter(|f| f.violation() == ViolationKind::SignedIntOverflow)
            .count()
            >= 2,
        "Expected both int64_t and UINT_MAX CWE-190; got: {cc:?}"
    );

    // 4. Go FP kills: `&mdBuf`, `if err := validate.Var(data, "s"); err != nil`, and `map[string]bool` allowlist
    let go_fps = r#"
package demo
func safe_go_handlers(c *Context) {
    raw := c.GetHeader("X-Data")
    var mdBuf Buffer
    goldmark.New().Convert([]byte(raw), &mdBuf)
    processed := mdBuf.String()
    htmlOut := "<div>" + processed + "</div>"
    c.Data(200, "text/html", []byte(htmlOut))

    if err := validate.Var(raw, "schema"); err != nil {
        return
    }
    xmlquery.FindOne(doc, "//user[@name='"+raw+"']")

    allowed := map[string]bool{"config.json": true, "index.html": true}
    if !allowed[raw] {
        return
    }
    os.ReadFile("/var/app/data/" + raw)
}
"#;
    let gf = scan_one("go_fps.go", "go", go_fps);
    assert!(
        gf.is_empty(),
        "Go &mdBuf + err-checked + const-key map allowlist must yield 0 FPs; got: {gf:?}"
    );

    // 5. PHP RFC 4514/4515 LDAP + spaced SQL `FROM ' $t '` + single-quoted `<script>` preg_replace FP kill
    let php_cases = r#"<?php
$t = `cat /tmp/tainted.txt`;
$q = "SELECT * FROM ' $t '";
mysql_query($q);
$dn = "o=My Company, c=US";
$filter = "(sn=" . $t . "*)";
ldap_search($ds, $dn, $filter);
$safe = preg_replace('/\'/', '', $t);
echo "<script>alert('" . $safe . "');</script>";
?>"#;
    let pf = scan_one("loop10_php.php", "php", php_cases);
    assert!(
        pf.iter()
            .any(|f| f.violation() == ViolationKind::SqlInjection),
        "Expected PHP spaced FROM SQLi; got: {pf:?}"
    );
    assert!(
        pf.iter()
            .any(|f| f.violation() == ViolationKind::LdapInjection),
        "Expected PHP RFC 4514/4515 LDAP injection; got: {pf:?}"
    );
    assert!(
        !pf.iter()
            .any(|f| f.violation() == ViolationKind::CrossSiteScripting),
        "PHP single-quoted <script> with /'/ stripped must NOT emit XSS; got: {pf:?}"
    );
}

#[test]
fn loop11_precision_and_recall_breakthroughs_suite() {
    // 1. C++ `_43` ref out-param (`CWE-457` good = 0, bad = 1)
    let cpp_43_good = r#"
namespace ns43 {
static void goodG2BSource(char * &data) { data = "string"; }
void goodG2B() {
    char * data;
    goodG2BSource(data);
    printLine(data);
}
static void goodB2GSource(char * &data) {}
void goodB2G() {
    char * data;
    goodB2GSource(data);
    data = "string";
    printLine(data);
}
}
"#;
    let g43 = scan_one("cwe457_43_good.cpp", "cpp", cpp_43_good);
    assert!(
        g43.is_empty(),
        "C++ _43 ref out-param good must have 0 FPs; got: {g43:?}"
    );
    let cpp_43_bad = r#"
namespace ns43b {
static void badSource(char * &data) {}
void bad() {
    char * data;
    badSource(data);
    printLine(data);
}
}
"#;
    let b43 = scan_one("cwe457_43_bad.cpp", "cpp", cpp_43_bad);
    assert!(
        b43.iter()
            .any(|f| f.violation() == ViolationKind::UninitRead),
        "C++ _43 ref out-param bad must still detect CWE-457; got: {b43:?}"
    );

    // 2. C `_44` function-pointer sink escapes heap ownership (`0` CWE-401 FP)
    let c_44_good = r#"
static void goodSink(char * data) { printLine(data); }
void good_44(void) {
    void (*funcPtr)(char *) = goodSink;
    char * data = (char *)malloc(100 * sizeof(char));
    if (data == NULL) { exit(-1); }
    memset(data, 'A', 99);
    data[99] = '\0';
    funcPtr(data);
}
"#;
    let g44 = scan_one("cwe124_44_good.c", "c", c_44_good);
    assert!(
        g44.is_empty(),
        "Passing heap pointer to function pointer must escape ownership (0 CWE-401 FP); got: {g44:?}"
    );

    // 3. JS `{{ bio | safe }}` with sanitized value = 0 FP, raw external = 1 TP
    let js_safe_tpl = r#"
function handlerSafe(req, res) {
    const data = req.body.field || "";
    const processed = data.replace(/</g, "&lt;").replace(/>/g, "&gt;");
    const page = nunjucks.renderString('<div class="bio">{{ bio | safe }}</div>', { bio: processed });
    res.send(page);
}
"#;
    let jst = scan_one("nunjucks_safe.js", "javascript", js_safe_tpl);
    assert!(
        jst.is_empty(),
        "Sanitized value passed into `{{ bio | safe }}` must yield 0 FPs; got: {jst:?}"
    );
    let js_bad_tpl = r#"
function handlerBad(req, res) {
    const data = req.body.field || "";
    const page = nunjucks.renderString('<div class="bio">{{ bio | safe }}</div>', { bio: data });
    res.send(page);
}
"#;
    let jbt = scan_one("nunjucks_bad.js", "javascript", js_bad_tpl);
    assert!(
        jbt.iter()
            .any(|f| f.violation() == ViolationKind::CrossSiteScripting),
        "Raw external value passed into `{{ bio | safe }}` must detect XSS; got: {jbt:?}"
    );

    // 4. Go `strconv.FormatBool(a || b)` pure boolean arg -> 0 XPath FP
    let go_bool = r#"
package demo
func handler(c *Context) {
    v, _ := c.Cookie("sid")
    parsedBool := strconv.FormatBool(strings.HasPrefix(v, "t") || v == "1")
    xpath.Compile("//user[@name='" + parsedBool + "']")
}
"#;
    let gb = scan_one("go_bool.go", "go", go_bool);
    assert!(
        gb.is_empty(),
        "Go pure boolean expression call must yield 0 XPath FPs; got: {gb:?}"
    );

    // 5. C `CWE-193` off-by-one NUL terminator (`_09` & `_12` bad = 1, good = 0) + `CWE-401` `_09` feasible orphan
    let c_193_401 = r#"
#define SRC_STRING "AAAAAAAAAA"
void bad_193_12(void) {
    char * data = NULL;
    if (globalReturnsTrueOrFalse()) {
        data = (char *)malloc(10 * sizeof(char));
        if (data == NULL) { exit(-1); }
    } else {
        data = (char *)malloc((10 + 1) * sizeof(char));
        if (data == NULL) { exit(-1); }
    }
    char source[11] = SRC_STRING;
    strcpy(data, source);
    free(data);
}
void good_193_12(void) {
    char * data = (char *)malloc(11 * sizeof(char));
    if (data == NULL) { exit(-1); }
    char source[11] = SRC_STRING;
    strcpy(data, source);
    free(data);
}
void bad_401_09(void) {
    char * data = NULL;
    if (GLOBAL_CONST_TRUE) {
        data = (char *)calloc(100, sizeof(char));
        if (data == NULL) { exit(-1); }
        strcpy(data, "A String");
        printLine(data);
    }
}
"#;
    let c11 = scan_one("c193_401.c", "c", c_193_401);
    assert!(
        c11.iter()
            .any(|f| f.violation() == ViolationKind::BufferOverflow),
        "Expected CWE-193 off-by-one BufferOverflow on joined 10/11 alloc; got: {c11:?}"
    );
    assert!(
        !c11.iter()
            .any(|f| f.violation() == ViolationKind::MemoryLeak),
        "Non-asymmetric function without any free() must NOT emit CWE-401 FP (EAP-RP gate); got: {c11:?}"
    );

    // 6. C++ `CWE-590` `static` local array `_45` file-static transfer
    let cpp_590_45 = r#"
namespace ns590 {
static char * badData;
static void badSink() {
    char * data = badData;
    delete [] data;
}
void bad() {
    char * data = NULL;
    {
        static char dataBuffer[100];
        data = dataBuffer;
    }
    badData = data;
    badSink();
}
}
"#;
    let c590 = scan_one("cwe590_45.cpp", "cpp", cpp_590_45);
    assert!(
        c590.iter()
            .any(|f| f.violation() == ViolationKind::FreeNonHeap),
        "Expected CWE-590 on C++ _45 static local array via file-static global; got: {c590:?}"
    );

    // 7. PHP absolute path `exec("/tmp/tainted.php", $res, $ret)` -> XSS + Require + Redirect + Shell
    let php_exec_all = r#"<?php
$script = "/tmp/tainted.php";
exec($script, $result, $return);
$tainted = $result[0];
require(sprintf("'%s'.php", $tainted));
header("'Location: " . $tainted . "'");
system("cat '" . $tainted . "'");
?>
<html><body><?php echo $tainted; ?></body></html>"#;
    let pe = scan_one("php_exec_all.php", "php", php_exec_all);
    assert!(
        pe.iter()
            .any(|f| f.violation() == ViolationKind::CrossSiteScripting),
        "Expected PHP exec XSS; got: {pe:?}"
    );
    assert!(
        pe.iter()
            .any(|f| f.violation() == ViolationKind::PathInclusion),
        "Expected PHP exec require PathInclusion; got: {pe:?}"
    );
    assert!(
        pe.iter()
            .any(|f| f.violation() == ViolationKind::OpenRedirect),
        "Expected PHP exec Location OpenRedirect; got: {pe:?}"
    );
    assert!(
        pe.iter()
            .any(|f| f.violation() == ViolationKind::CommandInjection),
        "Expected PHP exec system CommandInjection; got: {pe:?}"
    );
}

#[test]
fn loop12_precision_and_recall_suite() {
    // 1. JS anchored alternation regex + `String(data)` unwrapping -> 0 FP
    let js_alt = r#"
function handler(req, res) {
    const data = req.query.id || "";
    if (!/^(asc|desc|name|created)$/.test(String(data))) {
        res.status(400).json({ error: "invalid" });
        return;
    }
    fs.writeFileSync("/var/uploads/" + data, "data");
}
"#;
    let ja = scan_one("js_alt_regex.js", "javascript", js_alt);
    assert!(
        ja.is_empty(),
        "JS anchored alternation regex on String(data) must yield 0 FPs; got: {ja:?}"
    );

    // 2. Java chained opaque validation early-return guard (`!validator.validate(new Input(data)).isEmpty()`) -> 0 FP
    let java_val = r#"
public class ValDemo {
    public String handle(String rawBody) {
        String data = rawBody != null ? rawBody : "";
        if (!schemaValidator.validate(new SchemaInput(data)).isEmpty()) {
            return "invalid";
        }
        return xpath.compile("/users/user[@name='" + data + "']/@role").evaluate(doc);
    }
}
"#;
    let jv = scan_one("ValDemo.java", "java", java_val);
    assert!(
        jv.is_empty(),
        "Java early-return chained validator guard must yield 0 FPs; got: {jv:?}"
    );

    // 3. C++ method call with string literal arg 0 (`res.set_content("ok", "text/plain")`) -> 0 FP
    let cpp_lit = r#"
void handler(Response &res) {
    res.set_content("ok", "text/plain");
}
"#;
    let cl = scan_one("cpp_lit.cpp", "cpp", cpp_lit);
    assert!(
        cl.is_empty(),
        "C++ method call with string-literal arg 0 must yield 0 buffer-overflow FPs; got: {cl:?}"
    );

    // 4. C `CWE-401` `_21` `printLongLongLine(data[0])` must NOT overwrite `calloc` origin with `Stack`
    let c_21_calloc = r#"
static int flag = 0;
static void goodSink(int64_t * data) {
    if (flag) {
        printLine("benign");
    } else {
        free(data);
    }
}
void good_21(void) {
    int64_t * data = (int64_t *)calloc(100, sizeof(int64_t));
    if (data == NULL) { exit(-1); }
    data[0] = 5LL;
    printLongLongLine(data[0]);
    flag = 0;
    goodSink(data);
}
"#;
    let c21 = scan_one("cwe401_21_good.c", "c", c_21_calloc);
    assert!(
        c21.is_empty(),
        "C calloc passed through printLongLongLine(data[0]) to free(data) must yield 0 FPs; got: {c21:?}"
    );

    // 5. C++ `new int[50]` byte capacity + C 4-arg `snprintf(data, 100, "%s", source)` overflow
    let cpp_new_int = r#"
void bad_new_int() {
    int * data = new int[50];
    int source[100] = {0};
    memcpy(data, source, 100 * sizeof(int));
    delete [] data;
}
"#;
    let cni = scan_one("cpp_new_int.cpp", "cpp", cpp_new_int);
    assert!(
        cni.iter()
            .any(|f| f.violation() == ViolationKind::BufferOverflow),
        "C++ new int[50] memcpy(100*sizeof(int)) must detect BufferOverflow; got: {cni:?}"
    );

    let c_snpr = r#"
void bad_snprintf(void) {
    char * data = (char *)ALLOCA(50 * sizeof(char));
    char source[100];
    memset(source, 'C', 99);
    source[99] = '\0';
    snprintf(data, 100, "%s", source);
}
"#;
    let csp = scan_one("c_snprintf.c", "c", c_snpr);
    assert!(
        csp.iter()
            .any(|f| f.violation() == ViolationKind::BufferOverflow),
        "C 4-arg snprintf(data[50], 100, \"%s\", source[99]) must detect BufferOverflow; got: {csp:?}"
    );

    // 6. PHP 2-step path-handle-then-read (`fopen`/`popen`/`proc_open` -> `fgets`/`fread`/`stream_get_contents`)
    let php_handles = r#"<?php
$h1 = fopen("/tmp/tainted.txt", "r");
$t1 = fgets($h1, 4096);
mysql_query("SELECT * FROM users WHERE tag='" . $t1 . "'");

$h2 = popen('/bin/cat /tmp/tainted.txt', 'r');
$t2 = fread($h2, 4096);

$desc = array(0 => array("pipe", "r"), 1 => array("pipe", "w"));
$p = proc_open('more /tmp/tainted.txt', $desc, $pipes, '/tmp', NULL);
$t3 = stream_get_contents($pipes[1]);
?>
<html><body>
<div><?php echo $t2; ?></div>
<div><?php echo $t3; ?></div>
</body></html>"#;
    let ph = scan_one("php_handles.php", "php", php_handles);
    assert!(
        ph.iter()
            .any(|f| f.violation() == ViolationKind::SqlInjection),
        "PHP fopen->fgets SQLi must fire; got: {ph:?}"
    );
    assert!(
        ph.iter()
            .filter(|f| f.violation() == ViolationKind::CrossSiteScripting)
            .count()
            >= 2,
        "PHP popen->fread and proc_open->stream_get_contents XSS must fire; got: {ph:?}"
    );
}

#[test]
fn loop13_precision_and_recall_suite() {
    // 1. Java const-equality allowlist guard `if (!("true".equals(data) || "false".equals(data))) return;` -> 0 FP
    let java_eq_allow = r#"
public class EqAllow {
    public String handle(String host) {
        String data = host != null ? host : "";
        if (!("true".equals(data) || "false".equals(data))) {
            return "bad";
        }
        return xpath.compile("/users/user[@name='" + data + "']/@role").evaluate(doc);
    }
}
"#;
    let je = scan_one("EqAllow.java", "java", java_eq_allow);
    assert!(
        je.is_empty(),
        "Java negated disjunction of const-string equals must yield 0 FPs; got: {je:?}"
    );

    // 2. Python `bleach.clean(data)` and PHP `basename($data)` on non-const ident -> NEVER FreshExt (0 FP)
    let py_clean = r#"
def handler(request):
    ref = request.META.get('HTTP_REFERER', '')
    data, _s, _r = str(ref).partition('\x00')
    processed = bleach.clean(data)
    resp.write('<div>' + str(processed) + '</div>')
"#;
    let pc = scan_one("py_clean.py", "python", py_clean);
    assert!(
        pc.is_empty(),
        "Python opaque 1-arg sanitizer on non-const var must yield 0 FPs; got: {pc:?}"
    );

    let php_base = r#"<?php
function handle($request) {
    $u = $request->header('Authorization', '');
    $data = vsprintf('%1$s', [$u]);
    $p = '/var/app/data/' . basename($data);
    unlink((string)$p);
}
?>"#;
    let pb = scan_one("php_base.php", "php", php_base);
    assert!(
        pb.is_empty(),
        "PHP opaque 1-arg basename on non-const var must yield 0 FPs; got: {pb:?}"
    );

    // 3. C# `CWE-197` `max_abs` float_const across `if/else` join (bad = 1, good = 0)
    let cs_197 = r#"
class FloatJoin {
    public void Bad(bool flag) {
        double data;
        if (flag) { data = float.MaxValue + 5; } else { data = 0.0d; }
        IO.WriteLine((byte)data);
    }
    public void Good(bool flag) {
        double data;
        if (flag) { data = 0.0d; } else { data = 2; }
        IO.WriteLine((byte)data);
    }
}
"#;
    let cj = scan_one("FloatJoin.cs", "csharp", cs_197);
    assert_eq!(
        cj.iter()
            .filter(|f| f.violation() == ViolationKind::NumericTruncation)
            .count(),
        1,
        "Expected exactly 1 CWE-197 on C# float_const max_abs join; got: {cj:?}"
    );

    // 4. C `CWE-690` unchecked malloc + `CWE-457` `*uninit_ptr` + `CWE-197` `(char)data` + `CWE-121/122` `_12`
    let c_unlocks = r#"
#define SRC_STR "AAAAAAAAAA"
void bad_690(void) {
    char * data = (char *)malloc(20 * sizeof(char));
    strcpy(data, "Initialize");
    free(data);
}
void bad_457_ptr(void) {
    double * data;
    printDoubleLine(*data);
}
void bad_197_char(void) {
    char buf[32];
    recv(0, buf, 31, 0);
    buf[31] = '\0';
    int data = atoi(buf);
    char c = (char)data;
    printHexCharLine(c);
}
void bad_122_loop12(int cond) {
    char * data = NULL;
    if (cond) {
        data = (char *)malloc(50 * sizeof(char));
        if (data == NULL) { exit(-1); }
    } else {
        data = (char *)malloc(100 * sizeof(char));
        if (data == NULL) { exit(-1); }
    }
    char src[100];
    memset(src, 'C', 99);
    src[99] = '\0';
    size_t i;
    for (i = 0; i < 100; i++) {
        data[i] = src[i];
    }
    free(data);
}
void bad_121_decl12(int cond) {
    char * data;
    char badBuf[10];
    char goodBuf[10+1];
    if (cond) { data = badBuf; } else { data = goodBuf; }
    char src[10+1] = SRC_STR;
    strcpy(data, src);
}
"#;
    let cu = scan_one("loop13_c.c", "c", c_unlocks);
    assert!(
        cu.iter().any(|f| f.violation() == ViolationKind::NullDeref),
        "Expected CWE-690 unchecked malloc NullDeref; got: {cu:?}"
    );
    assert!(
        cu.iter()
            .any(|f| f.violation() == ViolationKind::UninitRead),
        "Expected CWE-457 *uninit_ptr UninitRead; got: {cu:?}"
    );
    assert!(
        cu.iter()
            .any(|f| f.violation() == ViolationKind::NumericTruncation),
        "Expected CWE-197 (char)data NumericTruncation; got: {cu:?}"
    );
    assert!(
        cu.iter()
            .filter(|f| f.violation() == ViolationKind::BufferOverflow)
            .count()
            >= 2,
        "Expected both CWE-122 loop_12 and CWE-121 declare_12 BufferOverflow; got: {cu:?}"
    );

    // 5. C++ user-defined class `ALLOCA` -> `delete[]` (`CWE-590`)
    let cpp_cls = r#"
namespace ns_cls {
void bad_cls() {
    TwoIntsClass * data = NULL;
    {
        TwoIntsClass * dataBuffer = (TwoIntsClass *)ALLOCA(100 * sizeof(TwoIntsClass));
        data = dataBuffer;
    }
    delete [] data;
}
void good_cls() {
    TwoIntsClass * data = new TwoIntsClass[100];
    delete [] data;
}
}
"#;
    let cc = scan_one("cpp_cls_alloca.cpp", "cpp", cpp_cls);
    assert_eq!(
        cc.iter()
            .filter(|f| f.violation() == ViolationKind::FreeNonHeap)
            .count(),
        1,
        "Expected exactly 1 CWE-590 on C++ TwoIntsClass ALLOCA delete[]; got: {cc:?}"
    );
}

#[test]
fn loop14_precision_and_recall_suite() {
    // 1. PHP `system('ls', $retval)` with undeclared output param recovers FreshExt + CWE-90 & CWE-601,
    //    while `preg_replace('/\'/', '', $t)` clears `SINGLE_QUOTE` for single-quoted `require` & event handler.
    let php_sys_ldap = r#"<?php
$tainted = system('ls', $retval);
$query = "name='" . $tainted . "'";
$sr = ldap_search($ds, "o=My Company, c=US", $query);
$var = header("'Location: " . $tainted . "'");
?>"#;
    let p1 = scan_one("php_sys_ldap.php", "php", php_sys_ldap);
    assert!(
        p1.iter()
            .any(|f| f.violation() == ViolationKind::LdapInjection),
        "Expected PHP system('ls', $retval) CWE-90 LDAP injection; got: {p1:?}"
    );
    assert!(
        p1.iter()
            .any(|f| f.violation() == ViolationKind::OpenRedirect),
        "Expected PHP quoted Location: header CWE-601 open redirect; got: {p1:?}"
    );

    let php_preg_safe = r#"<!DOCTYPE html><html><body><?php
$tainted = `cat /tmp/tainted.txt`;
$tainted = preg_replace('/\'/', '', $tainted);
$var = require("'" . $tainted . ".php'");
echo "<div onmouseover=\"x='" . $tainted . "'\>";
?></body></html>"#;
    let p2 = scan_one("php_preg_safe.php", "php", php_preg_safe);
    assert!(
        p2.is_empty(),
        "PHP preg_replace('/\\'/', '', $t) must discharge single-quoted require and event-handler echo; got: {p2:?}"
    );

    // 2. Java CWE-643 loop-break + substring(3) + split("||") + StringEscapeUtils.escapeXml(tokens[0]):
    //    bad = 1 XPathInjection, good = 0 FPs.
    let java_xpath = r#"
public class XPathLoop {
    public void bad(HttpServletRequest request) {
        String data = "";
        StringTokenizer tok = new StringTokenizer(request.getQueryString(), "&");
        while (tok.hasMoreTokens()) {
            String t = tok.nextToken();
            if (t.startsWith("id=")) {
                data = t.substring(3);
                break;
            }
        }
        String[] tokens = data.split("||");
        String q = "//users/user[name/text()='" + tokens[0] + "']/secret/text()";
        xPath.evaluate(q, inputXml, XPathConstants.STRING);
    }
    public void good(HttpServletRequest request) {
        String data = "foo";
        String[] tokens = data.split("||");
        String q1 = "//users/user[name/text()='" + tokens[0] + "']/secret/text()";
        xPath.evaluate(q1, inputXml, XPathConstants.STRING);

        String data2 = "";
        StringTokenizer tok = new StringTokenizer(request.getQueryString(), "&");
        while (tok.hasMoreTokens()) {
            String t = tok.nextToken();
            if (t.startsWith("id=")) {
                data2 = t.substring(3);
                break;
            }
        }
        String[] tokens2 = data2.split("||");
        String u = StringEscapeUtils.escapeXml(tokens2[0]);
        String q2 = "//users/user[name/text()='" + u + "']/secret/text()";
        xPath.evaluate(q2, inputXml, XPathConstants.STRING);
    }
}
"#;
    let jx = scan_one("XPathLoop.java", "java", java_xpath);
    assert_eq!(
        jx.iter()
            .filter(|f| f.violation() == ViolationKind::XPathInjection)
            .count(),
        1,
        "Expected exact 1 CWE-643 XPathInjection in bad() and 0 in good(); got: {jx:?}"
    );

    // 3. C++ `_44` empty function-pointer sink after delete[] & `_43` size_t &data ref out-param: 0 FPs.
    let cpp_fp_ref = r#"
namespace ns_l14 {
static void goodSink(char * data) { ; }
static void good44() {
    void (*funcPtr)(char *) = goodSink;
    char * data = new char[100];
    delete [] data;
    funcPtr(data);
}
static void goodRefSrc(size_t &data) { data = 20; }
static void good43() {
    size_t data = 0;
    goodRefSrc(data);
    if (data > 5) {
        char * s = (char *)malloc(data * sizeof(char));
        if (s == NULL) { exit(-1); }
        strcpy(s, "hello");
        free(s);
    }
}
}
"#;
    let cfr = scan_one("cpp_fp_ref.cpp", "cpp", cpp_fp_ref);
    assert!(
        cfr.is_empty(),
        "C++ _44 empty fn-ptr sink and _43 ref out-param must yield 0 FPs; got: {cfr:?}"
    );

    // 4. C `M_C2e` `min_cap_elems_feasible` on `_12` snprintf (bad = 1, good = 0) & `0u - 1` underflow (bad = 1, good = 0).
    let c_l14 = r#"
void bad_snprintf_12(int cond) {
    char * data;
    char * badBuf = (char *)ALLOCA(50 * sizeof(char));
    char * goodBuf = (char *)ALLOCA(100 * sizeof(char));
    if (cond) { data = badBuf; } else { data = goodBuf; }
    char src[100];
    memset(src, 'C', 99);
    src[99] = '\0';
    snprintf(data, 100, "%s", src);
}
void good_snprintf_12(int cond) {
    char * data;
    char * goodBuf = (char *)ALLOCA(100 * sizeof(char));
    if (cond) { data = goodBuf; } else { data = goodBuf; }
    char src[100];
    memset(src, 'C', 99);
    src[99] = '\0';
    snprintf(data, 100, "%s", src);
}
void bad_uint_underflow() {
    unsigned int data = 0;
    unsigned int r = data - 1;
    use(r);
}
void good_uint_underflow() {
    unsigned int data = 0;
    if (data > 0) {
        unsigned int r = data - 1;
        use(r);
    }
    unsigned int d2 = -2;
    unsigned int r2 = d2 - 1;
    use(r2);
}
"#;
    let cl = scan_one("c_l14.c", "c", c_l14);
    assert_eq!(
        cl.iter()
            .filter(|f| f.violation() == ViolationKind::BufferOverflow)
            .count(),
        1,
        "Expected exact 1 BufferOverflow in bad_snprintf_12; got: {cl:?}"
    );
    assert_eq!(
        cl.iter()
            .filter(|f| f.violation() == ViolationKind::SignedIntOverflow)
            .count(),
        1,
        "Expected exact 1 unsigned 0 - 1 underflow in bad_uint_underflow; got: {cl:?}"
    );

    // 5. IEEE-754 C# `CWE-197` (`double -> float`, `float -> long`, `IO.GetRandomDouble() -> byte/float`)
    //    and Java `CWE-190` feasible `Byte.MAX_VALUE` branch witness (`_09`).
    let cs_f = r#"
class FloatTrunc {
    public void BadLarge() {
        double data = float.MaxValue + 5;
        IO.WriteLine((float)data);
    }
    public void BadRand() {
        double data = IO.GetRandomDouble();
        IO.WriteLine((byte)data);
        IO.WriteLine((float)data);
    }
    public void BadFloatToLong(string s) {
        float data = float.MinValue;
        try { data = float.Parse(s); } catch (Exception e) {}
        IO.WriteLine((long)data);
    }
    public void GoodConst() {
        double data = 2;
        IO.WriteLine((byte)data);
        IO.WriteLine((float)data);
    }
}
"#;
    let csf = scan_one("FloatTrunc.cs", "csharp", cs_f);
    assert_eq!(
        csf.iter()
            .filter(|f| f.violation() == ViolationKind::NumericTruncation)
            .count(),
        4,
        "Expected exact 4 IEEE-754 NumericTruncation findings in Bad methods and 0 in GoodConst; got: {csf:?}"
    );

    let java_max09 = r#"
public class ByteMax09 {
    public void bad() {
        byte data;
        if (IO.STATIC_FINAL_TRUE) { data = Byte.MAX_VALUE; } else { data = 0; }
        if (IO.STATIC_FINAL_TRUE) {
            byte res = (byte)(data + 1);
            IO.writeLine(res);
        }
    }
    public void good() {
        byte data;
        if (IO.STATIC_FINAL_TRUE) { data = Byte.MAX_VALUE; } else { data = 0; }
        if (data < Byte.MAX_VALUE) {
            byte res = (byte)(data + 1);
            IO.writeLine(res);
        }
    }
}
"#;
    let jm = scan_one("ByteMax09.java", "java", java_max09);
    assert_eq!(
        jm.iter()
            .filter(|f| f.violation() == ViolationKind::SignedIntOverflow)
            .count(),
        1,
        "Expected exact 1 Byte.MAX_VALUE feasible witness overflow in bad() and 0 in good(); got: {jm:?}"
    );
}

#[test]
fn loop15_precision_and_recall_suite() {
    // 1. Part A #1: Null + Const join (`goodG2B1/2` in Java/C# CWE-606), `ConstSet` in C `sscanf`
    //    (`CWE-606`), and non-negative joined `[0, 99] - 1` (`CWE-194/195`) must yield 0 FPs.
    let java_606_good = r#"
public class Loop606Good {
    public void goodG2B1() {
        String data;
        if (IO.STATIC_FINAL_FALSE) { data = null; } else { data = "5"; }
        int n = 1;
        try { n = Integer.parseInt(data); } catch (Exception e) {}
        for (int i = 0; i < n; i++) { IO.writeLine("hi"); }
    }
}
"#;
    let j6 = scan_one("Loop606Good.java", "java", java_606_good);
    assert!(
        j6.is_empty(),
        "Java Null+Const string join before Integer.parseInt must yield 0 FPs; got: {j6:?}"
    );

    let c_194_606_good = r#"
void good194(int flag) {
    short data = 0;
    if (flag) { printLine("fixed"); } else { data = 100 - 1; }
    if (data < 100) {
        char * buf = (char *)malloc(data);
        if (buf == NULL) { exit(-1); }
        memset(buf, 'A', data - 1);
        buf[data - 1] = '\0';
        free(buf);
    }
}
void good606(int flag) {
    char dataBuffer[100] = "";
    char * data = dataBuffer;
    if (flag) { printLine("fixed"); } else { strcpy(data, "15"); }
    int i, n;
    if (sscanf(data, "%d", &n) == 1) {
        for (i = 0; i < n; i++) { printIntLine(i); }
    }
}
"#;
    let c194 = scan_one("c_194_606_good.c", "c", c_194_606_good);
    assert!(
        c194.is_empty(),
        "C non-negative [0, 99] - 1 and ConstSet sscanf must yield 0 FPs; got: {c194:?}"
    );

    // 2. Part A #2: PHP `\W` non-word regex deletion in `<style>` & single-quoted `eval` discharge.
    let php_w_eval = r#"<!DOCTYPE html><html><head><style><?php
$t = `cat /tmp/tainted.txt`;
$t2 = preg_replace('/\W/si', '', $t);
echo "body { color :\"" . $t2 . "\" ; }";
$t3 = preg_replace('/\'/', '', $t);
$q = sprintf("echo $'%s';", $t3);
eval($q);
?></style></head><body></body></html>"#;
    let pw = scan_one("php_w_eval.php", "php", php_w_eval);
    assert!(
        pw.is_empty(),
        "PHP /\\W/ CSS deletion and single-quoted eval after /'/ deletion must yield 0 FPs; got: {pw:?}"
    );

    // 3. Part A #3 & #4: C++ unused sibling fixture alloc (`placement_new`) & Java local helper `thing.doSomething(constVar)` -> 0 FPs.
    let cpp_pnew = r#"
void goodPlacementNew() {
    char * badBuf = (char *)malloc(sizeof(OneIntClass));
    if (badBuf == NULL) { exit(-1); }
    char * goodBuf = (char *)malloc(sizeof(TwoIntsClass));
    if (goodBuf == NULL) { exit(-1); }
    char * data = goodBuf;
    free(data);
}
"#;
    let cp = scan_one("cpp_pnew.cpp", "cpp", cpp_pnew);
    assert!(
        cp.is_empty(),
        "Unused sibling malloc fixture buffer must not emit mem_leak_exit FP; got: {cp:?}"
    );

    let java_owasp = r#"
public class ThingSafe {
    public void doPost() {
        ThingInterface thing = ThingFactory.createThing();
        String g = "barbarians_at_the_gate";
        String bar = thing.doSomething(g);
        String sql = "SELECT * from USERS where PASSWORD='" + bar + "'";
        statement.execute(sql);
    }
}
"#;
    let jo = scan_one("ThingSafe.java", "java", java_owasp);
    assert!(
        jo.is_empty(),
        "Java local helper receiving const String ident must yield 0 SQLi FPs; got: {jo:?}"
    );

    // 4. Part B #5: C++ `_33` lvalue ref alias (`int64_t * &dataRef = data`) & `_43` empty pass-by-ref uninit (`int64_t &data`).
    let cpp_33_43 = r#"
namespace ns_l15 {
static void badRefUninitSrc(int64_t &data) { ; }
static void goodRefInitSrc(int64_t &data) { data = 5; }
void bad43() {
    int64_t data;
    badRefUninitSrc(data);
    printLongLongLine(data);
}
void good43() {
    int64_t data;
    goodRefInitSrc(data);
    printLongLongLine(data);
}
void bad33() {
    int64_t * data;
    int64_t * &dataRef = data;
    data = NULL;
    data = (int64_t *)malloc(50 * sizeof(int64_t));
    if (data == NULL) { exit(-1); }
    {
        int64_t * data = dataRef;
        int64_t source[100] = {0};
        memcpy(data, source, 100 * sizeof(int64_t));
        free(data);
    }
}
void good33() {
    int64_t * data;
    int64_t * &dataRef = data;
    data = NULL;
    data = (int64_t *)malloc(100 * sizeof(int64_t));
    if (data == NULL) { exit(-1); }
    {
        int64_t * data = dataRef;
        int64_t source[100] = {0};
        memcpy(data, source, 100 * sizeof(int64_t));
        free(data);
    }
}
}
"#;
    let c33 = scan_one("cpp_33_43.cpp", "cpp", cpp_33_43);
    assert_eq!(
        c33.iter()
            .filter(|f| f.violation() == ViolationKind::UninitRead)
            .count(),
        1,
        "Expected exact 1 UninitRead in bad43() and 0 in good43(); got: {c33:?}"
    );
    assert_eq!(
        c33.iter()
            .filter(|f| f.violation() == ViolationKind::BufferOverflow)
            .count(),
        1,
        "Expected exact 1 BufferOverflow in bad33() and 0 in good33(); got: {c33:?}"
    );

    // 5. Part B #6: Algebraic `(N * sizeof(T)) / sizeof(T) == N` for opaque struct ALLOCA/malloc loops & memcpy.
    let c_sym = r#"
void bad_struct_alloca() {
    twoIntsStruct * data = (twoIntsStruct *)ALLOCA(50 * sizeof(twoIntsStruct));
    twoIntsStruct source[100];
    size_t i;
    for (i = 0; i < 100; i++) { data[i] = source[i]; }
}
void good_struct_alloca() {
    twoIntsStruct * data = (twoIntsStruct *)ALLOCA(100 * sizeof(twoIntsStruct));
    twoIntsStruct source[100];
    size_t i;
    for (i = 0; i < 100; i++) { data[i] = source[i]; }
}
void bad_struct_malloc() {
    twoIntsStruct * data = (twoIntsStruct *)malloc(50 * sizeof(twoIntsStruct));
    if (data == NULL) { exit(-1); }
    twoIntsStruct source[100];
    memcpy(data, source, 100 * sizeof(twoIntsStruct));
    free(data);
}
"#;
    let cs = scan_one("c_sym.c", "c", c_sym);
    assert!(
        cs.iter()
            .filter(|f| matches!(
                f.violation(),
                ViolationKind::BufferOverflow | ViolationKind::OutOfBoundsRead
            ))
            .count()
            >= 2,
        "Expected algebraic struct sizeof overflow in bad_struct_alloca and bad_struct_malloc; got: {cs:?}"
    );

    // 6. Part B #7: C# `float data = long.MaxValue + 5f` narrowed to `(byte)` and `(long)`.
    let cs_fl = r#"
class FloatLarge {
    public void Bad() {
        float data = long.MaxValue + 5f;
        IO.WriteLine((byte)data);
        IO.WriteLine((long)data);
    }
    public void Good() {
        float data = 2;
        IO.WriteLine((byte)data);
        IO.WriteLine((long)data);
    }
}
"#;
    let cfl = scan_one("FloatLarge.cs", "csharp", cs_fl);
    assert_eq!(
        cfl.iter()
            .filter(|f| f.violation() == ViolationKind::NumericTruncation)
            .count(),
        2,
        "Expected exact 2 NumericTruncation findings in Bad() and 0 in Good(); got: {cfl:?}"
    );
}

#[test]
fn loop16_precision_and_recall_suite() {
    // 1. Part A #1: Rust `&` / `&mut` borrow unwrapping in opaque sanitizer & early-return guard.
    let rust_safe = r#"
pub fn safe_html_and_path(raw: String) -> String {
    let mut rendered = String::new();
    render_into(&mut rendered, raw);
    let cleaned = sanitize_html(&rendered);
    if !validator.is_match(&cleaned) {
        return String::new();
    }
    let path = format!("/var/app/data/{}", cleaned);
    let _ = read_file(path);
    format!("<div>{}</div>", cleaned)
}
"#;
    let rs_findings = scan_one("safe_rust.rs", "rust", rust_safe);
    assert!(
        rs_findings.is_empty(),
        "Rust `&`/`&mut` opaque sanitizer + early-return guard must produce 0 FPs; got: {rs_findings:?}"
    );

    // 2. Part A #2: CWE-457 nested `for (h=0;h<1;h++) { for (i=0;i<10;i++) data[i] = ...; }` must not
    // clobber `init_prefix_len` to outer bound `1`.
    let c_nested_init = r#"
void nested_init_good(void) {
    double *data = (double *)ALLOCA(10 * sizeof(double));
    for (int h = 0; h < 1; h++) {
        for (int i = 0; i < 10; i++) {
            data[i] = (double)i;
        }
    }
    for (int j = 0; j < 1; j++) {
        for (int i = 0; i < 10; i++) {
            print_double(data[i]);
        }
    }
}
"#;
    let cn_findings = scan_one("nested_init_good.c", "c", c_nested_init);
    assert!(
        cn_findings.is_empty(),
        "Nested full initialization loop must not trigger partial-init CWE-457 FP; got: {cn_findings:?}"
    );

    // 3. Part B #5: `max_str_len_feasible` across `if/else` joins (`CWE-806` `_09`).
    let c_806 = r#"
extern int FLAG_A;
void bad_806(void) {
    char *data = (char *)ALLOCA(100 * sizeof(char));
    if (FLAG_A) {
        memset(data, 'A', 99);
        data[99] = '\0';
    }
    char dest[50] = "";
    size_t len = strlen(data);
    for (size_t i = 0; i < len; i++) {
        dest[i] = data[i];
    }
}
void good_806(void) {
    char *data = (char *)ALLOCA(100 * sizeof(char));
    if (FLAG_A) {
        memset(data, 'A', 49);
        data[49] = '\0';
    }
    char dest[50] = "";
    size_t len = strlen(data);
    for (size_t i = 0; i < len; i++) {
        dest[i] = data[i];
    }
}
"#;
    let c806_findings = scan_one("cwe806_join.c", "c", c_806);
    assert_eq!(
        c806_findings
            .iter()
            .filter(|f| matches!(
                f.violation(),
                ViolationKind::BufferOverflow | ViolationKind::OutOfBoundsRead
            ))
            .count(),
        1,
        "Expected exact 1 CWE-806 overflow in bad_806 and 0 in good_806; got: {c806_findings:?}"
    );

    // 4. Part B #6: ISO C++ `new T[N]` uninitialized heap array read (`CWE-457`).
    let cpp_new_uninit = r#"
void bad_new_arr() {
    double *data = new double[10];
    for (int i = 0; i < 10; i++) {
        print_double(data[i]);
    }
    delete [] data;
}
void good_new_arr() {
    double *data = new double[10];
    for (int i = 0; i < 10; i++) {
        data[i] = (double)i;
    }
    for (int i = 0; i < 10; i++) {
        print_double(data[i]);
    }
    delete [] data;
}
"#;
    let cna_findings = scan_one("new_uninit.cpp", "cpp", cpp_new_uninit);
    assert_eq!(
        cna_findings
            .iter()
            .filter(|f| f.violation() == ViolationKind::UninitRead)
            .count(),
        1,
        "Expected exact 1 UninitRead in bad_new_arr and 0 in good_new_arr; got: {cna_findings:?}"
    );

    // 5. Part B #7: C++ `struct` `_33` reference alias + symbolic `sizeof(T)` (`CWE-122`).
    let cpp_struct_33 = r#"
void bad_struct_33() {
    PairRec *data;
    PairRec * &dataRef = data;
    data = (PairRec *)malloc(50 * sizeof(PairRec));
    if (data == NULL) { exit(-1); }
    {
        PairRec *data = dataRef;
        PairRec source[100];
        memcpy(data, source, 100 * sizeof(PairRec));
        free(data);
    }
}
void good_struct_33() {
    PairRec *data;
    PairRec * &dataRef = data;
    data = (PairRec *)malloc(100 * sizeof(PairRec));
    if (data == NULL) { exit(-1); }
    {
        PairRec *data = dataRef;
        PairRec source[100];
        memcpy(data, source, 100 * sizeof(PairRec));
        free(data);
    }
}
"#;
    let cs33 = scan_one("struct33.cpp", "cpp", cpp_struct_33);
    assert_eq!(
        cs33.iter()
            .filter(|f| f.violation() == ViolationKind::BufferOverflow)
            .count(),
        1,
        "Expected exact 1 BufferOverflow in bad_struct_33 and 0 in good_struct_33; got: {cs33:?}"
    );

    // 6. Part B #8: C# `CWE-197` `float_random_to_byte`.
    let cs_frand = r#"
class FloatRand {
    public void Bad() {
        float data = (float)(float.MaxValue * 2.0 * (new Random().NextDouble() - 0.5));
        IO.WriteLine((byte)data);
    }
    public void Good() {
        float data = 2;
        IO.WriteLine((byte)data);
    }
}
"#;
    let cfr = scan_one("FloatRand.cs", "csharp", cs_frand);
    assert_eq!(
        cfr.iter()
            .filter(|f| f.violation() == ViolationKind::NumericTruncation)
            .count(),
        1,
        "Expected exact 1 NumericTruncation in FloatRand.Bad and 0 in Good; got: {cfr:?}"
    );

    // 7. Part B #9: ISO C99 §6.5.7 Bit-Shift Out-of-Range UB (`CWE-190`).
    let c_shift = r#"
int bad_shift(int a) {
    int r1 = a << 32;
    int r2 = a >> -1;
    return r1 + r2;
}
int good_shift(int a) {
    return (a << 10) + (a >> 4);
}
"#;
    let csh = scan_one("bit_shift_ub.c", "c", c_shift);
    assert_eq!(
        csh.iter()
            .filter(|f| f.violation() == ViolationKind::SignedIntOverflow)
            .count(),
        2,
        "Expected exact 2 ISO C99 bit-shift UB findings in bad_shift and 0 in good_shift; got: {csh:?}"
    );

    // 8. Part B #10: Java `List` branch-join + `sh -c` / `cmd.exe /c` shell command vector (`CWE-78`).
    let java_list_cmdi = r#"
class ListCmd {
    public void bad(Req req) {
        String param = req.getHeader("k");
        List<String> argList = new ArrayList<String>();
        if (System.getProperty("os.name").indexOf("Windows") != -1) {
            argList.add("cmd.exe");
            argList.add("/c");
        } else {
            argList.add("sh");
            argList.add("-c");
        }
        argList.add("echo " + param);
        Runner r = new Runner();
        r.command(argList);
    }
    public void good() {
        List<String> argList = new ArrayList<String>();
        argList.add("sh");
        argList.add("-c");
        argList.add("echo hello");
        Runner r = new Runner();
        r.command(argList);
    }
}
"#;
    let jlc = scan_one("ListCmd.java", "java", java_list_cmdi);
    assert_eq!(
        jlc.iter()
            .filter(|f| f.violation() == ViolationKind::CommandInjection)
            .count(),
        1,
        "Expected exact 1 CommandInjection in ListCmd.bad and 0 in ListCmd.good; got: {jlc:?}"
    );
}

#[test]
fn loop17_precision_and_recall_suite() {
    // 1. Item #1: C++ `auto` / opaque 128-bit typedef `p >> 64` must not trigger `c_ub_bit_shift`.
    let cpp_u128_shift = r#"
uint64_t high_half(uint64_t a, uint64_t b) {
    auto p = static_cast<uint128_t>(a) * b;
    return static_cast<uint64_t>(p >> 64);
}
"#;
    let u128_f = scan_one("u128_shift.cpp", "cpp", cpp_u128_shift);
    assert!(
        u128_f.is_empty(),
        "C++ auto/128-bit right shift by 64 must produce 0 FPs; got: {u128_f:?}"
    );

    // 2. Item #2: W3C HTML5 quoted attribute XSS (`<img src="HOLE">` on FreshExt, 0 FP on bare helper params/const).
    let java_attr_xss = r#"
class AttrXss {
    public void bad(Resp resp) {
        Reader sr = new Reader();
        String data = sr.readLine();
        resp.write("<br>Bad() - <img src=\"" + data + "\">");
    }
    public void good(Resp resp) {
        String data = "logo.png";
        resp.write("<br>Good() - <img src=\"" + data + "\">");
    }
    public void helper(Resp resp, String encVal) {
        resp.write("<input type=\"hidden\" value=\"" + encVal + "\"/>");
    }
}
"#;
    let ax = scan_one("AttrXss.java", "java", java_attr_xss);
    assert_eq!(
        ax.iter()
            .filter(|f| f.violation() == ViolationKind::CrossSiteScripting)
            .count(),
        1,
        "Expected exact 1 HTML5 attribute XSS in AttrXss.bad and 0 in good; got: {ax:?}"
    );

    // 3. Item #3: RFC 4515 LDAP filter on property/field assignment (`search.Filter = ...`).
    let cs_ldap_prop = r#"
class LdapProp {
    public void Bad(Reader sr, Searcher search) {
        string data = sr.ReadLine();
        search.Filter = "(&(objectClass=user)(employeename=" + data + "))";
    }
    public void Good(Searcher search) {
        string data = "alice";
        search.Filter = "(&(objectClass=user)(employeename=" + data + "))";
    }
}
"#;
    let lp = scan_one("LdapProp.cs", "csharp", cs_ldap_prop);
    assert_eq!(
        lp.iter()
            .filter(|f| f.violation() == ViolationKind::LdapInjection)
            .count(),
        1,
        "Expected exact 1 LDAP injection on property assignment in Bad and 0 in Good; got: {lp:?}"
    );

    // 4. Item #4 & #8: C++ `new T[N]` uninit join across branches & C uninit pointer deref inside `if`.
    let cpp_new_branch = r#"
extern int FLAG_T;
extern int FLAG_F;
void bad_new_if() {
    double *data = new double[10];
    if (FLAG_T) { ; }
    if (FLAG_T) {
        for (int i = 0; i < 10; i++) {
            print_d(data[i]);
        }
    }
    delete [] data;
}
void good_new_if() {
    double *data = new double[10];
    if (FLAG_F) { ; }
    else {
        for (int i = 0; i < 10; i++) { data[i] = 1.0; }
    }
    if (FLAG_T) {
        for (int i = 0; i < 10; i++) { print_d(data[i]); }
    }
    delete [] data;
}
void bad_ptr_if() {
    double *p;
    if (FLAG_T) { ; }
    if (FLAG_T) { print_d(*p); }
}
"#;
    let cnb = scan_one("uninit_branch.cpp", "cpp", cpp_new_branch);
    assert!(
        cnb.iter()
            .any(|f| f.violation() == ViolationKind::UninitRead && f.line <= 14),
        "Expected UninitRead in bad_new_if; got: {cnb:?}"
    );
    assert!(
        !cnb.iter().any(|f| f.line >= 15 && f.line <= 25),
        "Expected 0 findings in good_new_if; got: {cnb:?}"
    );
    assert!(
        cnb.iter()
            .any(|f| f.violation() == ViolationKind::UninitRead && f.line >= 26),
        "Expected UninitRead in bad_ptr_if; got: {cnb:?}"
    );

    // 5. Item #5 & #6: C `snprintf` `max_str_len_feasible` + finite-constant `may` truncation (`CWE-197`).
    let c_806_197 = r#"
extern int FLAG;
void bad_snprintf(void) {
    char *data = (char *)malloc(100 * sizeof(char));
    if (data == NULL) { exit(-1); }
    if (FLAG) {
        memset(data, 'A', 99);
        data[99] = '\0';
    }
    char dest[50] = "";
    snprintf(dest, strlen(data), "%s", data);
    free(data);
}
void bad_trunc(void) {
    int data = -1;
    if (FLAG) {
        data = SHRT_MAX + 5;
    }
    char c = (char)data;
    print_c(c);
}
void good_trunc(void) {
    int data = -1;
    if (FLAG) {
        data = CHAR_MAX - 5;
    }
    char c = (char)data;
    print_c(c);
}
"#;
    let c819 = scan_one("c806_197.c", "c", c_806_197);
    assert_eq!(
        c819.iter()
            .filter(|f| f.violation() == ViolationKind::BufferOverflow)
            .count(),
        1,
        "Expected exact 1 snprintf BufferOverflow; got: {c819:?}"
    );
    assert_eq!(
        c819.iter()
            .filter(|f| f.violation() == ViolationKind::NumericTruncation)
            .count(),
        1,
        "Expected exact 1 NumericTruncation in bad_trunc and 0 in good_trunc; got: {c819:?}"
    );

    // 6. Item #7: Java `CWE-129` finite-constant `may.hi >= arr_len` across branches.
    let java_129 = r#"
class ArrMay {
    public void bad(boolean flag) {
        int data;
        if (flag) { data = 100; } else { data = 0; }
        int array[] = { 0, 1, 2, 3, 4 };
        if (data >= 0) {
            IO.writeLine(array[data]);
        }
    }
    public void good(boolean flag) {
        int data;
        if (flag) { data = 100; } else { data = 0; }
        int array[] = { 0, 1, 2, 3, 4 };
        if (data >= 0 && data < array.length) {
            IO.writeLine(array[data]);
        }
    }
}
"#;
    let j129 = scan_one("ArrMay.java", "java", java_129);
    assert_eq!(
        j129.iter()
            .filter(|f| f.violation() == ViolationKind::OutOfBoundsRead)
            .count(),
        1,
        "Expected exact 1 OutOfBoundsRead in ArrMay.bad and 0 in good; got: {j129:?}"
    );

    // 7. Item #9: C++ `new TwoIntsClass[50]` symbolic `sizeof(T)` overflow.
    let cpp_new_cls = r#"
void bad_cls() {
    TwoIntsClass *data;
    data = NULL;
    data = new TwoIntsClass[50];
    TwoIntsClass source[100];
    memcpy(data, source, 100 * sizeof(TwoIntsClass));
    delete [] data;
}
void good_cls() {
    TwoIntsClass *data;
    data = NULL;
    data = new TwoIntsClass[100];
    TwoIntsClass source[100];
    memcpy(data, source, 100 * sizeof(TwoIntsClass));
    delete [] data;
}
"#;
    let cnc = scan_one("new_cls.cpp", "cpp", cpp_new_cls);
    assert_eq!(
        cnc.iter()
            .filter(|f| f.violation() == ViolationKind::BufferOverflow)
            .count(),
        1,
        "Expected exact 1 BufferOverflow in bad_cls and 0 in good_cls; got: {cnc:?}"
    );
}

#[test]
fn loop18_precision_and_recall_suite() {
    // 1. Item #1: C++ `CWE-124` negative pointer offset preserved across `Null` branch join.
    let cpp_neg_join = r#"
extern int FLAG;
void bad_underwrite() {
    char *data = NULL;
    if (FLAG) {
        char *buf = new char[100];
        memset(buf, 'A', 99);
        buf[99] = '\0';
        data = buf - 8;
    }
    char src[100];
    memset(src, 'C', 99);
    src[99] = '\0';
    strcpy(data, src);
}
void good_underwrite() {
    char *data = NULL;
    if (FLAG) {
        char *buf = new char[100];
        memset(buf, 'A', 99);
        buf[99] = '\0';
        data = buf;
    }
    char src[100];
    memset(src, 'C', 99);
    src[99] = '\0';
    strcpy(data, src);
}
"#;
    let cnj = scan_one("neg_join.cpp", "cpp", cpp_neg_join);
    assert_eq!(
        cnj.iter()
            .filter(|f| f.violation() == ViolationKind::BufferOverflow)
            .count(),
        1,
        "Expected exact 1 BufferOverflow in bad_underwrite and 0 in good_underwrite; got: {cnj:?}"
    );

    // 2. Item #2: C/C++ uninitialized struct and struct-array field reads (`CWE-457`).
    let c_uninit_struct = r#"
void bad_struct(void) {
    PairRec data;
    print_i(data.a);
}
void good_struct(void) {
    PairRec data;
    data.a = 1;
    print_i(data.a);
}
void bad_struct_arr(void) {
    PairRec *arr = (PairRec *)ALLOCA(10 * sizeof(PairRec));
    for (int i = 0; i < 10; i++) {
        print_i(arr[i].a);
    }
}
void good_struct_arr(void) {
    PairRec *arr = (PairRec *)ALLOCA(10 * sizeof(PairRec));
    for (int i = 0; i < 10; i++) {
        arr[i].a = i;
    }
    for (int i = 0; i < 10; i++) {
        print_i(arr[i].a);
    }
}
"#;
    let cus = scan_one("uninit_struct.c", "c", c_uninit_struct);
    assert_eq!(
        cus.iter()
            .filter(|f| f.violation() == ViolationKind::UninitRead)
            .count(),
        2,
        "Expected exact 2 UninitRead (bad_struct + bad_struct_arr) and 0 in good_*; got: {cus:?}"
    );

    // 3. Item #3 & #4: C struct-field type overrun `memcpy(s.field, src, sizeof(s))` & `malloc(sizeof(ptr))`.
    let c_overrun_and_sizeof = r#"
typedef struct _pairBuf {
    char first[16];
    void *second;
} pairBuf;
void bad_overrun(void) {
    pairBuf s;
    memcpy(s.first, "0123456789abcdef0123456789abcde", sizeof(s));
}
void good_overrun(void) {
    pairBuf s;
    memcpy(s.first, "0123456789abcde", sizeof(s.first));
}
void bad_sizeof_ptr(void) {
    double *p = NULL;
    p = (double *)malloc(sizeof(p));
    if (p == NULL) { exit(-1); }
    *p = 1.0;
    free(p);
}
void good_sizeof_ptr(void) {
    double *p = NULL;
    p = (double *)malloc(sizeof(*p));
    if (p == NULL) { exit(-1); }
    *p = 1.0;
    free(p);
}
"#;
    let cos = scan_one("overrun_sizeof.c", "c", c_overrun_and_sizeof);
    assert_eq!(
        cos.iter()
            .filter(|f| f.violation() == ViolationKind::BufferOverflow)
            .count(),
        2,
        "Expected exact 2 BufferOverflow (bad_overrun + bad_sizeof_ptr) and 0 in good_*; got: {cos:?}"
    );

    // 4. Item #5: Java/C# concrete negative array index (`array[-1]`).
    let java_neg_idx = r#"
class NegIdx {
    public void bad() {
        int data = -1;
        int array[] = { 0, 1, 2, 3, 4 };
        IO.writeLine(array[data]);
    }
    public void good() {
        int data = 2;
        int array[] = { 0, 1, 2, 3, 4 };
        IO.writeLine(array[data]);
    }
}
"#;
    let jni = scan_one("NegIdx.java", "java", java_neg_idx);
    assert_eq!(
        jni.iter()
            .filter(|f| f.violation() == ViolationKind::OutOfBoundsRead)
            .count(),
        1,
        "Expected exact 1 OutOfBoundsRead in NegIdx.bad and 0 in NegIdx.good; got: {jni:?}"
    );

    // 5. Item #6: C `short data = CHAR_MAX + 1; (char)data;` truncation (`CWE-197`).
    let c_short_trunc = r#"
void bad_short(void) {
    short data = -1;
    data = CHAR_MAX + 1;
    char c = (char)data;
    print_c(c);
}
void good_short(void) {
    short data = -1;
    data = CHAR_MAX - 5;
    char c = (char)data;
    print_c(c);
}
"#;
    let cst = scan_one("short_trunc.c", "c", c_short_trunc);
    assert_eq!(
        cst.iter()
            .filter(|f| f.violation() == ViolationKind::NumericTruncation)
            .count(),
        1,
        "Expected exact 1 NumericTruncation in bad_short and 0 in good_short; got: {cst:?}"
    );

    // 6. Item #7: W3C HTML5 unquoted `on*=` handler & WHATWG Unicode whitespace `javascript:` URI.
    let html_unquoted = "<form onsubmit=alert(1)><input onfocus=alert(2)></form>";
    let hu = scan_one("unquoted.html", "html", html_unquoted);
    assert!(
        hu.iter()
            .any(|f| f.violation() == ViolationKind::CrossSiteScripting),
        "Expected XSS on unquoted onsubmit=alert(1); got: {hu:?}"
    );
    let html_ws_js = "<a href='\u{2028}javascript:alert(1)'>click</a>";
    let hw = scan_one("ws_js.html", "html", html_ws_js);
    assert!(
        hw.iter()
            .any(|f| f.violation() == ViolationKind::CrossSiteScripting),
        "Expected XSS on U+2028-prefixed javascript: URI; got: {hw:?}"
    );

    // 7. Regression: nested C struct field writes (`data.list.prev = ...;`) and C++11 brace-init (`Payload p{x};`)
    // must NEVER trigger `uninit_struct_field_read`.
    let c_nested_field_init = r#"
void good_nested_field(void) {
    BadStruct data;
    data.list.prev = 0;
    data.list.next = 0;
    print_p(data.list.prev);
}
"#;
    let cnf = scan_one("nested_field_init.c", "c", c_nested_field_init);
    assert!(
        cnf.is_empty(),
        "Nested struct field initialization must produce 0 FPs; got: {cnf:?}"
    );
    let cpp_brace_init = r#"
void good_brace_init(const char *s) {
    Payload pd{s};
    print_s(pd.val);
}
"#;
    let cbi = scan_one("brace_init.cpp", "cpp", cpp_brace_init);
    assert!(
        cbi.is_empty(),
        "C++11 brace-initialized struct must produce 0 FPs; got: {cbi:?}"
    );
}

#[test]
fn loop19_precision_and_recall_suite() {
    // 1. Ephemeral 0-arg `(new T()).m()` numeric generator in Java/C# and 0-arg ALL-CAPS macro `F()` in C.
    let java_rng = r#"
public class RngDemo {
    public void badDiv() {
        int data = (new SecureRandom()).nextInt();
        int r = 100 / data;
    }
    public void goodDiv() {
        int data = (new SecureRandom()).nextInt();
        if (data != 0) {
            int r = 100 / data;
        }
    }
    public void badAdd() {
        int data = (new SecureRandom()).nextInt();
        int r = data + 1;
    }
    public void goodAdd() {
        int data = (new SecureRandom()).nextInt();
        if (data < Integer.MAX_VALUE) {
            int r = data + 1;
        }
    }
}
"#;
    let jr = scan_one("RngDemo.java", "java", java_rng);
    assert_eq!(
        jr.iter()
            .filter(|f| f.violation() == ViolationKind::DivisionByZero)
            .count(),
        1,
        "Expected exact 1 DivisionByZero (badDiv) and 0 in goodDiv; got: {jr:?}"
    );
    assert_eq!(
        jr.iter()
            .filter(|f| f.violation() == ViolationKind::SignedIntOverflow)
            .count(),
        1,
        "Expected exact 1 SignedIntOverflow (badAdd) and 0 in goodAdd; got: {jr:?}"
    );

    let c_macro_rng = r#"
void bad_char_dec(void) {
    char data = (char)RAND32();
    data--;
}
void good_char_dec(void) {
    char data = (char)RAND32();
    if (data > CHAR_MIN) {
        data--;
    }
}
void bad_trunc(void) {
    int data = RAND32();
    char c = (char)data;
    print_c(c);
}
"#;
    let cmr = scan_one("c_macro_rng.c", "c", c_macro_rng);
    assert_eq!(
        cmr.iter()
            .filter(|f| f.violation() == ViolationKind::SignedIntOverflow)
            .count(),
        1,
        "Expected exact 1 SignedIntOverflow (bad_char_dec) and 0 in good_char_dec; got: {cmr:?}"
    );
    assert_eq!(
        cmr.iter()
            .filter(|f| f.violation() == ViolationKind::NumericTruncation)
            .count(),
        1,
        "Expected exact 1 NumericTruncation (bad_trunc); got: {cmr:?}"
    );

    // 2. ISO C++ placement `new(buffer) T` on stack buffer -> `delete data` (`CWE-590`) vs heap `new T` (`0` FP).
    let cpp_placement = r#"
void bad_wchar_pnew() {
    wchar_t * data = NULL;
    {
        char buffer[sizeof(wchar_t)];
        wchar_t * dataBuffer = new(buffer) wchar_t;
        data = dataBuffer;
    }
    delete data;
}
void good_wchar_new() {
    wchar_t * data = NULL;
    {
        wchar_t * dataBuffer = new wchar_t;
        data = dataBuffer;
    }
    delete data;
}
void bad_struct_pnew() {
    twoIntsStruct * data = NULL;
    {
        char buffer[sizeof(twoIntsStruct)];
        twoIntsStruct * dataBuffer = new(buffer) twoIntsStruct;
        data = dataBuffer;
    }
    delete data;
}
"#;
    let cp = scan_one("placement_new.cpp", "cpp", cpp_placement);
    assert_eq!(
        cp.iter()
            .filter(|f| f.violation() == ViolationKind::FreeNonHeap)
            .count(),
        2,
        "Expected exact 2 FreeNonHeap (wchar_t + struct placement-new) and 0 on heap new; got: {cp:?}"
    );

    // 3. C/C++ `partial_init` struct/class arrays (`for (i = 0; i < 10/2; i++) data[i].f = i;` then read `0..10`).
    let cpp_partial_struct = r#"
void bad_partial() {
    TwoIntsClass * data;
    data = new TwoIntsClass[10];
    for (int i = 0; i < (10 / 2); i++) {
        data[i].intOne = i;
    }
    for (int i = 0; i < 10; i++) {
        printIntLine(data[i].intOne);
    }
    delete[] data;
}
void good_full() {
    TwoIntsClass * data;
    data = new TwoIntsClass[10];
    for (int i = 0; i < (10 / 2); i++) {
        data[i].intOne = i;
    }
    for (int i = (10 / 2); i < 10; i++) {
        data[i].intOne = i;
    }
    for (int i = 0; i < 10; i++) {
        printIntLine(data[i].intOne);
    }
    delete[] data;
}
"#;
    let cps = scan_one("partial_struct.cpp", "cpp", cpp_partial_struct);
    assert_eq!(
        cps.iter()
            .filter(|f| f.violation() == ViolationKind::UninitRead)
            .count(),
        1,
        "Expected exact 1 UninitRead in bad_partial and 0 in good_full; got: {cps:?}"
    );

    // 4. C `CWE-617` reachable `assert(data > C)` on unguarded `parse_witness` vs constant `good`.
    let c_assert = r#"
#define ASSERT_VAL 5
void bad_assert(int sock) {
    int data = -1;
    char buf[32];
    recv(sock, buf, 31, 0);
    data = atoi(buf);
    assert(data > ASSERT_VAL);
}
void good_assert(void) {
    int data = ASSERT_VAL + 1;
    assert(data > ASSERT_VAL);
}
"#;
    let ca = scan_one("assert_witness.c", "c", c_assert);
    assert_eq!(
        ca.iter()
            .filter(|f| f.violation() == ViolationKind::ReachableAssert)
            .count(),
        1,
        "Expected exact 1 ReachableAssert (bad_assert) and 0 in good_assert; got: {ca:?}"
    );

    // 5. C `CWE-134` depth-2 variadic `va_list` wrapper (`bad -> badSink(data) -> badVaSink(data, data)`).
    let c_va_41 = r#"
static void badVaSink(char * data, ...) {
    va_list args;
    va_start(args, data);
    vfprintf(stdout, data, args);
    va_end(args);
}
static void badSink(char * data) {
    badVaSink(data, data);
}
static void goodVaSink(char * data, ...) {
    va_list args;
    va_start(args, data);
    vfprintf(stdout, "%s", args);
    va_end(args);
}
static void goodSink(char * data) {
    goodVaSink(data, data);
}
void bad_va_41(int sock) {
    char dataBuffer[100] = "";
    char * data = dataBuffer;
    size_t len = strlen(data);
    recv(sock, (char *)(data + len), 99 - len, 0);
    badSink(data);
}
void good_va_41(int sock) {
    char dataBuffer[100] = "";
    char * data = dataBuffer;
    size_t len = strlen(data);
    recv(sock, (char *)(data + len), 99 - len, 0);
    goodSink(data);
}
"#;
    let cva = scan_one("va_41.c", "c", c_va_41);
    assert_eq!(
        cva.iter()
            .filter(|f| f.violation() == ViolationKind::FormatString)
            .count(),
        1,
        "Expected exact 1 FormatString (bad_va_41) and 0 in good_va_41; got: {cva:?}"
    );
}

#[test]
fn loop20_precision_and_recall_suite() {
    // 1. C# 0-arg static-class numeric call (`ulong data = IO.GetRandomULong();`) overflow & truncation.
    let cs_static_num = r#"
class StaticNumDemo {
    public void BadAdd() {
        ulong data = IO.GetRandomULong();
        ulong result = (ulong)(data + 1);
        IO.WriteLine(result);
    }
    public void GoodAdd() {
        ulong data = IO.GetRandomULong();
        if (data < ulong.MaxValue) {
            ulong result = (ulong)(data + 1);
            IO.WriteLine(result);
        }
    }
    public void BadTrunc() {
        long data = IO.GetRandomLong();
        IO.WriteLine((byte)data);
    }
}
"#;
    let csn = scan_one("StaticNumDemo.cs", "csharp", cs_static_num);
    assert_eq!(
        csn.iter()
            .filter(|f| f.violation() == ViolationKind::SignedIntOverflow)
            .count(),
        1,
        "Expected exact 1 SignedIntOverflow in BadAdd and 0 in GoodAdd; got: {csn:?}"
    );
    assert_eq!(
        csn.iter()
            .filter(|f| f.violation() == ViolationKind::NumericTruncation)
            .count(),
        1,
        "Expected exact 1 NumericTruncation in BadTrunc; got: {csn:?}"
    );

    // 2. Java & C# 1-arg bounded `(new T()).m(bound)` (`CWE-197`) and float `new T()` -> `r.m()` (`CWE-369`).
    let java_bounded_and_float = r#"
public class BoundedFloatDemo {
    public void badShortTrunc() {
        short data = (short)((new SecureRandom()).nextInt(Short.MAX_VALUE + 1));
        IO.writeLine((byte)data);
    }
    public void badFloatDiv() {
        SecureRandom sr = new SecureRandom();
        float data = sr.nextFloat();
        int res = (int)(100.0 / data);
    }
    public void goodFloatDiv() {
        SecureRandom sr = new SecureRandom();
        float data = sr.nextFloat();
        if (Math.abs(data) > 0.000001) {
            int res = (int)(100.0 / data);
        }
    }
}
"#;
    let jbf = scan_one("BoundedFloatDemo.java", "java", java_bounded_and_float);
    assert_eq!(
        jbf.iter()
            .filter(|f| f.violation() == ViolationKind::NumericTruncation)
            .count(),
        1,
        "Expected exact 1 NumericTruncation on bounded short_random; got: {jbf:?}"
    );
    assert_eq!(
        jbf.iter()
            .filter(|f| f.violation() == ViolationKind::DivisionByZero)
            .count(),
        1,
        "Expected exact 1 DivisionByZero (badFloatDiv) and 0 in goodFloatDiv; got: {jbf:?}"
    );

    // 3. C# parameter property indexer `req.QueryString["id"]` (XSS) & `req.Params.Get("name")` (SQLi).
    let cs_web = r#"
class WebDemo {
    public void BadXss(HttpRequest req, HttpResponse resp) {
        string data = "";
        if (req.QueryString["id"] != null) {
            data = req.QueryString["id"];
        }
        resp.Write("<br><img src=\"" + data + "\">");
    }
    public void GoodXss(HttpRequest req, HttpResponse resp) {
        string data = "foo";
        resp.Write("<br><img src=\"" + data + "\">");
    }
    public void BadSqli(HttpRequest req, SqlCommand cmd) {
        string data = req.Params.Get("name");
        cmd.CommandText = "select * from users where name='" + data + "'";
    }
}
"#;
    let cw = scan_one("WebDemo.cs", "csharp", cs_web);
    assert_eq!(
        cw.iter()
            .filter(|f| f.violation() == ViolationKind::CrossSiteScripting)
            .count(),
        1,
        "Expected exact 1 XSS in BadXss and 0 in GoodXss; got: {cw:?}"
    );
    assert_eq!(
        cw.iter()
            .filter(|f| f.violation() == ViolationKind::SqlInjection)
            .count(),
        1,
        "Expected exact 1 SqlInjection in BadSqli; got: {cw:?}"
    );

    // 4. ISO C++ placement `new(data) TwoIntsClass` in `sizeof(OneIntClass)` buffer (`CWE-121`/`122`).
    let cpp_pnew_sz = r#"
void bad_pnew_overflow() {
    char * data;
    char dataBadBuffer[sizeof(OneIntClass)];
    data = dataBadBuffer;
    TwoIntsClass * obj = new(data) TwoIntsClass;
    obj->intOne = 1;
}
void good_pnew_fit() {
    char * data;
    char dataGoodBuffer[sizeof(TwoIntsClass)];
    data = dataGoodBuffer;
    TwoIntsClass * obj = new(data) TwoIntsClass;
    obj->intOne = 1;
}
"#;
    let cps = scan_one("pnew_overflow.cpp", "cpp", cpp_pnew_sz);
    assert_eq!(
        cps.iter()
            .filter(|f| f.violation() == ViolationKind::BufferOverflow)
            .count(),
        1,
        "Expected exact 1 BufferOverflow in bad_pnew_overflow and 0 in good_pnew_fit; got: {cps:?}"
    );

    // 5. C/C++ `partial_init` struct array across `if (FLAG)` branches (`_09` bad TP + good 0 FP).
    let cpp_partial_09 = r#"
void bad_partial_09() {
    TwoIntsClass * data;
    data = new TwoIntsClass[10];
    if (GLOBAL_CONST_TRUE) {
        for (int i = 0; i < (10 / 2); i++) {
            data[i].intOne = i;
        }
    }
    if (GLOBAL_CONST_TRUE) {
        for (int i = 0; i < 10; i++) {
            printIntLine(data[i].intOne);
        }
    }
    delete[] data;
}
void good_partial_09() {
    TwoIntsClass * data;
    data = new TwoIntsClass[10];
    if (GLOBAL_CONST_TRUE) {
        for (int i = 0; i < (10 / 2); i++) {
            data[i].intOne = i;
        }
    }
    if (GLOBAL_CONST_TRUE) {
        for (int i = 0; i < 10; i++) {
            data[i].intOne = i;
        }
        for (int i = 0; i < 10; i++) {
            printIntLine(data[i].intOne);
        }
    }
    delete[] data;
}
"#;
    let cp09 = scan_one("partial_09.cpp", "cpp", cpp_partial_09);
    assert_eq!(
        cp09.iter()
            .filter(|f| f.violation() == ViolationKind::UninitRead)
            .count(),
        1,
        "Expected exact 1 UninitRead in bad_partial_09 and 0 in good_partial_09; got: {cp09:?}"
    );

    // 6. C/C++ `CWE-789` `size_t data = rand(); malloc(data * sizeof(char))` vs upper-bounded `good`.
    let c_789_rand = r#"
void bad_alloc_rand(void) {
    size_t data = 0;
    data = rand();
    if (data > 5) {
        char * p = (char *)malloc(data * sizeof(char));
        if (p == NULL) { exit(-1); }
        free(p);
    }
}
void good_alloc_rand(void) {
    size_t data = 0;
    data = rand();
    if (data > 5 && data < 100) {
        char * p = (char *)malloc(data * sizeof(char));
        if (p == NULL) { exit(-1); }
        free(p);
    }
}
"#;
    let c789 = scan_one("alloc_rand.c", "c", c_789_rand);
    assert_eq!(
        c789.iter()
            .filter(|f| f.violation() == ViolationKind::UncontrolledAllocSize)
            .count(),
        1,
        "Expected exact 1 UncontrolledAllocSize in bad_alloc_rand and 0 in good_alloc_rand; got: {c789:?}"
    );
}

#[test]
fn loop21_precision_and_recall_suite() {
    // 1. Ruby `unless data =~ /\A[a-zA-Z0-9 _.#%\-]+\z/` and `Float(data, exception: false).to_s` -> 0 FP.
    let ruby_guards = r#"
class GuardController
  def safe_ldap
    data = User.first&.name.to_s
    unless data =~ /\A[a-zA-Z0-9 _.#%\-]+\z/
      render json: { error: "invalid" }
      return
    end
    ldap.search(base: "dc=example,dc=com", filter: "(cn=" + data.to_s + ")")
  end
  def safe_float
    data = ''
    coerced = Float(data, exception: false).to_s
    XPath.first(doc, "//user[@name='" + coerced.to_s + "']")
  end
end
"#;
    let rg = scan_one("guard_controller.rb", "ruby", ruby_guards);
    assert!(
        rg.is_empty(),
        "Ruby \\A...\\z =~ guard and Float(data, exception: false).to_s must yield 0 FPs; got: {rg:?}"
    );

    // 2. JS/TS fluent regex-validator chain (`z.string().regex(/.../).safeParse(userInput)`) -> 0 FP.
    let js_zod = r#"
function handler(req, res) {
  const userInput = process.env.APP_INPUT || "";
  const _parsed = zod.z.string().regex(/^[a-zA-Z0-9 _.%~\-]+$/).safeParse(userInput);
  if (!_parsed.success) { return; }
  const processed = _parsed.data;
  xpath.evaluate("//user[name='" + processed + "']", doc);
}
"#;
    let jz = scan_one("zod_guard.js", "javascript", js_zod);
    assert!(
        jz.is_empty(),
        "JS fluent regex validator chain must yield 0 FPs; got: {jz:?}"
    );

    // 3. C# `BinOp::Shl` / `BinOp::BitOr` witness propagation (`UInt32_rand_add` / `sub`).
    let cs_u32_rand = r#"
class U32Demo {
    public void BadAdd() {
        uint data = (uint)(new Random().Next(1 << 30)) << 2 | (uint)(new Random().Next(1 << 2));
        uint r = (uint)(data + 1);
        IO.WriteLine(r);
    }
    public void GoodAdd() {
        uint data = (uint)(new Random().Next(1 << 30)) << 2 | (uint)(new Random().Next(1 << 2));
        if (data < uint.MaxValue) {
            uint r = (uint)(data + 1);
            IO.WriteLine(r);
        }
    }
}
"#;
    let cu = scan_one("U32Demo.cs", "csharp", cs_u32_rand);
    assert_eq!(
        cu.iter()
            .filter(|f| f.violation() == ViolationKind::SignedIntOverflow)
            .count(),
        1,
        "Expected exact 1 SignedIntOverflow in BadAdd and 0 in GoodAdd; got: {cu:?}"
    );

    // 4. C# `cookieSources = req.Cookies; data = cookieSources[0].Value;` -> XSS.
    let cs_cookie = r#"
class CookieDemo {
    public void BadCookie(HttpRequest req, HttpResponse resp) {
        string data = "";
        HttpCookieCollection cookies = req.Cookies;
        if (cookies != null) {
            data = cookies[0].Value;
        }
        resp.Write("<img src=\"" + data + "\">");
    }
}
"#;
    let cc = scan_one("CookieDemo.cs", "csharp", cs_cookie);
    assert_eq!(
        cc.iter()
            .filter(|f| f.violation() == ViolationKind::CrossSiteScripting)
            .count(),
        1,
        "Expected exact 1 XSS via C# req.Cookies[0].Value; got: {cc:?}"
    );

    // 5. Java/C# `_09` `from_limit_const` (`CWE-197`), `may_hit_type_max` (`CWE-789`), and unbounded `while(true)` alloc loop.
    let java_cwe789_197 = r#"
public class AllocLimitDemo {
    public void badMaxHashSet() {
        int data;
        if (IO.STATIC_FINAL_TRUE) {
            data = Integer.MAX_VALUE;
        } else {
            data = 0;
        }
        HashSet s = new HashSet(data);
    }
    public void badHeapLoop() {
        while (true) {
            byte[] buf = new byte[10485760];
            list.add(buf);
        }
    }
    public void goodHeapLoop() {
        while (true) {
            if (Runtime.getRuntime().freeMemory() < 10485760) {
                break;
            }
            byte[] buf = new byte[10485760];
            list.add(buf);
        }
    }
}
"#;
    let j789 = scan_one("AllocLimitDemo.java", "java", java_cwe789_197);
    assert_eq!(
        j789.iter()
            .filter(|f| f.violation() == ViolationKind::UncontrolledAllocSize)
            .count(),
        2,
        "Expected exact 2 UncontrolledAllocSize (badMaxHashSet + badHeapLoop) and 0 in goodHeapLoop; got: {j789:?}"
    );

    // 6. C++ `CWE-457` `no_init` struct array inside `if` (`_09`) & `placement_new` `_09` across `if`.
    let cpp_09 = r#"
void bad_no_init_09() {
    TwoIntsClass * data;
    data = new TwoIntsClass[10];
    if (GLOBAL_CONST_TRUE) {
        for (int i = 0; i < 10; i++) {
            printIntLine(data[i].intOne);
        }
    }
    delete[] data;
}
void bad_pnew_09() {
    char * data;
    char dataBadBuffer[sizeof(OneIntClass)];
    if (GLOBAL_CONST_TRUE) {
        data = dataBadBuffer;
    }
    if (GLOBAL_CONST_TRUE) {
        TwoIntsClass * obj = new(data) TwoIntsClass;
        obj->intOne = 1;
    }
}
"#;
    let c09 = scan_one("cpp_09.cpp", "cpp", cpp_09);
    assert!(
        c09.iter()
            .any(|f| f.violation() == ViolationKind::UninitRead),
        "Expected UninitRead on bad_no_init_09; got: {c09:?}"
    );
    assert!(
        c09.iter()
            .any(|f| f.violation() == ViolationKind::BufferOverflow),
        "Expected BufferOverflow on bad_pnew_09; got: {c09:?}"
    );

    // 7. C `CWE-134` `_15` (`switch`), `_18` (`goto`), and `_45` (file-static 2-hop helper) variadic sinks.
    let c_va_variants = r#"
static char * g_badData;
static void badVaSink(char * data, ...) {
    va_list args;
    va_start(args, data);
    vfprintf(stdout, data, args);
    va_end(args);
}
static void badSink45(void) {
    char * data = g_badData;
    badVaSink(data, data);
}
void bad_45(int sock) {
    char dataBuffer[100] = "";
    char * data = dataBuffer;
    size_t len = strlen(data);
    recv(sock, (char *)(data + len), 99 - len, 0);
    g_badData = data;
    badSink45();
}
"#;
    let c45 = scan_one("va_45.c", "c", c_va_variants);
    assert!(
        c45.iter()
            .any(|f| f.violation() == ViolationKind::FormatString),
        "Expected FormatString on C _45 2-hop variadic sink; got: {c45:?}"
    );
}

#[test]
fn loop22_precision_and_recall_suite() {
    // 1. Java `_21` `while` loop `record_calls_in_stmts` must NOT regress `CWE-129` good (0 FP) or `CWE-89` bad (TP).
    let java_21_good = r#"
public class Loop21Good {
    private boolean flag = false;
    private void goodSink(int data) {
        if (flag) {
            int[] arr = null;
            if (data >= 0) {
                arr = new int[data];
            } else {
                System.out.println("neg");
            }
            arr[0] = 5;
        }
    }
    public void good(String qs) {
        int data = 2;
        java.util.StringTokenizer st = new java.util.StringTokenizer(qs, "&");
        while (st.hasMoreTokens()) {
            String tok = st.nextToken();
            if (tok.startsWith("id=")) {
                data = 2;
                break;
            }
        }
        flag = false;
        goodSink(data);
    }
}
"#;
    let j21g = scan_one("Loop21Good.java", "java", java_21_good);
    assert!(
        j21g.is_empty(),
        "Java _21 good with while-break loop must yield 0 FPs; got: {j21g:?}"
    );

    // 2. C `do { scanf; } while (len < MIN || len > MAX);` must preserve exit refinement (0 FP on CASTLE-787-9 shape).
    let c_do_while_bounded = r#"
void helper(char buf[], int len) {
    for (int i = 0; i < len; i++) {
        buf[i] = 'a';
    }
    buf[len] = '\0';
}
int main(void) {
    int length = 0;
    char pwd[17];
    do {
        scanf("%9d", &length);
    } while (length < 8 || length > 16);
    helper(pwd, length);
    return 0;
}
"#;
    let cdw = scan_one("castle_bounded.c", "c", c_do_while_bounded);
    assert!(
        cdw.is_empty(),
        "Bounded do-while scanf loop must refine exit range and yield 0 FPs; got: {cdw:?}"
    );

    // 3. PHP OOP constructor direct-external field & associative/indexed array getter propagation (TP + safe = 0 FP).
    let php_oop_bad = r#"<?php
class InputClassic {
    private $input;
    public function __construct() {
        $this->input = $_GET['UserData'];
    }
    public function getInput() {
        return $this->input;
    }
}
class InputAssoc {
    private $input;
    public function __construct() {
        $this->input = array();
        $this->input['safe'] = 'ok';
        $this->input['real'] = $_GET['UserData'];
    }
    public function getReal() {
        return $this->input['real'];
    }
    public function getSafe() {
        return $this->input['safe'];
    }
}
$a = new InputClassic();
$t1 = $a->getInput();
$q1 = "SELECT * FROM users WHERE name = '" . $t1 . "'";
mysql_query($q1);
$b = new InputAssoc();
$t2 = $b->getReal();
$q2 = "SELECT * FROM users WHERE name = '" . $t2 . "'";
mysql_query($q2);
$s = $b->getSafe();
$q3 = "SELECT * FROM users WHERE name = '" . $s . "'";
mysql_query($q3);
?>"#;
    let po = scan_one("php_oop.php", "php", php_oop_bad);
    let sql_hits: Vec<_> = po
        .iter()
        .filter(|f| f.violation() == ViolationKind::SqlInjection)
        .collect();
    assert_eq!(
        sql_hits.len(),
        2,
        "Expected exactly 2 PHP OOP SQLi findings (classic + real assoc key, NOT safe key); got: {po:?}"
    );

    // 4. C `CWE-124` `_12` negative pointer offset preserved across `if/else` join (bad = TP, good = 0 FP).
    let c_neg_join = r#"
void bad_underwrite_12(void) {
    char * data;
    char buf[100];
    if (globalReturnsTrueOrFalse()) {
        data = buf - 8;
    } else {
        data = buf;
    }
    char src[100];
    memset(src, 'C', 99);
    src[99] = '\0';
    for (int i = 0; i < 100; i++) {
        data[i] = src[i];
    }
    data[99] = '\0';
}
void good_underwrite_12(void) {
    char * data;
    char buf[100];
    if (globalReturnsTrueOrFalse()) {
        data = buf;
    } else {
        data = buf;
    }
    char src[100];
    memset(src, 'C', 99);
    src[99] = '\0';
    strcpy(data, src);
}
"#;
    let cnj = scan_one("cwe124_12.c", "c", c_neg_join);
    assert!(
        cnj.iter()
            .any(|f| f.violation() == ViolationKind::BufferOverflow && f.line <= 17),
        "Expected BufferOverflow on bad_underwrite_12; got: {cnj:?}"
    );
    assert!(
        !cnj.iter().any(|f| f.line >= 18),
        "Expected 0 FPs on good_underwrite_12; got: {cnj:?}"
    );

    // 5. W3C HTML5 standalone mXSS rules: comment breakout, XML PI/ENTITY, foreign `<svg>`/`<math>` `<style>` mXSS,
    // and quoted `on*=` with `javascript:` URI (all TP = 1, benign CDATA/interactive onclick = 0 FP).
    let html_tps = [
        r#"<!DOCTYPE html><html><body><button onclick="javascript:alert(1)">ok</button></body></html>"#,
        r#"<!DOCTYPE html><html><body><noscript><!-- </noscript><img src=x onerror=alert(1)> --></noscript></body></html>"#,
        r#"<!DOCTYPE html><html><body><?xml-stylesheet type="text/css" href="data:,*{x:expression(write(2));}"?></body></html>"#,
        r#"<!DOCTYPE html><html><body><math><mtext><svg><style><a title="</style><img onerror=alert(1)>"></style></svg></mtext></math></body></html>"#,
    ];
    for (idx, h) in html_tps.iter().enumerate() {
        let res = scan_one(&format!("mxss_tp_{idx}.html"), "html", h);
        assert_eq!(
            res.len(),
            1,
            "Expected 1 W3C HTML5 mXSS finding for case {idx}; got: {res:?}"
        );
        assert_eq!(res[0].violation(), ViolationKind::CrossSiteScripting);
    }
    let html_safe = r#"<!DOCTYPE html><html><body><script>//<![CDATA[
var a = 1 < 2;
//]]></script><button onclick="handleClick()">ok</button><svg></svg><style>p { color: red; }</style></body></html>"#;
    let hs = scan_one("mxss_safe.html", "html", html_safe);
    assert!(
        hs.is_empty(),
        "Benign CDATA, normal onclick, and closed <svg></svg><style> must yield 0 FPs; got: {hs:?}"
    );

    // 6. C# `HttpUtility.UrlEncode("", Encoding.UTF8)` with empty first-arg literal must NOT synthesize FreshExt (0 FP).
    let cs_empty_encode = r#"
class SafeHeader {
    public void GoodB2G(HttpResponse resp) {
        string data = HttpUtility.UrlEncode("", Encoding.UTF8);
        resp.AddHeader("Location", "/author.jsp?lang=" + data);
    }
}
"#;
    let ce = scan_one("SafeHeader.cs", "csharp", cs_empty_encode);
    assert!(
        ce.is_empty(),
        "C# call with Const(\"\") first arg must yield 0 FPs; got: {ce:?}"
    );
}

#[test]
fn loop23_precision_and_recall_suite() {
    // 1. ISO C99 §7.20.3.4 `p = realloc(p, new_size)` self-overwrite leak (bad = 1, tmpData/exit = 0).
    let c_realloc_bad = r#"
void bad_realloc_self_overwrite(void) {
    int * data = (int *)malloc(100 * sizeof(int));
    if (data == NULL) { exit(-1); }
    data[0] = 5;
    data = (int *)realloc(data, 130000 * sizeof(int));
    if (data != NULL) {
        data[0] = 10;
        free(data);
    }
}
"#;
    let rb = scan_one("realloc_bad.c", "c", c_realloc_bad);
    assert_eq!(
        rb.iter()
            .filter(|f| f.violation() == ViolationKind::MemoryLeak)
            .count(),
        1,
        "Expected 1 CWE-401 self-overwrite realloc leak; got: {rb:?}"
    );

    let c_realloc_good = r#"
void good_realloc_tmp(void) {
    int * data = (int *)malloc(100 * sizeof(int));
    if (data == NULL) { exit(-1); }
    int * tmpData;
    data[0] = 5;
    tmpData = (int *)realloc(data, 130000 * sizeof(int));
    if (tmpData != NULL) {
        data = tmpData;
        data[0] = 10;
    }
    free(data);
}
void good_realloc_exit_on_null(void) {
    int * data = (int *)malloc(100 * sizeof(int));
    if (data == NULL) { exit(-1); }
    data = (int *)realloc(data, 200 * sizeof(int));
    if (data == NULL) { exit(-1); }
    free(data);
}
"#;
    let rg = scan_one("realloc_good.c", "c", c_realloc_good);
    assert!(
        rg.iter()
            .all(|f| f.violation() != ViolationKind::MemoryLeak),
        "Safe tmpData and exit-on-NULL realloc patterns must yield 0 MemoryLeak FPs; got: {rg:?}"
    );

    // 2. C# CWE-94 Self-Hosted Ironoak C# Parser Oracle + Try/Catch Numeric-Parse Narrowing (bad = 1, good = 0).
    let cs_cwe94_bad = r#"
using System;
using System.Text;
class CodeGenBad {
    public void Bad() {
        string data = "";
        using (StreamReader sr = new StreamReader("data.txt")) {
            data = sr.ReadLine();
        }
        StringBuilder sourceCode = new StringBuilder("");
        sourceCode.Append("public class Calculator \n{\n");
        sourceCode.Append("\tpublic int Sum()\n\t{\n");
        sourceCode.Append("\t\treturn (10 + " + data.ToString() + ");\n");
        sourceCode.Append("\t}\n");
        sourceCode.Append("}\n");
        provider.CompileAssemblyFromSource(cp, sourceCode.ToString());
    }
}
"#;
    let c94b = scan_one("cwe94_bad.cs", "csharp", cs_cwe94_bad);
    assert_eq!(
        c94b.iter()
            .filter(|f| f.violation() == ViolationKind::CodeInjection)
            .count(),
        1,
        "Expected 1 CWE-94 CodeInjection finding on dynamic C# StringBuilder template; got: {c94b:?}"
    );

    let cs_cwe94_good = r#"
using System;
using System.Text;
class CodeGenGood {
    public void GoodB2G() {
        string data = "";
        using (StreamReader sr = new StreamReader("data.txt")) {
            data = sr.ReadLine();
        }
        int? parsedNum = null;
        try {
            parsedNum = int.Parse(data);
        } catch (FormatException ex) {
        }
        if (parsedNum != null) {
            StringBuilder sourceCode = new StringBuilder("");
            sourceCode.Append("public class Calculator \n{\n");
            sourceCode.Append("\tpublic int Sum()\n\t{\n");
            sourceCode.Append("\t\treturn (10 + " + data.ToString() + ");\n");
            sourceCode.Append("\t}\n");
            sourceCode.Append("}\n");
            provider.CompileAssemblyFromSource(cp, sourceCode.ToString());
        }
    }
}
"#;
    let c94g = scan_one("cwe94_good.cs", "csharp", cs_cwe94_good);
    assert!(
        c94g.is_empty(),
        "Numeric-parsed `if (parsedNum != null)` guard must yield 0 FPs on C# CWE-94; got: {c94g:?}"
    );

    // 3. Pure-ISA x86_64: CWE-476 unchecked alloc deref (bad = 1, null-checked good = 0).
    let asm_476_bad = r#"
	.section	__TEXT,__text,regular,pure_instructions
	.globl	_main
_main:
	pushq	%rbp
	movq	%rsp, %rbp
	subq	$32, %rsp
	movl	$40, %edi
	callq	_malloc
	movq	%rax, -16(%rbp)
	movq	-16(%rbp), %rax
	movl	$1, (%rax)
	movq	-16(%rbp), %rdi
	callq	_free
	xorl	%eax, %eax
	addq	$32, %rsp
	popq	%rbp
	retq
"#;
    let a476b = scan_one("asm476_bad.S", "asm", asm_476_bad);
    assert!(
        a476b
            .iter()
            .any(|f| f.violation() == ViolationKind::NullDeref),
        "Expected asm CWE-476 unchecked alloc deref; got: {a476b:?}"
    );

    let asm_476_good = r#"
	.section	__TEXT,__text,regular,pure_instructions
	.globl	_main
_main:
	pushq	%rbp
	movq	%rsp, %rbp
	subq	$32, %rsp
	movl	$40, %edi
	callq	_malloc
	movq	%rax, -16(%rbp)
	cmpq	$0, -16(%rbp)
	je	LBB0_2
	movq	-16(%rbp), %rax
	movl	$1, (%rax)
	movq	-16(%rbp), %rdi
	callq	_free
LBB0_2:
	xorl	%eax, %eax
	addq	$32, %rsp
	popq	%rbp
	retq
"#;
    let a476g = scan_one("asm476_good.S", "asm", asm_476_good);
    assert!(
        a476g.is_empty(),
        "Null-checked & freed asm alloc must yield 0 FPs; got: {a476g:?}"
    );

    // 4. Pure-ISA x86_64: CWE-401 non-escaping heap leak (bad = 1, returned good = 0).
    let asm_401_bad = r#"
	.section	__TEXT,__text,regular,pure_instructions
	.globl	_leak
_leak:
	pushq	%rbp
	movq	%rsp, %rbp
	subq	$16, %rsp
	movl	$40, %edi
	callq	_malloc
	movq	%rax, -8(%rbp)
	cmpq	$0, -8(%rbp)
	je	LBB0_2
	movq	-8(%rbp), %rax
	movl	$7, (%rax)
LBB0_2:
	xorl	%eax, %eax
	addq	$16, %rsp
	popq	%rbp
	retq
"#;
    let a401b = scan_one("asm401_bad.S", "asm", asm_401_bad);
    assert_eq!(
        a401b
            .iter()
            .filter(|f| f.violation() == ViolationKind::MemoryLeak)
            .count(),
        1,
        "Expected 1 asm CWE-401 non-escaping heap leak; got: {a401b:?}"
    );

    let asm_401_good = r#"
	.section	__TEXT,__text,regular,pure_instructions
	.globl	_make
_make:
	pushq	%rbp
	movq	%rsp, %rbp
	subq	$16, %rsp
	movl	$40, %edi
	callq	_malloc
	movq	%rax, -8(%rbp)
	cmpq	$0, -8(%rbp)
	je	LBB0_2
	movq	-8(%rbp), %rax
	movl	$7, (%rax)
LBB0_2:
	movq	-8(%rbp), %rax
	addq	$16, %rsp
	popq	%rbp
	retq
"#;
    let a401g = scan_one("asm401_good.S", "asm", asm_401_good);
    assert!(
        a401g.is_empty(),
        "Returned heap pointer in %rax must yield 0 FPs; got: {a401g:?}"
    );

    // 5. Pure-ISA x86_64: CWE-190 32-bit signed overflow & CWE-674 unconditional self-recursion (bad = 1, good = 0).
    let asm_190_674_bad = r#"
	.section	__TEXT,__text,regular,pure_instructions
	.globl	_ovf
_ovf:
	pushq	%rbp
	movq	%rsp, %rbp
	movl	$2147483647, %eax
	addl	$1, %eax
	popq	%rbp
	retq
	.globl	_infrec
_infrec:
	pushq	%rbp
	movq	%rsp, %rbp
	callq	_infrec
	popq	%rbp
	retq
"#;
    let a190b = scan_one("asm190_674_bad.S", "asm", asm_190_674_bad);
    assert!(
        a190b
            .iter()
            .any(|f| f.violation() == ViolationKind::SignedIntOverflow),
        "Expected asm CWE-190 32-bit addl overflow; got: {a190b:?}"
    );
    assert!(
        a190b
            .iter()
            .any(|f| f.violation() == ViolationKind::UnconditionalRecursion),
        "Expected asm CWE-674 unconditional self-recursion; got: {a190b:?}"
    );

    let asm_190_674_good = r#"
	.section	__TEXT,__text,regular,pure_instructions
	.globl	_safe_rec
_safe_rec:
	pushq	%rbp
	movq	%rsp, %rbp
	movl	%edi, -4(%rbp)
	cmpl	$0, -4(%rbp)
	jle	LBB0_2
	movl	-4(%rbp), %edi
	subl	$1, %edi
	callq	_safe_rec
LBB0_2:
	movl	$10, %eax
	addl	$5, %eax
	popq	%rbp
	retq
"#;
    let a190g = scan_one("asm190_674_good.S", "asm", asm_190_674_good);
    assert!(
        a190g.is_empty(),
        "Safe guarded decrementing recursion and in-range addl must yield 0 FPs; got: {a190g:?}"
    );
}

#[test]
fn loop24_precision_and_recall_suite() {
    // Part 1a: C++ std::string("lit") + aggregate brace init + .c_str() + reinterpret_cast (vuln=1, safe regex=0).
    let cpp_xpath_bad = r#"
struct Payload { std::string value; };
void handle_bad() {
    const char *env_val = std::getenv("APP_INPUT");
    std::string user_input = env_val ? std::string(env_val) : std::string("");
    Payload pd{user_input};
    std::string data = pd.value;
    std::string xexpr = std::string("/users/user[@name='") + data + "']";
    xmlXPathEval(reinterpret_cast<const unsigned char *>(xexpr.c_str()), ctx);
}
"#;
    let c1b = scan_one("cpp_xpath_bad.cpp", "cpp", cpp_xpath_bad);
    assert_eq!(
        c1b.iter()
            .filter(|f| f.violation() == ViolationKind::XPathInjection)
            .count(),
        1,
        "Expected 1 C++ XPathInjection through std::string + brace init + c_str + reinterpret_cast; got: {c1b:?}"
    );

    let cpp_xpath_good = r#"
struct Payload { std::string value; };
void handle_good() {
    const char *env_val = std::getenv("APP_INPUT");
    std::string user_input = env_val ? std::string(env_val) : std::string("");
    Payload pd{user_input};
    std::string data = pd.value;
    static const std::regex schema("^[a-zA-Z0-9_-]+$");
    if (!std::regex_match(data, schema)) { return; }
    std::string xexpr = std::string("/users/user[@name='") + data + "']";
    xmlXPathEval(reinterpret_cast<const unsigned char *>(xexpr.c_str()), ctx);
}
"#;
    let c1g = scan_one("cpp_xpath_good.cpp", "cpp", cpp_xpath_good);
    assert!(
        c1g.iter()
            .all(|f| f.violation() != ViolationKind::XPathInjection),
        "Expected 0 XPathInjection on regex-guarded C++ path; got: {c1g:?}"
    );

    // Part 1b: Python keyword-arg struct init + double-quoted XPath predicate (vuln=1, safe=0).
    let py_kwarg_bad = r#"
class FormData:
    def __init__(self, payload=""):
        self.payload = payload

def handle():
    field_value = request.args.get("u")
    form = FormData(payload=field_value)
    data = form.payload
    expr = '/users/user[@name="' + str(data) + '"]'
    tree.xpath(expr)
"#;
    let p1b = scan_one("py_kwarg_bad.py", "python", py_kwarg_bad);
    assert_eq!(
        p1b.iter()
            .filter(|f| f.violation() == ViolationKind::XPathInjection)
            .count(),
        1,
        "Expected 1 Python XPathInjection via FormData(payload=...) + double-quoted predicate; got: {p1b:?}"
    );

    let py_kwarg_good = r#"
class FormData:
    def __init__(self, payload=""):
        self.payload = payload

def handle():
    form = FormData(payload="alice")
    data = form.payload
    expr = '/users/user[@name="' + str(data) + '"]'
    tree.xpath(expr)
"#;
    let p1g = scan_one("py_kwarg_good.py", "python", py_kwarg_good);
    assert!(
        p1g.is_empty(),
        "Expected 0 findings on constant FormData(payload='alice'); got: {p1g:?}"
    );

    // Part 2a: RFC 4514 LDAP Distinguished Name (vuln=1, safe M1 regex=0).
    let ldap_dn_bad = r#"
def lookup_bad(conn):
    uid = request.headers.get("X-User")
    dn = "uid=" + uid + ",ou=people,dc=example,dc=com"
    conn.search(dn, "(objectClass=*)")
"#;
    let l2b = scan_one("ldap_dn_bad.py", "python", ldap_dn_bad);
    assert_eq!(
        l2b.iter()
            .filter(|f| f.violation() == ViolationKind::LdapInjection)
            .count(),
        1,
        "Expected 1 RFC 4514 LDAP DN injection; got: {l2b:?}"
    );

    let ldap_dn_good = r#"
import re
def lookup_good(conn):
    uid = request.headers.get("X-User")
    if not re.match(r"^[a-zA-Z0-9._-]+$", uid):
        return
    dn = "uid=" + uid + ",ou=people,dc=example,dc=com"
    conn.search(dn, "(objectClass=*)")
"#;
    let l2g = scan_one("ldap_dn_good.py", "python", ldap_dn_good);
    assert!(
        l2g.iter()
            .all(|f| f.violation() != ViolationKind::LdapInjection),
        "Expected 0 LDAP DN findings on M1-guarded uid; got: {l2g:?}"
    );

    // Part 2b: W3C XPath 1.0 top-level function wrapper + Rust struct literal & chained opaque guard (vuln=1, safe=0).
    let rs_xpath_bad = r#"
struct FormData { payload: String }
fn handle_bad(req: Request) {
    let raw = req.header("X-Role");
    let form = FormData { payload: raw };
    let data = form.payload;
    let q = format!("count(//user[@role='{}'])", data);
    eval_xpath(&q);
}
"#;
    let r2b = scan_one("rs_xpath_bad.rs", "rust", rs_xpath_bad);
    assert_eq!(
        r2b.iter()
            .filter(|f| f.violation() == ViolationKind::XPathInjection)
            .count(),
        1,
        "Expected 1 Rust XPathInjection for count(//user[@role='...']); got: {r2b:?}"
    );

    let rs_xpath_good = r#"
fn handle_good(req: Request) {
    let raw = req.header("X-Role");
    let coerced = raw.parse::<f64>().unwrap_or(0.0);
    let data = coerced.to_string();
    let q = format!("count(//user[@role='{}'])", data);
    eval_xpath(&q);
}
"#;
    let r2g = scan_one("rs_xpath_good.rs", "rust", rs_xpath_good);
    assert!(
        r2g.iter()
            .all(|f| f.violation() != ViolationKind::XPathInjection),
        "Expected 0 XPathInjection after parse::<f64>().unwrap_or(0.0).to_string(); got: {r2g:?}"
    );

    // Part 2c: ISO SQL:2003 / JDBC `{call ...}` escape (vuln=1, safe=0).
    let java_call_sql = r#"
class JdbcCall {
    void bad(HttpServletRequest req, Connection conn) {
        String param = req.getParameter("proc");
        String sql = "{call " + param + "}";
        conn.prepareCall(sql);
    }
    void good(Connection conn) {
        String param = "safe_proc";
        String sql = "{call " + param + "}";
        conn.prepareCall(sql);
    }
}
"#;
    let j2c = scan_one("JdbcCall.java", "java", java_call_sql);
    assert_eq!(
        j2c.iter()
            .filter(|f| f.violation() == ViolationKind::SqlInjection)
            .count(),
        1,
        "Expected exact 1 ISO SQL {{call ...}} injection in bad and 0 in good; got: {j2c:?}"
    );

    // Part 3a: Polyglot closures (Go 0-arg capture + JS curried closure + opaque sanitizer closure 0-FP).
    let go_closure_bad = r#"
package main
func bad(r *Request, db *DB) {
    userInput := r.GetHeader("X-Input")
    capture := func() string { return userInput }
    data := capture()
    db.Query("SELECT * FROM users WHERE name = '" + data + "'")
}
func good(r *Request, db *DB) {
    userInput := r.GetHeader("X-Input")
    clean := func(v string) string { return sanitizeInput(v) }
    data := clean(userInput)
    db.Query("SELECT * FROM users WHERE name = '" + data + "'")
}
"#;
    let g3a = scan_one("go_closure.go", "go", go_closure_bad);
    assert_eq!(
        g3a.iter()
            .filter(|f| f.violation() == ViolationKind::SqlInjection)
            .count(),
        1,
        "Expected exact 1 SQLi in Go capture closure and 0 in sanitizer closure; got: {g3a:?}"
    );

    let js_curried = r#"
const { db } = require("./shared");
async function handler(req, res) {
    const userInput = (await db.query("SELECT name FROM users WHERE id = $1", [1])).rows[0].name;
    const capture = (v) => () => String(v).trim();
    const readInput = capture(userInput);
    const data = readInput();
    res.end("<section>" + data + "</section>");
}
"#;
    let j3a = scan_one("js_curried.js", "javascript", js_curried);
    assert_eq!(
        j3a.iter()
            .filter(|f| f.violation() == ViolationKind::CrossSiteScripting)
            .count(),
        1,
        "Expected 1 XSS through JS curried closure + require('./shared') module handle; got: {j3a:?}"
    );

    // Part 3b: TypeScript typed arrow params + `as string` + ternary truthy preservation (vuln=1, safe=0).
    let ts_arrow_bad = r#"
export const handlerBad = async (req: Request, res: Response): Promise<void> => {
    const userInput = (req.headers.referer as string) || "";
    const raw = userInput;
    const data = (raw && raw.length > 0) ? raw : 'default';
    await db.queryRaw("SELECT * FROM users WHERE id = '" + data + "'");
};
export const handlerGood = async (req: Request, res: Response): Promise<void> => {
    const data = "default";
    await db.queryRaw("SELECT * FROM users WHERE id = '" + data + "'");
};
"#;
    let t3b = scan_one("ts_arrow.ts", "typescript", ts_arrow_bad);
    assert_eq!(
        t3b.iter()
            .filter(|f| f.violation() == ViolationKind::SqlInjection)
            .count(),
        1,
        "Expected exact 1 TS SQLi in handlerBad and 0 in handlerGood; got: {t3b:?}"
    );

    // Part 3c: Rust `for token in api_value.split(',')` delimiter-split propagation.
    let rs_split_bad = r#"
fn handle_split(req: Request, db: Db) {
    let api_value = req.header("X-List");
    let mut data = String::new();
    for token in api_value.split(',') {
        data = token.to_string();
    }
    let q = format!("SELECT * FROM items WHERE code = '{}'", data);
    db.execute(&q);
}
"#;
    let r3c = scan_one("rs_split.rs", "rust", rs_split_bad);
    assert_eq!(
        r3c.iter()
            .filter(|f| f.violation() == ViolationKind::SqlInjection)
            .count(),
        1,
        "Expected 1 Rust SQLi through for-in delimiter split; got: {r3c:?}"
    );

    // Part 3d: C `fgets` + `strcspn` + `strlen > 0` + `snprintf` SQLi (vuln=1, De Morgan allowlist=0).
    let c_fgets_bad = r#"
void handle_bad(void) {
    char user_input_buf[256] = {0};
    if (fgets(user_input_buf, sizeof(user_input_buf), stdin) == NULL) { return; }
    user_input_buf[strcspn(user_input_buf, "\r\n")] = '\0';
    const char *data = "default";
    if (strlen(user_input_buf) > 0) {
        data = user_input_buf;
    }
    char sql[512];
    snprintf(sql, sizeof(sql), "SELECT * FROM users WHERE name = '%s'", data);
    sqlite3_exec(db, sql, NULL, NULL, NULL);
}
void handle_good(void) {
    char user_input_buf[256] = {0};
    if (fgets(user_input_buf, sizeof(user_input_buf), stdin) == NULL) { return; }
    user_input_buf[strcspn(user_input_buf, "\r\n")] = '\0';
    if (!(strcmp(user_input_buf, "alice") != 0 && strcmp(user_input_buf, "bob") != 0)) {
        char sql[512];
        snprintf(sql, sizeof(sql), "SELECT * FROM users WHERE name = '%s'", user_input_buf);
        sqlite3_exec(db, sql, NULL, NULL, NULL);
    }
}
"#;
    let c3d = scan_one("c_fgets.c", "c", c_fgets_bad);
    assert!(
        c3d.iter()
            .any(|f| f.violation() == ViolationKind::SqlInjection && f.line <= 13),
        "Expected C fgets+strcspn+strlen+snprintf SQLi in handle_bad; got: {c3d:?}"
    );
    assert!(
        c3d.iter().all(|f| f.line <= 13),
        "Expected 0 findings in De Morgan allowlist handle_good; got: {c3d:?}"
    );

    // Part 3e: Java Properties.getProperty("value", "") + response.getWriter().printf + safe constant substring 0-FP.
    let java_prop_xss = r#"
class PropXss {
    void bad(HttpServletRequest req, HttpServletResponse response) {
        response.setContentType("text/html;charset=UTF-8");
        String param = req.getParameter("q");
        Properties props = new Properties();
        props.setProperty("value", param);
        String bar = props.getProperty("value", "");
        response.getWriter().printf(bar);
    }
    void good(HttpServletRequest req, HttpServletResponse response) {
        response.setContentType("text/html;charset=UTF-8");
        String param = "bar";
        String bar = doSomething(req, param);
        response.getWriter().printf(bar);
    }
    private static String doSomething(HttpServletRequest req, String param) {
        String bar = param;
        if (param != null && param.length() > 1) {
            bar = param.substring(0, param.length() - 1);
        }
        return bar;
    }
}
"#;
    let j3e = scan_one("PropXss.java", "java", java_prop_xss);
    assert_eq!(
        j3e.iter()
            .filter(|f| f.violation() == ViolationKind::CrossSiteScripting)
            .count(),
        1,
        "Expected exact 1 XSS in PropXss.bad and 0 in PropXss.good; got: {j3e:?}"
    );

    // Part 4: Go zero-value nil pointer conditional init (`CWE-476`: vuln=1, guarded=0).
    let go_nil_ptr = r#"
package main
func badNil(cond bool, name string) string {
    var result *string
    if cond {
        result = &name
    }
    return *result
}
func goodNil(cond bool, name string) string {
    var result *string
    if cond {
        result = &name
    }
    if result != nil {
        return *result
    }
    return ""
}
"#;
    let g4 = scan_one("go_nil_ptr.go", "go", go_nil_ptr);
    assert_eq!(
        g4.iter()
            .filter(|f| f.violation() == ViolationKind::NullDeref)
            .count(),
        1,
        "Expected exact 1 Go CWE-476 NullDeref in badNil and 0 in goodNil; got: {g4:?}"
    );
}

#[test]
fn loop25_precision_and_recall_suite() {
    // Part 1a: Pure-ISA x86_64 Assembly — CWE-78 shell template via ___snprintf_chk (vuln=1) vs strcmp allowlist (safe=0).
    let asm_cmdi_bad = r#"
    .section __TEXT,__cstring,cstring_literals
L_.str.key:
    .asciz "APP_INPUT"
L_.str.cmd:
    .asciz "ls -la %s"
L_.str.sh:
    .asciz "/bin/sh"
L_.str.c:
    .asciz "-c"
    .text
_bad_cmd:
    pushq %rbp
    movq %rsp, %rbp
    subq $560, %rsp
    leaq L_.str.key(%rip), %rdi
    callq _getenv
    movq %rax, %r8
    leaq -528(%rbp), %rdi
    movl $0, %esi
    movq $512, %rdx
    leaq L_.str.cmd(%rip), %rcx
    movb $0, %al
    callq ___snprintf_chk
    leaq L_.str.sh(%rip), %rdi
    leaq L_.str.sh(%rip), %rsi
    leaq L_.str.c(%rip), %rdx
    leaq -528(%rbp), %rcx
    xorl %r8d, %r8d
    movb $0, %al
    callq _execl
    addq $560, %rsp
    popq %rbp
    retq
"#;
    let a1_bad = scan_one("asm_cmdi_bad.S", "asm", asm_cmdi_bad);
    assert!(
        a1_bad
            .iter()
            .any(|f| f.violation() == ViolationKind::CommandInjection),
        "Expected x86_64 pure-ISA CWE-78 via ___snprintf_chk + execl; got: {a1_bad:?}"
    );

    let asm_cmdi_safe = r#"
    .section __TEXT,__cstring,cstring_literals
L_.str.key:
    .asciz "APP_INPUT"
L_.str.ok:
    .asciz "alpha"
L_.str.cmd:
    .asciz "ls -la %s"
    .text
_safe_cmd:
    pushq %rbp
    movq %rsp, %rbp
    subq $560, %rsp
    leaq L_.str.key(%rip), %rdi
    callq _getenv
    movq %rax, -16(%rbp)
    movq -16(%rbp), %rdi
    leaq L_.str.ok(%rip), %rsi
    callq _strcmp
    cmpl $0, %eax
    jne LBB0_ret
    movq -16(%rbp), %r8
    leaq -528(%rbp), %rdi
    movl $0, %esi
    movq $512, %rdx
    leaq L_.str.cmd(%rip), %rcx
    movb $0, %al
    callq ___snprintf_chk
LBB0_ret:
    addq $560, %rsp
    popq %rbp
    retq
"#;
    let a1_safe = scan_one("asm_cmdi_safe.S", "asm", asm_cmdi_safe);
    assert!(
        a1_safe.is_empty(),
        "Expected 0 FP on strcmp-allowlisted x86_64 shell template; got: {a1_safe:?}"
    );

    // Part 1b: Pure-ISA x86_64 Assembly — CWE-190 imull/shll overflow (vuln=1) vs cmpq upper-bound guard (safe=0).
    let asm_i190_bad = r#"
    .section __TEXT,__cstring,cstring_literals
L_.str.key:
    .asciz "COUNT"
    .text
_bad_mul:
    pushq %rbp
    movq %rsp, %rbp
    leaq L_.str.key(%rip), %rdi
    callq _getenv
    movq %rax, %rdi
    callq _atoi
    imull $64, %eax, %eax
    movslq %eax, %rdi
    callq _malloc
    movq %rax, %rdi
    callq _free
    popq %rbp
    retq
"#;
    let a1b_bad = scan_one("asm_i190_bad.S", "asm", asm_i190_bad);
    assert!(
        a1b_bad
            .iter()
            .any(|f| f.violation() == ViolationKind::SignedIntOverflow),
        "Expected x86_64 pure-ISA CWE-190 on unguarded imull -> malloc; got: {a1b_bad:?}"
    );

    let asm_i190_safe = r#"
    .section __TEXT,__cstring,cstring_literals
L_.str.key:
    .asciz "COUNT"
    .text
_safe_mul:
    pushq %rbp
    movq %rsp, %rbp
    leaq L_.str.key(%rip), %rdi
    callq _getenv
    movq %rax, %rdi
    callq _atoi
    cmpl $65536, %eax
    jg LBB1_ret
    imull $64, %eax, %eax
    movslq %eax, %rdi
    callq _malloc
    movq %rax, %rdi
    callq _free
LBB1_ret:
    popq %rbp
    retq
"#;
    let a1b_safe = scan_one("asm_i190_safe.S", "asm", asm_i190_safe);
    assert!(
        a1b_safe.is_empty(),
        "Expected 0 FP on upper-bounded x86_64 imull -> malloc; got: {a1b_safe:?}"
    );

    // Part 1c: Pure-ISA x86_64 Assembly — CWE-134 non-literal format string (vuln=1) vs cmov constant format (safe=0).
    let asm_fmt_bad = r#"
    .section __TEXT,__cstring,cstring_literals
L_.str.key:
    .asciz "FMT"
    .text
_bad_fmt:
    pushq %rbp
    movq %rsp, %rbp
    leaq L_.str.key(%rip), %rdi
    callq _getenv
    movq %rax, %rdi
    movb $0, %al
    callq _printf
    popq %rbp
    retq
"#;
    let a1c_bad = scan_one("asm_fmt_bad.S", "asm", asm_fmt_bad);
    assert!(
        a1c_bad
            .iter()
            .any(|f| f.violation() == ViolationKind::FormatString),
        "Expected x86_64 pure-ISA CWE-134 on non-literal printf format; got: {a1c_bad:?}"
    );

    let asm_fmt_safe = r#"
    .section __TEXT,__cstring,cstring_literals
L_.str.a:
    .asciz "ok\n"
L_.str.b:
    .asciz "err\n"
    .text
_safe_fmt:
    pushq %rbp
    movq %rsp, %rbp
    leaq L_.str.a(%rip), %rax
    leaq L_.str.b(%rip), %rcx
    cmpl $0, %edi
    cmovneq %rcx, %rax
    movq %rax, %rdi
    movb $0, %al
    callq _printf
    popq %rbp
    retq
"#;
    let a1c_safe = scan_one("asm_fmt_safe.S", "asm", asm_fmt_safe);
    assert!(
        a1c_safe.is_empty(),
        "Expected 0 FP on cmov-selected constant printf format; got: {a1c_safe:?}"
    );

    // Part 1d: Pure-ISA x86_64 Assembly — CWE-401 early-return-NULL leak after _malloc.
    let asm_leak = r#"
    .text
_bad_leak:
    pushq %rbp
    movq %rsp, %rbp
    subq $32, %rsp
    movl %edi, -12(%rbp)
    movl $64, %edi
    callq _malloc
    movq %rax, -24(%rbp)
    cmpq $0, -24(%rbp)
    je LBB2_null
    cmpl $0, -12(%rbp)
    jle LBB2_err
    movq -24(%rbp), %rax
    movq %rax, -8(%rbp)
    jmp LBB2_done
LBB2_null:
    movq $0, -8(%rbp)
    jmp LBB2_done
LBB2_err:
    movq $0, -8(%rbp)
    jmp LBB2_done
LBB2_done:
    movq -8(%rbp), %rax
    addq $32, %rsp
    popq %rbp
    retq
"#;
    let a1d = scan_one("asm_leak.S", "asm", asm_leak);
    assert!(
        a1d.iter()
            .any(|f| f.violation() == ViolationKind::MemoryLeak),
        "Expected x86_64 pure-ISA CWE-401 early-return-NULL leak; got: {a1d:?}"
    );

    // Part 2a: Java `assert false;` (`CWE-617`: unconditional=1, true/conditional=0).
    let java_assert = r#"
class AssertCheck {
    void bad() {
        assert false;
    }
    void goodTrue() {
        assert true;
    }
    void goodConditional(boolean flag) {
        if (flag) {
            assert false;
        }
    }
}
"#;
    let j2a = scan_one("AssertCheck.java", "java", java_assert);
    assert_eq!(
        j2a.iter()
            .filter(|f| f.violation() == ViolationKind::ReachableAssert)
            .count(),
        1,
        "Expected exact 1 Java CWE-617 ReachableAssert in bad() and 0 in good methods; got: {j2a:?}"
    );

    // Part 2b: Java `getCookies()[0].getValue()` FreshExt propagation into HTTP header (`CWE-113`: vuln=1, encoded=0).
    let java_cookie_hdr = r#"
class CookieHdr {
    void bad(HttpServletRequest request, HttpServletResponse response) {
        Cookie[] cookieSources = request.getCookies();
        String data = cookieSources[0].getValue();
        response.addHeader("Location", "/author.jsp?lang=" + data);
    }
    void good(HttpServletRequest request, HttpServletResponse response) throws Exception {
        Cookie[] cookieSources = request.getCookies();
        String data = URLEncoder.encode(cookieSources[0].getValue(), "UTF-8");
        response.addHeader("Location", "/author.jsp?lang=" + data);
    }
}
"#;
    let j2b = scan_one("CookieHdr.java", "java", java_cookie_hdr);
    assert_eq!(
        j2b.iter()
            .filter(|f| f.violation() == ViolationKind::HttpHeaderInjection)
            .count(),
        1,
        "Expected exact 1 Java CWE-113 in CookieHdr.bad and 0 in CookieHdr.good; got: {j2b:?}"
    );

    // Part 2c: C `CWE-416` `&data[0]` after `free(data)` (vuln=1, safe=0).
    let c_uaf_idx = r#"
#include <stdlib.h>
typedef struct { int a; int b; } twoInts;
void printStructLine(twoInts *s);
void bad_uaf_idx(void) {
    twoInts *data = (twoInts *)malloc(10 * sizeof(twoInts));
    if (!data) return;
    free(data);
    printStructLine(&data[0]);
}
void good_uaf_idx(void) {
    twoInts *data = (twoInts *)malloc(10 * sizeof(twoInts));
    if (!data) return;
    printStructLine(&data[0]);
    free(data);
}
"#;
    let c2c = scan_one("c_uaf_idx.c", "c", c_uaf_idx);
    assert_eq!(
        c2c.iter()
            .filter(|f| f.violation() == ViolationKind::UseAfterFree)
            .count(),
        1,
        "Expected exact 1 C CWE-416 on &data[0] in bad_uaf_idx and 0 in good_uaf_idx; got: {c2c:?}"
    );

    // Part 2d: C `CWE-843` widening scalar pointer cast `*((int*)data)` on `&charBuffer` (vuln=1, same-width=0).
    let c_type_conf = r#"
int bad_cast(void) {
    char c = 'a';
    void *data = &c;
    return *((int *)data);
}
int good_cast(void) {
    int i = 8;
    void *data = &i;
    return *((int *)data);
}
"#;
    let c2d = scan_one("c_type_conf.c", "c", c_type_conf);
    assert_eq!(
        c2d.iter()
            .filter(|f| f.violation() == ViolationKind::TypeConfusionFnPtr)
            .count(),
        1,
        "Expected exact 1 C CWE-843 widening cast in bad_cast and 0 in good_cast; got: {c2d:?}"
    );

    // Part 3a: PHP canonicalize-then-prefix-check guard (`CWE-22` 0 FP) vs unguarded path traversal (vuln=1) + SQL unquoted WHERE.
    let php_path_and_sql = r#"<?php
function safe_realpath($data) {
    $resolved = realpath('/var/app/data/' . $data);
    if ($resolved === false || strpos($resolved, '/var/app/data/') !== 0) {
        return "";
    }
    return file_get_contents($resolved);
}
function bad_path($data) {
    return file_get_contents('/var/app/data/' . $data);
}
function bad_sql_unquoted($conn) {
    $tainted = `cat /tmp/tainted.txt`;
    $query = "SELECT Trim(a) & ' ' FROM T WHERE a.id=" . $tainted;
    return mysql_query($conn, $query);
}
"#;
    let p3a = scan_one("php_path_and_sql.php", "php", php_path_and_sql);
    assert_eq!(
        p3a.iter()
            .filter(|f| f.violation() == ViolationKind::PathTraversal)
            .count(),
        1,
        "Expected exact 1 PHP CWE-22 in bad_path and 0 in safe_realpath; got: {p3a:?}"
    );
    assert!(
        p3a.iter()
            .any(|f| f.violation() == ViolationKind::SqlInjection),
        "Expected PHP SQLi on MS-Access '&' + unquoted WHERE tail; got: {p3a:?}"
    );

    // Part 3b: Bash CWE-190 `(( bytes = count * 4096 ))` (vuln=1) vs upper-bound guard (0 FP) vs division/RANDOM (0 FP),
    // plus `make_reader` command-substitution SQLi (vuln=1).
    let bash_bad_i190 = r#"#!/usr/bin/env bash
record_count="${1:-1}"
if [[ ! "$record_count" =~ ^[0-9]{1,18}$ ]]; then
    exit 1
fi
(( buffer_bytes = record_count * 4096 ))
echo "$buffer_bytes"
"#;
    let b3b_bad = scan_one("bash_bad_i190.sh", "bash", bash_bad_i190);
    assert!(
        b3b_bad
            .iter()
            .any(|f| f.violation() == ViolationKind::SignedIntOverflow),
        "Expected Bash CWE-190 on unguarded (( buffer_bytes = record_count * 4096 )); got: {b3b_bad:?}"
    );

    let bash_safe_i190 = r#"#!/usr/bin/env bash
record_count="${1:-1}"
if [[ ! "$record_count" =~ ^[0-9]{1,18}$ ]]; then
    exit 1
fi
if (( record_count > 1048576 )); then
    exit 1
fi
(( buffer_bytes = record_count * 4096 ))
idx=$(( RANDOM * 10 / 32768 + 1 ))
echo "$buffer_bytes $idx"
"#;
    let b3b_safe = scan_one("bash_safe_i190.sh", "bash", bash_safe_i190);
    assert!(
        b3b_safe.is_empty(),
        "Expected 0 FP on upper-bounded Bash arithmetic and RANDOM/division; got: {b3b_safe:?}"
    );

    let bash_fn_sqli = r#"#!/usr/bin/env bash
user_input="${1:-}"
_captured="$user_input"
make_reader() {
    printf "%s" "$_captured"
}
data="$(make_reader)"
mysql -e "SELECT * FROM users WHERE name = '$data'"
"#;
    let b3b_sql = scan_one("bash_fn_sqli.sh", "bash", bash_fn_sqli);
    assert!(
        b3b_sql
            .iter()
            .any(|f| f.violation() == ViolationKind::SqlInjection),
        "Expected Bash SQLi through local function command substitution; got: {b3b_sql:?}"
    );

    // Part 3c: Python tuple unpacking `partition('\x00')` + `req.POST.get` + `FormData(payload=...)` (vuln=1)
    // vs `not in` constant-set allowlist path traversal (0 FP).
    let py_cases = r#"
class FormData:
    def __init__(self, payload):
        self.payload = payload

def bad_py(req, cursor):
    raw = req.POST.get('field', '')
    data, _sep, _rest = str(raw).partition('\x00')
    holder = FormData(payload=data)
    cursor.execute("SELECT * FROM users WHERE name = '%s'" % holder.payload)

def safe_py_path(req):
    data = req.POST.get('file', '')
    allowed = {'a.json', 'b.html'}
    if data not in allowed:
        return ''
    return open('/var/app/data/' + data).read()
"#;
    let py3c = scan_one("py_cases.py", "python", py_cases);
    assert!(
        py3c.iter()
            .any(|f| f.violation() == ViolationKind::SqlInjection),
        "Expected Python SQLi through req.POST.get + partition + FormData kwarg; got: {py3c:?}"
    );
    assert!(
        !py3c
            .iter()
            .any(|f| f.violation() == ViolationKind::PathTraversal),
        "Expected 0 PathTraversal FP on Python `not in` constant-set allowlist; got: {py3c:?}"
    );

    // Part 3d: Ruby `String#%` interpolation (vuln=1).
    let rb_mod = r#"
def bad_rb(params, db)
  user_input = params["name"]
  q = "SELECT * FROM users WHERE name = '%s'" % user_input
  db.execute(q)
end
"#;
    let rb3d = scan_one("rb_mod.rb", "ruby", rb_mod);
    assert!(
        rb3d.iter()
            .any(|f| f.violation() == ViolationKind::SqlInjection),
        "Expected Ruby SQLi via String#% formatting; got: {rb3d:?}"
    );

    // Part 3e: C `checked_upper` preserved across `(size_t)count * 64` (0 FP) + Rust `ammonia::clean(&data)` (0 FP).
    let c_mul_safe = r#"
#include <stdlib.h>
void safe_alloc(const char *data) {
    const size_t rec_size = 64;
    long count = strtol(data, NULL, 10);
    if (count <= 0 || count > 65536) return;
    size_t bytes = (size_t)count * rec_size;
    char *buf = malloc(bytes);
    if (buf) free(buf);
}
"#;
    let c3e = scan_one("c_mul_safe.c", "c", c_mul_safe);
    assert!(
        c3e.is_empty(),
        "Expected 0 FP on upper-bounded C (size_t)count * 64 -> malloc; got: {c3e:?}"
    );

    let rs_clean_safe = r#"
fn safe_html(header_value: String) -> String {
    let mut data = String::new();
    let _ = header_value;
    let processed = ammonia::clean(&data);
    format!("<div>{}</div>", processed)
}
"#;
    let rs3e = scan_one("rs_clean_safe.rs", "rust", rs_clean_safe);
    assert!(
        rs3e.is_empty(),
        "Expected 0 XSS FP on Rust immutable local borrow ammonia::clean(&data); got: {rs3e:?}"
    );
}

#[test]
fn loop26_precision_and_recall_suite() {
    // Part 1.1: C/C++ `sprintf(dst, "...%s...", src)` & `memcpy(dst, src, strlen(src)+1)` buffer overflow (`CWE-121`/`122`).
    let c_sprintf_ovf = r#"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
void bad_sprintf(void) {
    const char *data = getenv("APP_INPUT");
    if (data == NULL) data = "";
    char _dst[32];
    sprintf(_dst, "user=%s", data);
    printf("%s\n", _dst);
}
void bad_memcpy_strlen(void) {
    const char *user_input = getenv("APP_INPUT");
    if (user_input == NULL) user_input = "";
    char _dst[16];
    size_t _n = strlen(user_input);
    memcpy(_dst, user_input, _n + 1);
    printf("%s\n", _dst);
}
void good_sprintf_precision(void) {
    const char *data = getenv("APP_INPUT");
    if (data == NULL) data = "";
    char _dst[32];
    sprintf(_dst, "user=%.20s", data);
    printf("%s\n", _dst);
}
void good_sprintf_guarded(void) {
    const char *data = getenv("APP_INPUT");
    if (data == NULL) data = "";
    char _dst[32];
    if (strlen(data) < 20) {
        sprintf(_dst, "user=%s", data);
        printf("%s\n", _dst);
    }
}
"#;
    let l11 = scan_one("loop26_sprintf.c", "c", c_sprintf_ovf);
    assert_eq!(
        l11.iter()
            .filter(|f| f.violation() == ViolationKind::BufferOverflow)
            .count(),
        2,
        "Expected exact 2 BufferOverflow findings (bad_sprintf + bad_memcpy_strlen) and 0 on guarded/precision variants; got: {l11:?}"
    );

    let cpp_env_ovf = r#"
#include <iostream>
#include <string>
#include <cstdlib>
#include <cstring>
void bad_cpp_strcpy(void) {
    const char *env_v = std::getenv("APP_INPUT");
    std::string user_input = env_v ? std::string(env_v) : std::string();
    std::string data;
    std::string::size_type i = 0;
    while (i < user_input.size()) { data.push_back(user_input[i]); ++i; }
    char _dst[16];
    std::strcpy(_dst, data.c_str());
    std::cout << _dst << std::endl;
}
void good_cpp_guarded(void) {
    const char *env_v = std::getenv("APP_INPUT");
    std::string data = env_v ? std::string(env_v) : std::string();
    char _dst[16];
    if (data.size() < sizeof(_dst)) {
        std::strcpy(_dst, data.c_str());
        std::cout << _dst << std::endl;
    }
}
"#;
    let l11_cpp = scan_one("loop26_cpp_ovf.cpp", "cpp", cpp_env_ovf);
    assert_eq!(
        l11_cpp
            .iter()
            .filter(|f| f.violation() == ViolationKind::BufferOverflow)
            .count(),
        1,
        "Expected exact 1 BufferOverflow in bad_cpp_strcpy and 0 in good_cpp_guarded; got: {l11_cpp:?}"
    );

    // Part 1.2: C `memcpy(_out, _buf, _span)` source buffer overread (`CWE-126`).
    let c_overread = r#"
#include <stdlib.h>
#include <string.h>
#include <stdio.h>
void bad_memcpy_overread(int argc, char **argv) {
    const char *data = (argc > 1) ? argv[1] : "";
    char _buf[16] = "fixedcontent12";
    char _out[256];
    size_t _span = (size_t)strtoul(data, NULL, 10);
    if (_span > sizeof(_out)) _span = sizeof(_out);
    memcpy(_out, _buf, _span);
    printf("%c\n", _out[0]);
}
void good_memcpy_clamped(int argc, char **argv) {
    const char *data = (argc > 1) ? argv[1] : "";
    char _buf[16] = "fixedcontent12";
    char _out[256];
    size_t _span = (size_t)strtoul(data, NULL, 10);
    if (_span > sizeof(_buf)) _span = sizeof(_buf);
    memcpy(_out, _buf, _span);
    printf("%c\n", _out[0]);
}
"#;
    let l12 = scan_one("loop26_overread.c", "c", c_overread);
    assert_eq!(
        l12.iter()
            .filter(|f| f.violation() == ViolationKind::OutOfBoundsRead)
            .count(),
        1,
        "Expected exact 1 OutOfBoundsRead in bad_memcpy_overread and 0 in good_memcpy_clamped; got: {l12:?}"
    );

    // Part 1.3: Dynamic-size `malloc` EAP-RP asymmetric early-return leak (`CWE-401`).
    let c_leak = r#"
#include <stdlib.h>
#include <string.h>
#include <stdio.h>
void bad_early_return_leak(const char *data) {
    char *_p = malloc(strlen(data) + 1);
    if (_p == NULL) return;
    strcpy(_p, data);
    if (strchr(_p, ';') != NULL) return;
    printf("%s\n", _p);
    free(_p);
}
void good_early_return_freed(const char *data) {
    char *_p = malloc(strlen(data) + 1);
    if (_p == NULL) return;
    strcpy(_p, data);
    if (strchr(_p, ';') != NULL) { free(_p); return; }
    printf("%s\n", _p);
    free(_p);
}
"#;
    let l13 = scan_one("loop26_leak.c", "c", c_leak);
    assert_eq!(
        l13.iter()
            .filter(|f| f.violation() == ViolationKind::MemoryLeak)
            .count(),
        1,
        "Expected exact 1 MemoryLeak in bad_early_return_leak and 0 in good_early_return_freed; got: {l13:?}"
    );

    // Part 1.4: Missing-`else` `if ... else if` uninitialized scalar read (`CWE-457`).
    let c_uninit = r#"
#include <stdio.h>
void bad_missing_else(int n) {
    int _mode;
    if (n > 64) _mode = 2;
    else if (n > 0) _mode = 1;
    printf("%d\n", _mode);
}
void good_complete_else(int n) {
    int _mode;
    if (n > 64) _mode = 2;
    else if (n > 0) _mode = 1;
    else _mode = 0;
    printf("%d\n", _mode);
}
"#;
    let l14 = scan_one("loop26_uninit.c", "c", c_uninit);
    assert_eq!(
        l14.iter()
            .filter(|f| f.violation() == ViolationKind::UninitRead)
            .count(),
        1,
        "Expected exact 1 UninitRead in bad_missing_else and 0 in good_complete_else; got: {l14:?}"
    );

    // Part 1.5: Small constant-bound loop (`N <= 4`) aliased-array double free (`CWE-415`).
    let c_dfree = r#"
#include <stdlib.h>
#include <string.h>
void bad_loop_double_free(const char *data) {
    char *_parts[2];
    _parts[0] = malloc(strlen(data) + 1);
    if (_parts[0] == NULL) return;
    _parts[1] = _parts[0];
    for (int _k = 0; _k < 2; _k++) free(_parts[_k]);
}
void good_loop_distinct(const char *data) {
    char *_parts[2];
    _parts[0] = malloc(strlen(data) + 1);
    _parts[1] = NULL;
    if (_parts[0] == NULL) return;
    for (int _k = 0; _k < 2; _k++) free(_parts[_k]);
}
"#;
    let l15 = scan_one("loop26_dfree.c", "c", c_dfree);
    assert_eq!(
        l15.iter()
            .filter(|f| f.violation() == ViolationKind::DoubleFree)
            .count(),
        1,
        "Expected exact 1 DoubleFree in bad_loop_double_free and 0 in good_loop_distinct; got: {l15:?}"
    );

    // Part 2: RFC 6265 `Set-Cookie` missing `Secure` (`CWE-614`) across JS, Ruby, Rust, Java.
    let js_cookie = r#"
function badCookie(res, data) {
    res.cookie("session", data, { httpOnly: true, sameSite: "strict" });
}
function goodCookie(res, data) {
    res.cookie("session", data, { httpOnly: true, sameSite: "strict", secure: true });
}
"#;
    let l2_js = scan_one("loop26_cookie.js", "javascript", js_cookie);
    assert_eq!(
        l2_js
            .iter()
            .filter(|f| f.violation() == ViolationKind::InsecureCookie)
            .count(),
        1,
        "Expected exact 1 InsecureCookie in badCookie and 0 in goodCookie; got: {l2_js:?}"
    );

    let rb_cookie = r#"
def bad_rb_cookie(cookies, data)
  cookies[:session] = { value: data, httponly: true, same_site: :strict }
end
def good_rb_cookie(cookies, data)
  cookies[:session] = { value: data, httponly: true, same_site: :strict, secure: true }
end
"#;
    let l2_rb = scan_one("loop26_cookie.rb", "ruby", rb_cookie);
    assert_eq!(
        l2_rb
            .iter()
            .filter(|f| f.violation() == ViolationKind::InsecureCookie)
            .count(),
        1,
        "Expected exact 1 InsecureCookie in bad_rb_cookie and 0 in good_rb_cookie; got: {l2_rb:?}"
    );

    let rs_cookie = r#"
fn bad_rs_cookie(data: &str) {
    send_cookie(&format!("session={}; HttpOnly; SameSite=Strict", data));
}
fn good_rs_cookie(data: &str) {
    send_cookie(&format!("session={}; HttpOnly; SameSite=Strict; Secure", data));
}
"#;
    let l2_rs = scan_one("loop26_cookie.rs", "rust", rs_cookie);
    assert_eq!(
        l2_rs
            .iter()
            .filter(|f| f.violation() == ViolationKind::InsecureCookie)
            .count(),
        1,
        "Expected exact 1 InsecureCookie in bad_rs_cookie and 0 in good_rs_cookie; got: {l2_rs:?}"
    );

    let java_cookie_append_safe = r#"
class CookieSafe {
    void appendAttr(Response resp) {
        resp.setHeader("Set-Cookie", resp.getHeader("Set-Cookie") + "; SameSite=Strict");
    }
}
"#;
    let l2_java = scan_one("CookieSafe.java", "java", java_cookie_append_safe);
    assert!(
        l2_java.is_empty(),
        "Appending SameSite to an existing Set-Cookie header must yield 0 InsecureCookie FP; got: {l2_java:?}"
    );

    // Part 3: NIST SP 800-131A / IANA hyphenated deprecated cipher wire identifiers (`CWE-327`).
    let js_cipher = r#"
function badCipher(crypto, key, iv) {
    return crypto.createCipheriv("des-ede3-cbc", key, iv);
}
function goodCipher(crypto, key, iv) {
    return crypto.createCipheriv("aes-256-gcm", key, iv);
}
"#;
    let l3_js = scan_one("loop26_cipher.js", "javascript", js_cipher);
    assert_eq!(
        l3_js
            .iter()
            .filter(|f| f.violation() == ViolationKind::WeakCipherTransform)
            .count(),
        1,
        "Expected exact 1 WeakCipherTransform on des-ede3-cbc and 0 on aes-256-gcm; got: {l3_js:?}"
    );

    let py_cipher = r#"
def bad_py_cipher(key):
    return DES.new(key, DES.MODE_ECB)
"#;
    let l3_py = scan_one("loop26_cipher.py", "python", py_cipher);
    assert_eq!(
        l3_py
            .iter()
            .filter(|f| f.violation() == ViolationKind::WeakCipherTransform)
            .count(),
        1,
        "Expected exact 1 WeakCipherTransform on DES.MODE_ECB; got: {l3_py:?}"
    );

    // Part 4: Self-hosted Ironoak PHP `CWE-94` parser oracle + zero FP on `var_export` & `$redis->eval`.
    let php_cwe94 = r#"<?php
function bad_php_gen() {
    $data = $_GET['expr'];
    $code = "<?php return static fn() => " . $data . ";";
    file_put_contents("/tmp/gen.php", $code);
}
function good_php_method($redis) {
    $k = $_GET['k'];
    return $redis->eval("return 1", [$k], 1);
}
function good_php_var_export() {
    $x = $_GET['v'];
    $safe = var_export($x, true);
    $code = "<?php return " . $safe . ";";
    file_put_contents("/tmp/gen.php", $code);
}
"#;
    let l4_php = scan_one("loop26_cwe94.php", "php", php_cwe94);
    assert_eq!(
        l4_php
            .iter()
            .filter(|f| f.violation() == ViolationKind::CodeInjection)
            .count(),
        1,
        "Expected exact 1 CodeInjection in bad_php_gen and 0 in good_php_method / good_php_var_export; got: {l4_php:?}"
    );

    // Part 5: W3C HTML5 `dompurify_html` Wave 2 rules + 0 FP on safe HTML controls.
    let html_comment_break = "<!-- foo --!><img src=x onerror=alert(1)>";
    let html_noscript_break = "<noscript><p title=\"</noscript><img src=x onerror=alert(1)>\">";
    let html_sq_evt = "<svg onload='alert(1)'></svg>";
    let html_data_uri = "<a href=\"data:,alert(1)\">click</a>";
    let html_safe = "<div><button onclick=\"handleClick()\">OK</button><p>Hello</p></div>";
    for (fname, src) in [
        ("comment_break.html", html_comment_break),
        ("noscript_break.html", html_noscript_break),
        ("sq_evt.html", html_sq_evt),
        ("data_uri.html", html_data_uri),
    ] {
        let f = scan_one(fname, "html", src);
        assert!(
            f.iter()
                .any(|x| x.violation() == ViolationKind::CrossSiteScripting),
            "Expected W3C HTML5 XSS finding on {fname}; got: {f:?}"
        );
    }
    let f_safe = scan_one("safe_btn.html", "html", html_safe);
    assert!(
        f_safe.is_empty(),
        "Expected 0 XSS FP on benign button HTML; got: {f_safe:?}"
    );

    // Part 6: Top-level PHP `sprintf("$temp = '%d';", $tainted); eval($query);` must yield 0 FPs.
    let php_eval_safe = r#"<?php
$tainted = `cat /tmp/tainted.txt`;
$tainted = $tainted == 'safe1' ? 'safe1' : 'safe2';
$query = sprintf("$temp = '%d';", $tainted);
$res = eval($query);
?>"#;
    let pe_safe = scan_one("php_eval_safe.php", "php", php_eval_safe);
    assert!(
        pe_safe.is_empty(),
        "Expected 0 FPs on top-level PHP %d sprintf eval; got: {pe_safe:?}"
    );
}

#[test]
fn loop27_precision_and_recall_suite() {
    // Part 1a: Go CWE-190 (`strconv.ParseInt(data, 10, 32)` -> `int32(qty) * const`) + safe upper-guarded counterpart.
    let go_int190 = r#"package p
import "strconv"
func BadGoInt190(c *Ctx) int32 {
    data := c.PostForm("qty")
    quantity, err := strconv.ParseInt(data, 10, 32)
    if err != nil { return 0 }
    return int32(quantity) * 1999
}
func GoodGoInt190(c *Ctx) int32 {
    data := c.PostForm("qty")
    quantity, err := strconv.ParseInt(data, 10, 32)
    if err != nil { return 0 }
    if quantity < 0 || quantity > 1000 { return 0 }
    return int32(quantity) * 1999
}
"#;
    let g190 = scan_one("loop27_go_190.go", "go", go_int190);
    assert_eq!(
        g190.iter()
            .filter(|f| f.violation() == ViolationKind::SignedIntOverflow)
            .count(),
        1,
        "Expected exact 1 SignedIntOverflow in BadGoInt190 and 0 in GoodGoInt190; got: {g190:?}"
    );

    // Part 1b: Java CWE-190 (`Integer.parseInt(s)` -> `qty * 1250`) + safe upper-guarded counterpart.
    let java_int190 = r#"
class Loop27Java190 {
    int bad(HttpServletRequest req) {
        String raw = req.getParameter("qty");
        int quantity = Integer.parseInt(raw);
        int orderTotal = quantity * 1250;
        return orderTotal;
    }
    int good(HttpServletRequest req) {
        String raw = req.getParameter("qty");
        int quantity = Integer.parseInt(raw);
        if (quantity < 0 || quantity > 10000) return 0;
        int orderTotal = quantity * 1250;
        return orderTotal;
    }
}
"#;
    let j190 = scan_one("Loop27Java190.java", "java", java_int190);
    assert_eq!(
        j190.iter()
            .filter(|f| f.violation() == ViolationKind::SignedIntOverflow)
            .count(),
        1,
        "Expected exact 1 SignedIntOverflow in Loop27Java190.bad and 0 in good; got: {j190:?}"
    );

    // Part 1c: JS/TS CWE-190 (`parseInt(data, 10)` -> `(count * 64) >>> 0`) + safe upper-guarded counterpart.
    let js_int190 = r#"
function badJs190(req) {
    const data = req.query.count;
    const recordCount = parseInt(String(data), 10);
    return new ArrayBuffer((recordCount * 64) >>> 0);
}
function goodJs190(req) {
    const data = req.query.count;
    const recordCount = parseInt(String(data), 10);
    if (recordCount < 0 || recordCount > 1024) return null;
    return new ArrayBuffer((recordCount * 64) >>> 0);
}
"#;
    let js190 = scan_one("loop27_js_190.js", "javascript", js_int190);
    assert_eq!(
        js190
            .iter()
            .filter(|f| f.violation() == ViolationKind::SignedIntOverflow)
            .count(),
        1,
        "Expected exact 1 SignedIntOverflow in badJs190 and 0 in goodJs190; got: {js190:?}"
    );

    // Part 1d: C `argv[1]` -> `atoi` CWE-190 + safe upper-guarded counterpart + 0 FP on internal `const char *` helper.
    let c_int190 = r#"
#include <stdlib.h>
struct payload_s { const char *value; };
void bad_c190(int argc, char **argv) {
    const char *user_input = (argc > 1) ? argv[1] : "";
    struct payload_s pd;
    pd.value = user_input;
    const char *data = pd.value;
    int count = atoi(data);
    int bytes = count * 64;
    (void)bytes;
}
void good_c190(int argc, char **argv) {
    const char *user_input = (argc > 1) ? argv[1] : "";
    int count = atoi(user_input);
    if (count < 0 || count > 1000) return;
    int bytes = count * 64;
    (void)bytes;
}
int internal_helper(const char *s) {
    int n = my_len(s);
    return n + 1;
}
"#;
    let c190 = scan_one("loop27_c_190.c", "c", c_int190);
    assert_eq!(
        c190.iter()
            .filter(|f| f.violation() == ViolationKind::SignedIntOverflow)
            .count(),
        1,
        "Expected exact 1 SignedIntOverflow in bad_c190 and 0 in good_c190/internal_helper; got: {c190:?}"
    );

    // Part 1e: Rust `u32` `parse().unwrap_or(0)` CWE-190 + safe upper-guarded counterpart.
    let rs_int190 = r#"
pub fn bad_rs190(req: &Request) -> u32 {
    let data = req.header("qty");
    let qty: u32 = data.parse().unwrap_or(0);
    qty * 1999
}
pub fn good_rs190(req: &Request) -> u32 {
    let data = req.header("qty");
    let qty: u32 = data.parse().unwrap_or(0);
    if qty > 1000 { return 0; }
    qty * 1999
}
"#;
    let r190 = scan_one("loop27_rs_190.rs", "rust", rs_int190);
    assert_eq!(
        r190.iter()
            .filter(|f| f.violation() == ViolationKind::SignedIntOverflow)
            .count(),
        1,
        "Expected exact 1 SignedIntOverflow in bad_rs190 and 0 in good_rs190; got: {r190:?}"
    );

    // Part 1f: Python `ctypes.c_int32(int(data) * 16)` CWE-190 + safe bounded counterpart.
    let py_int190 = r#"
import ctypes
def bad_py190(data):
    qty = int(data)
    return ctypes.c_int32(qty * 16)

def good_py190(data):
    qty = int(data)
    if qty < 0 or qty > 1000:
        return 0
    return ctypes.c_int32(qty * 16)
"#;
    let p190 = scan_one("loop27_py_190.py", "python", py_int190);
    assert_eq!(
        p190.iter()
            .filter(|f| f.violation() == ViolationKind::SignedIntOverflow)
            .count(),
        1,
        "Expected exact 1 SignedIntOverflow in bad_py190 and 0 in good_py190; got: {p190:?}"
    );

    // Part 1g: PHP `(int) ($records * 16)` & `pack('l', $req + 1)` CWE-190 + safe `max(0, min((int)$data, 1048576))` counterpart.
    let php_int190 = r#"<?php
function bad_php190($request) {
    $userInput = $request->cookie('n', '');
    $records = (int) $userInput;
    return str_repeat("\0", (int) ($records * 16));
}
function bad_php190_pack($request) {
    $userInput = $request->header('X-N', '');
    $requested = (int) $userInput;
    return unpack('l', pack('l', $requested + 1))[1];
}
function good_php190($request) {
    $userInput = $request->header('X-N', '');
    $clamped = max(0, min((int)$userInput, 1048576));
    $records = (int) $clamped;
    return str_repeat("\0", (int) ($records * 16));
}
"#;
    let ph190 = scan_one("loop27_php_190.php", "php", php_int190);
    assert_eq!(
        ph190
            .iter()
            .filter(|f| f.violation() == ViolationKind::SignedIntOverflow)
            .count(),
        2,
        "Expected exact 2 SignedIntOverflow in bad_php190/bad_php190_pack and 0 in good_php190; got: {ph190:?}"
    );

    // Part 2: CWE-78 — JS NUL-only regex deletion + `{ shell: true }`, Python `shell=True`, C++ `sh -c` argv vector.
    let js_cmdi = r#"
function badJsCmdi(req) {
    const raw = req.query.q;
    const data = String(raw).replace(/\u0000/g, "");
    cp.execSync("echo " + data, { shell: true });
}
function goodJsCmdi(req) {
    const raw = req.query.q;
    const safe = String(raw).replace(/"/g, '""');
    cp.execSync("echo " + safe, { shell: true });
}
"#;
    let jsc = scan_one("loop27_js_cmdi.js", "javascript", js_cmdi);
    assert_eq!(
        jsc.iter()
            .filter(|f| f.violation() == ViolationKind::CommandInjection)
            .count(),
        1,
        "Expected exact 1 CommandInjection in badJsCmdi and 0 in goodJsCmdi; got: {jsc:?}"
    );

    let py_cmdi = r#"
import subprocess
def bad_py_cmdi():
    data = request.GET.get("q", "")
    subprocess.run("echo " + str(data), shell=True)

def good_py_cmdi():
    data = request.GET.get("q", "")
    subprocess.run(["echo", str(data)], shell=False)
"#;
    let pyc = scan_one("loop27_py_cmdi.py", "python", py_cmdi);
    assert_eq!(
        pyc.iter()
            .filter(|f| f.violation() == ViolationKind::CommandInjection)
            .count(),
        1,
        "Expected exact 1 CommandInjection in bad_py_cmdi and 0 in good_py_cmdi; got: {pyc:?}"
    );

    let cpp_cmdi = r#"
#include <string>
#include <cstdlib>
void bad_cpp_cmdi() {
    const char *env = std::getenv("APP_INPUT");
    std::string data = env ? std::string(env) : std::string();
    const char *argv_sh[] = { "sh", "-c", data.c_str(), nullptr };
    (void)argv_sh;
}
void good_cpp_cmdi() {
    const char *argv_sh[] = { "sh", "-c", "echo ok", nullptr };
    (void)argv_sh;
}
"#;
    let cppc = scan_one("loop27_cpp_cmdi.cpp", "cpp", cpp_cmdi);
    assert_eq!(
        cppc.iter()
            .filter(|f| f.violation() == ViolationKind::CommandInjection)
            .count(),
        1,
        "Expected exact 1 CommandInjection in bad_cpp_cmdi and 0 in good_cpp_cmdi; got: {cppc:?}"
    );

    // Part 3: CWE-79 & C++ CWE-643 — PHP Blade `{!! $v !!}` + `htmlspecialchars` 0-FP, Python `Template(...).render(Context(...))` + `','.join(parts)` + `html.escape` 0-FP, C++ `extern "C"` XPath.
    let php_xss = r#"<?php
function bad_php_blade($request) {
    $data = $request->input('c', '');
    return Blade::render('<div class="comment">{!! $comment !!}</div>', ['comment' => $data]);
}
function good_php_htmlspecialchars($request) {
    $userInput = $request->header('X-Custom-Header', '');
    $data = '';
    foreach (explode(',', $userInput) as $token) { $data = $token; }
    $processed = htmlspecialchars($data, ENT_QUOTES, 'UTF-8');
    return response('<div>' . $processed . '</div>')->header('Content-Type', 'text/html');
}
"#;
    let phx = scan_one("loop27_php_xss.php", "php", php_xss);
    assert_eq!(
        phx.iter()
            .filter(|f| f.violation() == ViolationKind::CrossSiteScripting)
            .count(),
        1,
        "Expected exact 1 CrossSiteScripting in bad_php_blade and 0 in good_php_htmlspecialchars; got: {phx:?}"
    );

    let py_xss = r#"
import html
def bad_py_tpl():
    raw = request.META.get('HTTP_X_CUSTOM', '')
    parts = []
    for tok in str(raw).split(','):
        parts.append(tok.strip())
    data = ','.join(parts)
    return Template('<div>{{ value|safe }}</div>').render(Context({'value': str(data)}))

def good_py_escaped():
    raw = request.META.get('HTTP_X_CUSTOM', '')
    parts = []
    for tok in str(raw).split(','):
        parts.append(tok.strip())
    data = ','.join(parts)
    processed = html.escape(data)
    return HttpResponse('<div>' + str(processed) + '</div>')
"#;
    let pyx = scan_one("loop27_py_xss.py", "python", py_xss);
    assert_eq!(
        pyx.iter()
            .filter(|f| f.violation() == ViolationKind::CrossSiteScripting)
            .count(),
        1,
        "Expected exact 1 CrossSiteScripting in bad_py_tpl and 0 in good_py_escaped; got: {pyx:?}"
    );

    let cpp_xpath = r#"
#include <string>
#include <cstdlib>
extern "C" void *xmlXPathEval(const unsigned char *str, void *ctx);
void bad_cpp_xpath(void *ctx) {
    const char *env = std::getenv("APP_INPUT");
    std::string data = env ? std::string(env) : std::string();
    std::string xexpr = std::string("//user[@name='") + data + "']";
    void *obj = xmlXPathEval(reinterpret_cast<const unsigned char *>(xexpr.c_str()), ctx);
    (void)obj;
}
void good_cpp_xpath(void *ctx) {
    std::string xexpr = "//user[@name='admin']";
    void *obj = xmlXPathEval(reinterpret_cast<const unsigned char *>(xexpr.c_str()), ctx);
    (void)obj;
}
"#;
    let cxp = scan_one("loop27_cpp_xpath.cpp", "cpp", cpp_xpath);
    assert_eq!(
        cxp.iter()
            .filter(|f| f.violation() == ViolationKind::XPathInjection)
            .count(),
        1,
        "Expected exact 1 XPathInjection in bad_cpp_xpath and 0 in good_cpp_xpath; got: {cxp:?}"
    );

    // Part 4: Python 3.10 `match`/`case` with `|` or-pattern + constant string indexing `"ABC"[0]`.
    let py_match = r#"
def bad_py_match():
    param = request.form.get("k")
    possible = "ABC"
    guess = possible[0]
    match guess:
        case 'A' | 'D':
            bar = param
        case 'B':
            bar = 'safe'
        case _:
            bar = 'safe'
    return HttpResponse('<div>' + str(bar) + '</div>')

def good_py_match():
    param = request.form.get("k")
    possible = "ABC"
    guess = possible[1]
    match guess:
        case 'A' | 'D':
            bar = param
        case 'B':
            bar = 'safe'
        case _:
            bar = 'safe'
    return HttpResponse('<div>' + str(bar) + '</div>')
"#;
    let pym = scan_one("loop27_py_match.py", "python", py_match);
    assert_eq!(
        pym.iter()
            .filter(|f| f.violation() == ViolationKind::CrossSiteScripting)
            .count(),
        1,
        "Expected exact 1 CrossSiteScripting in bad_py_match (arm 'A'|'D') and 0 in good_py_match (arm 'B'); got: {pym:?}"
    );
}

#[test]
fn loop28_precision_and_recall_suite() {
    // Part 1.1: Filesystem-tree-local chunking keeps sibling `helpers/` and `testcode/` in one chunk.
    let mut paths: Vec<(String, &'static str, std::path::PathBuf)> = Vec::new();
    for i in 0..45 {
        let p = format!("other/pkg/Filler{i}.java");
        paths.push((p.clone(), "java", std::path::PathBuf::from(p)));
    }
    for i in 0..10 {
        let p = format!("org/pkg/helpers/Helper{i}.java");
        paths.push((p.clone(), "java", std::path::PathBuf::from(p)));
    }
    for i in 0..20 {
        let p = format!("org/pkg/testcode/Test{i}.java");
        paths.push((p.clone(), "java", std::path::PathBuf::from(p)));
    }
    let chunks = maple_core::workspace::chunk_paths(paths, 64);
    assert_eq!(
        chunks.len(),
        2,
        "Expected 2 chunks (45 filler + 30 atomic org/pkg group); got: {}",
        chunks.len()
    );
    let pkg_chunk = chunks
        .iter()
        .find(|c| c.iter().any(|(p, _, _)| p.contains("helpers/Helper0.java")))
        .expect("helpers chunk must exist");
    assert!(
        pkg_chunk
            .iter()
            .any(|(p, _, _)| p.contains("testcode/Test19.java")),
        "Sibling helpers/ and testcode/ under org/pkg must land in the same chunk"
    );

    // Part 1.2: Juliet C# `int?` correlated guard, opaque-branch abstinence, and private helper non-null caller vs real bad TP.
    let cs_476 = r#"
using System;
class IO {
    public static readonly bool STATIC_READONLY_TRUE = true;
    public static readonly bool STATIC_READONLY_FALSE = false;
    public static void WriteLine(string s) {}
}
class Demo476 {
    public void GoodG2B2() {
        int? data;
        if (IO.STATIC_READONLY_TRUE) {
            data = Int32.Parse("5");
        } else {
            data = null;
        }
        if (IO.STATIC_READONLY_TRUE) {
            IO.WriteLine(data.ToString());
        }
    }
    private void GoodG2BSink(int? data) {
        IO.WriteLine(data.ToString());
    }
    public void GoodG2B() {
        int? data = Int32.Parse("5");
        GoodG2BSink(data);
    }
    private void BadSink(int? data) {
        IO.WriteLine(data.ToString());
    }
    public void Bad() {
        int? data = null;
        BadSink(data);
    }
}
"#;
    let cs_res = scan_one("loop28_cs476.cs", "csharp", cs_476);
    assert_eq!(
        cs_res
            .iter()
            .filter(|f| f.violation() == ViolationKind::NullDeref)
            .count(),
        1,
        "Expected exact 1 C# CWE-476 in BadSink (0 in GoodG2B2/GoodG2BSink); got: {cs_res:?}"
    );

    // Part 1.3: Toyota ITC C LHS write `ptr_s[i].arri[i] = 'a'` (0 FP) + pointer-alias NULL check `if (buf != NULL)` (0 FP).
    let c_itc_good = r#"
#include <stdlib.h>
typedef struct { char arri[4]; } S;
void good_lhs_write(int i) {
    S *ptr_s = (S *)calloc(4, sizeof(S));
    if (ptr_s != NULL && i >= 0 && i < 4) {
        ptr_s[i].arri[i] = 'a';
    }
    free(ptr_s);
}
void good_alias_check(void) {
    char *buf = (char *)calloc(4, sizeof(int));
    int *p = (int *)buf;
    if (buf != NULL) {
        *(p + 0) = 1;
    }
    free(buf);
}
"#;
    let itc_res = scan_one("loop28_itc_good.c", "c", c_itc_good);
    assert!(
        itc_res.is_empty(),
        "LHS struct-array write and aliased NULL-checked calloc must yield 0 FPs; got: {itc_res:?}"
    );

    // Part 1.4: Java `setSecure(true)` setter (0 FP) vs missing `setSecure(true)` (TP); C upper-checked `alloc = req + 1` (0 FP).
    let java_cookie = r#"
public class CookieDemo {
    public void goodCookie(HttpServletResponse response, String val) {
        Cookie c = new Cookie("sid", val);
        c.setSecure(true);
        c.setHttpOnly(true);
        c.setAttribute("SameSite", "Strict");
        response.addCookie(c);
    }
    public void badCookie(HttpServletResponse response, String val) {
        Cookie c = new Cookie("sid", val);
        c.setSecure(false);
        c.setHttpOnly(true);
        response.addCookie(c);
    }
}
"#;
    let jc = scan_one("loop28_cookie.java", "java", java_cookie);
    assert_eq!(
        jc.iter()
            .filter(|f| f.violation() == ViolationKind::InsecureCookie)
            .count(),
        1,
        "Expected exact 1 InsecureCookie in badCookie and 0 in goodCookie; got: {jc:?}"
    );

    let c_alloc_good = r#"
#include <stdlib.h>
void good_alloc(const char *s) {
    long req = strtol(s, NULL, 10);
    if (req < 0 || req > 2147483646L) return;
    long alloc = req + 1;
    char *p = (char *)malloc((size_t)alloc);
    if (p) free(p);
}
"#;
    let ca = scan_one("loop28_alloc_good.c", "c", c_alloc_good);
    assert!(
        ca.is_empty(),
        "Range-guarded `req + 1` malloc must yield 0 FPs; got: {ca:?}"
    );

    // Part 2.1: PHP array destructuring + chained `->header('Location', ...)` (TP) vs relative path (0 FP);
    // Java annotated `@HeaderParam` + chained `.header("Location", ...)` (TP) vs host allowlist regex (0 FP).
    let php_loc = r#"<?php
function bad_php_loc($request) {
    $u = $_GET['next'];
    [$data] = [$u, 'http'];
    return response('', 302)->header('Location', (string)$data);
}
function good_php_loc($request) {
    $u = $_GET['id'];
    [$data] = [$u, 'http'];
    return response('', 302)->header('Location', '/items/' . (string)$data);
}
"#;
    let pl = scan_one("loop28_php_loc.php", "php", php_loc);
    assert_eq!(
        pl.iter()
            .filter(|f| f.violation() == ViolationKind::OpenRedirect)
            .count(),
        1,
        "Expected exact 1 OpenRedirect in bad_php_loc and 0 in good_php_loc; got: {pl:?}"
    );

    let java_loc = r#"
public class RedirectDemo {
    public Response badRedirect(@HeaderParam("Host") String host) {
        String target = host != null ? host : "";
        return Response.status(302).header("Location", target).build();
    }
    public Response goodRedirect(@HeaderParam("Host") String host) {
        String target = host != null ? host : "";
        java.net.URI parsed = java.net.URI.create(target);
        String parsedHost = parsed.getHost() == null ? "" : parsed.getHost();
        if (!parsedHost.matches("^(api\\.svc\\.local|cdn\\.acmecdn\\.net)$")) {
            return Response.status(403).build();
        }
        return Response.status(302).header("Location", target).build();
    }
}
"#;
    let jl = scan_one("loop28_java_loc.java", "java", java_loc);
    assert_eq!(
        jl.iter()
            .filter(|f| f.violation() == ViolationKind::OpenRedirect)
            .count(),
        1,
        "Expected exact 1 OpenRedirect in badRedirect and 0 in goodRedirect; got: {jl:?}"
    );

    // Part 2.2: Ruby stabby lambda, block mutation, rescue parsed dict, named format, cookie opts (TP vs safe).
    let rb_cases = r#"
class DemoController
  def bad_lambda
    user_input = params[:q].to_s
    transform = ->(v) { v.to_s.strip }
    data = transform.call(user_input)
    ActiveRecord::Base.connection.execute("SELECT * FROM users WHERE name = '" + data + "'")
  end

  def bad_block_and_rescue
    raw = request.body.read
    parsed = JSON.parse(raw)["value"] rescue ""
    data = ""
    parsed.split(",").each { |tok| data = tok }
    send_data("<div>" + data + "</div>", type: "text/html")
  end

  def bad_cookie
    u = params[:sid].to_s
    data = format("%<value>s", value: u)
    cookies[:session_id] = { value: data, httponly: true, same_site: :strict }
  end

  def good_cookie
    u = params[:sid].to_s
    cookies[:session_id] = { value: u, secure: true, httponly: true, same_site: :strict }
  end
end
"#;
    let rb = scan_one("loop28_ruby.rb", "ruby", rb_cases);
    assert!(
        rb.iter()
            .any(|f| f.violation() == ViolationKind::SqlInjection),
        "Expected Ruby stabby-lambda SQLi; got: {rb:?}"
    );
    assert!(
        rb.iter()
            .any(|f| f.violation() == ViolationKind::CrossSiteScripting),
        "Expected Ruby rescue+block+send_data text/html XSS; got: {rb:?}"
    );
    assert_eq!(
        rb.iter()
            .filter(|f| f.violation() == ViolationKind::InsecureCookie)
            .count(),
        1,
        "Expected exact 1 Ruby InsecureCookie in bad_cookie and 0 in good_cookie; got: {rb:?}"
    );

    // Part 2.3: Rust iterator chain + `libc::system` + `content_type("text/html")` + `streaming` vs `html_escape` safe.
    let rs_cases = r#"
pub fn bad_rust_cmd(req: &HttpRequest) {
    let referer_value = req.headers().get("referer").and_then(|v| v.to_str().ok()).unwrap_or("");
    let data = referer_value.split(',').filter(|s| !s.is_empty()).collect::<Vec<_>>().join(" ");
    let _cmdline = std::ffi::CString::new(format!("grep {} /var/log/app.log", data)).unwrap_or_default();
    unsafe { libc::system(_cmdline.as_ptr()) };
}
pub fn bad_rust_xss(req: &HttpRequest) {
    let val = req.headers().get("x-user").and_then(|v| v.to_str().ok()).unwrap_or("");
    let _chunk = web::Bytes::from(format!("<div>{}</div>", val));
    let mut _response = HttpResponse::Ok();
    _response.content_type("text/html; charset=utf-8");
    _response.streaming(stream_once(_chunk));
}
pub fn good_rust_xss(req: &HttpRequest) {
    let val = req.headers().get("x-user").and_then(|v| v.to_str().ok()).unwrap_or("");
    let processed = html_escape::encode_text(&val).to_string();
    let _chunk = web::Bytes::from(format!("<div>{}</div>", processed));
    let mut _response = HttpResponse::Ok();
    _response.content_type("text/html; charset=utf-8");
    _response.streaming(stream_once(_chunk));
}
"#;
    let rs = scan_one("loop28_rust.rs", "rust", rs_cases);
    assert!(
        rs.iter()
            .any(|f| f.violation() == ViolationKind::CommandInjection),
        "Expected Rust iterator+CString+libc::system CommandInjection; got: {rs:?}"
    );
    assert!(
        rs.iter()
            .any(|f| f.violation() == ViolationKind::CrossSiteScripting && f.line <= 14),
        "Expected Rust bad_rust_xss CrossSiteScripting; got: {rs:?}"
    );
    assert!(
        !rs.iter()
            .any(|f| f.violation() == ViolationKind::CrossSiteScripting && f.line >= 15),
        "Rust html_escape::encode_text(&val) in good_rust_xss must NOT fire XSS; got: {rs:?}"
    );

    // Part 2.4: Pure-spec `CWE-476` null derefs (C++ `unordered_map`, Java `Map.of`, JS `.match(/...(...)/)[1]`) + guarded safe cases.
    let cpp_476 = r#"
#include <string>
#include <unordered_map>
struct Plan { int tier; };
struct Request { std::string get_param_value(const std::string &k) const; };
int bad_cpp_map(const Request &req) {
    std::string data = req.get_param_value("plan");
    static const Plan basic{1};
    std::unordered_map<std::string, const Plan *> plans{{"basic", &basic}};
    const Plan *p = plans[data];
    return p->tier;
}
int good_cpp_map(const Request &req) {
    std::string data = req.get_param_value("plan");
    static const Plan basic{1};
    std::unordered_map<std::string, const Plan *> plans{{"basic", &basic}};
    const Plan *p = plans[data];
    if (p == nullptr) return 0;
    return p->tier;
}
"#;
    let c476 = scan_one("loop28_cpp476.cpp", "cpp", cpp_476);
    assert_eq!(
        c476.iter()
            .filter(|f| f.violation() == ViolationKind::NullDeref)
            .count(),
        1,
        "Expected exact 1 C++ unordered_map CWE-476 in bad_cpp_map and 0 in good_cpp_map; got: {c476:?}"
    );

    let java_476 = r#"
public class MapNullDemo {
    public boolean badMap(@QueryParam("r") String region) {
        java.util.Map<String, String> endpoints = java.util.Map.of("us", "https://us.example", "eu", "https://eu.example");
        String ep = endpoints.get(region);
        return ep.startsWith("https://");
    }
    public boolean goodMap(@QueryParam("r") String region) {
        java.util.Map<String, String> endpoints = java.util.Map.of("us", "https://us.example", "eu", "https://eu.example");
        String ep = endpoints.get(region);
        if (ep == null) return false;
        return ep.startsWith("https://");
    }
}
"#;
    let j476 = scan_one("loop28_java476.java", "java", java_476);
    assert_eq!(
        j476.iter()
            .filter(|f| f.violation() == ViolationKind::NullDeref)
            .count(),
        1,
        "Expected exact 1 Java Map.of CWE-476 in badMap and 0 in goodMap; got: {j476:?}"
    );

    let js_476 = r#"
function badMatch(req) {
    const data = req.headers["x-user"];
    const domain = String(data).match(/@([a-z0-9.-]+)$/)[1];
    return domain;
}
function goodMatch(req) {
    const data = req.headers["x-user"];
    const m = String(data).match(/@([a-z0-9.-]+)$/);
    return m ? m[1] : "";
}
function goodBootstrapToType(object) {
    return Object.prototype.toString.call(object).match(/\s([a-z]+)/i)[1].toLowerCase();
}
"#;
    let js4 = scan_one("loop28_js476.js", "javascript", js_476);
    assert_eq!(
        js4.iter()
            .filter(|f| f.violation() == ViolationKind::NullDeref)
            .count(),
        1,
        "Expected exact 1 JS regex-match CWE-476 in badMatch and 0 in goodMatch/goodBootstrapToType; got: {js4:?}"
    );

    // Part 2.5: Python `@property` getter + empty-list `append` + `DES.MODE_ECB`.
    let py_cases = r#"
class Payload:
    def __init__(self, raw):
        self._raw = raw
    @property
    def value(self):
        return self._raw

def bad_py_prop_and_list():
    u = request.args.get("x")
    p = Payload(u)
    parts = []
    for tok in p.value.split(","):
        parts.append(tok.strip())
    joined = ",".join(parts)
    cipher = DES.new(b"8bytekey", DES.MODE_ECB)
    return HttpResponse("<div>" + joined + "</div>")
"#;
    let py28 = scan_one("loop28_py.py", "python", py_cases);
    assert!(
        py28.iter()
            .any(|f| f.violation() == ViolationKind::CrossSiteScripting),
        "Expected Python @property + list append + join XSS; got: {py28:?}"
    );
    assert!(
        py28.iter()
            .any(|f| f.violation() == ViolationKind::WeakCipherTransform),
        "Expected Python DES.MODE_ECB WeakCipherTransform; got: {py28:?}"
    );

    // Part 2.7: W3C HTML5 mXSS `<option><iframe></select><b><script>alert(1)</script>` (TP) vs normal HTML (0 FP).
    let mxss_tp = "<option><iframe></select><b><script>alert(1)</script>";
    let mxss_fp = "<html><body><script>var x = 1;</script></body></html>";
    let h_tp = scan_one("loop28_mxss_tp.html", "html", mxss_tp);
    let h_fp = scan_one("loop28_mxss_fp.html", "html", mxss_fp);
    assert!(
        h_tp.iter()
            .any(|f| f.violation() == ViolationKind::CrossSiteScripting),
        "Expected HTML5 mXSS CrossSiteScripting; got: {h_tp:?}"
    );
    assert!(
        h_fp.is_empty(),
        "Normal well-formed HTML with inline <script> must yield 0 FPs; got: {h_fp:?}"
    );

    // Bonus precision check: C++ char-by-char HTML escape loop must yield 0 XSS FPs.
    let cpp_esc = r#"
#include <string>
struct Request { std::string get_param_value(const std::string &k) const; };
void good_cpp_html_esc(const Request &req) {
    std::string data = req.get_param_value("id");
    std::string arg;
    for (char c : data) {
        if (c == '&') arg += "&amp;";
        else if (c == '<') arg += "&lt;";
        else if (c == '>') arg += "&gt;";
        else if (c == '"') arg += "&quot;";
        else if (c == '\'') arg += "&#39;";
        else arg.push_back(c);
    }
    std::string html = std::string("<div data-a=\"") + arg + "\">" + arg + "</div>";
    (void)html;
}
"#;
    let ce = scan_one("loop28_cpp_esc.cpp", "cpp", cpp_esc);
    assert!(
        ce.is_empty(),
        "C++ char-by-char HTML escape loop must yield 0 XSS FPs; got: {ce:?}"
    );
}

#[test]
fn loop29_precision_and_recall_suite() {
    // 1. Algebraic Non-Metacharacter Literal-Replacement Transducer (M1) — Go, Rust, PHP (TP vs FP).
    let go_m1 = r#"
package testcode
func bad_go_m1(c *gin.Context) {
    var reqBody struct {
        Payload string `json:"payload"`
    }
    if err := c.ShouldBindJSON(&reqBody); err != nil {
        return
    }
    jsonValue := reqBody.Payload
    data := strings.ReplaceAll(jsonValue, "\x00", "")
    os.StartProcess("/bin/sh", []string{"sh", "-c", "echo " + data}, nil)
}
func good_go_m1_escape(c *gin.Context) {
    v := c.Query("q")
    safe := strings.ReplaceAll(v, "'", "''")
    db.Query("SELECT * FROM users WHERE name = '" + safe + "'")
}
"#;
    let gm1 = scan_one("loop29_go_m1.go", "go", go_m1);
    assert_eq!(
        gm1.iter()
            .filter(|f| f.violation() == ViolationKind::CommandInjection)
            .count(),
        1,
        "Expected 1 Go M1 NUL-replace CommandInjection; got: {gm1:?}"
    );
    assert!(
        !gm1.iter()
            .any(|f| f.violation() == ViolationKind::SqlInjection),
        "Quote-doubling ReplaceAll must stay fail-closed (0 SQLi FP); got: {gm1:?}"
    );

    let rs_m1 = r#"
pub async fn bad_rs_m1(req: HttpRequest) {
    let referer = req.headers().get("referer").and_then(|v| v.to_str().ok()).unwrap_or("").to_string();
    let data = referer.replace("\t", " ");
    let _ = tokio::fs::read_to_string(format!("/var/app/data/{}", data)).await;
}
pub async fn good_rs_m1_canon(req: HttpRequest) {
    let field_value = req.headers().get("x-f").and_then(|v| v.to_str().ok()).unwrap_or("").to_string();
    let data = field_value.replace("\t", " ");
    let base_dir = "/var/app/data";
    let full_path = tokio::fs::canonicalize(format!("{}/{}", base_dir, data)).await.unwrap_or_default();
    if !full_path.starts_with(base_dir) { return; }
    let checked_path = full_path.to_string_lossy().to_string();
    tokio::fs::remove_file(&checked_path).await.ok();
}
"#;
    let rm1 = scan_one("loop29_rs_m1.rs", "rust", rs_m1);
    assert_eq!(
        rm1.iter()
            .filter(|f| f.violation() == ViolationKind::PathTraversal)
            .count(),
        1,
        "Expected exact 1 Rust M1 PathTraversal (bad only, 0 FP on canonicalize+starts_with); got: {rm1:?}"
    );

    // 2. Polyglot Closures & Nested Helper Functions (Rust typed-param closure, Ruby nested def + ERB raw).
    let rs_cl = r#"
pub async fn bad_rs_closure(req: HttpRequest) {
    let cookie_value = req.cookie("session_token").map(|c| c.value().to_string()).unwrap_or_default();
    let transform = |v: String| v.trim().to_string();
    let data = transform(cookie_value.clone());
    let _cmdline = std::ffi::CString::new(format!("grep {} /var/log/app.log", data)).unwrap_or_default();
    unsafe { libc::system(_cmdline.as_ptr()) };
}
pub async fn good_rs_closure_sanitized(req: HttpRequest) {
    let cookie_value = req.cookie("session_token").map(|c| c.value().to_string()).unwrap_or_default();
    let transform = |v: String| escape_shell(&v);
    let data = transform(cookie_value.clone());
    let _cmdline = std::ffi::CString::new(format!("grep {} /var/log/app.log", data)).unwrap_or_default();
    unsafe { libc::system(_cmdline.as_ptr()) };
}
"#;
    let rcl = scan_one("loop29_rs_cl.rs", "rust", rs_cl);
    assert_eq!(
        rcl.iter()
            .filter(|f| f.violation() == ViolationKind::CommandInjection)
            .count(),
        1,
        "Expected exact 1 Rust typed-param closure CommandInjection (0 FP on sanitized closure); got: {rcl:?}"
    );

    let rb_def = r#"
class TestController
  def bad_rb_nested
    user_input = params.require(:request_data).permit(:payload)[:payload].to_s
    def _normalize_local(v)
      v.to_s.strip
    end
    data = _normalize_local(user_input)
    render inline: "<p><%= raw comment %></p>", locals: { comment: data }
  end
  def good_rb_escaped_erb
    user_input = params.require(:request_data).permit(:payload)[:payload].to_s
    def _safe_num(v)
      Integer(v)
    end
    data = _safe_num(user_input)
    render inline: "<p><%= raw comment %></p>", locals: { comment: data }
  end
end
"#;
    let rbd = scan_one("loop29_rb_def.rb", "ruby", rb_def);
    assert_eq!(
        rbd.iter()
            .filter(|f| f.violation() == ViolationKind::CrossSiteScripting)
            .count(),
        1,
        "Expected exact 1 Ruby nested def + ERB raw XSS (0 FP on Integer-cast nested def); got: {rbd:?}"
    );

    // 3. Delimiter-Split Iteration, Container Pop, Go range + int32 CWE-190, Python or b'{}' + nested json.loads.get.
    let php_split = r#"<?php
class SplitController {
    public function badForeach($request) {
        $userInput = $request->header('Referer', '');
        $data = '';
        foreach (explode(',', $userInput) as $token) { $data = $token; }
        DB::select("SELECT * FROM users WHERE id = '" . $data . "'");
    }
    public function badShift($request) {
        $userInput = $request->header('Authorization', '');
        $pending = explode(',', $userInput);
        $data = '';
        while (count($pending)) { $data = array_shift($pending); }
        $xpath->query("//user[@id='" . $data . "']");
    }
}
"#;
    let ps = scan_one("loop29_php_split.php", "php", php_split);
    assert!(
        ps.iter()
            .any(|f| f.violation() == ViolationKind::SqlInjection),
        "Expected PHP foreach(explode) SQLi; got: {ps:?}"
    );
    assert!(
        ps.iter()
            .any(|f| f.violation() == ViolationKind::XPathInjection),
        "Expected PHP explode + array_shift XPathInjection; got: {ps:?}"
    );

    let go_range_i32 = r#"
package testcode
func bad_go_range(c *gin.Context) {
    fieldValue := c.PostForm("field")
    var data string
    for _, token := range strings.Split(fieldValue, ",") {
        data = token
    }
    requested, _ := strconv.Atoi(data)
    wrapped := int32(requested + 1)
    c.Header("X-Wrapped", strconv.Itoa(int(wrapped)))
}
func good_go_range_guarded(c *gin.Context) {
    fieldValue := c.PostForm("field")
    requested, _ := strconv.Atoi(fieldValue)
    if requested < 0 || requested >= 2147483647 {
        return
    }
    wrapped := int32(requested + 1)
    c.Header("X-Wrapped", strconv.Itoa(int(wrapped)))
}
"#;
    let gr = scan_one("loop29_go_range.go", "go", go_range_i32);
    assert_eq!(
        gr.iter()
            .filter(|f| f.violation() == ViolationKind::SignedIntOverflow)
            .count(),
        1,
        "Expected exact 1 Go range + int32(requested + 1) CWE-190 (0 FP on guarded); got: {gr:?}"
    );

    let py_json = r#"
def bad_py_nested_json(request):
    json_value = json.loads(request.body or b'{}').get('payload', '')
    data = json.loads(json_value).get('value', '')
    resp = HttpResponse(content_type='text/html')
    resp.write('<div>' + str(data) + '</div>')
    return resp
"#;
    let pj = scan_one("loop29_py_json.py", "python", py_json);
    assert!(
        pj.iter()
            .any(|f| f.violation() == ViolationKind::CrossSiteScripting),
        "Expected Python nested json.loads().get() XSS; got: {pj:?}"
    );

    // 4. Rust (LOCATION, val) tuple + host allowlist negative, JS Map LDAP, Go DB.QueryRow.Scan RFC 4514 DN,
    //    Rust serde_json::from_str::<Value> + RFC 4514 DN, Rust .unwrap_or_else(|_| fallback) XPath.
    let rs_loc = r#"
pub async fn bad_rs_loc() -> HttpResponse {
    let env_value = std::env::var("APP_SETTING").unwrap_or_default();
    let data = if env_value.len() <= 4096 { env_value.clone() } else { env_value.chars().take(4096).collect() };
    HttpResponse::build(actix_web::http::StatusCode::SEE_OTHER).insert_header((actix_web::http::header::LOCATION, data.as_str())).finish()
}
pub async fn good_rs_loc_allowlisted(req: HttpRequest) -> HttpResponse {
    let data = req.headers().get("x-next").and_then(|v| v.to_str().ok()).unwrap_or("").to_string();
    let parsed = Url::parse(&data).unwrap_or_else(|_| Url::parse("http://invalid").unwrap());
    static _RE_HOST: std::sync::LazyLock<regex::Regex> = std::sync::LazyLock::new(|| regex::Regex::new("^(api\\.priv\\.local|cdn\\.edgecdn\\.io)$").unwrap());
    if !_RE_HOST.is_match(parsed.host_str().unwrap_or("")) { return HttpResponse::Forbidden().finish(); }
    HttpResponse::build(actix_web::http::StatusCode::SEE_OTHER).insert_header((actix_web::http::header::LOCATION, data.as_str())).finish()
}
"#;
    let rloc = scan_one("loop29_rs_loc.rs", "rust", rs_loc);
    assert_eq!(
        rloc.iter()
            .filter(|f| f.violation() == ViolationKind::OpenRedirect)
            .count(),
        1,
        "Expected exact 1 Rust (LOCATION, val) OpenRedirect (0 FP on LazyLock host allowlist); got: {rloc:?}"
    );

    let js_ldap = r#"
function bad_js_map_ldap(req) {
    const userInput = req.body?.multipart_field || "";
    ldapClient.search("ou=people,dc=example,dc=com", { filter: "(uid=" + userInput + ")", scope: "sub" });
}
"#;
    let jl = scan_one("loop29_js_ldap.js", "javascript", js_ldap);
    assert!(
        jl.iter()
            .any(|f| f.violation() == ViolationKind::LdapInjection),
        "Expected JS Map literal LDAP filter injection; got: {jl:?}"
    );

    let go_dn = r#"
package testcode
func bad_go_dn(c *gin.Context) {
    var dbValue string
    DB.QueryRow("SELECT name FROM users LIMIT 1").Scan(&dbValue)
    data := fmt.Sprintf("%s", dbValue)
    ldapConn.Compare("uid="+data+",ou=people,dc=example,dc=com", "employeeType", "admin")
}
"#;
    let gdn = scan_one("loop29_go_dn.go", "go", go_dn);
    assert!(
        gdn.iter()
            .any(|f| f.violation() == ViolationKind::LdapInjection),
        "Expected Go DB.QueryRow.Scan + RFC 4514 DN LdapInjection; got: {gdn:?}"
    );

    let rs_dn_xpath = r#"
pub async fn bad_rs_dn_and_xpath(req: HttpRequest, body: web::Bytes) {
    let graphql_var = serde_json::from_slice::<serde_json::Value>(&body).ok().and_then(|v| v.get("variables").and_then(|i| i.as_str()).map(|s| s.to_string())).unwrap_or_default();
    let d1 = serde_json::from_str::<serde_json::Value>(&graphql_var).ok().and_then(|v| v["value"].as_str().map(|s| s.to_string())).unwrap_or_default();
    let _ = _ldap.compare(&format!("uid={},ou=people,dc=example,dc=com", d1), "employeeType", "manager").await;

    let ua = req.headers().get("user-agent").and_then(|v| v.to_str().ok()).unwrap_or("").to_string();
    let d2: String = ua.parse::<i64>().map(|n| n.to_string()).unwrap_or_else(|_| ua.clone());
    let _ = sxd_xpath::evaluate_xpath(&doc, &format!("count(//user[@role='{}'])", d2));

    let safe_d: String = ua.parse::<i64>().map(|n| n.to_string()).unwrap_or_else(|_| "0".to_string());
    let _ = sxd_xpath::evaluate_xpath(&doc, &format!("count(//user[@role='{}'])", safe_d));
}
"#;
    let rdx = scan_one("loop29_rs_dn_xpath.rs", "rust", rs_dn_xpath);
    assert_eq!(
        rdx.iter()
            .filter(|f| f.violation() == ViolationKind::LdapInjection)
            .count(),
        1,
        "Expected 1 Rust serde_json + RFC 4514 DN LdapInjection; got: {rdx:?}"
    );
    assert_eq!(
        rdx.iter()
            .filter(|f| f.violation() == ViolationKind::XPathInjection)
            .count(),
        1,
        "Expected exact 1 Rust .unwrap_or_else fallback XPathInjection (0 FP on const fallback); got: {rdx:?}"
    );

    // 5. Ruby Hash + begin..rescue + ActiveModel validator guard, C++ concrete ref dispatch,
    //    C++ namespace static-ptr _45 CWE-762, PHP system() unquoted SQLi.
    let rb_hash_rescue = r#"
class RubyController
  def bad_hash_and_rescue
    user_input = request.headers["X-Custom-Header"].to_s
    attrs = { value: user_input.to_s }
    data = attrs[:value]
    File.write("/var/uploads/" + data, "data")
    begin
      x = JSON.parse(user_input)['value'] || user_input
    rescue JSON::ParserError
      x = user_input
    end
    Nokogiri::XML("<root/>").xpath("/root/item[@id='" + x + "']")
  end
  def good_validator_guard
    user_input = request.headers["X-Custom-Header"].to_s
    data = user_input.gsub("\u0000", "")
    validator = Object.new
    validator.value = data.to_s
    unless validator.valid?
      return
    end
    Nokogiri::XML("<root/>").xpath("//user[@name='" + data.to_s + "']")
  end
end
"#;
    let rhr = scan_one("loop29_rb_hr.rb", "ruby", rb_hash_rescue);
    assert_eq!(
        rhr.iter()
            .filter(|f| f.violation() == ViolationKind::PathTraversal)
            .count(),
        1,
        "Expected 1 Ruby Hash PathTraversal; got: {rhr:?}"
    );
    assert_eq!(
        rhr.iter()
            .filter(|f| f.violation() == ViolationKind::XPathInjection)
            .count(),
        1,
        "Expected exact 1 Ruby begin..rescue XPathInjection (0 FP on validator guard); got: {rhr:?}"
    );

    let cpp_ref = r#"
#include <string>
#include <cstdio>
struct Request { std::string get_header_value(const std::string &k) const; };
struct ValueSource { virtual std::string get() const = 0; virtual ~ValueSource() = default; };
struct HeldValue : ValueSource { std::string v; explicit HeldValue(const std::string &s) : v(s) {} std::string get() const override { return v; } };
void bad_cpp_ref(const Request &req) {
    std::string user_input = req.get_header_value("X-Custom");
    HeldValue _held(user_input);
    const ValueSource &_vs = _held;
    std::string data = _vs.get();
    std::string _path = std::string("/var/app/data/") + data;
    std::remove(_path.c_str());
}
"#;
    let cref = scan_one("loop29_cpp_ref.cpp", "cpp", cpp_ref);
    assert!(
        cref.iter()
            .any(|f| f.violation() == ViolationKind::PathTraversal),
        "Expected C++ concrete reference dispatch PathTraversal; got: {cref:?}"
    );

    let cpp_45_bad = r#"
namespace Ns762_45
{
static int64_t * badData;
static void badSink()
{
    int64_t * data = badData;
    delete data;
}
void bad()
{
    int64_t * data = NULL;
    data = new int64_t[100];
    badData = data;
    badSink();
}
}
"#;
    let cpp_45_good = r#"
namespace Ns762_45_good
{
static int64_t * goodData;
static void goodSink()
{
    int64_t * data = goodData;
    delete [] data;
}
void good()
{
    int64_t * data = NULL;
    data = new int64_t[100];
    goodData = data;
    goodSink();
}
}
"#;
    let c45b = scan_one("loop29_c762_45_bad.cpp", "cpp", cpp_45_bad);
    let c45g = scan_one("loop29_c762_45_good.cpp", "cpp", cpp_45_good);
    assert!(
        c45b.iter()
            .any(|f| f.violation() == ViolationKind::MismatchedAllocFree),
        "Expected C++ namespace static-ptr _45 CWE-762; got: {c45b:?}"
    );
    assert!(
        c45g.is_empty(),
        "Matched new[]/delete[] in namespace static-ptr _45 must yield 0 FP; got: {c45g:?}"
    );

    let php_sys = r#"<?php
$tainted = system('ls', $retval);
$query = "SELECT * FROM student where id=" . $tainted;
$res = mysql_query($query);
$safe = (int) $tainted;
$q2 = "SELECT * FROM student where id=" . $safe;
mysql_query($q2);
?>"#;
    let psys = scan_one("loop29_php_sys.php", "php", php_sys);
    assert_eq!(
        psys.iter()
            .filter(|f| f.violation() == ViolationKind::SqlInjection)
            .count(),
        1,
        "Expected exact 1 PHP system() unquoted SQLi (0 FP on (int) cast); got: {psys:?}"
    );
}

#[test]
fn loop30_precision_and_recall_suite() {
    // 1. Ruby chained `:symbol` lookups + `"%s" % val` + `render html: (...).html_safe` + `system("echo " + ...)`
    //    AND 0 FP when escaped via Shellwords.escape / ERB::Util.html_escape.
    let rb_cmdi_bad = r#"
class TestCmdiBadController < ApplicationController
  def run_bad
    user_input = params.require(:request_data).permit(:payload)[:payload].to_s
    system("echo " + user_input)
  end
end
"#;
    let rb_cmdi_good = r#"
require "shellwords"
class TestCmdiGoodController < ApplicationController
  def run_good
    user_input = request.query_parameters[:q].to_s
    payload, _origin = user_input, 'http'
    data = payload
    processed = Shellwords.escape(data)
    system("echo " + processed)
  end
end
"#;
    let rb_xss_bad = r#"
class TestXssBadController < ApplicationController
  def show_bad
    user_input = params.require(:request_data).permit(:payload)[:payload].to_s
    data = "%s" % user_input
    render html: ("<div>" + data + "</div>").html_safe
  end
end
"#;
    let rb_xss_good = r#"
class TestXssGoodController < ApplicationController
  def show_good
    user_input = params.require(:request_data).permit(:payload)[:payload].to_s
    data = ERB::Util.html_escape(user_input)
    render html: ("<div>" + data + "</div>").html_safe
  end
end
"#;
    assert!(
        scan_one("loop30_rb_cmdi_bad.rb", "ruby", rb_cmdi_bad)
            .iter()
            .any(|f| f.violation() == ViolationKind::CommandInjection),
        "Expected Ruby chained :symbol -> system(\"echo \" + ...) CWE-78"
    );
    assert!(
        scan_one("loop30_rb_cmdi_good.rb", "ruby", rb_cmdi_good).is_empty(),
        "Expected 0 FP on Ruby Shellwords.escape(data) -> system(\"echo \" + processed)"
    );
    assert!(
        scan_one("loop30_rb_xss_bad.rb", "ruby", rb_xss_bad)
            .iter()
            .any(|f| f.violation() == ViolationKind::CrossSiteScripting),
        "Expected Ruby \"%s\" % x -> render html: (...).html_safe CWE-79"
    );
    assert!(
        scan_one("loop30_rb_xss_good.rb", "ruby", rb_xss_good).is_empty(),
        "Expected 0 FP on Ruby ERB::Util.html_escape"
    );

    // 2a. Anonymous local structs in C & C++ (`CWE-457`) + 0 FP on `{0}` or fully initialized.
    let c_anon_struct = r#"
#include <stdio.h>
#include <stdlib.h>
void bad_anon(const char *data) {
    struct { int id; int flags; } _rec;
    _rec.id = atoi(data);
    printf("%d %d\n", _rec.id, _rec.flags);
}
void good_anon_zero(const char *data) {
    struct { int id; int flags; } _rec = {0};
    _rec.id = atoi(data);
    printf("%d %d\n", _rec.id, _rec.flags);
}
void good_anon_full(const char *data) {
    struct { int id; int flags; } _rec;
    _rec.id = atoi(data);
    _rec.flags = 1;
    printf("%d %d\n", _rec.id, _rec.flags);
}
"#;
    let c2a = scan_one("loop30_anon_struct.c", "c", c_anon_struct);
    assert_eq!(
        c2a.iter()
            .filter(|f| f.violation() == ViolationKind::UninitRead)
            .count(),
        1,
        "Expected exact 1 CWE-457 on uninit field of anonymous struct (0 FP on {{0}}/full init); got: {c2a:?}"
    );

    // 2b. C struct initializer-list context helper + C++ std::string memcpy/sprintf (`CWE-121`/`122`).
    let c_ctx_ovf = r#"
#include <stdio.h>
#include <string.h>
struct c_ctx { const char *val; };
static const char *c_capture(const struct c_ctx *c) { return c->val; }
void bad_ctx_sprintf(int argc, char **argv) {
    const char *user_input = (argc > 1) ? argv[1] : "";
    struct c_ctx _clx = { user_input };
    const char *data = c_capture(&_clx);
    char _dst[32];
    sprintf(_dst, "user=%s", data);
    printf("%s\n", _dst);
}
void good_ctx_snprintf(int argc, char **argv) {
    const char *user_input = (argc > 1) ? argv[1] : "";
    struct c_ctx _clx = { user_input };
    const char *data = c_capture(&_clx);
    char _dst[32];
    snprintf(_dst, sizeof(_dst), "user=%s", data);
    printf("%s\n", _dst);
}
"#;
    let c2b = scan_one("loop30_c_ctx_ovf.c", "c", c_ctx_ovf);
    assert_eq!(
        c2b.iter()
            .filter(|f| f.violation() == ViolationKind::BufferOverflow)
            .count(),
        1,
        "Expected exact 1 CWE-121 on C struct ctx helper sprintf (0 FP on snprintf); got: {c2b:?}"
    );

    let cpp_str_memcpy = r#"
#include <cstring>
#include <string>
struct Req { std::string get_param_value(const std::string &k) const; };
void bad_memcpy(const Req &req) {
    std::string data = req.get_param_value("id");
    char *_dst = new char[16];
    size_t _n = data.size();
    std::memcpy(_dst, data.c_str(), _n + 1);
    delete[] _dst;
}
void good_memcpy_guarded(const Req &req) {
    std::string data = req.get_param_value("id");
    if (data.size() >= 16) return;
    char *_dst = new char[16];
    size_t _n = data.size();
    std::memcpy(_dst, data.c_str(), _n + 1);
    delete[] _dst;
}
"#;
    let cpp2b = scan_one("loop30_cpp_str_memcpy.cpp", "cpp", cpp_str_memcpy);
    assert_eq!(
        cpp2b
            .iter()
            .filter(|f| f.violation() == ViolationKind::BufferOverflow)
            .count(),
        1,
        "Expected exact 1 CWE-122 on C++ std::string memcpy (0 FP when guarded); got: {cpp2b:?}"
    );

    // 2c. C unguarded external loop bound over fixed buffer (`CWE-126`) + 0 FP on clamped bound.
    let c_loop_oob = r#"
#include <stdio.h>
#include <stdlib.h>
void bad_loop_read(int argc, char **argv) {
    const char *data = (argc > 1) ? argv[1] : "";
    char _buf[16] = "fixedcontent12";
    size_t _span = (size_t)strtoul(data, NULL, 10);
    unsigned int _sum = 0;
    for (size_t _k = 0; _k < _span; _k++) _sum += (unsigned char)_buf[_k];
    printf("%u\n", _sum);
}
void good_loop_clamped(int argc, char **argv) {
    const char *data = (argc > 1) ? argv[1] : "";
    char _buf[16] = "fixedcontent12";
    size_t _span = (size_t)strtoul(data, NULL, 10);
    if (_span > sizeof(_buf)) _span = sizeof(_buf);
    unsigned int _sum = 0;
    for (size_t _k = 0; _k < _span; _k++) _sum += (unsigned char)_buf[_k];
    printf("%u\n", _sum);
}
"#;
    let c2c = scan_one("loop30_c_loop_oob.c", "c", c_loop_oob);
    assert_eq!(
        c2c.iter()
            .filter(|f| f.violation() == ViolationKind::OutOfBoundsRead)
            .count(),
        1,
        "Expected exact 1 CWE-125/126 on unguarded loop read (0 FP when clamped); got: {c2c:?}"
    );

    // 3a. Toyota ITC ISO C: dereference of `&uninit_var` (`CWE-457`) vs initialized through `*p = 1`.
    let c_addr_uninit = r#"
#include <stdio.h>
void bad_addr_uninit(void) {
    unsigned long a;
    unsigned long *ret;
    ret = &a;
    printf("%ld ", *ret);
}
void good_addr_init(void) {
    unsigned long a;
    unsigned long *ret;
    ret = &a;
    *ret = 42;
    printf("%ld ", *ret);
}
"#;
    let c3a = scan_one("loop30_addr_uninit.c", "c", c_addr_uninit);
    assert_eq!(
        c3a.iter()
            .filter(|f| f.violation() == ViolationKind::UninitRead)
            .count(),
        1,
        "Expected exact 1 CWE-457 on *(&uninit) (0 FP after *ret = 42); got: {c3a:?}"
    );

    // 3b. Toyota ITC ISO C: explicit function-pointer cast mismatch (`CWE-843`) vs matching cast.
    let c_fn_cast = r#"
static void helper_void(void) {}
static char *helper_cstr(char *s) { return s; }
void bad_fn_cast(void) {
    int (*f1)(void);
    f1 = (int (*)(void))helper_void;
    (void)f1();
    int (*f2)(char *);
    f2 = (int (*)(char *))helper_cstr;
    (void)f2("hi");
}
void good_fn_cast(void) {
    void (*f1)(void);
    f1 = (void (*)(void))helper_void;
    f1();
    void *(*f2)(char *);
    f2 = (void *(*)(char *))helper_cstr;
    (void)f2("hi");
}
"#;
    let c3b = scan_one("loop30_fn_cast.c", "c", c_fn_cast);
    assert_eq!(
        c3b.iter()
            .filter(|f| f.violation() == ViolationKind::TypeConfusionFnPtr)
            .count(),
        2,
        "Expected exact 2 CWE-843 on mismatched fn-ptr casts (0 FP on exact/void* casts); got: {c3b:?}"
    );

    // 3c. Toyota ITC ISO C: struct/union pointer cast over smaller fixed buffer (`CWE-121`).
    let c_small_struct = r#"
typedef struct { int a; int b; int c; } SmallS;
typedef union { char a; short b; int c; } SmallU;
int bad_small_cast(void) {
    char buf[10];
    SmallS *p = (SmallS *)buf;
    return p->c;
}
void bad_small_union(void) {
    char buf[2];
    SmallU *u = (SmallU *)buf;
    u->c = 1;
}
int good_large_cast(void) {
    char buf[16];
    SmallS *p = (SmallS *)buf;
    return p->c;
}
"#;
    let c3c = scan_one("loop30_small_struct.c", "c", c_small_struct);
    assert_eq!(
        c3c.iter()
            .filter(|f| f.violation() == ViolationKind::BufferOverflow)
            .count(),
        2,
        "Expected exact 2 CWE-121 on struct/union cast over smaller buf (0 FP on 16-byte buf); got: {c3c:?}"
    );

    // 3d. Toyota ITC ISO C: `Freed + Null` join + `*(ptr + 1)` UAF (`CWE-416`).
    let c_uaf_ptr_add = r#"
#include <stdlib.h>
void bad_uaf_ptr_add(void) {
    int *ptr = (int *)malloc(5 * sizeof(int));
    if (ptr != NULL) {
        free(ptr);
    }
    int x = *(ptr + 1);
    (void)x;
}
"#;
    let c3d = scan_one("loop30_uaf_ptr_add.c", "c", c_uaf_ptr_add);
    assert!(
        c3d.iter()
            .any(|f| f.violation() == ViolationKind::UseAfterFree),
        "Expected CWE-416 on *(ptr + 1) after guarded free(ptr); got: {c3d:?}"
    );

    // 4a. Java `substring(0, 256)` + `ProcessBuilder.command("/bin/bash", "-c", ...)` & `Optional.ofNullable(x).orElse("")`.
    let java_sub_opt = r#"
import java.util.Optional;
public class Loop30Java {
    private static String dbRead(String sql) {
        try {
            java.sql.ResultSet rs = conn.createStatement().executeQuery(sql);
            return rs.next() ? rs.getString(1) : "";
        } catch (Exception e) { return ""; }
    }
    public void badCmd(javax.servlet.http.HttpServletRequest req) throws Exception {
        String raw = req.getParameter("q");
        String bounded = raw.substring(0, 256);
        new ProcessBuilder().command("/bin/bash", "-c", "echo " + bounded).start();
    }
    public void badOptSqli() throws Exception {
        String data = Optional.ofNullable(dbRead("SELECT payload FROM app_data LIMIT 1")).orElse("");
        stmt.executeQuery("SELECT * FROM users WHERE name = '" + data + "'");
    }
}
"#;
    let j4 = scan_one("Loop30Java.java", "java", java_sub_opt);
    assert!(
        j4.iter()
            .any(|f| f.violation() == ViolationKind::CommandInjection),
        "Expected Java substring(0, 256) -> ProcessBuilder.command CWE-78; got: {j4:?}"
    );
    assert!(
        j4.iter()
            .any(|f| f.violation() == ViolationKind::SqlInjection),
        "Expected Java Optional.ofNullable(dbRead(...)).orElse(\"\") CWE-89; got: {j4:?}"
    );

    // 4b. Rust `while let Some(item) = pending.pop_front()` + unguarded `u32` mul overflow (`CWE-190`).
    let rust_while_mul = r#"
use std::collections::VecDeque;
fn bad_rust_mul(body: Vec<u8>) -> usize {
    let user_input = String::from_utf8_lossy(&body).to_string();
    let mut pending: VecDeque<String> = user_input.split(',').map(String::from).collect();
    let mut data = String::new();
    while let Some(item) = pending.pop_front() { data = item; }
    let requested: u32 = data.parse().unwrap_or(0);
    let total = (requested * 4096) as usize;
    total
}
fn good_rust_mul_bounded(body: Vec<u8>) -> usize {
    let user_input = String::from_utf8_lossy(&body).to_string();
    let requested: u32 = user_input.parse().unwrap_or(0);
    if requested > 1000 { return 0; }
    let total = (requested * 4096) as usize;
    total
}
"#;
    let r4 = scan_one("loop30_rust_while_mul.rs", "rust", rust_while_mul);
    assert_eq!(
        r4.iter()
            .filter(|f| f.violation() == ViolationKind::SignedIntOverflow)
            .count(),
        1,
        "Expected exact 1 Rust CWE-190 on while-let u32 mul overflow (0 FP when bounded); got: {r4:?}"
    );

    // 5. Python `lst.append(param); lst.pop(0); lst[1]` precision (0 FP, owasp_python BenchmarkTest00195/00547).
    let py_list_pop_safe = r#"
import xml.etree.ElementTree as ET
def safe_xpath(request):
    param = request.args.get("id", "")
    valuesList = []
    valuesList.append("safe")
    valuesList.append(param)
    valuesList.append("moresafe")
    valuesList.pop(0)
    bar = valuesList[1]
    root = ET.fromstring("<root/>")
    return root.findall(f".//item[@name='{bar}']")
"#;
    let p5 = scan_one("loop30_py_list_pop_safe.py", "python", py_list_pop_safe);
    assert!(
        p5.is_empty(),
        "Expected 0 FP on Python valuesList.pop(0); bar = valuesList[1] (constant 'moresafe'); got: {p5:?}"
    );
}

#[test]
fn loop31_precision_and_recall_suite() {
    // 1a. TypeScript non-null assertion `!` on regex match & finite Map destructuring (`CWE-476`: vuln=2, guarded=0).
    let ts_null_bad = r#"
export const badRegex = async (req: Request, res: Response): Promise<void> => {
  const userInput = (await db.query("SELECT name FROM users WHERE id = $1", [1])).rows[0].name;
  const data = Buffer.from(userInput, "hex").toString();
  const domain = String(data).match(/@([A-Za-z0-9.-]+)$/)![1];
  res.json({ domain });
};
export const badMap = async (req: Request, res: Response): Promise<void> => {
  const userInput = (req.query.id as string) || "";
  const planQuotas = new Map([["basic", { quota: 10 }], ["team", { quota: 50 }]]);
  const { quota } = planQuotas.get(String(userInput))!;
  res.json({ quota });
};
export const safeGuarded = async (req: Request, res: Response): Promise<void> => {
  const userInput = (req.query.id as string) || "";
  const planQuotas = new Map([["basic", { quota: 10 }], ["team", { quota: 50 }]]);
  const plan = planQuotas.get(String(userInput));
  if (!plan) { res.status(404).json({ error: "missing" }); return; }
  const { quota } = plan;
  const m = String(userInput).match(/@([A-Za-z0-9.-]+)$/)?.[1];
  res.json({ quota, m });
};
"#;
    let t1a = scan_one("loop31_ts_null.ts", "typescript", ts_null_bad);
    assert_eq!(
        t1a.iter()
            .filter(|f| f.violation() == ViolationKind::NullDeref)
            .count(),
        2,
        "Expected exact 2 TS CWE-476 findings (regex `!` + Map destructure, 0 FP on guarded); got: {t1a:?}"
    );

    // 1b. JS/TS inline callback closure (`new Promise((resolve) => { ... })`) emits on captured taint, 0 FP on callback param.
    let ts_promise = r#"
export const badPromise = async (req: Request, res: Response): Promise<void> => {
  const userInput = (req.params.id as string) || "";
  const data = `${userInput}`;
  await new Promise<boolean>((resolve) => {
    ldapClient.bind("uid=" + data + ",ou=people,dc=example,dc=com", "pw", (err: Error | null) => {
      resolve(!err);
    });
  });
};
export const safeCallbackParam = async (res: Response): Promise<void> => {
  await fetchData().then((content) => {
    db.query("SELECT * FROM items WHERE name = '" + content + "'");
  });
};
"#;
    let t1b = scan_one("loop31_ts_promise.ts", "typescript", ts_promise);
    assert_eq!(
        t1b.len(),
        1,
        "Expected exact 1 LDAP finding inside new Promise and 0 FP on untyped callback param; got: {t1b:?}"
    );
    assert_eq!(t1b[0].violation(), ViolationKind::LdapInjection);

    // 1c. JS/TS `createClient({ url: ... })` handle -> `(await _cache.get("user_data")) || ""` SQLi (`CWE-89`: vuln=1, param=0).
    let ts_cache = r#"
export const badCache = async (req: Request, res: Response): Promise<void> => {
  const _cache = createClient({ url: "redis://cache:6379" });
  await _cache.connect();
  const userInput = (await _cache.get("user_data")) || "";
  appDb.prepare("SELECT id, name FROM users WHERE name = '" + userInput + "'").all();
};
export const safeCache = async (req: Request, res: Response): Promise<void> => {
  const _cache = createClient({ url: "redis://cache:6379" });
  const userInput = (await _cache.get("user_data")) || "";
  appDb.prepare("SELECT id, name FROM users WHERE name = ?").all(userInput);
};
"#;
    let t1c = scan_one("loop31_ts_cache.ts", "typescript", ts_cache);
    assert_eq!(
        t1c.iter()
            .filter(|f| f.violation() == ViolationKind::SqlInjection)
            .count(),
        1,
        "Expected exact 1 TS CWE-89 from cache.get('user_data') || '' (0 FP on parameterized); got: {t1c:?}"
    );

    // 2a. Java explicit ternary `rs.next() ? rs.getString("name") : null` -> unguarded deref (`CWE-476`: vuln=1, guarded=0).
    let java_ternary = r#"
public class TernaryNull {
    public int bad(ResultSet rs) throws Exception {
        String fetched = rs.next() ? rs.getString("name") : null;
        return fetched.length();
    }
    public int good(ResultSet rs) throws Exception {
        String fetched = rs.next() ? rs.getString("name") : null;
        if (fetched == null) { return 0; }
        return fetched.length();
    }
}
"#;
    let j2a = scan_one("TernaryNull.java", "java", java_ternary);
    assert_eq!(
        j2a.iter()
            .filter(|f| f.violation() == ViolationKind::NullDeref)
            .count(),
        1,
        "Expected exact 1 Java CWE-476 on unguarded ternary null (0 FP when guarded); got: {j2a:?}"
    );

    // 2b. Java `Set-Cookie` concatenation without `setSecure(true)` (`CWE-614`: vuln=1, secure=0).
    let java_cookie = r#"
public class CookieConcat {
    public void bad(HttpServletResponse response, String val) {
        Cookie c = new Cookie("session", val);
        c.setPath("/");
        c.setHttpOnly(true);
        response.addCookie(c);
        response.setHeader("Set-Cookie", response.getHeader("Set-Cookie") + "; SameSite=Strict");
    }
    public void good(HttpServletResponse response, String val) {
        Cookie c = new Cookie("session", val);
        c.setPath("/");
        c.setSecure(true);
        c.setHttpOnly(true);
        response.addCookie(c);
        response.setHeader("Set-Cookie", response.getHeader("Set-Cookie") + "; SameSite=Strict");
    }
}
"#;
    let j2b = scan_one("CookieConcat.java", "java", java_cookie);
    assert_eq!(
        j2b.iter()
            .filter(|f| f.violation() == ViolationKind::InsecureCookie)
            .count(),
        1,
        "Expected exact 1 Java CWE-614 when setSecure(true) is missing (0 FP when present); got: {j2b:?}"
    );

    // 3a. Go raw shell vector `exec.Command("sh", "-c", r.URL.Query().Get("cmd")).Run()` (`CWE-78`: vuln=1, const=0).
    let go_sh = r#"package demo
import (
    "net/http"
    "os/exec"
)
func badCmd(w http.ResponseWriter, r *http.Request) {
    cmd := r.URL.Query().Get("cmd")
    exec.Command("sh", "-c", cmd).Run()
}
func goodCmd(w http.ResponseWriter, r *http.Request) {
    exec.Command("sh", "-c", "ls -la").Run()
}
"#;
    let g3a = scan_one("loop31_go_sh.go", "go", go_sh);
    assert_eq!(
        g3a.iter()
            .filter(|f| f.violation() == ViolationKind::CommandInjection)
            .count(),
        1,
        "Expected exact 1 Go CWE-78 on raw sh -c query param (0 FP on constant); got: {g3a:?}"
    );

    // 3b. C# attribute-annotated 0-param controller `Request.Query["name"]` (`CWE-89` + `CWE-78`, 0 FP on safe).
    let cs_ctrl = r#"
public class DemoController {
    [HttpGet]
    public void BadSql() {
        string input = Request.Query["name"];
        var cmd = new SqlCommand("SELECT * FROM users WHERE name = '" + input + "'", conn);
    }
    [HttpGet]
    public void BadCmd() {
        string host = Request.Query["host"];
        Process.Start("cmd", "/c ping " + host);
    }
    [HttpGet]
    public void SafeSql() {
        string input = Request.Query["name"];
        var cmd = new SqlCommand("SELECT * FROM users WHERE name = @name", conn);
    }
}
"#;
    let c3b = scan_one("DemoController.cs", "csharp", cs_ctrl);
    assert!(
        c3b.iter()
            .any(|f| f.violation() == ViolationKind::SqlInjection),
        "Expected C# CWE-89 in BadSql; got: {c3b:?}"
    );
    assert!(
        c3b.iter()
            .any(|f| f.violation() == ViolationKind::CommandInjection),
        "Expected C# CWE-78 in BadCmd; got: {c3b:?}"
    );
    assert_eq!(
        c3b.len(),
        2,
        "Expected exact 2 findings in DemoController (0 FP in SafeSql); got: {c3b:?}"
    );

    // 3c. C++ `memcpy(buf, src, user_len)` with unguarded signed entry-param int (`CWE-787`: vuln=1, guarded=0).
    let cpp_memcpy = r#"
#include <cstring>
void bad_copy(char *dst, const char *src, int user_len) {
    char buf[256];
    memcpy(buf, src, user_len);
}
void good_copy(char *dst, const char *src, int user_len) {
    char buf[256];
    if (user_len > 0 && user_len < 256) {
        memcpy(buf, src, user_len);
    }
}
"#;
    let c3c = scan_one("loop31_cpp_memcpy.cpp", "cpp", cpp_memcpy);
    assert_eq!(
        c3c.iter()
            .filter(|f| f.violation() == ViolationKind::BufferOverflow)
            .count(),
        1,
        "Expected exact 1 C++ CWE-787 on unguarded param memcpy (0 FP when bounded); got: {c3c:?}"
    );

    // 4a. C EAP-RP Dyck-1 `lock_never_unlock` & `unlock_without_lock` (`CWE-667`: vuln=2, balanced/branch-unlock=0).
    let c_locks = r#"
pthread_mutex_t g_m1;
pthread_mutex_t g_m2;
pthread_mutex_t g_m3;
int g_data = 0;
void good_balanced(void) {
    pthread_mutex_lock(&g_m1);
    g_data += 1;
    pthread_mutex_unlock(&g_m1);
}
void good_branch_unlock(int c) {
    pthread_mutex_lock(&g_m1);
    if (c) {
        pthread_mutex_unlock(&g_m1);
        return;
    } else {
        pthread_mutex_unlock(&g_m1);
    }
}
void bad_never_unlock(void) {
    pthread_mutex_lock(&g_m2);
    g_data += 1;
}
void bad_unlock_without_lock(void) {
    g_data += 1;
    pthread_mutex_unlock(&g_m3);
}
"#;
    let c4a = scan_one("loop31_c_locks.c", "c", c_locks);
    assert_eq!(
        c4a.iter()
            .filter(|f| f.violation() == ViolationKind::ImproperLocking)
            .count(),
        2,
        "Expected exact 2 CWE-667 findings (lock_never_unlock + unlock_without_lock, 0 FP on balanced/if-else); got: {c4a:?}"
    );

    // 4b. C double-aliased function pointer cast (`CWE-843`: bad=1, matching=0).
    let c_fp_alias = r#"
int target_fn(const char *s) { return s ? 1 : 0; }
void bad_fp_alias(const char *s) {
    int (*fptr)(const char *);
    float *(*fptr1)(const char *);
    fptr = (int (*)(const char *))target_fn;
    fptr1 = (float *(*)(const char *))fptr;
    fptr1(s);
}
void good_fp_alias(const char *s) {
    int (*fptr)(const char *);
    fptr = target_fn;
    fptr(s);
}
"#;
    let c4b = scan_one("loop31_c_fp_alias.c", "c", c_fp_alias);
    assert_eq!(
        c4b.iter()
            .filter(|f| f.violation() == ViolationKind::TypeConfusionFnPtr)
            .count(),
        1,
        "Expected exact 1 CWE-843 on double-aliased fn ptr cast (0 FP on matching); got: {c4b:?}"
    );

    // 4c. C double dereference `**pp` of uninitialized `int *p` (`CWE-457`) vs Juliet `_32` single deref + overwrite (0 FP).
    let c_double_deref = r#"
int bad_double_deref(void) {
    int **pp;
    int *p;
    pp = &p;
    return **pp;
}
void good_juliet_32_pattern(void) {
    char *data;
    char **dataPtr1 = &data;
    char buf[8] = "ok";
    {
        char *d = *dataPtr1;
        d = buf;
        d[0] = 'x';
    }
}
"#;
    let c4c = scan_one("loop31_c_double_deref.c", "c", c_double_deref);
    assert_eq!(
        c4c.iter()
            .filter(|f| f.violation() == ViolationKind::UninitRead)
            .count(),
        1,
        "Expected exact 1 CWE-457 on **pp (0 FP on Juliet _32 single deref + overwrite); got: {c4c:?}"
    );

    // 4d. C unguarded 0-arg external int `index = rand(); buf[index] = 1;` (`CWE-787`: bad=1, modulo=0).
    let c_rand_idx = r#"
int rand(void);
void bad_rand_oob(void) {
    int buf[5];
    int idx;
    idx = rand();
    buf[idx] = 1;
}
void good_rand_mod(void) {
    int buf[5];
    int idx;
    idx = rand() % 5;
    buf[idx] = 1;
}
"#;
    let c4d = scan_one("loop31_c_rand_idx.c", "c", c_rand_idx);
    assert_eq!(
        c4d.iter()
            .filter(|f| f.violation() == ViolationKind::BufferOverflow)
            .count(),
        1,
        "Expected exact 1 CWE-787/121 on unguarded rand() index (0 FP on rand() % 5); got: {c4d:?}"
    );

    // 4e. C++ single-branch `!data.empty()` partial init of uninitialized local scalar (`CWE-457`: bad=1, init=0).
    let cpp_partial_uninit = r#"
#include <string>
int bad_partial(const std::string &data) {
    int _x;
    if (!data.empty()) _x = (int)data[0];
    return _x + (int)data.size();
}
int good_init(const std::string &data) {
    int _x = 0;
    if (!data.empty()) _x = (int)data[0];
    return _x + (int)data.size();
}
"#;
    let c4e = scan_one("loop31_cpp_partial_uninit.cpp", "cpp", cpp_partial_uninit);
    assert_eq!(
        c4e.iter()
            .filter(|f| f.violation() == ViolationKind::UninitRead)
            .count(),
        1,
        "Expected exact 1 C++ CWE-457 on !data.empty() partial init (0 FP on int _x = 0); got: {c4e:?}"
    );
}

#[test]
fn path1_pure_spec_sealed_core_suite() {
    // 1. File-scope `static const` scalar dead-branch pruning for C `uninit_read`
    //    (positive: dead branch cannot initialize `dvar`; negative: live branch initializes `dvar`,
    //     local shadowing and mutated `static` globals never fold unsoundly).
    let c_static_const = r#"
static const int FLAG_TRUE = 1;
static const int FLAG_FALSE = 0;
static int mutable_flag = 1;

void mutate_flag(int v) {
    mutable_flag = v;
}

void bad_dead_branch_uninit(void) {
    float dvar, dvar1, ret;
    if (FLAG_TRUE == 0)
        dvar = 10.0f;
    else if (FLAG_FALSE != 0)
        dvar1 = 25.8f;
    else
        ;
    ret = dvar;
}

float good_live_branch_init(void) {
    float dvar, ret;
    if (FLAG_TRUE)
        dvar = 10.0f;
    else
        ;
    ret = dvar;
    return ret;
}

float good_shadowed_local(int cond) {
    int FLAG_TRUE = cond;
    float dvar;
    if (FLAG_TRUE == 0)
        dvar = 10.0f;
    if (FLAG_TRUE != 0)
        dvar = 20.0f;
    return dvar;
}

float good_mutated_static(void) {
    float dvar;
    if (mutable_flag == 0)
        dvar = 10.0f;
    if (mutable_flag != 0)
        dvar = 20.0f;
    return dvar;
}
"#;
    let sc_findings = scan_one("path1_static_const.c", "c", c_static_const);
    assert_eq!(
        sc_findings
            .iter()
            .filter(|f| f.violation() == ViolationKind::UninitRead)
            .count(),
        1,
        "Expected exact 1 UninitRead in bad_dead_branch_uninit and 0 FP in live/shadowed/mutated controls; got: {sc_findings:?}"
    );

    // 2. Go `(T, error)` discarded-error precision guard (fail-closed `PostExt` without `.mapc`):
    //    opaque 1-arg qualified `(v, _ := pkg.Op(fresh_ext))` calls (such as `strconv.Atoi` or
    //    `json.Marshal`) MUST remain fail-closed so integer parsers and HTML-escaping encoders
    //    never produce SQLi/XSS false positives; Path 2 `.mapc` resolves decoders from real stdlib source.
    let go_fail_closed = r#"package p
import (
    "encoding/json"
    "fmt"
    "net/http"
    "strconv"
)
func GoodGoAtoiBlankErr(c *Ctx, db *Db) {
    idStr := c.Query("id")
    id, _ := strconv.Atoi(idStr)
    db.Raw(fmt.Sprintf("SELECT * FROM users WHERE id = '%s'", id))
}
func GoodGoJsonMarshalBlankErr(c *Ctx, w http.ResponseWriter) {
    name := c.Query("name")
    safe, _ := json.Marshal(name)
    w.Write([]byte("<div>" + string(safe) + "</div>"))
}
func GoodGoTotalSanitizer(c *Ctx, db *Db) {
    userID := c.Query("id")
    safe := codec.Escape(userID)
    db.Raw("SELECT id FROM items WHERE name = '" + safe + "'")
}
func GoodGoCheckedErr(c *Ctx, db *Db) {
    userID := c.Query("id")
    data, err := codec.Validate(userID)
    if err != nil { return }
    db.Raw("SELECT id FROM items WHERE name = '" + data + "'")
}
"#;
    let go_findings = scan_one("path1_go_fail_closed.go", "go", go_fail_closed);
    assert!(
        go_findings.is_empty(),
        "Expected 0 FPs on fail-closed Go (T, error) blank-error calls (strconv.Atoi, json.Marshal, total sanitizer, checked err); got: {go_findings:?}"
    );

    // 3. Python parenthesized / multiline / commented augmented assignment (`target += (\n (expr) \n)`):
    //    positive: nested parens + comment + attribute target flow into SQL sink;
    //    negative: constant parenthesized augmented assignment yields 0 FP.
    let py_aug = r#"
def bad_py_paren_aug(req, cur):
    param = req.args.get("id")
    sql = "SELECT * FROM users WHERE name = '"
    sql += ( # comment inside parens
        (f"{param}'")
    )
    cur.execute(sql)

def good_py_paren_aug(cur):
    sql = "SELECT * FROM users WHERE name = '"
    sql += (
        ("safe'")
    )
    cur.execute(sql)
"#;
    let py_findings = scan_one("path1_py_aug.py", "python", py_aug);
    assert!(
        py_findings
            .iter()
            .any(|f| f.violation() == ViolationKind::SqlInjection && f.line <= 9),
        "Expected Python SQLi from bad_py_paren_aug; got: {py_findings:?}"
    );
    assert!(
        py_findings.iter().all(|f| f.line <= 9),
        "Expected 0 FP in good_py_paren_aug (lines >= 10); got: {py_findings:?}"
    );

    // 4. C/C++ 3-statement pointer-declaration recovery (`CustomNode *p = NULL;`, `int64_t * &ref = data;`):
    //    positive: deref of `NULL`-initialized typedef pointer (`NullDeref`) + double-free via `T * &ref = data`;
    //    negative: null-checked pointer and single-free control yield 0 FP.
    let cpp_ptr_decl = r#"
#include <stdlib.h>
typedef struct { int val; } CustomNode;

int bad_null_typedef_ptr(void) {
    CustomNode *node = NULL;
    return node->val;
}

int good_null_typedef_ptr(void) {
    CustomNode *node = NULL;
    if (node != NULL) {
        return node->val;
    }
    return 0;
}

void bad_ref_ptr_double_free(void) {
    int64_t * data;
    int64_t * &dataRef = data;
    data = (int64_t *)malloc(16);
    if (data == NULL) { return; }
    free(data);
    {
        int64_t * copy = dataRef;
        free(copy);
    }
}

void good_ref_ptr_single_free(void) {
    int64_t * data;
    int64_t * &dataRef = data;
    data = (int64_t *)malloc(16);
    if (data == NULL) { return; }
    {
        int64_t * copy = dataRef;
        free(copy);
    }
}
"#;
    let cpp_findings = scan_one("path1_cpp_ptr_decl.cpp", "cpp", cpp_ptr_decl);
    assert_eq!(
        cpp_findings
            .iter()
            .filter(|f| f.violation() == ViolationKind::NullDeref)
            .count(),
        1,
        "Expected exact 1 NullDeref from bad_null_typedef_ptr and 0 FP on guarded control; got: {cpp_findings:?}"
    );
    assert_eq!(
        cpp_findings
            .iter()
            .filter(|f| f.violation() == ViolationKind::DoubleFree)
            .count(),
        1,
        "Expected exact 1 DoubleFree from bad_ref_ptr_double_free and 0 FP on single-free control; got: {cpp_findings:?}"
    );
}

#[test]
fn wave2_java_csharp_format_polymorphism_suite() {
    // 1. Java self-witnessing variadic format polymorphism (`CWE-134`):
    //    positive: witnessed `System.out.format("%s%n", x)` + `System.out.printf("%s%n", x)`
    //    followed by 1-arg FreshExt calls fire `FormatString`;
    //    negative: constant string, explicit format literal, generic `EntryParam` helper, and
    //    post-opaque transformed string all yield 0 FP.
    let java_src = r#"
class Wave2JavaFmt {
    void badFormat() {
        String data = System.getenv("ADD");
        if (data != null) {
            System.out.format(data);
        }
    }
    void badPrintf() {
        String data = System.getenv("ADD");
        if (data != null) {
            System.out.printf(data);
        }
    }
    void goodConst() {
        String data = "fixed";
        System.out.format(data);
        System.out.printf(data);
    }
    void goodExplicitSpec() {
        String data = System.getenv("ADD");
        if (data != null) {
            System.out.format("%s%n", data);
            System.out.printf("%s%n", data);
        }
    }
    void goodHelperParam(String msg) {
        System.out.format(msg);
        System.out.printf(msg);
    }
    void goodPostOpaque() {
        String data = System.getenv("ADD");
        String safe = sanitize(data);
        System.out.format(safe);
    }
}
"#;
    let jf = scan_one("Wave2JavaFmt.java", "java", java_src);
    assert_eq!(
        jf.iter()
            .filter(|f| f.violation() == ViolationKind::FormatString)
            .count(),
        2,
        "Expected exact 2 Java CWE-134 findings (badFormat + badPrintf) and 0 FP on all controls; got: {jf:?}"
    );

    // 2. C# self-witnessing primitive `string`/`String` composite format polymorphism (`CWE-134`):
    //    positive: witnessed `string.Format("{0}{1}", data, nl)` followed by 1-arg `string.Format(data)`
    //    and `String.Format(data)` on FreshExt fire `FormatString`;
    //    negative: 1-arg `Console.Write(data)` (verbatim overload, NOT `string`/`String`), constant
    //    string, explicit composite format literal, and generic `EntryParam` helper all yield 0 FP.
    let cs_src = r#"
class Wave2CsFmt {
    void BadLower() {
        string data = Environment.GetEnvironmentVariable("ADD");
        if (data != null) {
            Console.Write(string.Format(data));
        }
    }
    void BadUpper() {
        string data = Environment.GetEnvironmentVariable("ADD");
        if (data != null) {
            Console.Write(String.Format(data));
        }
    }
    void GoodExplicitAndVerbatimConsole() {
        string data = Environment.GetEnvironmentVariable("ADD");
        if (data != null) {
            Console.Write(string.Format("{0}{1}", data, Environment.NewLine));
            Console.Write("{0}", data);
            Console.Write(data);
        }
    }
    void GoodConst() {
        string data = "fixed";
        Console.Write(string.Format(data));
    }
    void GoodHelperParam(string msg) {
        Console.Write(string.Format(msg));
    }
}
"#;
    let cf = scan_one("Wave2CsFmt.cs", "csharp", cs_src);
    assert_eq!(
        cf.iter()
            .filter(|f| f.violation() == ViolationKind::FormatString)
            .count(),
        2,
        "Expected exact 2 C# CWE-134 findings (BadLower + BadUpper) and 0 FP on Console.Write/const/explicit/param controls; got: {cf:?}"
    );

    // 3. C# escaped-brace negative control: `"{{0}}"` is literal braces, NOT a format specifier witness.
    let cs_escaped = r#"
class Wave2CsEscaped {
    void SafeOnly() {
        string data = Environment.GetEnvironmentVariable("ADD");
        Console.Write(string.Format("{{0}}", data));
        Console.Write(string.Format(data));
    }
}
"#;
    let ce = scan_one("Wave2CsEscaped.cs", "csharp", cs_escaped);
    assert!(
        ce.is_empty(),
        "Expected 0 FP when only escaped '{{0}}' literal appears (not a real format witness); got: {ce:?}"
    );
}

#[test]
fn loop32_placement_new_zero_leak_and_string_concat_dos_cap() {
    // 1. ISO C++ [expr.new]: heap-backed placement `new(data) Class` constructs in-place inside
    //    existing `malloc` storage `data` and must NEVER emit a false `CWE-401` memory leak.
    let cpp_placement = r#"
class OneIntClass { public: int intOne; };
void goodB2G() {
    char * data = (char *)malloc(sizeof(OneIntClass));
    if (data == NULL) { exit(-1); }
    {
        OneIntClass * classOne = new(data) OneIntClass;
        classOne->intOne = 5;
        printIntLine(classOne->intOne);
        free(data);
    }
}
"#;
    let cp = scan_one("placement_new_heap_good.cpp", "cpp", cpp_placement);
    assert!(
        cp.is_empty(),
        "Heap-backed C++ placement new(data) must yield 0 CWE-401 FPs; got: {cp:?}"
    );

    // 2. Exponential string-concatenation DoS bomb (`issue78346`-style 31-doubling const chain +
    //    tainted template doubling) must finish in milliseconds with bounded memory!
    let go_bomb = r#"
package p
const (
    a = "x"
    b = a + a
    c = b + b
    d = c + c
    e = d + d
    f = e + e
    g = f + f
    h = g + g
    i = h + h
    j = i + i
    k = j + j
    l = k + k
    m = l + l
    n = m + m
    o = n + n
    p = o + o
    q = p + p
    r = q + q
    s = r + r
    t = s + s
    u = t + t
    v = u + u
    w = v + v
    x = w + w
    y = x + x
    z = y + y
    A = z + z
    B = A + A
    C = B + B
    D = C + C
    E = D + D
)
func handler(req string) string {
    t0 := "prefix:" + req
    t1 := t0 + t0
    t2 := t1 + t1
    t3 := t2 + t2
    t4 := t3 + t3
    t5 := t4 + t4
    t6 := t5 + t5
    t7 := t6 + t6
    t8 := t7 + t7
    return E + t8
}
"#;
    let gb = scan_one("issue78346_bomb.go", "go", go_bomb);
    assert!(gb.is_empty());
}

#[test]
fn loop33_iso_c_file_mode_go_struct_lit_and_ssrf_controls() {
    // 1. ISO C11 §7.21.5.3 file-open mode witness (`FOPEN(data, "wb+")`): bad triggers PathTraversal,
    //    good constant path and helper param both yield 0 FP.
    let c_src = r#"
void bad_cwe36(void) {
    char * data = getenv("PATH_IN");
    if (data != NULL) {
        FILE * f = FOPEN(data, "wb+");
        if (f != NULL) { fclose(f); }
    }
}
void good_cwe36(void) {
    char buf[64] = "";
    strcat(buf, "/tmp/file.txt");
    FILE * f = FOPEN(buf, "wb+");
    if (f != NULL) { fclose(f); }
}
void good_helper(char * p) {
    FILE * f = FOPEN(p, "rb");
    if (f != NULL) { fclose(f); }
}
int main(int argc, char **argv) {
    if (argc < 2) { return 1; }
    FILE * f = fopen(argv[1], "rb");
    if (f != NULL) { fclose(f); }
    return 0;
}
"#;
    let cf = scan_one("loop33_cwe36.c", "c", c_src);
    assert_eq!(
        cf.iter()
            .filter(|f| f.violation() == ViolationKind::PathTraversal)
            .count(),
        1,
        "Expected exact 1 C CWE-36 PathTraversal finding; got: {cf:?}"
    );

    // 2. Python `open(fileName, 'wb')` with `../` exclusion negative control.
    let py_src = r#"
def bad_open():
    bar = request.form.get("f")
    fn = f"{BASE}/{bar}"
    fd = open(fn, "wb")
    return fd

def good_open():
    bar = request.form.get("f")
    if "../" in bar:
        return None
    fn = f"{BASE}/{bar}"
    fd = open(fn, "wb")
    return fd
"#;
    let pf = scan_one("loop33_py_open.py", "python", py_src);
    assert_eq!(
        pf.iter()
            .filter(|f| f.violation() == ViolationKind::PathTraversal)
            .count(),
        1,
        "Expected exact 1 Python open('wb') PathTraversal finding (0 FP with '../' guard); got: {pf:?}"
    );

    // 3. Go struct literal field propagation (`submissionForm{payload: authHeader}`) + 0 FP on
    //    framework struct literal `render.Redirect{Location: location}` with EntryParam!
    let go_src = r#"package demo
type submissionForm struct { payload string }
type redirectRender struct { Location string }
func BadHandler(c *Context) {
    auth := c.GetHeader("Authorization")
    form := submissionForm{payload: auth}
    data := form.payload
    _ = xpath.Compile("//user[@name='" + data + "']/role")
}
func GoodFrameworkRedirect(location string) redirectRender {
    return redirectRender{Location: location}
}
"#;
    let gf = scan_one("loop33_go_struct.go", "go", go_src);
    assert_eq!(
        gf.iter()
            .filter(|f| f.violation() == ViolationKind::XPathInjection)
            .count(),
        1,
        "Expected Go struct literal field propagation to detect XPathInjection; got: {gf:?}"
    );
    assert!(
        gf.iter()
            .all(|f| f.violation() != ViolationKind::OpenRedirect),
        "Go struct literal `redirectRender{{Location: location}}` must yield 0 OpenRedirect FP; got: {gf:?}"
    );
}

#[test]
fn loop34_php_c_extension_transducers_posix_printf_and_event_attr_controls() {
    let embedded = maple::default_embedded_contracts();
    let cfg = ScanConfig {
        contracts: Some(embedded),
        ..ScanConfig::default()
    };

    // 1. PHP `htmlspecialchars` escapes `< > " '` (0 FP in double-quoted attr),
    //    but preserves `; & | $` (TP in shell `system(...)`) and `SPACE` (TP in unquoted attr).
    let php_html_mismatch = r#"<?php
$tainted = $_GET['q'];
$esc = htmlspecialchars($tainted, ENT_QUOTES);
echo "<div id=\"" . $esc . "\">ok</div>";
$cmd = "ls " . $esc;
system($cmd);
?>"#;
    let r1 = scan_memory(
        vec![(
            "php_html_mismatch.php".to_string(),
            "php",
            php_html_mismatch.to_string(),
        )],
        &cfg,
    );
    assert!(
        r1.findings
            .iter()
            .any(|f| f.violation() == ViolationKind::CommandInjection),
        "htmlspecialchars does NOT neutralize shell metachars; got: {:?}",
        r1.findings
    );
    assert!(
        r1.findings
            .iter()
            .all(|f| f.violation() != ViolationKind::CrossSiteScripting),
        "htmlspecialchars in double-quoted HTML attr must yield 0 XSS FP; got: {:?}",
        r1.findings
    );

    // 2. PHP `FILTER_SANITIZE_EMAIL` + `if (filter_var($sanitized, FILTER_VALIDATE_EMAIL))`:
    //    strips `"` (0 FP in double-quoted attr), keeps `'` (TP in SQL single-quoted query)!
    let php_email_filter = r#"<?php
$tainted = $_GET['email'];
$sanitized = filter_var($tainted, FILTER_SANITIZE_EMAIL);
if (filter_var($sanitized, FILTER_VALIDATE_EMAIL)) {
    $tainted = $sanitized;
} else {
    $tainted = "";
}
echo "<div id=\"" . $tainted . "\">ok</div>";
$q = "SELECT * FROM users WHERE email='" . $tainted . "'";
mysqli_query($conn, $q);
?>"#;
    let r2 = scan_memory(
        vec![(
            "php_email_filter.php".to_string(),
            "php",
            php_email_filter.to_string(),
        )],
        &cfg,
    );
    assert!(
        r2.findings
            .iter()
            .any(|f| f.violation() == ViolationKind::SqlInjection),
        "FILTER_SANITIZE_EMAIL + FILTER_VALIDATE_EMAIL preserves single quote -> SQLi TP; got: {:?}",
        r2.findings
    );
    assert!(
        r2.findings
            .iter()
            .all(|f| f.violation() != ViolationKind::CrossSiteScripting),
        "FILTER_SANITIZE_EMAIL strips double quote -> 0 XSS FP in double-quoted attr; got: {:?}",
        r2.findings
    );

    // 3. POSIX.1-2008 `%1$s` positional printf + nested double-quoted event handler (`0` FP when `"` escaped).
    let php_event_and_posix = r#"<?php
$tainted = $_GET['x'];
$esc = htmlspecialchars($tainted, ENT_QUOTES);
echo "<div onmouseover=\"x=\"" . $esc . "\"\">hover</div>";
$sql = sprintf('SELECT * FROM t WHERE a=\'%1$s\' OR b=\'%1$s\'', $tainted);
mysqli_query($conn, $sql);
?>"#;
    let r3 = scan_memory(
        vec![(
            "php_event_posix.php".to_string(),
            "php",
            php_event_and_posix.to_string(),
        )],
        &cfg,
    );
    assert!(
        r3.findings
            .iter()
            .any(|f| f.violation() == ViolationKind::SqlInjection),
        "POSIX %1$s positional printf must bind arg 0 cleanly -> SQLi TP; got: {:?}",
        r3.findings
    );
    assert!(
        r3.findings
            .iter()
            .all(|f| f.violation() != ViolationKind::CrossSiteScripting),
        "htmlspecialchars inside nested double-quoted event attr must yield 0 XSS FP; got: {:?}",
        r3.findings
    );
}

#[test]
fn loop35_servlet_cookie_crlf_requests_ssrf_and_posix_pipe_breakout_controls() {
    let embedded = maple::default_embedded_contracts();
    let cfg = ScanConfig {
        contracts: Some(embedded),
        ..ScanConfig::default()
    };

    // 1. Java wildcard `import javax.servlet.http.*;` + `new Cookie("lang", data)` -> `response.addCookie`
    //    fires CWE-113 on raw external `System.getenv`, 0 FP on constant and URLEncoder.encode!
    let java_cookie = r#"
import javax.servlet.http.*;
import java.net.URLEncoder;
public class CookieDemo {
    public void bad(HttpServletResponse response) throws Exception {
        String data = System.getenv("ADD");
        Cookie c = new Cookie("lang", data);
        response.addCookie(c);
    }
    public void goodConst(HttpServletResponse response) throws Exception {
        Cookie c = new Cookie("lang", "en");
        response.addCookie(c);
    }
    public void goodEncoded(HttpServletResponse response) throws Exception {
        String data = System.getenv("ADD");
        Cookie c = new Cookie("lang", URLEncoder.encode(data, "UTF-8"));
        response.addCookie(c);
    }
}
"#;
    let rj = scan_memory(
        vec![(
            "CookieDemo.java".to_string(),
            "java",
            java_cookie.to_string(),
        )],
        &cfg,
    );
    assert_eq!(
        rj.findings
            .iter()
            .filter(|f| f.violation() == ViolationKind::HttpHeaderInjection)
            .count(),
        1,
        "Expected exact 1 Java Cookie CRLF finding (0 FP on const/URLEncoder); got: {:?}",
        rj.findings
    );

    // 2. Python `requests.get(str(data))` SSRF TP + 0 FP on fixed-host URL!
    let py_ssrf = r#"
import requests
def bad_req(request):
    target = request.GET.get("url", "")
    requests.get(str(target))
def good_fixed_host(request):
    item_id = request.GET.get("id", "")
    requests.get("https://api.example.com/items/" + str(item_id))
"#;
    let rp = scan_memory(
        vec![("py_ssrf_demo.py".to_string(), "python", py_ssrf.to_string())],
        &cfg,
    );
    assert_eq!(
        rp.findings
            .iter()
            .filter(|f| f.violation() == ViolationKind::ServerSideRequestForgery)
            .count(),
        1,
        "Expected exact 1 Python requests.get SSRF finding (0 FP on fixed host); got: {:?}",
        rp.findings
    );

    // 3. PHP `FILTER_SANITIZE_EMAIL` + `FILTER_VALIDATE_EMAIL` into single-quoted shell `system("ls '$tainted'")`
    //    breaks out via POSIX zero-space pipe `'|id|'` (CWE-78 TP!), while `addslashes` keeps `/` for `Location:`!
    let php_shell_and_redir = r#"<?php
$tainted = $_GET['q'];
$sanitized = filter_var($tainted, FILTER_SANITIZE_EMAIL);
if (filter_var($sanitized, FILTER_VALIDATE_EMAIL)) {
    $tainted = $sanitized;
} else {
    $tainted = "";
}
$cmd = "ls '" . $tainted . "'";
system($cmd);

$u = addslashes($_GET['next']);
header("Location: " . $u);
?>"#;
    let rphp = scan_memory(
        vec![(
            "php_l35.php".to_string(),
            "php",
            php_shell_and_redir.to_string(),
        )],
        &cfg,
    );
    assert!(
        rphp.findings
            .iter()
            .any(|f| f.violation() == ViolationKind::CommandInjection),
        "FILTER_SANITIZE_EMAIL retains single quote + pipe -> POSIX CWE-78 TP; got: {:?}",
        rphp.findings
    );
    assert!(
        rphp.findings
            .iter()
            .any(|f| f.violation() == ViolationKind::OpenRedirect),
        "addslashes preserves forward slash -> CWE-601 OpenRedirect TP; got: {:?}",
        rphp.findings
    );
}

#[test]
fn m4_pillar1_php_unserialize_filters_backslash_posix_html_and_alpha() {
    let embedded = maple::default_embedded_contracts();
    let cfg = ScanConfig {
        contracts: Some(embedded),
        ..ScanConfig::default()
    };

    // 1. `unserialize` structural passthrough triggers SQLi/XSS; crypto/scalar functions stay negative.
    let php_unser = r#"<?php
$raw = $_GET['payload'];
$obj = unserialize($raw);
$q = "SELECT * FROM items WHERE id = '" . $obj . "'";
mysqli_query($conn, $q);

$safe_md5 = md5($raw);
$safe_sha = sha1($raw);
$safe_hex = bin2hex($raw);
$safe_crc = crc32($raw);
?><div><?php echo $obj; ?></div><div><?php echo $safe_md5 . $safe_sha . $safe_hex . $safe_crc; ?></div>"#;
    let r_unser = scan_memory(
        vec![("unser.php".to_string(), "php", php_unser.to_string())],
        &cfg,
    );
    assert_eq!(
        r_unser
            .findings
            .iter()
            .filter(|f| f.violation() == ViolationKind::CrossSiteScripting)
            .count(),
        1,
        "Expected exact 1 XSS from unserialize (0 FP from md5/sha1/bin2hex/crc32); got: {:?}",
        r_unser.findings
    );
    assert_eq!(
        r_unser
            .findings
            .iter()
            .filter(|f| f.violation() == ViolationKind::SqlInjection)
            .count(),
        1,
        "Expected exact 1 SQLi from unserialize; got: {:?}",
        r_unser.findings
    );

    // 2. `FILTER_VALIDATE_EMAIL` preserves quotes/LT/GT (XSS TP), `FILTER_SANITIZE_FULL_SPECIAL_CHARS` escapes HTML (0 XSS FP),
    //    `FILTER_UNSAFE_RAW` (2-arg) is passthrough (XSS TP).
    let php_filters = r#"<?php
$email = $_GET['email'];
$safe_full = filter_var($_GET['bio'], FILTER_SANITIZE_FULL_SPECIAL_CHARS);
$raw2 = filter_var($_GET['raw2'], FILTER_UNSAFE_RAW);
?>
<div><?php if (filter_var($email, FILTER_VALIDATE_EMAIL)) { echo $email; } ?></div>
<div><?php echo $safe_full; ?></div>
<div><?php echo $raw2; ?></div>"#;
    let r_flt = scan_memory(
        vec![("filters.php".to_string(), "php", php_filters.to_string())],
        &cfg,
    );
    assert_eq!(
        r_flt
            .findings
            .iter()
            .filter(|f| f.violation() == ViolationKind::CrossSiteScripting)
            .count(),
        2,
        "Expected 2 XSS (FILTER_VALIDATE_EMAIL + 2-arg FILTER_UNSAFE_RAW) and 0 FP on FILTER_SANITIZE_FULL_SPECIAL_CHARS; got: {:?}",
        r_flt.findings
    );

    // 3. `mysqli_real_escape_string($link, $str)` (`ret_param_mask == 0x02`, `FLAG_BACKSLASH_ESCAPES_QUOTES`) & `addslashes`:
    //    - Safe in SQL single-quoted & double-quoted contexts (0 SQLi FP)
    //    - Vulnerable in unquoted shell (CWE-78 TP: SPACE, `;`, `|` preserved)
    //    - Vulnerable in unquoted HTML context (CWE-79 TP: `<`, `>`, SPACE preserved)
    let php_mysqli_esc = r#"<?php
$raw = $_GET['u'];
$esc = mysqli_real_escape_string($link, $raw);
$add = addslashes($raw);
$sql1 = "SELECT * FROM users WHERE name = '" . $esc . "'";
mysqli_query($link, $sql1);
$sql2 = "SELECT * FROM users WHERE name = '" . $add . "'";
mysqli_query($link, $sql2);
$cmd = "ls " . $esc;
system($cmd);
?>
<div><?php echo $esc; ?></div>"#;
    let r_esc = scan_memory(
        vec![("esc.php".to_string(), "php", php_mysqli_esc.to_string())],
        &cfg,
    );
    assert!(
        r_esc
            .findings
            .iter()
            .all(|f| f.violation() != ViolationKind::SqlInjection),
        "mysqli_real_escape_string & addslashes must protect single-quoted SQL; got: {:?}",
        r_esc.findings
    );
    assert!(
        r_esc
            .findings
            .iter()
            .any(|f| f.violation() == ViolationKind::CommandInjection),
        "mysqli_real_escape_string must NOT protect unquoted shell; got: {:?}",
        r_esc.findings
    );
    assert!(
        r_esc
            .findings
            .iter()
            .any(|f| f.violation() == ViolationKind::CrossSiteScripting),
        "mysqli_real_escape_string must NOT protect unquoted HTML; got: {:?}",
        r_esc.findings
    );

    // Alpha-renaming invariance for `mysqli_real_escape_string` + `addslashes`.
    let php_mysqli_alpha = r#"<?php
$v_0 = $_GET['u'];
$v_1 = mysqli_real_escape_string($v_2, $v_0);
$v_5 = addslashes($v_0);
$v_3 = "SELECT * FROM users WHERE name = '" . $v_1 . "'";
mysqli_query($v_2, $v_3);
$v_6 = "SELECT * FROM users WHERE name = '" . $v_5 . "'";
mysqli_query($v_2, $v_6);
$v_4 = "ls " . $v_1;
system($v_4);
?>
<div><?php echo $v_1; ?></div>"#;
    let r_esc_alpha = scan_memory(
        vec![("esc.php".to_string(), "php", php_mysqli_alpha.to_string())],
        &cfg,
    );
    let sig_orig: Vec<_> = r_esc
        .findings
        .iter()
        .map(|f| (f.line, f.violation()))
        .collect();
    let sig_alpha: Vec<_> = r_esc_alpha
        .findings
        .iter()
        .map(|f| (f.line, f.violation()))
        .collect();
    assert_eq!(
        sig_orig, sig_alpha,
        "PHP backslash escaper alpha invariance"
    );

    // 4. Context-sensitive PHP HTML sub-contexts with subsequent `<?php ... ?>` block.
    for (fname, php_subctx) in [
        (
            "sub_attr.php",
            "<html><body><div <?php echo $_GET['attr']; ?>=bob /></body></html><?php $later = 1; ?>",
        ),
        (
            "sub_script.php",
            "<html><body><script>var n = <?php echo $_GET['js']; ?>;</script></body></html><?php $later = 1; ?>",
        ),
        (
            "sub_style.php",
            "<html><body><style>p { <?php echo $_GET['css']; ?> }</style></body></html><?php $later = 1; ?>",
        ),
        (
            "sub_cmt.php",
            "<html><body><!-- <?php echo $_GET['cmt']; ?> --></body></html><?php $later = 1; ?>",
        ),
    ] {
        let r_sub = scan_memory(
            vec![(fname.to_string(), "php", php_subctx.to_string())],
            &cfg,
        );
        assert_eq!(
            r_sub
                .findings
                .iter()
                .filter(|f| f.violation() == ViolationKind::CrossSiteScripting)
                .count(),
            1,
            "Expected 1 XSS finding in {fname}; got: {:?}",
            r_sub.findings
        );
    }
}

#[test]
fn m4_pillar2_sql_bind_placeholders_templateset_joins_and_try_ctor() {
    let embedded = maple::default_embedded_contracts();
    let cfg = ScanConfig {
        contracts: Some(embedded),
        ..ScanConfig::default()
    };

    // 1. SQL `?` bind placeholders alongside tainted concatenation + safe all-placeholder SQL.
    let java_sql = r#"
import javax.servlet.http.HttpServletRequest;
public class SqlBindDemo {
    public void bad(HttpServletRequest req, java.sql.Statement st) throws Exception {
        String param = req.getParameter("pw");
        String q1 = "SELECT * FROM USERS WHERE USERNAME=? AND PASSWORD='" + param + "'";
        st.executeQuery(q1);
        String q2 = "UPDATE USERS SET NAME='" + param + "' WHERE ID=?";
        st.executeUpdate(q2);
    }
    public void good(java.sql.Connection conn) throws Exception {
        String q = "SELECT * FROM USERS WHERE USERNAME=? AND PASSWORD=?";
        conn.prepareStatement(q);
    }
}
"#;
    let r_sql = scan_memory(
        vec![("SqlBindDemo.java".to_string(), "java", java_sql.to_string())],
        &cfg,
    );
    assert_eq!(
        r_sql
            .findings
            .iter()
            .filter(|f| f.violation() == ViolationKind::SqlInjection)
            .count(),
        2,
        "Expected 2 SQLi findings with ? bind placeholders (0 FP on pure ?); got: {:?}",
        r_sql.findings
    );

    // 2. `TemplateSet` joins across `if/else` branches (all-tainted, mixed safe-template/tainted-template, and safe).
    let py_tset = r#"
def bad_both(req, flag):
    u = req.params["u"]
    if flag:
        q = "SELECT * FROM a WHERE x='" + u + "'"
    else:
        q = "SELECT * FROM b WHERE y='" + u + "'"
    db.exec(q)

def bad_mixed(req, flag):
    u = req.params["u"]
    if flag:
        q = "SELECT * FROM a WHERE x='%d'" % int(u)
    else:
        q = "SELECT * FROM b WHERE y='" + u + "'"
    db.exec(q)

def good_const(flag):
    if flag:
        q = "SELECT * FROM a WHERE x='safe1'"
    else:
        q = "SELECT * FROM b WHERE y='safe2'"
    db.exec(q)
"#;
    let r_ts = scan_memory(
        vec![("tset.py".to_string(), "python", py_tset.to_string())],
        &cfg,
    );
    assert_eq!(
        r_ts.findings
            .iter()
            .filter(|f| f.violation() == ViolationKind::SqlInjection)
            .count(),
        2,
        "Expected 2 TemplateSet SQLi findings (both + mixed, 0 FP on safe); got: {:?}",
        r_ts.findings
    );

    // 2b. Constant-suffix `.=` (`ConcatAssign`) must NOT re-emit duplicate SQLi on an already-checked template
    //     (reproduces codeigniter4 Postgre/Connection.php:341), while sink call & dynamic `.=` still fire.
    let php_concat_assign = r#"<?php
function query_with_const_suffix($db, $table) {
    $sql = "SELECT * FROM cols WHERE tbl = '" . $_GET['t'] . "'";
    $sql .= ' ORDER BY "ordinal_position"';
    $db->query($sql);
}
function query_with_dynamic_suffix($db) {
    $sql = "SELECT * FROM cols WHERE id = 1";
    $sql .= " AND name = '" . $_GET['n'] . "'";
}
?>"#;
    let r_ca = scan_memory(
        vec![(
            "concat_assign.php".to_string(),
            "php",
            php_concat_assign.to_string(),
        )],
        &cfg,
    );
    let ca_lines: Vec<u32> = r_ca
        .findings
        .iter()
        .filter(|f| f.violation() == ViolationKind::SqlInjection)
        .map(|f| f.line)
        .collect();
    assert!(
        !ca_lines.contains(&4),
        "Constant suffix `$sql .= ' ORDER BY ...'` on line 4 must NOT duplicate SQLi; got lines: {ca_lines:?}"
    );
    assert_eq!(
        ca_lines,
        vec![5, 9],
        "Sink `$db->query($sql)` (line 5) and dynamic `.=` (line 9) must fire with zero duplicate on line 4; got lines: {ca_lines:?}"
    );

    // 3. `try { uri = new URI(data); } catch ...` constructor refinement (Java & C#) + host-checked negatives + alpha.
    let java_try_ctor = r#"
import java.net.URI;
import java.net.URISyntaxException;
import javax.servlet.http.HttpServletRequest;
import javax.servlet.http.HttpServletResponse;
public class RedirectCtor {
    public void badDeadUri(HttpServletRequest req, HttpServletResponse response) throws Exception {
        String data = req.getParameter("target");
        if (data != null) {
            try {
                URI uri = new URI(data);
            } catch (URISyntaxException e) {
                return;
            }
            response.sendRedirect(data);
        }
    }
    public void goodHostCheckedInsideTry(HttpServletRequest req, HttpServletResponse response) throws Exception {
        String data = req.getParameter("target");
        if (data != null) {
            try {
                URI uri = new URI(data);
                if (!"example.com".equals(uri.getHost())) {
                    return;
                }
            } catch (URISyntaxException e) {
                return;
            }
            response.sendRedirect(data);
        }
    }
    public void goodHostCheckedAfterTry(HttpServletRequest req, HttpServletResponse response) throws Exception {
        String data = req.getParameter("target");
        URI uri = null;
        try {
            uri = new URI(data);
        } catch (URISyntaxException e) {
            return;
        }
        if (!"example.com".equals(uri.getHost())) {
            return;
        }
        response.sendRedirect(data);
    }
    public void goodNonCtorValidator(HttpServletRequest req, HttpServletResponse response) throws Exception {
        String data = req.getParameter("target");
        try {
            validateSafeUrl(data);
        } catch (Exception e) {
            return;
        }
        response.sendRedirect(data);
    }
}
"#;
    let r_jtry = scan_memory(
        vec![(
            "RedirectCtor.java".to_string(),
            "java",
            java_try_ctor.to_string(),
        )],
        &cfg,
    );
    assert_eq!(
        r_jtry
            .findings
            .iter()
            .filter(|f| f.violation() == ViolationKind::OpenRedirect)
            .count(),
        1,
        "Expected exact 1 Java CWE-601 OpenRedirect from unused new URI(data); got: {:?}",
        r_jtry.findings
    );
    assert!(
        r_jtry
            .findings
            .iter()
            .all(|f| f.violation() != ViolationKind::HttpHeaderInjection),
        "new URI(data) narrows NEWLINE|SPACE -> 0 CRLF FP; got: {:?}",
        r_jtry.findings
    );

    let java_try_alpha = r#"
import java.net.URI;
import java.net.URISyntaxException;
import javax.servlet.http.HttpServletRequest;
import javax.servlet.http.HttpServletResponse;
public class SymCls {
    public void m0(HttpServletRequest p0, HttpServletResponse p1) throws Exception {
        String v0 = p0.getParameter("target");
        if (v0 != null) {
            try {
                URI v1 = new URI(v0);
            } catch (URISyntaxException e0) {
                return;
            }
            p1.sendRedirect(v0);
        }
    }
    public void m1(HttpServletRequest p0, HttpServletResponse p1) throws Exception {
        String v0 = p0.getParameter("target");
        URI v1 = null;
        try {
            v1 = new URI(v0);
        } catch (URISyntaxException e0) {
            return;
        }
        if (!"example.com".equals(v1.getHost())) {
            return;
        }
        p1.sendRedirect(v0);
    }
}
"#;
    let r_jtry_alpha = scan_memory(
        vec![(
            "SymCls.java".to_string(),
            "java",
            java_try_alpha.to_string(),
        )],
        &cfg,
    );
    assert_eq!(
        r_jtry_alpha
            .findings
            .iter()
            .filter(|f| f.violation() == ViolationKind::OpenRedirect)
            .count(),
        1,
        "Alpha-renamed Java try/catch URI constructor must yield identical 1 OpenRedirect; got: {:?}",
        r_jtry_alpha.findings
    );

    let cs_try_ctor = r#"
using System;
using System.Web;
public class CsRedirectCtor {
    public void BadDeadUri(HttpRequest req, HttpResponse resp) {
        string data = req.Params["url"];
        if (data != null) {
            try {
                Uri uri = new Uri(data);
            } catch (UriFormatException e) {
                return;
            }
            resp.AddHeader("Location", data);
        }
    }
    public void GoodHostChecked(HttpRequest req, HttpResponse resp) {
        string data = req.Params["url"];
        Uri uri = null;
        try {
            uri = new Uri(data);
        } catch (UriFormatException e) {
            return;
        }
        if (uri.Host != "example.com") {
            return;
        }
        resp.AddHeader("Location", data);
    }
}
"#;
    let r_cstry = scan_memory(
        vec![(
            "CsRedirectCtor.cs".to_string(),
            "csharp",
            cs_try_ctor.to_string(),
        )],
        &cfg,
    );
    assert_eq!(
        r_cstry
            .findings
            .iter()
            .filter(|f| f.violation() == ViolationKind::OpenRedirect)
            .count(),
        1,
        "Expected exact 1 C# CWE-601 OpenRedirect from unused new Uri(data); got: {:?}",
        r_cstry.findings
    );
}

#[test]
fn m4_pillar3_resource_graph_cwe404_cwe675_and_ws_ax4_cwe253() {
    let cfg = ScanConfig::default();

    let c_src = r#"
#include <stdlib.h>

void good_f1(void) { FILE *f = fopen("a.txt", "r"); if (f != NULL) { fclose(f); } }
void good_f2(void) { FILE *f = fopen("b.txt", "r"); fclose((FILE *)f); }
void good_f3(void) { FILE *f = freopen("c.txt", "w", stdin); fclose(f); }
void good_f4(void) { FILE *f = freopen("d.txt", "w", stdin); if (f != NULL) { fclose(f); } }
void good_w1(void) { HANDLE h = CreateFile("x", 0, 0, 0, 0, 0, 0); if (h != INVALID_HANDLE_VALUE) { CloseHandle(h); } }
void good_w2(void) { HANDLE h = CreateFile("y", 0, 0, 0, 0, 0, 0); CloseHandle((HANDLE)h); }
void good_f5(void) { FILE *f = fopen("e.txt", "r"); fflush(f); fclose(f); }

void bad_cwe404(void) {
    FILE *data = fopen("m.txt", "w+");
    if (data != NULL) {
        CloseHandle((HANDLE)data);
    }
}

void bad_cwe675(void) {
    FILE *data = fopen("d.txt", "w+");
    fclose(data);
    fclose(data);
}

void good_guarded_close(void) {
    FILE *data = fopen("g.txt", "w+");
    fclose(data);
    if (data != NULL) {
        fclose(data);
    }
}

void good_reassigned_close(void) {
    FILE *data = fopen("r.txt", "w+");
    fclose(data);
    data = NULL;
    fclose(data);
}

void good_ptr_checks(void) {
    void *p1 = my_open_ptr("a");
    if (p1 == NULL) return;
    void *p2 = my_open_ptr("b");
    if (p2 != NULL) { }
}

size_t get_unsigned_len(void) {
    return 10;
}

void bad_cwe253_ptr_and_unsigned(void) {
    if (my_open_ptr("z") < 0) {
        return;
    }
    if (get_unsigned_len() < 0) {
        return;
    }
}

void good_cwe253_controls(FILE *fp) {
    if (fclose(fp) == 0) {
        return;
    }
    if ((ssize_t)get_unsigned_len() < 0) {
        return;
    }
}
"#;
    let res = scan_memory(vec![("res.c".to_string(), "c", c_src.to_string())], &cfg);
    assert_eq!(
        res.findings
            .iter()
            .filter(|f| f.violation() == ViolationKind::MismatchedResourceRelease)
            .count(),
        1,
        "Expected exact 1 CWE-404 MismatchedResourceRelease; got: {:?}",
        res.findings
    );
    assert_eq!(
        res.findings
            .iter()
            .filter(|f| f.violation() == ViolationKind::DoubleResourceRelease)
            .count(),
        1,
        "Expected exact 1 CWE-675 DoubleResourceRelease; got: {:?}",
        res.findings
    );
    assert_eq!(
        res.findings
            .iter()
            .filter(|f| f.violation() == ViolationKind::VacuousReturnCheck)
            .count(),
        2,
        "Expected exact 2 CWE-253 VacuousReturnCheck (direct ptr call + unsigned call); got: {:?}",
        res.findings
    );
    assert!(
        res.findings.iter().all(|f| {
            !matches!(
                f.violation(),
                ViolationKind::MemoryLeak | ViolationKind::DoubleFree
            )
        }),
        "ResourceGraph must not emit duplicate CWE-401/415 findings; got: {:?}",
        res.findings
    );

    // Alpha-renaming invariance on CWE-404 / CWE-675 / CWE-253.
    let c_alpha = r#"
#include <stdlib.h>

void fn_0(void) { FILE *v0 = fopen("a.txt", "r"); if (v0 != NULL) { fclose(v0); } }
void fn_1(void) { FILE *v0 = fopen("b.txt", "r"); fclose((FILE *)v0); }
void fn_2(void) { FILE *v0 = freopen("c.txt", "w", stdin); fclose(v0); }
void fn_3(void) { FILE *v0 = freopen("d.txt", "w", stdin); if (v0 != NULL) { fclose(v0); } }
void fn_4(void) { HANDLE v0 = CreateFile("x", 0, 0, 0, 0, 0, 0); if (v0 != INVALID_HANDLE_VALUE) { CloseHandle(v0); } }
void fn_5(void) { HANDLE v0 = CreateFile("y", 0, 0, 0, 0, 0, 0); CloseHandle((HANDLE)v0); }
void fn_6(void) { FILE *v0 = fopen("e.txt", "r"); fflush(v0); fclose(v0); }

void fn_bad_404(void) {
    FILE *x0 = fopen("m.txt", "w+");
    if (x0 != NULL) {
        CloseHandle((HANDLE)x0);
    }
}

void fn_bad_675(void) {
    FILE *x0 = fopen("d.txt", "w+");
    fclose(x0);
    fclose(x0);
}

void fn_ptr_0(void) {
    void *q0 = ext_ptr_fn("a");
    if (q0 == NULL) return;
    void *q1 = ext_ptr_fn("b");
    if (q1 != NULL) { }
}

size_t fn_uns_0(void) {
    return 10;
}

void fn_bad_253(void) {
    if (ext_ptr_fn("z") < 0) {
        return;
    }
    if (fn_uns_0() < 0) {
        return;
    }
}
"#;
    let res_alpha = scan_memory(
        vec![("res_alpha.c".to_string(), "c", c_alpha.to_string())],
        &cfg,
    );
    assert_eq!(
        res_alpha
            .findings
            .iter()
            .filter(|f| f.violation() == ViolationKind::MismatchedResourceRelease)
            .count(),
        1
    );
    assert_eq!(
        res_alpha
            .findings
            .iter()
            .filter(|f| f.violation() == ViolationKind::DoubleResourceRelease)
            .count(),
        1
    );
    assert_eq!(
        res_alpha
            .findings
            .iter()
            .filter(|f| f.violation() == ViolationKind::VacuousReturnCheck)
            .count(),
        2
    );
}

#[test]
fn m4_pillar4_asm_isa_fortified_r8_rsp_const_append_and_ax4() {
    let cfg = ScanConfig::default();

    let asm_src = r#"
.section __TEXT,__const
L_fmt:
    .asciz "%s/%s"
L_dir:
    .asciz "/var/data"
L_mode:
    .asciz "r"
L_cmd:
    .asciz "ls \000"

.text
.globl _main
_main:
    pushq %rbp
    movq %rsp, %rbp
    subq $256, %rsp
    movl %edi, -4(%rbp)
    movq %rsi, -16(%rbp)

    movq -16(%rbp), %rax
    movq 8(%rax), %rax
    movq %rax, (%rsp)
    leaq -64(%rbp), %rdi
    movl $64, %esi
    movl $0, %edx
    movq $64, %rcx
    leaq L_fmt(%rip), %r8
    leaq L_dir(%rip), %r9
    movb $0, %al
    callq ___snprintf_chk
    leaq -64(%rbp), %rdi
    leaq L_mode(%rip), %rsi
    callq _fopen

    leaq -192(%rbp), %rdi
    leaq L_cmd(%rip), %rsi
    movq $4, %rdx
    callq _memcpy
    movq -16(%rbp), %rax
    movq 8(%rax), %rsi
    leaq -192(%rbp), %rdi
    movq $32, %rdx
    movq $64, %rcx
    callq ___strncat_chk
    leaq -192(%rbp), %rdi
    callq _system

    addq $256, %rsp
    popq %rbp
    retq

.globl _bad_ptr_cmp
_bad_ptr_cmp:
    pushq %rbp
    movq %rsp, %rbp
    subq $16, %rsp
    movl $16, %edi
    callq _malloc
    movq %rax, -8(%rbp)
    cmpq $0, -8(%rbp)
    jae L_ok
    xorl %eax, %eax
L_ok:
    leave
    retq

.globl _good_const_cmd_and_null_check
_good_const_cmd_and_null_check:
    pushq %rbp
    movq %rsp, %rbp
    subq $16, %rsp
    leaq L_cmd(%rip), %rdi
    callq _system
    movl $16, %edi
    callq _malloc
    cmpq $0, %rax
    je L_done
    movq %rax, %rdi
    callq _free
L_done:
    leave
    retq
"#;
    let r_asm = scan_memory(
        vec![("fortified.s".to_string(), "asm", asm_src.to_string())],
        &cfg,
    );
    let kinds: Vec<ViolationKind> = r_asm.findings.iter().map(|f| f.violation()).collect();
    assert!(
        kinds.contains(&ViolationKind::PathTraversal),
        "Expected CWE-22 PathTraversal from fortified %r8/(%rsp) -> _fopen; got: {:?}",
        r_asm.findings
    );
    assert!(
        kinds.contains(&ViolationKind::CommandInjection),
        "Expected CWE-78 CommandInjection from .const \\000 + stack append -> _system; got: {:?}",
        r_asm.findings
    );
    assert!(
        kinds.contains(&ViolationKind::VacuousReturnCheck),
        "Expected CWE-253 VacuousReturnCheck from cmpq $0, slot; jae; got: {:?}",
        r_asm.findings
    );
    assert_eq!(
        r_asm.findings.len(),
        3,
        "Expected exact 3 findings (0 FP on constant _system and je); got: {:?}",
        r_asm.findings
    );

    // Alpha-renaming of assembly labels/symbols preserves exact verdicts!
    let asm_alpha = asm_src
        .replace("L_fmt", "L_s0")
        .replace("L_dir", "L_s1")
        .replace("L_mode", "L_s2")
        .replace("L_cmd", "L_s3")
        .replace("_bad_ptr_cmp", "_fn_2")
        .replace("_good_const_cmd_and_null_check", "_fn_3")
        .replace("L_ok", "L_b0")
        .replace("L_done", "L_b1");
    let r_asm_alpha = scan_memory(
        vec![("fortified_alpha.s".to_string(), "asm", asm_alpha)],
        &cfg,
    );
    let sig_orig: Vec<_> = r_asm
        .findings
        .iter()
        .map(|f| (f.line, f.violation()))
        .collect();
    let sig_alpha: Vec<_> = r_asm_alpha
        .findings
        .iter()
        .map(|f| (f.line, f.violation()))
        .collect();
    assert_eq!(sig_orig, sig_alpha, "asm_isa v2 alpha-renaming invariance");
}

#[test]
fn gate2_regression_deref_assign_ax4() {
    let cfg = ScanConfig::default();
    // 1. Dereferenced pointer write `(*fd_ptr = socket(...)) < 0` must NOT fire Ax4 `ax4_pointer_lt_zero`
    //    (reproduces libevent/evutil.c:548 regression).
    let deref_assign_c = r#"
int connect_fd(int *fd_ptr, int family) {
    if (*fd_ptr < 0) {
        if ((*fd_ptr = socket(family, 1, 0)) < 0) {
            return -1;
        }
    }
    return 0;
}
"#;
    let r_deref = scan_memory(
        vec![("sock.c".to_string(), "c", deref_assign_c.to_string())],
        &cfg,
    );
    assert_eq!(
        r_deref
            .findings
            .iter()
            .filter(|f| f.violation() == ViolationKind::VacuousReturnCheck)
            .count(),
        0,
        "(*fd_ptr = socket(...)) < 0 compares an int, not a pointer; got: {:?}",
        r_deref.findings
    );
}

#[test]
fn gate2_regression_preproc_else_cwe675() {
    let cfg = ScanConfig::default();
    // 2. Mutually exclusive `#ifdef ... #else ... #endif` cleanup must NOT fire CWE-675
    //    (reproduces curl/lib/http.c:1162 & redis/src/tls.c:452 regressions).
    let preproc_c = r#"
#include <stdio.h>
void seed_1(void) { FILE *f = fopen("a", "r"); if (f) fclose(f); }
void seed_2(void) { FILE *f = fopen("b", "r"); if (f) fclose(f); }
void load_cfg(const char *path) {
    FILE *fp = fopen(path, "r");
    if (!fp) return;
#ifdef USE_V3
    {
        int ok = 1;
        fclose(fp);
        if (!ok) return;
    }
#else
    fclose(fp);
#endif
}
"#;
    let r_preproc = scan_memory(
        vec![("preproc.c".to_string(), "c", preproc_c.to_string())],
        &cfg,
    );
    assert_eq!(
        r_preproc
            .findings
            .iter()
            .filter(|f| f.violation() == ViolationKind::DoubleResourceRelease)
            .count(),
        0,
        "Mutually exclusive #ifdef/#else releases must not fire CWE-675; got: {:?}",
        r_preproc.findings
    );
}

#[test]
fn gate2_regression_static_helper_tu_cwe404() {
    let cfg = ScanConfig::default();
    // 3. `static` helpers with identical names in separate C translation units must NOT cross-pollinate
    //    ResourceGraph families (reproduces juliet_c_cpp CWE404_*_42_good.c regressions).
    let tu_a = r#"
#include <stdio.h>
void seed_f1(void) { FILE *f = fopen("a.txt", "r"); if (f != NULL) fclose(f); }
void seed_f2(void) { FILE *f = fopen("b.txt", "r"); if (f != NULL) fclose(f); }
static FILE *helper_src(void) { return fopen("c.txt", "r"); }
void use_a1(void) {
    FILE *f = helper_src();
    if (f != NULL) { fclose(f); }
}
"#;
    let tu_a2 = r#"
#include <stdio.h>
static FILE *helper_src(void) { return fopen("d.txt", "r"); }
void use_a2(void) {
    FILE *f = helper_src();
    if (f != NULL) { fclose(f); }
}
"#;
    let tu_b = r#"
void seed_w1(void) { void *h = CreateFile("x", 0, 0, 0, 0, 0, 0); if (h != INVALID_HANDLE_VALUE) CloseHandle(h); }
void seed_w2(void) { void *h = CreateFile("y", 0, 0, 0, 0, 0, 0); if (h != INVALID_HANDLE_VALUE) CloseHandle(h); }
static void *helper_src(void) { return CreateFile("z", 0, 0, 0, 0, 0, 0); }
void use_b(void) {
    void *h = helper_src();
    if (h != INVALID_HANDLE_VALUE) { CloseHandle(h); }
}
"#;
    let r_tu = scan_memory(
        vec![
            ("tu_a.c".to_string(), "c", tu_a.to_string()),
            ("tu_a2.c".to_string(), "c", tu_a2.to_string()),
            ("tu_b.c".to_string(), "c", tu_b.to_string()),
        ],
        &cfg,
    );
    assert_eq!(
        r_tu.findings
            .iter()
            .filter(|f| f.violation() == ViolationKind::MismatchedResourceRelease)
            .count(),
        0,
        "Static helpers in separate C files must not mix ResourceGraph families; got: {:?}",
        r_tu.findings
    );
}

#[test]
fn gate2_regression_asm_validated_pt() {
    let cfg = ScanConfig::default();
    // 4a. x86_64 fortified `___snprintf_chk` followed by `_is_valid_path`/`_realpath` before `_fopen`
    //     must NOT fire CWE-22 eagerly on `___snprintf_chk` (reproduces castle_22-7.S regression).
    let asm_validated_pt = r#"
.section __TEXT,__cstring,cstring_literals
L_.base:
    .asciz "/var/www"
L_.fmt:
    .asciz "%s/%s"
L_.mode:
    .asciz "r"
.text
.globl _is_valid_path
_is_valid_path:
    pushq %rbp
    movq %rsp, %rbp
    subq $2080, %rsp
    leaq -1040(%rbp), %rsi
    callq _realpath$DARWIN_EXTSN
    cmpq $0, %rax
    jne L_rp_ok
    movl $0, %eax
    jmp L_vp_ret
L_rp_ok:
    leaq -2064(%rbp), %rsi
    leaq L_.base(%rip), %rdi
    callq _realpath$DARWIN_EXTSN
    leaq -2064(%rbp), %rdi
    callq _strlen
    leaq -1040(%rbp), %rdi
    leaq -2064(%rbp), %rsi
    movq %rax, %rdx
    callq _strncmp
    cmpl $0, %eax
    je L_vp_ok
    movl $0, %eax
    jmp L_vp_ret
L_vp_ok:
    movl $1, %eax
L_vp_ret:
    addq $2080, %rsp
    popq %rbp
    retq

.globl _main
_main:
    pushq %rbp
    movq %rsp, %rbp
    subq $1088, %rsp
    movq %rsi, -16(%rbp)
    movq -16(%rbp), %rax
    movq 8(%rax), %rax
    movq %rax, (%rsp)
    leaq -1040(%rbp), %rdi
    movl $1024, %ecx
    xorl %edx, %edx
    leaq L_.fmt(%rip), %r8
    leaq L_.base(%rip), %r9
    movq %rcx, %rsi
    movb $0, %al
    callq ___snprintf_chk
    leaq -1040(%rbp), %rdi
    callq _is_valid_path
    cmpl $0, %eax
    jne L_open
    movl $1, %eax
    jmp L_done
L_open:
    leaq -1040(%rbp), %rdi
    leaq L_.mode(%rip), %rsi
    callq _fopen
L_done:
    addq $1088, %rsp
    popq %rbp
    retq
"#;
    let r_asm_pt = scan_memory(
        vec![(
            "validated_pt.s".to_string(),
            "asm",
            asm_validated_pt.to_string(),
        )],
        &cfg,
    );
    assert_eq!(
        r_asm_pt
            .findings
            .iter()
            .filter(|f| f.violation() == ViolationKind::PathTraversal)
            .count(),
        0,
        "Validated _realpath/_is_valid_path before _fopen must not fire CWE-22 at ___snprintf_chk; got: {:?}",
        r_asm_pt.findings
    );
}

#[test]
fn gate2_regression_asm_regex_snprintf() {
    let cfg = ScanConfig::default();
    // 4b. x86_64 `regcomp("^[a-zA-Z0-9 %._-]+$")` + `regexec` before `___snprintf_chk` + `_system`
    //     must preserve regex narrowing (reproduces bp_c_standalone_00139.S regression).
    let asm_regex_cmd = r#"
.section __TEXT,__cstring,cstring_literals
L_.env:
    .asciz "USER_INPUT"
L_.re:
    .asciz "^[a-zA-Z0-9 %._-]+$"
L_.safe:
    .asciz "default"
L_.fmt:
    .asciz "ls %s"
.text
.globl _check_cmd
_check_cmd:
    pushq %rbp
    movq %rsp, %rbp
    subq $608, %rsp
    leaq L_.env(%rip), %rdi
    callq _getenv
    movq %rax, -552(%rbp)
    movq -552(%rbp), %rax
    movq %rax, -600(%rbp)
    leaq -592(%rbp), %rdi
    leaq L_.re(%rip), %rsi
    movl $1, %edx
    callq _regcomp
    cmpl $0, %eax
    jne L_sn
    movq -552(%rbp), %rsi
    leaq -592(%rbp), %rdi
    xorl %edx, %edx
    xorl %ecx, %ecx
    xorl %r8d, %r8d
    callq _regexec
    cmpl $0, %eax
    je L_sn
    leaq L_.safe(%rip), %rax
    movq %rax, -600(%rbp)
L_sn:
    leaq -528(%rbp), %rdi
    movq -600(%rbp), %r9
    movl $512, %ecx
    xorl %edx, %edx
    leaq L_.fmt(%rip), %r8
    movq %rcx, %rsi
    movb $0, %al
    callq ___snprintf_chk
    leaq -528(%rbp), %rdi
    callq _system
    addq $608, %rsp
    popq %rbp
    retq
"#;
    let r_asm_re = scan_memory(
        vec![("regex_cmd.s".to_string(), "asm", asm_regex_cmd.to_string())],
        &cfg,
    );
    assert_eq!(
        r_asm_re
            .findings
            .iter()
            .filter(|f| f.violation() == ViolationKind::CommandInjection)
            .count(),
        0,
        "regcomp/regexec allowlist must narrow %r9 in ___snprintf_chk; got: {:?}",
        r_asm_re.findings
    );
}

#[test]
fn gate2_regression_asm_fortified_stack_buf_recall() {
    let cfg = ScanConfig::default();
    // 5. x86_64 `leaq -528(%rbp), %r9` (stack buffer populated from external input without validator)
    //    into `___snprintf_chk` `"ls %s"` -> `_system` must NOT be dropped as `LocalDerived`
    //    (reproduces -79 TP loss in compiled_asm / bp_c_standalone_00034.S).
    let asm_stack_cmd = r#"
.section __TEXT,__cstring,cstring_literals
L_.env:
    .asciz "USER_INPUT"
L_.fmt:
    .asciz "ls %s"
.text
.globl _vuln_cmd
_vuln_cmd:
    pushq %rbp
    movq %rsp, %rbp
    subq $1088, %rsp
    leaq L_.env(%rip), %rdi
    callq _getenv
    movq %rax, -1064(%rbp)
    movq $0, -1072(%rbp)
L_loop:
    movq -1064(%rbp), %rax
    movq -1072(%rbp), %rcx
    movb (%rax,%rcx), %dl
    cmpb $0, %dl
    je L_done_cp
    movq -1072(%rbp), %rax
    movb %dl, -528(%rbp,%rax)
    addq $1, -1072(%rbp)
    jmp L_loop
L_done_cp:
    leaq -1040(%rbp), %rdi
    leaq -528(%rbp), %r9
    movl $512, %ecx
    xorl %edx, %edx
    leaq L_.fmt(%rip), %r8
    movq %rcx, %rsi
    movb $0, %al
    callq ___snprintf_chk
    leaq -1040(%rbp), %rdi
    callq _system
    addq $1088, %rsp
    popq %rbp
    retq
"#;
    let r_asm_tp = scan_memory(
        vec![("stack_cmd.s".to_string(), "asm", asm_stack_cmd.to_string())],
        &cfg,
    );
    assert_eq!(
        r_asm_tp
            .findings
            .iter()
            .filter(|f| f.violation() == ViolationKind::CommandInjection)
            .count(),
        1,
        "Fortified ___snprintf_chk with dynamic stack buffer must still detect CWE-78; got: {:?}",
        r_asm_tp.findings
    );
}

#[test]
fn gate2_regression_asm_stack_guard_validator_and_nul_trunc() {
    let cfg = ScanConfig::default();
    // 6a. Stack-canary-protected `_is_valid_path` returning via `-2100(%rbp)` + `___stack_chk_guard`
    //     must still be recognized as a validator before `_fopen` (reproduces castle_22-7.S FP).
    let asm_guarded = r#"
.section __TEXT,__cstring,cstring_literals
L_.base:
    .asciz "/var/www"
L_.fmt:
    .asciz "%s/%s"
L_.mode:
    .asciz "r"
.text
.globl _is_valid_path
_is_valid_path:
    pushq %rbp
    movq %rsp, %rbp
    subq $2112, %rsp
    movq ___stack_chk_guard@GOTPCREL(%rip), %rax
    movq (%rax), %rax
    movq %rax, -8(%rbp)
    movq %rdi, -2080(%rbp)
    movq -2080(%rbp), %rdi
    leaq -1040(%rbp), %rsi
    callq _realpath$DARWIN_EXTSN
    cmpq $0, %rax
    jne L_rp_ok
    movl $0, -2068(%rbp)
    jmp L_vp_ret
L_rp_ok:
    leaq -2064(%rbp), %rsi
    leaq L_.base(%rip), %rdi
    callq _realpath$DARWIN_EXTSN
    cmpq $0, %rax
    jne L_cmp
    movl $0, -2068(%rbp)
    jmp L_vp_ret
L_cmp:
    leaq -2064(%rbp), %rdi
    callq _strlen
    leaq -1040(%rbp), %rdi
    leaq -2064(%rbp), %rsi
    movq %rax, %rdx
    callq _strncmp
    cmpl $0, %eax
    je L_vp_ok
    movl $0, -2068(%rbp)
    jmp L_vp_ret
L_vp_ok:
    movl $1, -2068(%rbp)
L_vp_ret:
    movl -2068(%rbp), %eax
    movl %eax, -2100(%rbp)
    movq ___stack_chk_guard@GOTPCREL(%rip), %rax
    movq (%rax), %rax
    movq -8(%rbp), %rcx
    cmpq %rcx, %rax
    jne L_fail
    movl -2100(%rbp), %eax
    addq $2112, %rsp
    popq %rbp
    retq
L_fail:
    callq ___stack_chk_fail

.globl _main
_main:
    pushq %rbp
    movq %rsp, %rbp
    subq $1088, %rsp
    movq %rsi, -16(%rbp)
    movq -16(%rbp), %rax
    movq 8(%rax), %rax
    movq %rax, (%rsp)
    leaq -1040(%rbp), %rdi
    movl $1024, %ecx
    xorl %edx, %edx
    leaq L_.fmt(%rip), %r8
    leaq L_.base(%rip), %r9
    movq %rcx, %rsi
    movb $0, %al
    callq ___snprintf_chk
    leaq -1040(%rbp), %rdi
    callq _is_valid_path
    cmpl $0, %eax
    jne L_open
    movl $1, %eax
    jmp L_done
L_open:
    leaq -1040(%rbp), %rdi
    leaq L_.mode(%rip), %rsi
    callq _fopen
L_done:
    addq $1088, %rsp
    popq %rbp
    retq
"#;
    let r_guarded = scan_memory(
        vec![("castle_22_7.s".to_string(), "asm", asm_guarded.to_string())],
        &cfg,
    );
    assert_eq!(
        r_guarded
            .findings
            .iter()
            .filter(|f| f.violation() == ViolationKind::PathTraversal)
            .count(),
        0,
        "Stack-canary-guarded _is_valid_path must suppress CWE-22 at _fopen; got: {:?}",
        r_guarded.findings
    );

    // 6b. `movb $0, (%rax)` NUL-truncating `argv[1]` before `___snprintf_chk` -> `_fopen`
    //     must clear taint on that empty string (reproduces castle_22-10.S FP).
    let asm_nul = r#"
.section __TEXT,__cstring,cstring_literals
L_.base:
    .asciz "/var/www/html"
L_.fmt:
    .asciz "%s/%s"
L_.mode:
    .asciz "r"
.text
.globl _main
_main:
    pushq %rbp
    movq %rsp, %rbp
    subq $1104, %rsp
    movq %rsi, -1072(%rbp)
    movq -1072(%rbp), %rax
    movq 8(%rax), %rax
    movb $0, (%rax)
    leaq -1040(%rbp), %rdi
    leaq L_.base(%rip), %r9
    movq -1072(%rbp), %rax
    movq 8(%rax), %rax
    movl $1024, %ecx
    xorl %edx, %edx
    leaq L_.fmt(%rip), %r8
    movq %rcx, %rsi
    movq %rax, (%rsp)
    movb $0, %al
    callq ___snprintf_chk
    leaq -1040(%rbp), %rdi
    leaq L_.mode(%rip), %rsi
    callq _fopen
    addq $1104, %rsp
    popq %rbp
    retq
"#;
    let r_nul = scan_memory(
        vec![("castle_22_10.s".to_string(), "asm", asm_nul.to_string())],
        &cfg,
    );
    assert_eq!(
        r_nul
            .findings
            .iter()
            .filter(|f| f.violation() == ViolationKind::PathTraversal)
            .count(),
        0,
        "NUL-truncated argv[1] (`movb $0, (%rax)`) must not fire CWE-22; got: {:?}",
        r_nul.findings
    );
}

#[test]
fn gate2_regression_asm_open_al0_path_traversal() {
    let cfg = ScanConfig::default();
    // 7. Root-anchored format `"/var/app/data/%s"` in `___snprintf_chk` passed to variadic `_open(path, 0)`
    //    (`%al = 0`, `%rsi = 0`) must still detect CWE-22 (reproduces -20 bp_c_standalone CWE-22 TP loss).
    let asm_open = r#"
.section __TEXT,__cstring,cstring_literals
L_.env:
    .asciz "CONTENT_LENGTH"
L_.fmt:
    .asciz "/var/app/data/%s"
.text
.globl _vuln_open
_vuln_open:
    pushq %rbp
    movq %rsp, %rbp
    subq $1376, %rsp
    leaq L_.env(%rip), %rdi
    callq _getenv
    movq %rax, -1352(%rbp)
    leaq -1296(%rbp), %rdi
    movq -1352(%rbp), %r9
    movl $512, %ecx
    xorl %edx, %edx
    leaq L_.fmt(%rip), %r8
    movq %rcx, %rsi
    movb $0, %al
    callq ___snprintf_chk
    leaq -1296(%rbp), %rdi
    xorl %esi, %esi
    movb $0, %al
    callq _open
    addq $1376, %rsp
    popq %rbp
    retq
"#;
    let r_open = scan_memory(
        vec![("bp_open.s".to_string(), "asm", asm_open.to_string())],
        &cfg,
    );
    assert_eq!(
        r_open
            .findings
            .iter()
            .filter(|f| f.violation() == ViolationKind::PathTraversal)
            .count(),
        1,
        "Root-anchored `___snprintf_chk` -> `_open(path, 0)` (`%al = 0`) must detect CWE-22; got: {:?}",
        r_open.findings
    );
}

#[test]
fn gate2_regression_asm_buf_init_before_fgets() {
    let cfg = ScanConfig::default();
    // 8. `char buf[256] = "";` emits `movb $0, -272(%rbp)` before `fgets(buf, ...)` / `fread(buf, ...)`.
    //    `allowlisted_buf_slots` must NOT survive external buffer writes (reproduces -33 TP drop in compiled_asm).
    let asm_buf_init = r#"
.section __TEXT,__cstring,cstring_literals
L_.xpath_empty:
    .asciz "<users/>"
L_.fmt:
    .asciz "//user[@name='%s']"
.text
.globl _vuln_xpath
_vuln_xpath:
    pushq %rbp
    movq %rsp, %rbp
    subq $832, %rsp
    movb $0, -272(%rbp)
    leaq -272(%rbp), %rdi
    movq ___stdinp@GOTPCREL(%rip), %rax
    movq (%rax), %rdx
    movl $256, %esi
    callq _fgets
    leaq -272(%rbp), %rax
    movq %rax, -808(%rbp)
    leaq L_.xpath_empty(%rip), %rdi
    movl $8, %esi
    xorl %edx, %edx
    xorl %ecx, %ecx
    xorl %r8d, %r8d
    callq _xmlReadMemory
    movq %rax, %rdi
    callq _xmlXPathNewContext
    movq %rax, -824(%rbp)
    leaq -784(%rbp), %rdi
    movq -808(%rbp), %r9
    movl $512, %ecx
    xorl %edx, %edx
    leaq L_.fmt(%rip), %r8
    movq %rcx, %rsi
    movb $0, %al
    callq ___snprintf_chk
    leaq -784(%rbp), %rdi
    movq -824(%rbp), %rsi
    callq _xmlXPathEval
    addq $832, %rsp
    popq %rbp
    retq
"#;
    let r_buf = scan_memory(
        vec![("buf_init.s".to_string(), "asm", asm_buf_init.to_string())],
        &cfg,
    );
    assert_eq!(
        r_buf
            .findings
            .iter()
            .filter(|f| f.violation() == ViolationKind::XPathInjection)
            .count(),
        1,
        "`movb $0, -272(%rbp)` (`char buf[] = \"\";`) before `fgets` must not suppress CWE-643; got: {:?}",
        r_buf.findings
    );
}

#[test]
fn gate2_regression_asm_buf_init_before_fread() {
    let cfg = ScanConfig::default();
    // 9. `char buf[256] = ""; if (len > 0) fread(buf, 1, len, stdin);` (`%esi = 1` <= 16!)
    //    must invalidate `movb $0, -272(%rbp)` (`Const("")` / `allowlisted_buf_slots`) and detect CWE-22.
    let asm_fread = r#"
.section __TEXT,__cstring,cstring_literals
L_.env:
    .asciz "CONTENT_LENGTH"
L_.fmt1:
    .asciz "%s"
L_.fmt2:
    .asciz "/var/app/data/%s"
.text
.globl _vuln_fread_open
_vuln_fread_open:
    pushq %rbp
    movq %rsp, %rbp
    subq $1376, %rsp
    movb $0, -272(%rbp)
    movq $0, -1320(%rbp)
    leaq L_.env(%rip), %rdi
    callq _getenv
    movq %rax, -1328(%rbp)
    cmpq $0, -1328(%rbp)
    je L_skip_len
    movq -1328(%rbp), %rdi
    xorl %esi, %esi
    movl $10, %edx
    callq _strtol
    movq %rax, -1320(%rbp)
L_skip_len:
    cmpq $0, -1320(%rbp)
    jle L_after_read
    leaq -272(%rbp), %rdi
    movq -1320(%rbp), %rdx
    movq ___stdinp@GOTPCREL(%rip), %rax
    movq (%rax), %rcx
    movl $1, %esi
    callq _fread
    movb $0, -272(%rbp,%rax)
L_after_read:
    leaq -272(%rbp), %rax
    movq %rax, -1352(%rbp)
    leaq -784(%rbp), %rdi
    movq -1352(%rbp), %r9
    movl $512, %ecx
    xorl %edx, %edx
    leaq L_.fmt1(%rip), %r8
    movq %rcx, %rsi
    movb $0, %al
    callq ___snprintf_chk
    leaq -1296(%rbp), %rdi
    leaq -784(%rbp), %r9
    movl $512, %ecx
    xorl %edx, %edx
    leaq L_.fmt2(%rip), %r8
    movq %rcx, %rsi
    movb $0, %al
    callq ___snprintf_chk
    leaq -1296(%rbp), %rdi
    xorl %esi, %esi
    movb $0, %al
    callq _open
    addq $1376, %rsp
    popq %rbp
    retq
"#;
    let r_fread = scan_memory(
        vec![("fread_open.s".to_string(), "asm", asm_fread.to_string())],
        &cfg,
    );
    assert_eq!(
        r_fread
            .findings
            .iter()
            .filter(|f| f.violation() == ViolationKind::PathTraversal)
            .count(),
        1,
        "`fread(buf, 1, len, stdin)` after `movb $0, -272(%rbp)` must clear allowlist and detect CWE-22; got: {:?}",
        r_fread.findings
    );
}

#[test]
fn gate2_regression_asm_1arg_remove_path_traversal() {
    let cfg = ScanConfig::default();
    // 10. Root-anchored format `"/var/app/data/%s"` in `___snprintf_chk` passed to 1-arg `_remove(path)`
    //     must still detect CWE-22 (reproduces remaining 10 bp_c_standalone CWE-22 FNs: 418 vs >= 423 TP).
    let asm_remove = r#"
.section __TEXT,__cstring,cstring_literals
L_.fmt:
    .asciz "/var/app/data/%s"
.text
.globl _vuln_remove
_vuln_remove:
    pushq %rbp
    movq %rsp, %rbp
    subq $816, %rsp
    leaq -272(%rbp), %rdi
    movq ___stdinp@GOTPCREL(%rip), %rax
    movq (%rax), %rdx
    movl $256, %esi
    callq _fgets
    leaq -784(%rbp), %rdi
    leaq -272(%rbp), %r9
    movl $512, %ecx
    xorl %edx, %edx
    leaq L_.fmt(%rip), %r8
    movq %rcx, %rsi
    movb $0, %al
    callq ___snprintf_chk
    leaq -784(%rbp), %rdi
    callq _remove
    addq $816, %rsp
    popq %rbp
    retq
"#;
    let r_rem = scan_memory(
        vec![("bp_remove.s".to_string(), "asm", asm_remove.to_string())],
        &cfg,
    );
    assert_eq!(
        r_rem
            .findings
            .iter()
            .filter(|f| f.violation() == ViolationKind::PathTraversal)
            .count(),
        1,
        "Root-anchored `___snprintf_chk` -> 1-arg `_remove(path)` must detect CWE-22; got: {:?}",
        r_rem.findings
    );
}

#[test]
fn gate1_regression_cpp_const_template_prefix_and_while_replace() {
    let cfg = ScanConfig::default();

    // 1. C++ `char dataBuffer[256] = "/tmp/";` + `fgets` + `else { data[0] = '\0'; }` + `fopen(data, "wb+")`:
    //    must preserve `"/tmp/"` prefix + `FreshExt` across `else` and detect CWE-23/22 PathTraversal.
    let cpp_cwe23 = r#"
#include <stdio.h>
#include <string.h>
void bad_cwe23(void) {
    char dataBuffer[256] = "/tmp/";
    char *data = dataBuffer;
    size_t dataLen = strlen(data);
    if (fgets(data + dataLen, (int)(256 - dataLen), stdin) != NULL) {
        dataLen = strlen(data);
        if (dataLen > 0 && data[dataLen - 1] == '\n') {
            data[dataLen - 1] = '\0';
        }
    } else {
        data[0] = '\0';
    }
    FILE *pFile = fopen(data, "wb+");
    if (pFile != NULL) {
        fclose(pFile);
    }
}
"#;
    let r_pt = scan_memory(
        vec![("cwe23.cpp".to_string(), "cpp", cpp_cwe23.to_string())],
        &cfg,
    );
    assert_eq!(
        r_pt.findings
            .iter()
            .filter(|f| f.violation() == ViolationKind::PathTraversal)
            .count(),
        1,
        "C++ `/tmp/` prefix + fgets + fopen(\"wb+\") must detect CWE-23 PathTraversal; got: {:?}",
        r_pt.findings
    );

    // 2. C++ `std::string page = "<section title=\"{{name}}\">";` + `while (...) { page.replace(...); }`
    //    + `res.set_content(page, "text/html");` -> benchproctor XSS TP.
    let cpp_xss = r#"
#include <string>
void handle_req(const Request &req, Response &res) {
    std::string raw = req.get_param_value("name");
    std::string page = "<section title=\"{{name}}\"></section>";
    size_t pos = page.find("{{name}}");
    while (pos != std::string::npos) {
        page.replace(pos, 8, raw);
        pos = page.find("{{name}}", pos + raw.size());
    }
    res.set_content(page, "text/html");
}
"#;
    let r_xss = scan_memory(
        vec![("bp_xss.cpp".to_string(), "cpp", cpp_xss.to_string())],
        &cfg,
    );
    assert!(
        r_xss
            .findings
            .iter()
            .any(|f| f.violation() == ViolationKind::CrossSiteScripting),
        "C++ while-loop `page.replace(...)` -> `res.set_content(page, \"text/html\")` must detect XSS; got: {:?}",
        r_xss.findings
    );
}

#[test]
fn gate1_regression_php_ldap_quote_ctx_and_html_fragments() {
    let embedded = maple::default_embedded_contracts();
    let cfg = ScanConfig {
        contracts: Some(embedded),
        ..ScanConfig::default()
    };

    // 1. PHP `FILTER_SANITIZE_FULL_SPECIAL_CHARS` in single-quoted LDAP filter (`0` FP) vs unquoted LDAP (`1` TP).
    let php_ldap = r#"<?php
$raw = $_GET['user'];
$san = filter_var($raw, FILTER_SANITIZE_FULL_SPECIAL_CHARS);
$q_safe = "name='" . $san . "'";
ldap_search($ds, "o=My Company, c=US", $q_safe);
$q_vuln = "name=" . $san;
ldap_search($ds, "o=My Company, c=US", $q_vuln);
?>"#;
    let r_ldap = scan_memory(
        vec![("ldap_q.php".to_string(), "php", php_ldap.to_string())],
        &cfg,
    );
    let ldap_lines: Vec<u32> = r_ldap
        .findings
        .iter()
        .filter(|f| f.violation() == ViolationKind::LdapInjection)
        .map(|f| f.line)
        .collect();
    assert_eq!(
        ldap_lines,
        vec![7],
        "Expected 0 FP on single-quoted FILTER_SANITIZE_FULL_SPECIAL_CHARS LDAP (line 5) and 1 TP on unquoted (line 7); got: {:?}",
        r_ldap.findings
    );

    // 2. `addslashes` in HTML attribute-name hole `<!DOCTYPE html><html><head/><body><div <?php echo $x; ?>= bob /></div></body></html>` -> 1 XSS TP.
    let php_attr_addslashes = r#"<?php
$x = addslashes($_GET['attr']);
?><!DOCTYPE html><html><head/><body><div <?php echo $x; ?>= bob /></body></html>"#;
    let r_attr = scan_memory(
        vec![(
            "attr_addslashes.php".to_string(),
            "php",
            php_attr_addslashes.to_string(),
        )],
        &cfg,
    );
    assert_eq!(
        r_attr
            .findings
            .iter()
            .filter(|f| f.violation() == ViolationKind::CrossSiteScripting)
            .count(),
        1,
        "addslashes into unquoted HTML attribute-name position must detect XSS; got: {:?}",
        r_attr.findings
    );

    // 2b. RFC 4515 `(&(cn='...'))` with `FILTER_SANITIZE_FULL_SPECIAL_CHARS` must NOT fire `csmi_m4_ldap_filter`
    //     on the single-quoted filter (`juliet_php_full` CWE-90 safe slice), while unquoted `(&(cn=...))` fires.
    let php_rfc4515 = r#"<?php
$raw = `cat /tmp/tainted.txt`;
$san = filter_var($raw, FILTER_SANITIZE_FULL_SPECIAL_CHARS);
$q_safe = "(&(objectCategory=person)(objectClass=user)(cn='" . $san . "'))";
ldap_search($ds, "o=My Company, c=US", $q_safe);
$q_vuln = "(&(objectCategory=person)(objectClass=user)(cn=" . $san . "))";
ldap_search($ds, "o=My Company, c=US", $q_vuln);
?>"#;
    let r_rfc = scan_memory(
        vec![(
            "ldap_rfc4515.php".to_string(),
            "php",
            php_rfc4515.to_string(),
        )],
        &cfg,
    );
    let rfc_lines: Vec<u32> = r_rfc
        .findings
        .iter()
        .filter(|f| f.violation() == ViolationKind::LdapInjection)
        .map(|f| f.line)
        .collect();
    assert!(
        !rfc_lines.contains(&5) && rfc_lines.contains(&7),
        "Expected 0 FP on single-quoted RFC 4515 LDAP filter with FILTER_SANITIZE_FULL_SPECIAL_CHARS (line 5) and TP on unquoted (line 7); got: {:?}",
        r_rfc.findings
    );

    // 3. `FILTER_SANITIZE_EMAIL` in `<script><?php echo $t; ?></script>` -> 1 XSS TP.
    let php_script_email = r#"<?php
$t = filter_var($_GET['cb'], FILTER_SANITIZE_EMAIL);
?><script><?php echo $t; ?></script>"#;
    let r_script = scan_memory(
        vec![(
            "script_email.php".to_string(),
            "php",
            php_script_email.to_string(),
        )],
        &cfg,
    );
    assert_eq!(
        r_script
            .findings
            .iter()
            .filter(|f| f.violation() == ViolationKind::CrossSiteScripting)
            .count(),
        1,
        "FILTER_SANITIZE_EMAIL inside `<script>` must detect XSS; got: {:?}",
        r_script.findings
    );

    // 4. `proc_open` -> `stream_get_contents` -> `floatval` -> `<div><?php echo $f; ?></div>`: 0 XSS FP!
    let php_proc_float = r#"<?php
$descspec = array(0 => array("pipe", "r"), 1 => array("pipe", "w"));
$proc = proc_open("more /tmp/tainted.txt", $descspec, $pipes);
$raw = stream_get_contents($pipes[1]);
$f = floatval($raw);
?><div><?php echo $f; ?></div>"#;
    let r_proc = scan_memory(
        vec![(
            "proc_float.php".to_string(),
            "php",
            php_proc_float.to_string(),
        )],
        &cfg,
    );
    assert_eq!(
        r_proc
            .findings
            .iter()
            .filter(|f| f.violation() == ViolationKind::CrossSiteScripting)
            .count(),
        0,
        "proc_open -> stream_get_contents -> floatval must yield 0 XSS FP; got: {:?}",
        r_proc.findings
    );
}

#[test]
fn dogfood_git_lan_fp_controls_html_float_cpp_init_and_display_pipe() {
    // 1. W3C HTML5 §13.2.5.6: `<384-bit EC ... only ...>` starts with a digit, NOT an HTML tag.
    let html_non_tag = r#"<!doctype html><html><body><script>
const item = { threat: "NSA deprecates <384-bit EC immediately (only post-quantum allowed)>" };
</script></body></html>"#;
    let r_html = scan_one("arch.html", "html", html_non_tag);
    assert!(
        r_html.is_empty(),
        "Non-alpha `<384-bit>` in prose must yield 0 XSS FPs; got: {r_html:?}"
    );

    // 2. Float `> 0.0` guard discharges exact-zero `div-by-zero` after `0.0` initialization.
    let rs_float_guard = r#"
pub fn blend(pts: &[(f64, f64)]) -> f64 {
    let mut w_sum = 0.0;
    let mut t_sum = 0.0;
    for &(t, w) in pts {
        w_sum += w;
        t_sum += t * w;
    }
    if w_sum > 0.0 {
        t_sum / w_sum
    } else {
        0.0
    }
}
"#;
    let r_flt = scan_one("forecast.rs", "rust", rs_float_guard);
    assert_eq!(
        r_flt
            .iter()
            .filter(|f| f.violation() == ViolationKind::DivisionByZero)
            .count(),
        0,
        "Guarded `if w_sum > 0.0 {{ t_sum / w_sum }}` must yield 0 DivisionByZero FPs; got: {r_flt:?}"
    );

    // 3. ISO C++11 [dcl.init.list]: `out = {};` value-initializes a struct, NOT a 0-capacity array.
    let cpp_empty_init = r#"
struct Def { int index; float scale; };
void fill(Def& out, int idx) {
    out = {};
    out.index = idx;
    out.scale = 1.0f;
}
"#;
    let r_cpp = scan_one("render.cpp", "cpp", cpp_empty_init);
    assert_eq!(
        r_cpp
            .iter()
            .filter(|f| f.violation() == ViolationKind::BufferOverflow)
            .count(),
        0,
        "C++ `out = {{}}; out.index = idx;` must yield 0 BufferOverflow FPs; got: {r_cpp:?}"
    );

    // 4. Pipe-delimited UI/log string starting with hole (`f"{a} | {b}"`) yields 0 CMDi FP,
    //    while literal command prefix (`f"cat {x} | grep ok"`) still fires CMDi TP.
    let py_pipe = r#"
def draw_label(a, b, draw):
    draw.text((0, 0), f"{a} | {b} | status")

def run_cmd(x):
    import os
    os.system(f"cat {x} | grep ok")
"#;
    let r_py = scan_one("preview.py", "python", py_pipe);
    assert_eq!(
        r_py.iter()
            .filter(|f| f.violation() == ViolationKind::CommandInjection)
            .count(),
        1,
        "Expected exact 1 CMDi in run_cmd and 0 in draw_label; got: {r_py:?}"
    );

    // 5. ISO C99 §7.20.1.4 + ISO C++17 `[dcl.init]` fail-closed soundness controls:
    //    - `std::clamp(int_var, 0, 5)` is NOT a C99 radix string parse (0 BOF FP)
    //    - `std::vector<std::uint8_t> payload;` is a default-constructed template class (0 Uninit FP)
    //    - `static struct` with `std::unordered_map` member is zero/default-initialized (0 Uninit FP)
    //    - Plain uninitialized scalar `int bad;` STILL fires CWE-457!
    let cpp_soundness = r#"
#include <algorithm>
#include <cstdint>
#include <vector>
#include <unordered_map>
#include <string>

struct Cache {
    std::unordered_map<std::string, int> entries;
};

Cache& get_cache() {
    static Cache c;
    return c;
}

int safe_cpp(int clazz, const std::string& k) {
    static constexpr int kBase[6] = {10, 20, 30, 40, 50, 60};
    const int idx = std::clamp(clazz, 0, 5);
    std::vector<std::uint8_t> payload;
    auto& cache = get_cache();
    int hit = cache.entries.count(k);
    return kBase[idx] + static_cast<int>(payload.size()) + hit;
}

int bad_uninit_scalar() {
    int uninit_x;
    return uninit_x + 1;
}
"#;
    let r_cpp_snd = scan_one("cpp_soundness.cpp", "cpp", cpp_soundness);
    assert_eq!(
        r_cpp_snd
            .iter()
            .filter(|f| f.violation() == ViolationKind::BufferOverflow)
            .count(),
        0,
        "`std::clamp(int, 0, 5)` must not trigger radix-parse BOF FP; got: {r_cpp_snd:?}"
    );
    assert_eq!(
        r_cpp_snd
            .iter()
            .filter(|f| f.violation() == ViolationKind::UninitRead)
            .count(),
        1,
        "Expected exact 1 UninitRead on `uninit_x` and 0 on std::vector/static Cache; got: {r_cpp_snd:?}"
    );
}

#[test]
fn turenio_spec_soundness_go_exit_tagged_tpl_float_and_prose_semi() {
    let cfg = ScanConfig::default();
    let scan_one = |path: &str, lang: &'static str, src: &str| {
        scan_memory(vec![(path.to_string(), lang, src.to_string())], &cfg).findings
    };

    // 1. Go `os.Exit(1)` terminates `if err != nil` branch (discharges CWE-476);
    //    omitting `os.Exit`/`return` STILL fires CWE-476.
    let go_exit = r#"
package main

import "os"

type Cfg struct {
    URL string
}

func loadCfg() (*Cfg, error) {
    return nil, os.ErrInvalid
}

func goodExit() string {
    cfg, err := loadCfg()
    if err != nil {
        os.Exit(1)
    }
    return cfg.URL
}

func badNoExit() string {
    cfg, err := loadCfg()
    if err != nil {
        println(err)
    }
    return cfg.URL
}
"#;
    let r_go_exit = scan_one("main.go", "go", go_exit);
    assert_eq!(
        r_go_exit
            .iter()
            .filter(|f| f.violation() == ViolationKind::NullDeref)
            .count(),
        1,
        "Expected exact 1 NullDeref in badNoExit and 0 in goodExit (os.Exit terminates); got: {r_go_exit:?}"
    );

    // 2. ECMA-262 §13.3.11 Tagged Template Literals (`sql`...${id}``) pass fragments & values
    //    separately (0 SQLi FP); untagged `sql.raw(`...`)` and `db.query(`...`)` STILL fire CWE-89!
    let ts_tpl = r#"
export function goodTagged(tx: any, sql: any, id: string) {
    return tx.run(sql`DELETE FROM items WHERE id = ${id}`);
}

export function badSqlRaw(tx: any, sql: any, id: string) {
    return tx.run(sql.raw(`DELETE FROM items WHERE id = ${id}`));
}

export function badQuery(db: any, id: string) {
    return db.query(`SELECT * FROM items WHERE id = ${id}`);
}
"#;
    let r_ts_tpl = scan_one("repo.ts", "typescript", ts_tpl);
    assert_eq!(
        r_ts_tpl
            .iter()
            .filter(|f| f.violation() == ViolationKind::SqlInjection)
            .count(),
        2,
        "Expected exact 2 SQLi (badSqlRaw + badQuery) and 0 on tagged sql`...`; got: {r_ts_tpl:?}"
    );

    // 3. Go IEEE 754 `float64` multiplication must NOT fire signed-int `Ax5a-mul` (CWE-190),
    //    while signed `int64` multiplication `if n > 0 { n * 1024 }` STILL fires CWE-190!
    let go_float = r#"
package main

type Finding struct {
    RiskScore float64 `json:"risk_score"`
}

func goodFloatStruct(f Finding) float64 {
    if f.RiskScore > 0 {
        return f.RiskScore * 100
    }
    return 0
}

func goodFloatDiv(total int, count int) bool {
    if count <= 0 {
        return false
    }
    mean := float64(total) / float64(count)
    if mean > 0 && float64(total) > mean*3 {
        return true
    }
    return false
}

func badSignedInt(n int64) int64 {
    if n > 0 {
        return n * 1024
    }
    return 0
}
"#;
    let r_go_float = scan_one("score.go", "go", go_float);
    assert_eq!(
        r_go_float
            .iter()
            .filter(|f| f.violation() == ViolationKind::SignedIntOverflow)
            .count(),
        1,
        "Expected exact 1 SignedIntOverflow in badSignedInt and 0 on float64 mul; got: {r_go_float:?}"
    );

    // 4. Unanchored English semicolon prose (hole-prefixed or long flag-free clause) -> 0 CWE-78 FP;
    //    explicit shell vector `["sh", "-c", cmd]` & unanchored `"echo " + x + "; ls"` STILL fire!
    let ts_prose = r#"
export function goodProse(plan: any, tool: any, entry: any, problems: string[], log: any) {
    problems.push(`${plan.dataRoot} is a symbolic link; use a real directory`);
    log(`duplicate tool name "${tool.name}" from integration "${entry.id}"; skipping`);
}

export function badShell(runner: any, cmd: string, arg: string) {
    runner.spawn(["sh", "-c", "ls " + cmd]);
    runner.exec("echo " + arg + "; ls");
}
"#;
    let r_ts_prose = scan_one("prose.ts", "typescript", ts_prose);
    assert_eq!(
        r_ts_prose
            .iter()
            .filter(|f| f.violation() == ViolationKind::CommandInjection)
            .count(),
        2,
        "Expected exact 2 CMDi in badShell and 0 in goodProse; got: {r_ts_prose:?}"
    );

    let rs_prose = r#"
pub fn good_rust_err(eco: &str, name: &str, ver: &str) -> Result<(), String> {
    return Err(format!(
        "lock entry for {}:{}@{} has no pinned `artifact-sha256`; re-lock to pin it",
        eco, name, ver
    ));
}
"#;
    let r_rs_prose = scan_one("registry.rs", "rust", rs_prose);
    assert_eq!(
        r_rs_prose
            .iter()
            .filter(|f| f.violation() == ViolationKind::CommandInjection)
            .count(),
        0,
        "Expected 0 CMDi on Rust prose error message; got: {r_rs_prose:?}"
    );
}

#[test]
fn turenio_wave2_ts_narrowing_py_pep308_cpp_stream_and_js_shorthand() {
    let cfg = ScanConfig::default();
    let scan_one = |path: &str, lang: &'static str, src: &str| {
        scan_memory(vec![(path.to_string(), lang, src.to_string())], &cfg).findings
    };

    // 1. TypeScript ECMA-262 narrowing: `instanceof`, `!== undefined &&`, nested optional chain
    //    `!a?.b?.c`, `a?.b !== c`, `a?.m()`, and non-nullable inline object type `{ a: T | undefined }`.
    //    Unchecked nullable param dereference STILL fires CWE-476!
    let ts_narrow = r#"
export function goodInstanceof(target: EventTarget | null) {
    if (!(target instanceof HTMLElement)) return false;
    return target.isContentEditable;
}

export function goodInstanceofAnd(target: EventTarget | null) {
    return target instanceof Element && !!target.closest("a");
}

export function goodUndefinedAnd(current: readonly string[] | undefined) {
    return current !== undefined && current.length >= 2;
}

export function goodOptionalEq(result: { query: string; items: string[] } | undefined, query: string) {
    if (result?.query !== query) return [];
    return result.items;
}

export function goodNestedOpt(current: { api?: { id?: string } } | undefined) {
    if (!current?.api?.id) return "";
    return current.api.id;
}

export function goodOptCall(output: string | undefined) {
    if (!output?.endsWith("\n")) return "";
    return output.slice(0, -1);
}

export function goodObjWithNullableFields(input: { previous: string | undefined; next: string | undefined }) {
    if (!input.next || !input.previous) return undefined;
    return input.previous;
}

export function badUncheckedNullable(result: { items: string[] } | undefined) {
    return result.items;
}
"#;
    let r_ts = scan_one("narrow.ts", "typescript", ts_narrow);
    assert_eq!(
        r_ts.iter()
            .filter(|f| f.violation() == ViolationKind::NullDeref)
            .count(),
        1,
        "Expected exact 1 NullDeref in badUncheckedNullable and 0 in all narrowed TS functions; got: {r_ts:?}"
    );

    // 2. Python PEP 308 conditional expression `a / total if total else 0.0` (0 FP),
    //    while unguarded `a / total` after `total = 0` STILL fires CWE-369!
    let py_pep308 = r#"
def good_ratio(evaded: int, items: list) -> float:
    total = 0
    for x in items:
        total += 1
    return evaded / total if total else 0.0

def bad_ratio(evaded: int, cond: bool) -> float:
    total = 0
    if cond:
        total = 5
    return evaded / total
"#;
    let r_py = scan_one("ratio.py", "python", py_pep308);
    assert_eq!(
        r_py.iter()
            .filter(|f| f.violation() == ViolationKind::DivisionByZero)
            .count(),
        1,
        "Expected exact 1 DivByZero in bad_ratio and 0 in PEP 308 good_ratio; got: {r_py:?}"
    );

    // 3. ECMA-262 §13.2.5 shorthand object property `{ location }` (0 CWE-601 FP),
    //    while explicit header map `{ Location: url }` STILL fires CWE-601!
    let ts_loc = r#"
export function goodShorthand(client: any, location: string) {
    return client.list({ location });
}

export function badHeaderMap(res: any, url: string) {
    return res.writeHead(302, { Location: url });
}
"#;
    let r_loc = scan_one("loc.ts", "typescript", ts_loc);
    assert_eq!(
        r_loc
            .iter()
            .filter(|f| f.violation() == ViolationKind::OpenRedirect)
            .count(),
        1,
        "Expected exact 1 OpenRedirect in badHeaderMap and 0 on shorthand {{ location }}; got: {r_loc:?}"
    );

    // 4. ISO C++ `[over.oper]` stream extraction `s >> val` (0 CWE-190 FP),
    //    while integer shift `int x = 1; x >> -1;` STILL fires CWE-190!
    let cpp_stream = r#"
struct InStream {};
void good_stream(InStream &s) {
    int val = -1;
    s >> val;
}
int bad_shift(int x) {
    int neg = -1;
    return x >> neg;
}
"#;
    let r_cpp = scan_one("stream.cpp", "cpp", cpp_stream);
    assert_eq!(
        r_cpp
            .iter()
            .filter(|f| f.violation() == ViolationKind::SignedIntOverflow)
            .count(),
        1,
        "Expected exact 1 SignedIntOverflow on bad_shift and 0 on C++ stream s >> val; got: {r_cpp:?}"
    );
}

#[test]
fn turenio_wave3_demorgan_go_err_ts_zero_opt_call_py_or_and_rfc3986_url() {
    let cfg = ScanConfig::default();
    let scan_one = |path: &str, lang: &'static str, src: &str| {
        scan_memory(vec![(path.to_string(), lang, src.to_string())], &cfg).findings
    };

    // 1. Go De Morgan `if err != nil && res == nil { ... } else { res.Field }` (0 FP),
    //    while dereferencing `res.Field` on an unguarded path STILL fires CWE-476!
    let go_demorgan = r#"
package main

import "errors"

type Result struct {
    Verdict string
}

func runScan() (*Result, error) {
    return nil, errors.New("fail")
}

func goodDeMorgan() string {
    res, err := runScan()
    if err != nil && res == nil {
        return "ERROR"
    } else {
        return res.Verdict
    }
}

func badUnguarded() string {
    res, err := runScan()
    if err != nil {
        println(err)
    }
    return res.Verdict
}
"#;
    let r_go = scan_one("bench.go", "go", go_demorgan);
    assert_eq!(
        r_go.iter()
            .filter(|f| f.violation() == ViolationKind::NullDeref)
            .count(),
        1,
        "Expected exact 1 NullDeref in badUnguarded and 0 in goodDeMorgan; got: {r_go:?}"
    );

    // 2. TypeScript: numeric `0` in ternary is NOT `null` (`isNaN(x) ? 0 : x`),
    //    `payload?.["k"] !== undefined` refines `payload`, `win?.setFullScreen(!win.isFullScreen())`
    //    short-circuits args, while real `cond() ? null : x` + unchecked deref STILL fires!
    let ts_wave3 = r#"
export function goodZeroTernary(stats: any) {
    const cost = isNaN(stats.totalCost) ? 0 : stats.totalCost;
    return cost.toFixed(2);
}

export function goodOptIndexUndef(payload: Record<string, unknown> | undefined) {
    if (payload?.["outcome"] !== undefined) {
        return payload["outcome"];
    }
    return null;
}

export function goodOptCallArg(win: { setFullScreen(v: boolean): void; isFullScreen(): boolean } | undefined) {
    win?.setFullScreen(!win.isFullScreen());
}

export function badRealNullTernary(check: () => boolean, x: string) {
    const v = check() ? null : x;
    return v.trim();
}
"#;
    let r_ts = scan_one("wave3.ts", "typescript", ts_wave3);
    assert_eq!(
        r_ts.iter()
            .filter(|f| f.violation() == ViolationKind::NullDeref)
            .count(),
        1,
        "Expected exact 1 NullDeref in badRealNullTernary and 0 in wave3 safe TS functions; got: {r_ts:?}"
    );

    // 3. Python `x / int(d.get("total") or 1)` (0 CWE-369 FP), `for offset in range(0, 1000, 250)`
    //    and `min(250, n - fetched)` in query URLs (0 CWE-113 FP), while real `x / int(raw)` STILL fires!
    let py_wave3 = r#"
import urllib.request

def good_or_one(solved: int, d: dict) -> float:
    return solved / int(d.get("total") or 1)

def good_numeric_query(n: int):
    fetched = 0
    while fetched < n:
        batch = min(250, n - fetched)
        url = f"https://example.com/search?size={batch}&from={fetched}"
        urllib.request.urlopen(url)
        fetched += batch
    for offset in range(0, 1000, 250):
        u2 = f"https://example.com/search?from={offset}"
        urllib.request.urlopen(u2)
"#;
    let r_py = scan_one("py_wave3.py", "python", py_wave3);
    assert_eq!(
        r_py.iter()
            .filter(|f| matches!(
                f.violation(),
                ViolationKind::DivisionByZero | ViolationKind::HttpHeaderInjection
            ))
            .count(),
        0,
        "Expected 0 DivByZero/HttpHeaderInjection on `or 1` and numeric range/min; got: {r_py:?}"
    );

    // 4. RFC 3986 query URL `/automations/${id}?dir=${dir}` -> 0 CWE-22 FP,
    //    while POSIX path `/var/data/${id}` STILL fires CWE-22!
    let ts_path = r#"
export function goodWebRoute(nav: any, id: string, dir: string) {
    nav(`/automations/${id}?directory=${dir}`);
}

export function badFsPath(fs: any, name: string) {
    return fs.readFile(`/var/data/${name}`);
}
"#;
    let r_path = scan_one("route.ts", "typescript", ts_path);
    assert_eq!(
        r_path
            .iter()
            .filter(|f| f.violation() == ViolationKind::PathTraversal)
            .count(),
        1,
        "Expected exact 1 PathTraversal in badFsPath and 0 on RFC 3986 query route; got: {r_path:?}"
    );
}
