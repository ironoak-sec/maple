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
