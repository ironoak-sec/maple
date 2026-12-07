//! Maple V2 End-to-End Test Suite.
//!
//! Verifies all 4 mathematical primitives (Dataflow+Grammar, Typestate,
//! Value/Interval, Posture/IaC), SARIF 2.1.0 output, `.ioq` custom rules,
//! CLI smoke tests, and parallel determinism across BOTH true-positive
//! exploit/bypass cases AND provably-safe true-negative cases.

use std::fs;
use std::path::Path;
use std::process::Command;

use maple::engine::detect_language;
use maple::sarif::{format_json, format_sarif, format_text};
use maple::{RulePack, ScanConfig, ScanReport, Scanner, Severity};

fn scan_one(path: &str, lang: &'static str, src: &str) -> ScanReport {
    Scanner::new(ScanConfig::default())
        .scan_in_memory(&[(path.to_string(), lang, src.to_string())])
        .expect("scan_in_memory succeeds")
}

fn scan_many(files: &[(&str, &'static str, &str)], config: ScanConfig) -> ScanReport {
    let owned: Vec<(String, &'static str, String)> = files
        .iter()
        .map(|(p, l, s)| ((*p).to_string(), *l, (*s).to_string()))
        .collect();
    Scanner::new(config)
        .scan_in_memory(&owned)
        .expect("scan_in_memory succeeds")
}

fn has_rule(report: &ScanReport, rule_id: &str) -> bool {
    report.findings.iter().any(|f| f.rule_id == rule_id)
}

// =============================================================================
// Primitive #1: Dataflow + Grammar
// =============================================================================

#[test]
fn primitive1_sqli_raw_parameterized_and_php_escape_context() {
    // TP: Python raw f-string SQLi
    let vuln_py = r#"
def search(request):
    uid = request.args["id"]
    sql = f"SELECT * FROM users WHERE id = '{uid}'"
    cursor.execute(sql)
"#;
    let r_vuln = scan_one("app.py", "python", vuln_py);
    assert!(
        has_rule(&r_vuln, "maple/sqli"),
        "raw f-string SQLi must fire"
    );
    assert!(r_vuln.stats.secondary_verified >= 1);

    // TN: Python parameterized query
    let safe_py = r#"
def search_safe(request):
    uid = request.args["id"]
    cursor.execute("SELECT * FROM users WHERE id = %s", (uid,))
"#;
    let r_safe = scan_one("app.py", "python", safe_py);
    assert!(
        !has_rule(&r_safe, "maple/sqli"),
        "parameterized query must not fire SQLi: {:?}",
        r_safe.findings
    );

    // TN: PHP mysqli_real_escape_string inside single quotes -> SQL Differential AST Invariant
    let php_quoted = r#"<?php
function q_safe($conn) {
    $u = $_GET['id'];
    $e = mysqli_real_escape_string($conn, $u);
    mysqli_query($conn, "SELECT * FROM users WHERE name = '" . $e . "'");
}
"#;
    let r_php_safe = scan_one("q_safe.php", "php", php_quoted);
    assert!(
        !has_rule(&r_php_safe, "maple/sqli"),
        "quoted mysqli_real_escape_string must be suppressed by SQL prover: {:?}",
        r_php_safe.findings
    );
    assert!(r_php_safe.stats.secondary_suppressed >= 1);

    // TP (Adversarial Bypass): PHP mysqli_real_escape_string in UNQUOTED numeric slot MUST FIRE!
    let php_unquoted = r#"<?php
function q_bypass($conn) {
    $u = $_GET['id'];
    $e = mysqli_real_escape_string($conn, $u);
    mysqli_query($conn, "SELECT * FROM users WHERE id = " . $e);
}
"#;
    let r_php_bypass = scan_one("q_bad.php", "php", php_unquoted);
    assert!(
        has_rule(&r_php_bypass, "maple/sqli"),
        "unquoted mysqli_real_escape_string bypass MUST fire SQLi!"
    );
    assert!(r_php_bypass.stats.secondary_verified >= 1);
}

#[test]
fn primitive1_cmdi_shell_argv_and_shlex_quote() {
    // TP: os.system shell command injection
    let vuln = r#"
def run_cmd(request):
    host = request.args["host"]
    os.system("ping -c 1 " + host)
"#;
    let r_vuln = scan_one("cmd.py", "python", vuln);
    assert!(has_rule(&r_vuln, "maple/cmdi"), "os.system CMDi must fire");

    // TP (Adversarial Bypass): subprocess.run with shell interpreter `sh -c` MUST FIRE!
    let shell_bypass = r#"
def run_sh_c(request):
    host = request.args["host"]
    subprocess.run(["sh", "-c", "ping " + host])
"#;
    assert!(
        has_rule(&scan_one("cmd_sh.py", "python", shell_bypass), "maple/cmdi"),
        "subprocess.run(['sh', '-c', ...]) bypass MUST fire CMDi!"
    );

    // TN: subprocess.run with constant binary argv list (no shell=True)
    let safe_argv = r#"
def run_argv(request):
    target = request.args["dir"]
    subprocess.run(["ls", target])
"#;
    let r_argv = scan_one("cmd_argv.py", "python", safe_argv);
    assert!(
        !has_rule(&r_argv, "maple/cmdi"),
        "constant-binary argv subprocess.run must be safe: {:?}",
        r_argv.findings
    );

    // TN: shlex.quote clears HAZ_CMDI
    let safe_shlex = r#"
def run_quoted(request):
    host = request.args["host"]
    os.system("ping -c 1 " + shlex.quote(host))
"#;
    let r_shlex = scan_one("cmd_shlex.py", "python", safe_shlex);
    assert!(
        !has_rule(&r_shlex, "maple/cmdi"),
        "shlex.quote must neutralize CMDi: {:?}",
        r_shlex.findings
    );
}

#[test]
fn primitive1_xss_raw_escaped_and_wrong_slot_href_bypass() {
    // TP: raw HTML concatenation into response sink
    let vuln = r#"
def greet(request):
    name = request.args["name"]
    return make_response(f"<h1>Hello {name}</h1>")
"#;
    let r_vuln = scan_one("views.py", "python", vuln);
    assert!(has_rule(&r_vuln, "maple/xss"), "raw HTML XSS must fire");

    // TN: html.escape in plain HTML text context
    let safe = r#"
def greet_safe(request):
    name = request.args["name"]
    safe_name = html.escape(name)
    return make_response(f"<h1>Hello {safe_name}</h1>")
"#;
    let r_safe = scan_one("views_safe.py", "python", safe);
    assert!(
        !has_rule(&r_safe, "maple/xss"),
        "html.escape in plain text must be safe: {:?}",
        r_safe.findings
    );

    // TP (Adversarial Bypass): html.escape inside <a href="..."> allows `javascript:` URI!
    let href_bypass = r#"
def link_bypass(request):
    url = request.args["url"]
    escaped = html.escape(url)
    return make_response(f'<a href="{escaped}">Click</a>')
"#;
    let r_bypass = scan_one("views_href.py", "python", href_bypass);
    assert!(
        has_rule(&r_bypass, "maple/xss"),
        "<a href=\"html.escape(x)\"> wrong-slot XSS bypass MUST fire!"
    );
    assert!(r_bypass.stats.secondary_verified >= 1);
}

#[test]
fn primitive1_path_traversal_safe_containment_and_bypasses() {
    // TP: raw base + user into open()
    let vuln = r#"
def download(request):
    fname = request.args["file"]
    return open("/var/uploads/" + fname)
"#;
    let r_vuln = scan_one("files.py", "python", vuln);
    assert!(
        has_rule(&r_vuln, "maple/path-traversal"),
        "raw path concatenation must fire Path Traversal"
    );

    // TN: realpath + strict trailing separator prefix guard
    let safe = r#"
def download_safe(request):
    fname = request.args["file"]
    canon = os.path.realpath("/var/uploads/" + fname)
    if canon.startswith("/var/uploads/"):
        return open(canon)
"#;
    let r_safe = scan_one("files_safe.py", "python", safe);
    assert!(
        !has_rule(&r_safe, "maple/path-traversal"),
        "realpath + trailing-slash prefix guard must be safe: {:?}",
        r_safe.findings
    );

    // TP (Adversarial Bypasses): root "/" and missing trailing slash "/var/uploads" MUST FIRE!
    for bad_prefix in ["/", "/var/uploads"] {
        let bypass = format!(
            r#"
def download_bypass(request):
    fname = request.args["file"]
    canon = os.path.realpath("/var/uploads/" + fname)
    if canon.startswith("{bad_prefix}"):
        return open(canon)
"#
        );
        let r_bad = scan_one("files_bad.py", "python", &bypass);
        assert!(
            has_rule(&r_bad, "maple/path-traversal"),
            "weak prefix `{bad_prefix}` bypass MUST still fire Path Traversal!"
        );
    }
}

#[test]
fn primitive1_ssrf_and_open_redirect_origin_prover() {
    // TP: direct SSRF
    let ssrf_vuln = r#"
def fetch(request):
    url = request.args["url"]
    return requests.get(url)
"#;
    assert!(has_rule(
        &scan_one("ssrf.py", "python", ssrf_vuln),
        "maple/ssrf"
    ));

    // TP (Adversarial Bypass): host-slot SSRF (`https://{host}/api`) MUST FIRE!
    let ssrf_host = r#"
def fetch_host(request):
    host = request.args["host"]
    return requests.get("https://" + host + "/api")
"#;
    assert!(
        has_rule(&scan_one("ssrf_host.py", "python", ssrf_host), "maple/ssrf"),
        "attacker-controlled host slot SSRF MUST fire!"
    );

    // TN: SSRF with fixed origin and alphanumeric-validated path segment
    let ssrf_safe = r#"
def fetch_safe(request):
    item = request.args["id"]
    if not re.fullmatch(r"[a-zA-Z0-9_-]+", item):
        return None
    return requests.get("https://api.example.com/v1/items/" + item)
"#;
    let r_ssrf_safe = scan_one("ssrf_safe.py", "python", ssrf_safe);
    assert!(
        !has_rule(&r_ssrf_safe, "maple/ssrf"),
        "origin-invariant fixed-host path segment must be safe: {:?}",
        r_ssrf_safe.findings
    );

    // TP: Open Redirect with tainted target
    let redir_vuln = r#"
def go(request):
    next_url = request.args["next"]
    return redirect(next_url)
"#;
    assert!(has_rule(
        &scan_one("redir.py", "python", redir_vuln),
        "maple/open-redirect"
    ));

    // TN: Open Redirect confined to fixed origin with safe alphanumeric query param
    let redir_safe = r#"
def go_safe(request):
    tab = request.args["tab"]
    if not re.fullmatch(r"[a-z0-9]+", tab):
        return None
    return redirect("https://app.example.com/dashboard?tab=" + tab)
"#;
    let r_redir_safe = scan_one("redir_safe.py", "python", redir_safe);
    assert!(
        !has_rule(&r_redir_safe, "maple/open-redirect"),
        "origin-invariant redirect must be safe: {:?}",
        r_redir_safe.findings
    );
}

#[test]
fn primitive1_deser_xxe_ldapi_xpath_and_eval() {
    let py = r#"
def multi(request):
    raw = request.args["p"]
    pickle.loads(raw)
    eval(raw)
"#;
    let r_py = scan_one("multi.py", "python", py);
    assert!(has_rule(&r_py, "maple/unsafe-deserialization"));
    assert!(has_rule(&r_py, "maple/code-injection"));

    let java = r#"
class SearchController {
    void search(HttpServletRequest req, DirContext ctx, XPath xpath, Document doc) {
        String q = req.getParameter("q");
        ctx.search("ou=users", "(uid=" + q + ")", null);
        xpath.evaluate("//user[name='" + q + "']", doc);
    }
}
"#;
    let r_java = scan_one("SearchController.java", "java", java);
    assert!(has_rule(&r_java, "maple/ldapi"), "LDAPi must fire");
    assert!(has_rule(&r_java, "maple/xpathi"), "XPathi must fire");
}

#[test]
fn primitive1_cross_file_interprocedural_2hop_and_3hop_taint() {
    // 2-hop cross-file: api.py -> db.py
    let db_py = r#"
def db_exec(query):
    cursor.execute(query)
"#;
    let api_py = r#"
from db import db_exec

def handle(request):
    uid = request.args["uid"]
    db_exec("SELECT * FROM users WHERE id = " + uid)
"#;
    let r2 = scan_many(
        &[("db.py", "python", db_py), ("api.py", "python", api_py)],
        ScanConfig::default(),
    );
    assert!(
        has_rule(&r2, "maple/sqli"),
        "2-hop cross-file SQLi must fire: {:?}",
        r2.findings
    );
    assert!(r2.stats.cross_file_edges >= 1);
    let sqli_finding = r2
        .findings
        .iter()
        .find(|f| f.rule_id == "maple/sqli")
        .unwrap();
    assert!(
        !sqli_finding.trace.is_empty(),
        "inter-procedural finding must include trace steps"
    );

    // 3-hop cross-file: web.py -> service.py -> repo.py
    let repo_py = r#"
def run_sql(q):
    cursor.execute(q)
"#;
    let service_py = r#"
from repo import run_sql

def lookup_user(raw_id):
    run_sql(raw_id)
"#;
    let web_py = r#"
from service import lookup_user

def endpoint(request):
    u = request.args["u"]
    lookup_user("SELECT * FROM t WHERE id = " + u)
"#;
    let r3 = scan_many(
        &[
            ("repo.py", "python", repo_py),
            ("service.py", "python", service_py),
            ("web.py", "python", web_py),
        ],
        ScanConfig::default(),
    );
    assert!(
        has_rule(&r3, "maple/sqli"),
        "3-hop cross-file SQLi must fire: {:?}",
        r3.findings
    );
    assert!(r3.stats.cross_file_edges >= 2);
}

#[test]
fn primitive1_closures_and_containers() {
    // JS closure lifting: `[raw].map(x => eval(x))`
    let js_closure = r#"
function handle(req) {
    const code = req.query.code;
    [code].map(x => eval(x));
}
"#;
    let r_js = scan_one("cb.js", "javascript", js_closure);
    assert!(
        has_rule(&r_js, "maple/code-injection"),
        "lifted closure eval(x) must fire Code Injection: {:?}",
        r_js.findings
    );

    // Key-sensitive container: tainted key fires, clean key does NOT fire!
    let py_dict = r#"
def container_test(request):
    cfg = {}
    cfg["bad"] = request.args["cmd"]
    cfg["good"] = "echo ok"
    os.system(cfg["good"])
"#;
    let r_good = scan_one("dict_safe.py", "python", py_dict);
    assert!(
        !has_rule(&r_good, "maple/cmdi"),
        "key-sensitive clean key must not fire CMDi: {:?}",
        r_good.findings
    );

    let py_dict_bad = r#"
def container_bad(request):
    cfg = {}
    cfg["bad"] = request.args["cmd"]
    cfg["good"] = "echo ok"
    os.system(cfg["bad"])
"#;
    let r_bad = scan_one("dict_bad.py", "python", py_dict_bad);
    assert!(
        has_rule(&r_bad, "maple/cmdi"),
        "key-sensitive tainted key must fire CMDi"
    );
}

#[test]
fn primitive1_constant_template_xss_via_maple_verify() {
    // TN: auto-escaped `{{ name }}` in plain text
    let safe = r#"
def page_safe(request):
    name = request.args["name"]
    return render_template_string("<p>{{ name }}</p>", name=name)
"#;
    assert!(!has_rule(
        &scan_one("tpl_safe.py", "python", safe),
        "maple/xss"
    ));

    // TP: `{{ name | safe }}` raw filter bypass
    let raw_filter = r#"
def page_raw(request):
    name = request.args["name"]
    return render_template_string("<p>{{ name | safe }}</p>", name=name)
"#;
    assert!(has_rule(
        &scan_one("tpl_raw.py", "python", raw_filter),
        "maple/xss"
    ));

    // TP: `<a href="{{ url }}">` URL attribute bypass
    let href_tpl = r#"
def page_href(request):
    url = request.args["url"]
    return render_template_string('<a href="{{ url }}">go</a>', url=url)
"#;
    assert!(has_rule(
        &scan_one("tpl_href.py", "python", href_tpl),
        "maple/xss"
    ));
}

// =============================================================================
// Primitive #2: Typestate (Temporal)
// =============================================================================

#[test]
fn primitive2_java_xml_xxe_and_cookie_typestate() {
    // TP: unhardened DocumentBuilderFactory
    let xxe_bad = r#"
class XmlBad {
    void parse(String xml) {
        DocumentBuilderFactory dbf = DocumentBuilderFactory.newInstance();
        dbf.parse(xml);
    }
}
"#;
    assert!(has_rule(
        &scan_one("XmlBad.java", "java", xxe_bad),
        "maple/xxe"
    ));

    // TN: hardened DocumentBuilderFactory with disallow-doctype-decl
    let xxe_safe = r#"
class XmlSafe {
    void parse(String xml) {
        DocumentBuilderFactory dbf = DocumentBuilderFactory.newInstance();
        dbf.setFeature("http://apache.org/xml/features/disallow-doctype-decl", true);
        dbf.parse(xml);
    }
}
"#;
    let r_xxe_safe = scan_one("XmlSafe.java", "java", xxe_safe);
    assert!(
        !has_rule(&r_xxe_safe, "maple/xxe"),
        "hardened DocumentBuilderFactory must not fire XXE: {:?}",
        r_xxe_safe.findings
    );

    // TP: Cookie without setSecure(true)
    let cookie_bad = r#"
class CookieBad {
    void send(HttpServletResponse resp) {
        Cookie c = new Cookie("sid", "abc");
        resp.addCookie(c);
    }
}
"#;
    assert!(has_rule(
        &scan_one("CookieBad.java", "java", cookie_bad),
        "maple/insecure-cookie"
    ));

    // TN: Cookie with setSecure(true)
    let cookie_safe = r#"
class CookieSafe {
    void send(HttpServletResponse resp) {
        Cookie c = new Cookie("sid", "abc");
        c.setSecure(true);
        resp.addCookie(c);
    }
}
"#;
    let r_cookie_safe = scan_one("CookieSafe.java", "java", cookie_safe);
    assert!(
        !has_rule(&r_cookie_safe, "maple/insecure-cookie"),
        "secure cookie must not fire: {:?}",
        r_cookie_safe.findings
    );
}

#[test]
fn primitive2_c_uaf_double_free_invalid_offset_and_memory_leak() {
    let c_bugs = r#"
void bad_mem() {
    char *p = malloc(32);
    free(p);
    free(p);
    char x = *p;

    char *r = malloc(32);
    r = r + 4;
    free(r);

    char *leaked = malloc(64);
}
"#;
    let r_bugs = scan_one("mem_bugs.c", "c", c_bugs);
    assert!(
        has_rule(&r_bugs, "maple/use-after-free"),
        "UAF must fire: {:?}",
        r_bugs.findings
    );
    assert!(
        has_rule(&r_bugs, "maple/double-free"),
        "Double-Free must fire: {:?}",
        r_bugs.findings
    );
    assert!(
        has_rule(&r_bugs, "maple/invalid-free-offset"),
        "Invalid-Free-Offset must fire: {:?}",
        r_bugs.findings
    );
    assert!(
        has_rule(&r_bugs, "maple/memory-leak"),
        "Memory Leak must fire: {:?}",
        r_bugs.findings
    );

    // TN: clean malloc -> use -> free
    let c_safe = r#"
void clean_mem() {
    char *p = malloc(32);
    char x = *p;
    free(p);
}
"#;
    let r_safe = scan_one("mem_safe.c", "c", c_safe);
    assert!(!has_rule(&r_safe, "maple/use-after-free"));
    assert!(!has_rule(&r_safe, "maple/double-free"));
    assert!(!has_rule(&r_safe, "maple/invalid-free-offset"));
    assert!(
        !has_rule(&r_safe, "maple/memory-leak"),
        "properly freed pointer must not leak: {:?}",
        r_safe.findings
    );
}

// =============================================================================
// Primitive #3: Value / Interval
// =============================================================================

#[test]
fn primitive3_c_stack_oob_and_divide_by_zero() {
    // TP: constant stack OOB + divide-by-zero
    let c_bad = r#"
int main(int argc, char **argv) {
    char buf[16];
    buf[100] = 'a';
    int d = 0;
    int q = 100 / d;
    return q;
}
"#;
    let r_bad = scan_one("oob.c", "c", c_bad);
    assert!(
        has_rule(&r_bad, "maple/buffer-overflow"),
        "constant stack buffer OOB must fire: {:?}",
        r_bad.findings
    );
    assert!(
        has_rule(&r_bad, "maple/div-by-zero"),
        "integer divide-by-zero must fire: {:?}",
        r_bad.findings
    );

    // TP: tainted index stack OOB (without constant OOB)
    let c_tainted_oob = r#"
int main(int argc, char **argv) {
    char buf[16];
    int idx = atoi(argv[1]);
    buf[idx] = 'b';
    return 0;
}
"#;
    let r_tainted = scan_one("oob_tainted.c", "c", c_tainted_oob);
    assert!(
        has_rule(&r_tainted, "maple/buffer-overflow"),
        "tainted-index stack buffer OOB must fire: {:?}",
        r_tainted.findings
    );

    // TN: bounds-guarded tainted index must NOT fire OOB
    let c_guarded_oob = r#"
int main(int argc, char **argv) {
    char buf[16];
    int idx = atoi(argv[1]);
    if (idx < 16) {
        buf[idx] = 'b';
    }
    return 0;
}
"#;
    let r_guarded = scan_one("oob_guarded.c", "c", c_guarded_oob);
    assert!(
        !has_rule(&r_guarded, "maple/buffer-overflow"),
        "bounds-checked index must not fire OOB: {:?}",
        r_guarded.findings
    );

    // TN: in-bounds write + non-zero division
    let c_safe = r#"
int compute() {
    char buf[16];
    buf[4] = 'a';
    int q = 100 / 4;
    return q;
}
"#;
    let r_safe = scan_one("oob_safe.c", "c", c_safe);
    assert!(!has_rule(&r_safe, "maple/buffer-overflow"));
    assert!(!has_rule(&r_safe, "maple/div-by-zero"));
}

// =============================================================================
// Primitive #4: Posture, IaC, SARIF 2.1.0, .ioq, CLI & Parallel Determinism
// =============================================================================

#[test]
fn primitive4_posture_crypto_tls_and_secrets() {
    let py = r#"
def posture():
    api_key = "sk_live_9876543210abcdef"
    safe_placeholder = "changeme"
    h = hashlib.md5(b"data")
    r = random.random()
    requests.get("https://example.com", verify=False)
"#;
    let rep = scan_one("posture.py", "python", py);
    assert!(has_rule(&rep, "maple/hardcoded-secret"));
    assert_eq!(
        rep.findings
            .iter()
            .filter(|f| f.rule_id == "maple/hardcoded-secret")
            .count(),
        1,
        "placeholder secret must not fire"
    );
    assert!(has_rule(&rep, "maple/weak-hash"));
    assert!(has_rule(&rep, "maple/weak-prng"));
    assert!(has_rule(&rep, "maple/tls-bypass"));

    // Weak cipher / ECB mode (Java Cipher.getInstance)
    let java_cipher = r#"
class CryptoBad {
    void enc() {
        Cipher.getInstance("DES/ECB/PKCS5Padding");
    }
}
"#;
    assert!(has_rule(
        &scan_one("CryptoBad.java", "java", java_cipher),
        "maple/weak-cipher"
    ));

    // Test functions (annotated via @pytest.mark.*) MUST be skipped in SAST emission,
    // while unannotated functions merely named `test_*` MUST still be scanned (Law 5).
    let py_test = r#"
@pytest.mark.unit
def test_crypto():
    h = hashlib.md5(b"data")
"#;
    let rep_test = scan_one("test_crypto.py", "python", py_test);
    assert!(
        !has_rule(&rep_test, "maple/weak-hash"),
        "@pytest.mark.* test functions must not emit findings"
    );
    let py_non_test = r#"
def test_connection():
    h = hashlib.md5(b"data")
"#;
    assert!(
        has_rule(
            &scan_one("conn.py", "python", py_non_test),
            "maple/weak-hash"
        ),
        "unannotated function named test_* must still be scanned"
    );
}

#[test]
fn primitive4_iac_dockerfile_terraform_k8s_and_cdk() {
    let dockerfile = "FROM ubuntu:latest\nRUN curl -s https://example.com/install.sh | sh\n";
    let r_docker = scan_one("Dockerfile", "dockerfile", dockerfile);
    assert!(
        r_docker
            .findings
            .iter()
            .any(|f| f.pack == RulePack::Dockerfile),
        "Dockerfile rules must fire: {:?}",
        r_docker.findings
    );

    let tf = r#"
resource "aws_s3_bucket" "public_data" {
  bucket = "demo-bucket"
  acl    = "public-read"
}
"#;
    let r_tf = scan_one("main.tf", "hcl", tf);
    assert!(
        r_tf.findings.iter().any(|f| f.pack == RulePack::Iac),
        "Terraform IaC rules must fire: {:?}",
        r_tf.findings
    );

    let k8s = r#"
apiVersion: v1
kind: Pod
metadata:
  name: bad-pod
spec:
  containers:
    - name: app
      image: nginx:latest
      securityContext:
        privileged: true
"#;
    let r_k8s = scan_one("pod.yaml", "yaml", k8s);
    assert!(
        r_k8s.findings.iter().any(|f| f.pack == RulePack::Iac),
        "Kubernetes YAML IaC rules must fire: {:?}",
        r_k8s.findings
    );

    let cdk_ts = r#"
import * as s3 from 'aws-cdk-lib/aws-s3';
import { Stack } from 'aws-cdk-lib';

export class DemoStack extends Stack {
    constructor(scope: any, id: string) {
        super(scope, id);
        new s3.Bucket(this, 'BadBucket', {
            publicReadAccess: true,
        });
    }
}
"#;
    let r_cdk = scan_one("stack.ts", "typescript", cdk_ts);
    assert!(
        r_cdk.findings.iter().any(|f| f.pack == RulePack::AwsCdk),
        "AWS CDK v2 rules must fire: {:?}",
        r_cdk.findings
    );
}

#[test]
fn sarif_json_text_and_custom_ioq_rules() {
    let py = r#"
def bad(request):
    x = request.args["x"]
    return eval(x)
"#;
    let ioq_rule = r#"
rule no_eval:
    severity high
    message "Custom policy forbids eval() (CWE-95)"
    match call
    where callee_name == "eval"
"#;
    let cfg = ScanConfig {
        ioq_inline: vec![ioq_rule.to_string()],
        ..ScanConfig::default()
    };
    let report = scan_many(&[("app.py", "python", py)], cfg);
    assert!(has_rule(&report, "maple/code-injection"));
    assert!(
        has_rule(&report, "ioq/no_eval"),
        "custom .ioq rule must fire: {:?}",
        report.findings
    );

    let sarif = format_sarif(&report);
    assert!(sarif.contains("\"version\": \"2.1.0\""));
    assert!(sarif.contains("maple/code-injection"));
    assert!(sarif.contains("ioq/no_eval"));
    assert!(sarif.contains("CWE-95"));

    let json = format_json(&report);
    assert!(json.contains("\"findings\""));
    let text = format_text(&report);
    assert!(text.contains("maple/code-injection"));
}

#[test]
fn detect_language_covers_polyglot_and_tagless_php() {
    assert_eq!(
        detect_language(Path::new("app.py"), "x = 1"),
        Some("python")
    );
    assert_eq!(
        detect_language(Path::new("a.php"), "<?php echo 1;"),
        Some("php")
    );
    assert_eq!(
        detect_language(Path::new("a.php"), "function f() { return 1; }"),
        Some("php_only")
    );
    assert_eq!(
        detect_language(Path::new("Dockerfile"), "FROM alpine"),
        Some("dockerfile")
    );
    assert_eq!(
        detect_language(Path::new("infra.tf"), "resource \"a\" \"b\" {}"),
        Some("hcl")
    );
    assert_eq!(
        detect_language(Path::new("script"), "#!/usr/bin/env python3\nprint(1)\n"),
        Some("python")
    );
}

#[test]
fn cli_binary_smoke_and_parallel_determinism() {
    // Parallel determinism: 1 worker vs 4 workers must produce identical findings!
    let mut batch: Vec<(String, &'static str, String)> = Vec::new();
    for i in 0..24 {
        batch.push((
            format!("svc_{i:02}.py"),
            "python",
            format!(
                "def handler_{i}(request):\n    u = request.args['u']\n    cursor.execute(f'SELECT * FROM t WHERE id = {{u}}')\n"
            ),
        ));
    }
    let cfg_1 = ScanConfig {
        max_workers: 1,
        ..ScanConfig::default()
    };
    let cfg_4 = ScanConfig {
        max_workers: 4,
        ..ScanConfig::default()
    };
    let rep_1 = Scanner::new(cfg_1).scan_in_memory(&batch).expect("1w scan");
    let rep_4 = Scanner::new(cfg_4).scan_in_memory(&batch).expect("4w scan");
    assert_eq!(rep_1.findings.len(), 24);
    assert_eq!(
        rep_1.findings, rep_4.findings,
        "parallel scan must be strictly deterministic"
    );

    // CLI binary smoke test using a temporary directory
    let bin = env!("CARGO_BIN_EXE_maple");
    let ver = Command::new(bin)
        .arg("version")
        .output()
        .expect("run maple version");
    assert!(ver.status.success());
    assert!(String::from_utf8_lossy(&ver.stdout).contains("maple"));

    let rules = Command::new(bin)
        .args(["rules", "--format", "json"])
        .output()
        .expect("run maple rules");
    assert!(rules.status.success());
    assert!(String::from_utf8_lossy(&rules.stdout).contains("maple/sqli"));

    let tmp_dir = std::env::temp_dir().join(format!("maple_v2_cli_{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp_dir);
    fs::create_dir_all(&tmp_dir).expect("create temp dir");
    let sample = tmp_dir.join("vuln.py");
    fs::write(
        &sample,
        "def h(request):\n    u = request.args['u']\n    os.system('ls ' + u)\n",
    )
    .expect("write sample");

    let scan_out = Command::new(bin)
        .args([
            "scan",
            tmp_dir.to_str().unwrap(),
            "--format",
            "sarif",
            "--fail-on",
            "high",
        ])
        .output()
        .expect("run maple scan");
    let _ = fs::remove_dir_all(&tmp_dir);

    assert!(
        !scan_out.status.success(),
        "--fail-on high must exit non-zero on Critical CMDi"
    );
    let stdout = String::from_utf8_lossy(&scan_out.stdout);
    assert!(stdout.contains("\"version\": \"2.1.0\""));
    assert!(stdout.contains("maple/cmdi"));
    assert!(rep_1.exceeds_threshold(Severity::High));
}
