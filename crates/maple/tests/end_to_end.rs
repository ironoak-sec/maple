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
    // TP: direct SSRF at the language stdlib network boundary
    let ssrf_vuln = r#"
import urllib.request
def fetch(request):
    url = request.args["url"]
    return urllib.request.urlopen(url)
"#;
    assert!(has_rule(
        &scan_one("ssrf.py", "python", ssrf_vuln),
        "maple/ssrf"
    ));

    // Known limitation: a bare variable passed to an unresolved opaque third-party call
    // without a URI template or library source cannot be proven to be a network sink.
    let ssrf_opaque = r#"
def fetch_opaque(request):
    url = request.args["url"]
    return opaque_client.get(url)
"#;
    assert!(!has_rule(
        &scan_one("ssrf_opaque.py", "python", ssrf_opaque),
        "maple/ssrf"
    ));

    // TP (Adversarial Bypass): host-slot SSRF (`https://{host}/api`) on an unknown client
    // MUST still fire via RFC-3986 URI-grammar inference with zero client name lists!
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
    if (idx >= 0 && idx < 16) {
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

// =============================================================================
// Primitive #1 Core Compiler & Prover Pass Tests (Theorems 1..5)
// =============================================================================

#[test]
fn theorem1_external_propagation_decoders_formatters_and_linker_neutralization() {
    // 1A + 1B: Python 2-arg `.get(key, default)` + `.strip().lower()` + `html.escape` into SQLi (must fire!)
    let py_vuln = r#"
import html
def search(request):
    term = html.escape(request.args.get("q", "").strip().lower())
    cursor.execute("SELECT * FROM users WHERE name LIKE '%" + term + "%'")
"#;
    assert!(
        has_rule(&scan_one("search.py", "python", py_vuln), "maple/sqli"),
        "html.escape after .get(k, '') and .strip().lower() MUST still fire SQLi"
    );

    // 1C: Reversible decoders restore ALL_INJECTION_HAZ + ALL charset after sanitization,
    // while decoding a constant string stays clean!
    let py_decode_bypass = r#"
import urllib.parse
def decode_bypass(request):
    raw = request.args.get("q", "")
    enc = urllib.parse.quote(raw)
    dec = urllib.parse.unquote_plus(enc)
    cursor.execute("SELECT * FROM t WHERE k = '" + dec + "'")
"#;
    assert!(
        has_rule(
            &scan_one("dec.py", "python", py_decode_bypass),
            "maple/sqli"
        ),
        "unquote_plus(quote(raw)) MUST restore SQLi hazard"
    );
    let py_decode_safe = r#"
import urllib.parse
def decode_const():
    dec = urllib.parse.unquote_plus("hello%20world")
    cursor.execute("SELECT * FROM t WHERE k = '" + dec + "'")
"#;
    assert!(
        !has_rule(
            &scan_one("dec_safe.py", "python", py_decode_safe),
            "maple/sqli"
        ),
        "unquote_plus on constant string MUST remain clean"
    );

    // 1D: Speculative merges neutralized when callee resolves internally to constant-returning helper,
    // AND pure predicates (`.is_empty()`, `.len()`) never propagate taint!
    let py_neutralized = r#"
def always_safe(x):
    return "fixed_const"

def handler(request):
    u = request.args.get("u", "")
    v = always_safe(u)
    cursor.execute("SELECT * FROM t WHERE k = '" + v + "'")
"#;
    assert!(
        !has_rule(&scan_one("neut.py", "python", py_neutralized), "maple/sqli"),
        "linker must neutralize speculative merges for resolved internal helper returning constant"
    );

    // 1A + Java StringBuilder + String.format + HashMap/ArrayList precision
    let java_sb_vuln = r#"
import javax.servlet.http.HttpServletRequest;
import javax.servlet.http.HttpServletResponse;
class SbVuln {
    public void doGet(HttpServletRequest req, HttpServletResponse resp) throws Exception {
        String u = req.getParameter("u").trim();
        StringBuilder sb = new StringBuilder("SELECT * FROM users WHERE name = '");
        sb.append(u).append("'");
        stmt.executeQuery(sb.toString());
    }
}
"#;
    assert!(
        has_rule(&scan_one("SbVuln.java", "java", java_sb_vuln), "maple/sqli"),
        "StringBuilder.append().toString() must propagate taint + SQL template"
    );

    let java_map_list_safe = r#"
import java.util.*;
import javax.servlet.http.*;
class ContainerSafe {
    public void doPost(HttpServletRequest req, HttpServletResponse resp) throws Exception {
        String p = req.getParameter("x");
        HashMap<String, String> m = new HashMap<String, String>();
        m.put("safe", "ok");
        m.put("bad", p);
        String bar = m.get("safe");
        List<String> lst = new ArrayList<String>();
        lst.add("a");
        lst.add(p);
        lst.add("b");
        lst.remove(0);
        String bar2 = lst.get(1);
        resp.getWriter().println(bar);
        resp.getWriter().println(bar2);
    }
}
"#;
    let rep_cs = scan_one("ContainerSafe.java", "java", java_map_list_safe);
    assert!(
        !has_rule(&rep_cs, "maple/xss"),
        "key-sensitive HashMap and element-sensitive ArrayList safe reads must not FP: {:?}",
        rep_cs.findings
    );
}

#[test]
fn theorem2_zero_catalog_embedded_sink_prover() {
    // Unknown C SQL wire wrapper: %s fires SQLi, %ld after strtol is safe!
    let c_vuln = r#"
#include <stdio.h>
extern int custom_wire_send(const char *sql);
int lookup(const char *user_key) {
    char buf[256];
    snprintf(buf, sizeof(buf), "SELECT value FROM kv WHERE k = '%s'", user_key);
    return custom_wire_send(buf);
}
"#;
    let rep_c_v = scan_one("wire.c", "c", c_vuln);
    assert!(
        has_rule(&rep_c_v, "maple/sqli"),
        "zero-catalog C snprintf SQL wrapper must fire SQLi: {:?}",
        rep_c_v.findings
    );
    assert!(rep_c_v.stats.secondary_verified >= 1);

    let c_safe = r#"
#include <stdio.h>
#include <stdlib.h>
extern int custom_wire_send(const char *sql);
int lookup_id(const char *raw_id) {
    char *end = NULL;
    long id = strtol(raw_id, &end, 10);
    if (end == raw_id || *end != '\0') return -1;
    char buf[128];
    snprintf(buf, sizeof(buf), "SELECT value FROM kv WHERE id = %ld", id);
    return custom_wire_send(buf);
}
"#;
    let rep_c_s = scan_one("wire_safe.c", "c", c_safe);
    assert!(
        rep_c_s.findings.is_empty(),
        "strtol + %ld C wrapper must be clean (no SQLi, no null-deref): {:?}",
        rep_c_s.findings
    );

    // Unknown Rust FFI SQL wrapper: format! + .as_ptr() fires, .parse::<u64>() is safe!
    let rs_vuln = r#"
unsafe extern "C" {
    fn raw_sql_bridge(sql_ptr: *const u8, sql_len: usize) -> i32;
}
pub fn revoke_token(user_token: &str) -> i32 {
    let q = format!("DELETE FROM sessions WHERE token = '{}'", user_token);
    unsafe { raw_sql_bridge(q.as_ptr(), q.len()) }
}
"#;
    assert!(
        has_rule(&scan_one("bridge.rs", "rust", rs_vuln), "maple/sqli"),
        "zero-catalog Rust FFI SQL wrapper must fire SQLi"
    );

    let rs_safe = r#"
unsafe extern "C" {
    fn raw_sql_bridge(sql_ptr: *const u8, sql_len: usize) -> i32;
}
pub fn revoke_id(raw_id: &str) -> i32 {
    let id: u64 = raw_id.parse().unwrap_or(0);
    let q = format!("DELETE FROM sessions WHERE id = {}", id);
    unsafe { raw_sql_bridge(q.as_ptr(), q.len()) }
}
"#;
    assert!(
        !has_rule(&scan_one("bridge_safe.rs", "rust", rs_safe), "maple/sqli"),
        "Rust numeric typed parse() into SQL wrapper must be safe"
    );

    // Adversarial bypass: `parse()` into `String` MUST STILL FIRE SQLi!
    let rs_parse_str_bypass = r#"
unsafe extern "C" {
    fn raw_sql_bridge(sql_ptr: *const u8, sql_len: usize) -> i32;
}
pub fn revoke_str(raw_tok: &str) -> i32 {
    let tok: String = raw_tok.parse().unwrap_or_default();
    let q = format!("DELETE FROM sessions WHERE token = '{}'", tok);
    unsafe { raw_sql_bridge(q.as_ptr(), q.len()) }
}
"#;
    assert!(
        has_rule(
            &scan_one("bridge_bypass.rs", "rust", rs_parse_str_bypass),
            "maple/sqli"
        ),
        "Rust parse() into String MUST NOT clear injection hazards"
    );
}

#[test]
fn theorem3_4_5_stdlib_sinks_crossfile_entrypoints_and_execve_builders() {
    // Theorem 3 + 4D: C# SqlCommand + CommandText field sink on uncalled public method
    let cs_vuln = r#"
using System.Data.SqlClient;
public class Repo {
    public void Find(SqlConnection conn, string userId) {
        var cmd = new SqlCommand("SELECT * FROM Orders WHERE UserId = '" + userId + "'", conn);
        cmd.ExecuteReader();
    }
}
"#;
    assert!(has_rule(
        &scan_one("Repo.cs", "csharp", cs_vuln),
        "maple/sqli"
    ));

    let cs_safe = r#"
using System.Data.SqlClient;
public class RepoSafe {
    public void Find(SqlConnection conn, string userId) {
        var cmd = new SqlCommand("SELECT * FROM Orders WHERE UserId = @uid", conn);
        cmd.Parameters.AddWithValue("@uid", userId);
        cmd.ExecuteReader();
    }
}
"#;
    assert!(!has_rule(
        &scan_one("RepoSafe.cs", "csharp", cs_safe),
        "maple/sqli"
    ));

    // Theorem 4: Same-directory sibling linking disambiguates colliding filenames across folders
    let files = [
        (
            "dir_a/routes.py",
            "python",
            "from service import lookup\ndef h(request):\n    return lookup(request.args.get('q', ''))\n",
        ),
        (
            "dir_a/service.py",
            "python",
            "def lookup(x):\n    cursor.execute(\"SELECT * FROM t WHERE k = '\" + x.strip() + \"'\")\n",
        ),
        (
            "dir_b/routes.py",
            "python",
            "from service import lookup\ndef h(request):\n    return lookup(request.args.get('q', ''))\n",
        ),
        (
            "dir_b/service.py",
            "python",
            "def lookup(x):\n    cursor.execute(\"SELECT * FROM t WHERE k = %s\", (x.strip(),))\n",
        ),
    ];
    let rep_multi = scan_many(&files, ScanConfig::default());
    assert!(
        rep_multi
            .findings
            .iter()
            .any(|f| f.rule_id == "maple/sqli" && f.location.path.starts_with("dir_a/")),
        "dir_a must fire SQLi: {:?}",
        rep_multi.findings
    );
    assert!(
        !rep_multi
            .findings
            .iter()
            .any(|f| f.location.path.starts_with("dir_b/")),
        "dir_b parameterized helper must NOT fire: {:?}",
        rep_multi.findings
    );

    // Theorem 5: Rust Command::new("sh").arg("-c").arg(cmd) fires CMDi; Command::new("ls").arg(x) is safe!
    let rs_cmd_vuln = r#"
use std::process::Command;
pub fn deploy(env_name: &str) {
    let cmd = format!("deploy-tool --env {}", env_name);
    let _ = Command::new("sh").arg("-c").arg(cmd).status();
}
"#;
    assert!(
        has_rule(&scan_one("deploy.rs", "rust", rs_cmd_vuln), "maple/cmdi"),
        "Command::new(\"sh\").arg(\"-c\").arg(cmd) must fire CMDi"
    );

    let rs_cmd_safe = r#"
use std::process::Command;
pub fn list_dir(name: &str) {
    let _ = Command::new("ls").arg("-la").arg(name).status();
}
"#;
    assert!(
        !has_rule(&scan_one("ls.rs", "rust", rs_cmd_safe), "maple/cmdi"),
        "Command::new(\"ls\").arg(name) direct execve must be safe"
    );

    // Theorem 5: Go exec.Command("sh", "-c", cmd) fires CMDi; exec.Command("ping", "-c", "1", host) is safe!
    let go_cmd_vuln = r#"
package app
import ("net/http"; "os/exec")
func Handler(w http.ResponseWriter, r *http.Request) {
    h := r.URL.Query().Get("host")
    _, _ = exec.Command("sh", "-c", "ping -c 1 " + h).CombinedOutput()
}
"#;
    assert!(has_rule(&scan_one("h.go", "go", go_cmd_vuln), "maple/cmdi"));

    let go_cmd_safe = r#"
package app
import ("net/http"; "os/exec")
func HandlerSafe(w http.ResponseWriter, r *http.Request) {
    h := r.URL.Query().Get("host")
    _, _ = exec.Command("ping", "-c", "1", "--", h).CombinedOutput()
}
"#;
    assert!(!has_rule(
        &scan_one("h_safe.go", "go", go_cmd_safe),
        "maple/cmdi"
    ));

    // Theorem 4D + Law 12 exact relational path confinement:
    // constant base + tainted rel is SAFE; tainted base + rel STILL FIRES Path Traversal!
    let rs_path_files = [
        (
            "p_safe/api.rs",
            "rust",
            "use crate::store::read_safe;\npub fn endpoint(rel: String) -> String { read_safe(\"/var/data\", &rel).unwrap_or_default() }\n",
        ),
        (
            "p_safe/store.rs",
            "rust",
            "use std::fs;\nuse std::path::Path;\npub fn read_safe(base: &str, rel: &str) -> std::io::Result<String> {\n    let root = fs::canonicalize(base)?;\n    let target = fs::canonicalize(Path::new(&root).join(rel))?;\n    if !target.starts_with(&root) { return Err(std::io::Error::other(\"escape\")); }\n    fs::read_to_string(target)\n}\n",
        ),
        (
            "p_bad/api.rs",
            "rust",
            "use crate::store::read_safe;\npub fn endpoint_bad(raw_base: String) -> String { read_safe(&raw_base, \"file.txt\").unwrap_or_default() }\n",
        ),
        (
            "p_bad/store.rs",
            "rust",
            "use std::fs;\nuse std::path::Path;\npub fn read_safe(base: &str, rel: &str) -> std::io::Result<String> {\n    let root = fs::canonicalize(base)?;\n    let target = fs::canonicalize(Path::new(&root).join(rel))?;\n    if !target.starts_with(&root) { return Err(std::io::Error::other(\"escape\")); }\n    fs::read_to_string(target)\n}\n",
        ),
    ];
    let rep_path = scan_many(&rs_path_files, ScanConfig::default());
    assert!(
        !rep_path
            .findings
            .iter()
            .any(|f| f.location.path.starts_with("p_safe/")),
        "const base + canonicalized Path::starts_with(&root) must be safe: {:?}",
        rep_path.findings
    );
    assert!(
        rep_path
            .findings
            .iter()
            .any(|f| f.rule_id == "maple/path-traversal" && f.location.path.starts_with("p_bad/")),
        "attacker-controlled base passed into confined helper MUST still fire Path Traversal (Law 12): {:?}",
        rep_path.findings
    );
}

#[test]
fn theorem6_const_folding_small_str_eval_dead_branches_and_single_byte_guards() {
    // TN: Dead-branch elimination via arithmetic & string constant folding
    let java_dead = r#"
class ConstFoldSafe {
    void doGet(HttpServletRequest req, Statement stmt) {
        String param = req.getParameter("q");
        int num = 7 * 42 - 200;
        String bar = (num > 200) ? param : "safe";
        stmt.executeQuery("SELECT * FROM users WHERE name = '" + bar + "'");
    }
}
"#;
    assert!(
        !has_rule(
            &scan_one("ConstFoldSafe.java", "java", java_dead),
            "maple/sqli"
        ),
        "dead tainted ternary branch must be folded away"
    );

    // TP: Constant folding selects the tainted branch -> MUST FIRE!
    let java_live = r#"
class ConstFoldVuln {
    void doGet(HttpServletRequest req, Statement stmt) {
        String param = req.getParameter("q");
        int num = 7 * 42;
        String bar = (num > 200) ? param : "safe";
        stmt.executeQuery("SELECT * FROM users WHERE name = '" + bar + "'");
    }
}
"#;
    assert!(
        has_rule(
            &scan_one("ConstFoldVuln.java", "java", java_live),
            "maple/sqli"
        ),
        "live tainted ternary branch must still fire SQLi"
    );

    // TN: Small-string micro-evaluator (`contains`, `charAt`, `substring`, `Base64`, `switch`)
    let java_str_safe = r#"
class StrEvalSafe {
    void doGet(HttpServletRequest req, Statement stmt) {
        String param = req.getParameter("q");
        String target = "This should never happen";
        String bar = target.contains("should") ? "safe" : param;
        String b64 = Base64.getEncoder().encodeToString("hello".getBytes());
        String dec = new String(Base64.getDecoder().decode(b64));
        if (!dec.equals("hello")) {
            bar = param;
        }
        String sw = "ABC";
        char c = sw.charAt(1);
        switch (c) {
            case 'A':
                bar = param;
                break;
            case 'B':
                bar = "const_ok";
                break;
            default:
                bar = param;
                break;
        }
        stmt.executeQuery("SELECT * FROM users WHERE name = '" + bar + "'");
    }
}
"#;
    assert!(
        !has_rule(
            &scan_one("StrEvalSafe.java", "java", java_str_safe),
            "maple/sqli"
        ),
        "constant string evaluator + constant switch folding must suppress FP"
    );

    // TP: Constant switch fallthrough into tainted arm MUST FIRE!
    let java_sw_fallthrough = r#"
class StrSwitchFallthrough {
    void doGet(HttpServletRequest req, Statement stmt) {
        String param = req.getParameter("q");
        String bar = "safe";
        switch ("ABC".charAt(0)) {
            case 'A':
            case 'B':
                bar = param;
                break;
            default:
                bar = "safe";
                break;
        }
        stmt.executeQuery("SELECT * FROM users WHERE name = '" + bar + "'");
    }
}
"#;
    assert!(
        has_rule(
            &scan_one("StrSwitchFallthrough.java", "java", java_sw_fallthrough),
            "maple/sqli"
        ),
        "constant switch fallthrough into tainted arm MUST fire SQLi"
    );

    // TP: Dynamic Base64 roundtrip on tainted input MUST STILL FIRE!
    let java_b64_vuln = r#"
class B64Vuln {
    void doGet(HttpServletRequest req, Statement stmt) {
        String param = req.getParameter("q");
        String enc = Base64.getEncoder().encodeToString(param.getBytes());
        String dec = new String(Base64.getDecoder().decode(enc));
        stmt.executeQuery("SELECT * FROM users WHERE name = '" + dec + "'");
    }
}
"#;
    assert!(
        has_rule(
            &scan_one("B64Vuln.java", "java", java_b64_vuln),
            "maple/sqli"
        ),
        "dynamic Base64 encode+decode roundtrip MUST still fire SQLi"
    );

    // TN: Python `"should" in "This should never happen"` constant fold
    let py_in_safe = r#"
def view(request):
    raw = request.args["q"]
    if "should" in "This should never happen":
        bar = "safe"
    else:
        bar = raw
    cursor.execute("SELECT * FROM t WHERE k = '" + bar + "'")
"#;
    assert!(
        !has_rule(&scan_one("in_safe.py", "python", py_in_safe), "maple/sqli"),
        "constant string `in` folding must prune dead tainted else branch"
    );

    // TN: Single-byte ASCII denylist guard suppresses single-quoted XPath
    let py_xpath_safe = r#"
def search(request, doc):
    bar = request.args["u"]
    if "'" in bar:
        return None
    return xpath.evaluate("//user[@name='" + bar + "']", doc)
"#;
    assert!(
        !has_rule(
            &scan_one("xp_safe.py", "python", py_xpath_safe),
            "maple/xpathi"
        ),
        "single-byte `'` denylist must prove single-quoted XPath invariant"
    );

    let java_xpath_idx_safe = r#"
class XPathSafe {
    void find(HttpServletRequest req, XPath xpath, Document doc) {
        String bar = req.getParameter("u");
        if (bar.indexOf('\'') != -1) {
            return;
        }
        xpath.evaluate("//user[@name='" + bar + "']", doc);
    }
}
"#;
    assert!(
        !has_rule(
            &scan_one("XPathSafe.java", "java", java_xpath_idx_safe),
            "maple/xpathi"
        ),
        "`indexOf('\\'') != -1` guard must prove single-quoted XPath invariant"
    );

    // TP (Adversarial Bypass): Unquoted XPath with `'` stripped MUST STILL FIRE!
    let py_xpath_unquoted = r#"
def search_unquoted(request, doc):
    bar = request.args["u"]
    if "'" in bar:
        return None
    return xpath.evaluate("//user[@id=" + bar + "]", doc)
"#;
    assert!(
        has_rule(
            &scan_one("xp_unq.py", "python", py_xpath_unquoted),
            "maple/xpathi"
        ),
        "unquoted XPath slot with `'` stripped MUST still fire XPathi!"
    );

    // TP (Adversarial Bypass): Double-quoted XPath with `'` stripped MUST STILL FIRE!
    let py_xpath_dq = r#"
def search_dq(request, doc):
    bar = request.args["u"]
    if "'" in bar:
        return None
    return xpath.evaluate('//user[@name="' + bar + '"]', doc)
"#;
    assert!(
        has_rule(&scan_one("xp_dq.py", "python", py_xpath_dq), "maple/xpathi"),
        "double-quoted XPath slot with `'` stripped MUST still fire XPathi!"
    );

    // TP (Adversarial Bypass — Law 7): Multi-byte `"../"` denylist MUST NOT clear Path Traversal!
    let py_path_multibyte = r#"
def read_file(request):
    bar = request.args["f"]
    if "../" in bar:
        return None
    return open("/var/uploads/" + bar)
"#;
    assert!(
        has_rule(
            &scan_one("path_mb.py", "python", py_path_multibyte),
            "maple/path-traversal"
        ),
        "multi-byte `../` denylist guard MUST NOT clear Path Traversal (Law 7)!"
    );
}

#[test]
fn theorem7_break_exit_cfg_joins_in_loops_and_switches() {
    // TP: Java cookie loop with `break` inside `if` must preserve `param` taint across loop exit!
    let java_cookie_loop = r#"
class CookieLoop {
    void doGet(HttpServletRequest req, Statement stmt) {
        Cookie[] cookies = req.getCookies();
        String param = "default";
        for (Cookie c : cookies) {
            if ("user".equals(c.getName())) {
                param = c.getValue();
                break;
            }
        }
        stmt.executeQuery("SELECT * FROM users WHERE name = '" + param + "'");
    }
}
"#;
    assert!(
        has_rule(
            &scan_one("CookieLoop.java", "java", java_cookie_loop),
            "maple/sqli"
        ),
        "break-exit in Java cookie loop must preserve taint to post-loop SQLi sink"
    );

    // TP: Dynamic switch where every arm ends with `break;` must keep post-switch code reachable!
    let java_dyn_switch = r#"
class DynSwitch {
    void doGet(HttpServletRequest req, Statement stmt) {
        String kind = req.getParameter("k");
        String param = req.getParameter("v");
        String bar = "safe";
        switch (kind) {
            case "a":
                bar = param;
                break;
            default:
                bar = "safe";
                break;
        }
        stmt.executeQuery("SELECT * FROM users WHERE name = '" + bar + "'");
    }
}
"#;
    assert!(
        has_rule(
            &scan_one("DynSwitch.java", "java", java_dyn_switch),
            "maple/sqli"
        ),
        "dynamic switch with break in all arms must wire break exits to join block"
    );
}

#[test]
fn theorem8_xml_typestate_hardening_propagation_and_python_sax_make_parser() {
    // TN: Java DocumentBuilderFactory hardened before newDocumentBuilder() -> 0 FP!
    let java_xxe_safe = r#"
class XmlHardened {
    void parseSafe(InputStream in) throws Exception {
        DocumentBuilderFactory dbf = DocumentBuilderFactory.newInstance();
        dbf.setFeature("http://apache.org/xml/features/disallow-doctype-decl", true);
        DocumentBuilder db = dbf.newDocumentBuilder();
        db.parse(in);
    }
}
"#;
    assert!(
        !has_rule(
            &scan_one("XmlHardened.java", "java", java_xxe_safe),
            "maple/xxe"
        ),
        "hardened DocumentBuilderFactory must propagate TS_XML_HARDENED to DocumentBuilder"
    );

    // TP (Adversarial Bypass): Conditional hardening MUST STILL FIRE XXE!
    let java_xxe_cond = r#"
class XmlCondBypass {
    void parseCond(InputStream in, boolean harden) throws Exception {
        DocumentBuilderFactory dbf = DocumentBuilderFactory.newInstance();
        if (harden) {
            dbf.setFeature("http://apache.org/xml/features/disallow-doctype-decl", true);
        }
        DocumentBuilder db = dbf.newDocumentBuilder();
        db.parse(in);
    }
}
"#;
    assert!(
        has_rule(
            &scan_one("XmlCondBypass.java", "java", java_xxe_cond),
            "maple/xxe"
        ),
        "conditional XXE hardening MUST still fire XXE via dual-lattice AND-join!"
    );

    // TN: Python xml.sax.make_parser() is default-safe in Python 3.7.1+
    let py_sax_safe = r#"
import xml.sax
import xml.dom.minidom

def parse_safe(request):
    data = request.args["xml"]
    parser = xml.sax.make_parser()
    return xml.dom.minidom.parseString(data, parser)
"#;
    assert!(
        !has_rule(&scan_one("sax_safe.py", "python", py_sax_safe), "maple/xxe"),
        "default Python xml.sax.make_parser() passed to minidom.parseString must be safe"
    );

    // TP (Adversarial Bypass): Python make_parser() + feature_external_ges=True MUST FIRE!
    let py_sax_vuln = r#"
import xml.sax
import xml.dom.minidom

def parse_vuln(request):
    data = request.args["xml"]
    parser = xml.sax.make_parser()
    parser.setFeature(xml.sax.handler.feature_external_ges, True)
    return xml.dom.minidom.parseString(data, parser)
"#;
    assert!(
        has_rule(&scan_one("sax_vuln.py", "python", py_sax_vuln), "maple/xxe"),
        "xml.sax.make_parser() with feature_external_ges=True MUST fire XXE!"
    );
}

#[test]
fn theorem9_pathlib_div_file_exists_runtime_exec_envp_and_index_sinks() {
    // TP: Python `pathlib.Path("/var/uploads") / fname` + `.exists()` fires Path Traversal (not div-by-zero!)
    let py_pathlib_vuln = r#"
import pathlib

def check_file(request):
    fname = request.args["f"]
    p = pathlib.Path("/var/uploads") / fname
    return p.exists()
"#;
    let r_pl = scan_one("pl_vuln.py", "python", py_pathlib_vuln);
    assert!(
        has_rule(&r_pl, "maple/path-traversal"),
        "pathlib.Path / tainted + .exists() MUST fire Path Traversal: {:?}",
        r_pl.findings
    );
    assert!(
        !has_rule(&r_pl, "maple/div-by-zero"),
        "pathlib.Path `/` must NOT be lowered as integer division: {:?}",
        r_pl.findings
    );

    // TN: Python `pathlib.Path("/var/uploads") / "readme.txt"` is constant clean
    let py_pathlib_safe = r#"
import pathlib

def check_safe():
    p = pathlib.Path("/var/uploads") / "readme.txt"
    return p.exists()
"#;
    assert!(
        !has_rule(
            &scan_one("pl_safe.py", "python", py_pathlib_safe),
            "maple/path-traversal"
        ),
        "constant pathlib.Path join must be safe"
    );

    // TP: Java `new File("/var/uploads/" + param).exists()` existence oracle MUST fire!
    let java_exists = r#"
class FileOracle {
    boolean check(HttpServletRequest req) {
        String name = req.getParameter("f");
        File f = new File("/var/uploads/" + name);
        return f.exists();
    }
}
"#;
    assert!(
        has_rule(
            &scan_one("FileOracle.java", "java", java_exists),
            "maple/path-traversal"
        ),
        "File.exists() on tainted path MUST fire Path Traversal (Law 9)"
    );

    // TP: Java `Runtime.getRuntime().exec(safeCmd, taintedEnvp)` MUST fire CMDi on envp!
    let java_rt_envp = r#"
class RtEnvp {
    void run(HttpServletRequest req) throws Exception {
        String bar = req.getParameter("env");
        Runtime r = Runtime.getRuntime();
        r.exec(new String[]{"echo", "hello"}, new String[]{bar});
    }
}
"#;
    assert!(
        has_rule(&scan_one("RtEnvp.java", "java", java_rt_envp), "maple/cmdi"),
        "Runtime.exec with tainted envp (arg 1) MUST fire CMDi"
    );

    // TP: Python `flask.session[bar] = '12345'` index-key trust boundary MUST fire!
    let py_sess_key = r#"
def store_key(request):
    bar = request.args["k"]
    flask.session[bar] = "12345"
"#;
    assert!(
        has_rule(
            &scan_one("sess_key.py", "python", py_sess_key),
            "maple/trust-boundary"
        ),
        "tainted key in flask.session[bar] = const MUST fire Trust Boundary"
    );
}

#[test]
fn theorem10_ts_crossfile_async_await_template_sqli() {
    let controller = r#"
import express, { Request, Response } from "express";
import { fetchOrderByCode } from "./service";

const app = express();

export async function handleOrder(req: Request, res: Response) {
  const code = String(req.query.code || "");
  const rows = await fetchOrderByCode(code);
  res.json(rows);
}

app.get("/orders", handleOrder);
export default app;
"#;
    let service = r#"
import { executeRaw } from "./repo";

export async function fetchOrderByCode(code: string) {
  const cleaned = code.trim();
  return executeRaw(cleaned);
}
"#;
    let repo_vuln = r#"
import { Pool } from "pg";

const pool = new Pool();

export async function executeRaw(filterCode: string) {
  const sql = `SELECT * FROM orders WHERE order_code = '${filterCode}'`;
  return pool.query(sql);
}
"#;
    let rep_vuln = scan_many(
        &[
            ("app/controller.ts", "typescript", controller),
            ("app/service.ts", "typescript", service),
            ("app/repo.ts", "typescript", repo_vuln),
        ],
        ScanConfig::default(),
    );
    assert!(
        has_rule(&rep_vuln, "maple/sqli"),
        "3-file TypeScript async/await template-string SQLi MUST fire: {:?}",
        rep_vuln.findings
    );
    assert!(rep_vuln.stats.cross_file_edges >= 2);

    // TN: Same 3-file TypeScript topology with parameterized query -> 0 FP!
    let repo_safe = r#"
import { Pool } from "pg";

const pool = new Pool();

export async function executeRaw(filterCode: string) {
  return pool.query("SELECT * FROM orders WHERE order_code = $1", [filterCode]);
}
"#;
    let rep_safe = scan_many(
        &[
            ("safe/controller.ts", "typescript", controller),
            ("safe/service.ts", "typescript", service),
            ("safe/repo.ts", "typescript", repo_safe),
        ],
        ScanConfig::default(),
    );
    assert!(
        !has_rule(&rep_safe, "maple/sqli"),
        "parameterized 3-file TS repo MUST NOT fire SQLi: {:?}",
        rep_safe.findings
    );
}

#[test]
fn theorem11_key_sensitive_containers_and_eq_allowlist_chains() {
    // Python dict literal & index assignment key sensitivity: keyA clean, keyB tainted!
    let py_map_safe = r#"
def ok(request):
    raw = request.args["x"]
    m = {"keyA": "safe", "keyB": raw}
    bar = m["keyA"]
    cursor.execute("SELECT * FROM t WHERE k = '" + bar + "'")
"#;
    assert!(
        !has_rule(&scan_one("m_safe.py", "python", py_map_safe), "maple/sqli"),
        "reading clean keyA from dict literal containing tainted keyB must be safe"
    );

    let py_map_vuln = r#"
def bad(request):
    raw = request.args["x"]
    m = {"keyA": "safe", "keyB": raw}
    bar = m["keyB"]
    cursor.execute("SELECT * FROM t WHERE k = '" + bar + "'")
"#;
    assert!(
        has_rule(&scan_one("m_vuln.py", "python", py_map_vuln), "maple/sqli"),
        "reading tainted keyB from dict literal MUST fire SQLi"
    );

    // Java HashMap put/get key sensitivity
    let java_map_safe = r#"
class MapSafe {
    void doGet(HttpServletRequest req, Statement stmt) {
        String raw = req.getParameter("x");
        HashMap<String, Object> m = new HashMap<>();
        m.put("keyA", "safe");
        m.put("keyB", raw);
        String bar = (String) m.get("keyA");
        stmt.executeQuery("SELECT * FROM t WHERE k = '" + bar + "'");
    }
}
"#;
    assert!(
        !has_rule(
            &scan_one("MapSafe.java", "java", java_map_safe),
            "maple/sqli"
        ),
        "HashMap.get(\"keyA\") must stay clean when keyB is tainted"
    );

    let java_map_vuln = r#"
class MapVuln {
    void doGet(HttpServletRequest req, Statement stmt) {
        String raw = req.getParameter("x");
        HashMap<String, Object> m = new HashMap<>();
        m.put("keyA", "safe");
        m.put("keyB", raw);
        String bar = (String) m.get("keyB");
        stmt.executeQuery("SELECT * FROM t WHERE k = '" + bar + "'");
    }
}
"#;
    assert!(
        has_rule(
            &scan_one("MapVuln.java", "java", java_map_vuln),
            "maple/sqli"
        ),
        "HashMap.get(\"keyB\") MUST fire SQLi"
    );

    // Equality-chain allowlist guards: `.equals` chain, Yoda `.equals` chain, and De Morgan early return
    let java_eq_safe = r#"
class EqChainSafe {
    void doGet(HttpServletRequest req, Statement stmt) {
        String x = req.getParameter("col");
        if ("name".equals(x) || "email".equals(x)) {
            stmt.executeQuery("SELECT * FROM users ORDER BY " + x);
        }
        String y = req.getParameter("dir");
        if (!y.equals("asc") && !y.equals("desc")) {
            return;
        }
        stmt.executeQuery("SELECT * FROM users ORDER BY id " + y);
    }
}
"#;
    assert!(
        !has_rule(
            &scan_one("EqChainSafe.java", "java", java_eq_safe),
            "maple/sqli"
        ),
        "`.equals` allowlist chain & De Morgan early return must prove safety"
    );

    // TP (Adversarial Bypass): Disjunction with unrelated condition (`x.equals("asc") || isAdmin`) MUST STILL FIRE!
    let java_eq_bypass = r#"
class EqChainBypass {
    void doGet(HttpServletRequest req, Statement stmt, boolean isAdmin) {
        String x = req.getParameter("dir");
        if (x.equals("asc") || isAdmin) {
            stmt.executeQuery("SELECT * FROM users ORDER BY id " + x);
        }
    }
}
"#;
    assert!(
        has_rule(
            &scan_one("EqChainBypass.java", "java", java_eq_bypass),
            "maple/sqli"
        ),
        "`x.equals(\"asc\") || isAdmin` bypass MUST still fire SQLi!"
    );

    // Same-file class resolution precedence over sibling-file class-name collision:
    // Both files define `Helper.transform`, one returns constant safe, one returns param!
    let sibling_safe = r#"
class FileA {
    void doGet(HttpServletRequest req, Statement stmt) {
        String p = req.getParameter("q");
        String bar = new Helper().transform(p);
        stmt.executeQuery("SELECT * FROM t WHERE k = '" + bar + "'");
    }
}
class Helper {
    String transform(String x) {
        return (7 * 18) + 106 > 200 ? "safe" : x;
    }
}
"#;
    let sibling_vuln = r#"
class FileB {
    void doGet(HttpServletRequest req, Statement stmt) {
        String p = req.getParameter("q");
        String bar = new Helper().transform(p);
        stmt.executeQuery("SELECT * FROM t WHERE k = '" + bar + "'");
    }
}
class Helper {
    String transform(String x) {
        return x;
    }
}
"#;
    let rep_sib = scan_many(
        &[
            ("pkg/FileA.java", "java", sibling_safe),
            ("pkg/FileB.java", "java", sibling_vuln),
        ],
        ScanConfig::default(),
    );
    assert!(
        !rep_sib
            .findings
            .iter()
            .any(|f| f.location.path.ends_with("FileA.java")),
        "same-file safe Helper.transform must resolve cleanly despite sibling Helper collision: {:?}",
        rep_sib.findings
    );
    assert!(
        rep_sib
            .findings
            .iter()
            .any(|f| f.rule_id == "maple/sqli" && f.location.path.ends_with("FileB.java")),
        "same-file vulnerable Helper.transform MUST still fire SQLi: {:?}",
        rep_sib.findings
    );
}

#[test]
fn maple_cegar_witness_prover_and_mnet_prover_gated_contracts() {
    // 1. Maple-CEGAR: integer overflow witness vs guarded safe path (Java)
    let java_ovf_bad = r#"
class OvfBad {
    void run(String s) {
        int data = Integer.parseInt(s);
        int res = data + 1;
        System.out.println(res);
    }
}
"#;
    let rep_ovf_bad = scan_one("OvfBad.java", "java", java_ovf_bad);
    assert!(
        rep_ovf_bad
            .findings
            .iter()
            .any(|f| f.rule_id == "maple/int-overflow" && f.message.contains("Maple-CEGAR witness")),
        "unguarded Integer.parseInt(s) + 1 must produce CEGAR witness: {:?}",
        rep_ovf_bad.findings
    );

    let java_ovf_safe = r#"
class OvfSafe {
    void run(String s) {
        int data = Integer.parseInt(s);
        if (data < Integer.MAX_VALUE) {
            int res = data + 1;
            System.out.println(res);
        }
    }
}
"#;
    assert!(
        !has_rule(
            &scan_one("OvfSafe.java", "java", java_ovf_safe),
            "maple/int-overflow"
        ),
        "guarded `data < Integer.MAX_VALUE` must suppress CEGAR overflow"
    );

    // 2. Maple-CEGAR: C `while(1) { ... break; }` CFG join + stack buffer bounds
    let c_loop_bad = r#"
void loop_bad(void) {
    int data = -1;
    while (1) {
        data = 10;
        break;
    }
    int buf[10] = { 0 };
    if (data >= 0) {
        buf[data] = 1;
    }
}
"#;
    assert!(
        has_rule(
            &scan_one("loop_bad.c", "c", c_loop_bad),
            "maple/buffer-overflow"
        ),
        "while(1) break assigning data=10 into buf[10] must prove OOB write"
    );

    let c_loop_safe = r#"
void loop_safe(void) {
    int data = -1;
    while (1) {
        data = 7;
        break;
    }
    int buf[10] = { 0 };
    if (data >= 0 && data < 10) {
        buf[data] = 1;
    }
}
"#;
    assert!(
        !has_rule(
            &scan_one("loop_safe.c", "c", c_loop_safe),
            "maple/buffer-overflow"
        ),
        "while(1) break assigning data=7 with bounds check must be clean"
    );

    // 3. Maple-MNET: unseen framework API contract proposed by L1-cache INT8 assembly kernel,
    //    strictly gated by Maple's deterministic CFG + Differential AST prover!
    let ts_unseen_vuln = r#"
export function handler(fiberCtx: any, prismaClient: any) {
    const id = fiberCtx.QueryParam("id");
    return prismaClient.executeRawUnsafe("SELECT * FROM users WHERE id = '" + id + "'");
}
"#;
    assert!(
        has_rule(
            &scan_one("unseen_vuln.ts", "typescript", ts_unseen_vuln),
            "maple/sqli"
        ),
        "Maple-MNET must catch unseen framework SQLi end-to-end"
    );

    // Parameterized call to the SAME unseen API must be rejected by the prover gate!
    let ts_unseen_param_safe = r#"
export function handler(fiberCtx: any, prismaClient: any) {
    const id = fiberCtx.QueryParam("id");
    return prismaClient.executeRawUnsafe("SELECT * FROM users WHERE id = ?", id);
}
"#;
    assert!(
        !has_rule(
            &scan_one("unseen_param_safe.ts", "typescript", ts_unseen_param_safe),
            "maple/sqli"
        ),
        "parameterized unseen framework SQL call must NOT fire"
    );

    // Benign unseen framework calls (`userRepo.findById`, `userMap.get`, `metrics.increment`) must stay clean!
    let ts_benign = r#"
export function handler(fiberCtx: any, userRepo: any, userMap: any, metrics: any) {
    const id = fiberCtx.QueryParam("id");
    metrics.increment(id);
    const cached = userMap.get(id);
    return cached || userRepo.findById(id);
}
"#;
    let rep_benign = scan_one("unseen_benign.ts", "typescript", ts_benign);
    assert!(
        rep_benign.findings.is_empty(),
        "benign unseen calls must produce zero findings: {:?}",
        rep_benign.findings
    );
}

#[test]
fn primitives_c_d_e_polyglot_host_context_c_memory_regions_and_loop_bounds() {
    // Primitive C: Identical PHP code inside <body> vs <script> host HTML5 context!
    let php_body_safe = r#"<!DOCTYPE html>
<html><body>
<?php
$tainted = $_GET['q'];
$tainted = htmlentities($tainted, ENT_QUOTES);
echo $tainted;
?>
</body></html>"#;
    assert!(
        !has_rule(&scan_one("body.php", "php", php_body_safe), "maple/xss"),
        "htmlentities(ENT_QUOTES) inside HTML <body> text context must be proven safe"
    );

    let php_script_vuln = r#"<!DOCTYPE html>
<html><head><script>
<?php
$tainted = $_GET['q'];
$tainted = htmlentities($tainted, ENT_QUOTES);
echo $tainted;
?>
</script></head></html>"#;
    assert!(
        has_rule(&scan_one("script.php", "php", php_script_vuln), "maple/xss"),
        "identical htmlentities(ENT_QUOTES) inside HTML <script> host context MUST prove JS XSS bypass"
    );

    // Primitive D: C `#ifdef` + `do { ... } while (0)` + pointer-base projection + symbolic buffer region
    let c_ifdef_oob = r#"
#include <stdlib.h>
void check_sock(const char *s) {
    int data = -1;
    do {
#ifdef _WIN32
        if (init_net() != 0) { break; }
        int w = 1;
#endif
        data = atoi(s);
    } while (0);
    int buf[10] = { 0 };
    if (data >= 0) {
        buf[data] = 1;
    }
}
"#;
    assert!(
        has_rule(
            &scan_one("ifdef_oob.c", "c", c_ifdef_oob),
            "maple/buffer-overflow"
        ),
        "C #ifdef inside do-while(0) must preserve post-#endif assignment and prove OOB witness"
    );

    let c_strcpy_oob = r#"
#include <string.h>
void copy_bad(void) {
    char dst[10];
    char src[100];
    memset(src, 'A', 99);
    strcpy(dst, src);
}
"#;
    assert!(
        has_rule(
            &scan_one("strcpy_oob.c", "c", c_strcpy_oob),
            "maple/buffer-overflow"
        ),
        "symbolic buffer region length (100 > 10) must prove strcpy overflow"
    );

    let c_underwrite = r#"
#include <string.h>
void under_bad(void) {
    char buf[100];
    char *p = buf - 8;
    p[0] = 'x';
}
"#;
    assert!(
        has_rule(
            &scan_one("under.c", "c", c_underwrite),
            "maple/buffer-overflow"
        ),
        "negative pointer offset (buf - 8) write must prove buffer underwrite"
    );

    // Primitive E: Unbounded vs bounded external loop iteration count (CWE-400)
    let java_loop_bad = r#"
class LoopBad {
    void run(String s) {
        int count = Integer.parseInt(s);
        for (int i = 0; i < count; i++) {
            System.out.println(i);
        }
    }
}
"#;
    assert!(
        has_rule(
            &scan_one("LoopBad.java", "java", java_loop_bad),
            "maple/resource-exhaustion"
        ),
        "unbounded external loop count must prove CWE-400 resource exhaustion"
    );

    let java_loop_safe = r#"
class LoopSafe {
    void run(String s) {
        int count = Integer.parseInt(s);
        if (count > 0 && count <= 20) {
            for (int i = 0; i < count; i++) {
                System.out.println(i);
            }
        }
    }
}
"#;
    assert!(
        !has_rule(
            &scan_one("LoopSafe.java", "java", java_loop_safe),
            "maple/resource-exhaustion"
        ),
        "upper-bounded external loop (`count <= 20`) must be proven safe"
    );
}

#[test]
fn maple_mvm_concolic_micro_execution_and_differential_noninterference() {
    // 1. Correlated symbolic branch UAF (`if (flag)` / `if (flag)` = TP; `if (flag)` / `if (!flag)` = 0 FP)
    let c_uaf_corr = r#"
void corr_uaf(int flag) {
    int *data = NULL;
    if (flag) {
        data = (int *)malloc(10 * sizeof(int));
        free(data);
    }
    if (flag) {
        *data = 7;
    }
}
"#;
    assert!(
        has_rule(
            &scan_one("corr_uaf.c", "c", c_uaf_corr),
            "maple/use-after-free"
        ),
        "Maple-MVM must prove correlated-branch UAF"
    );

    let c_uaf_safe = r#"
void corr_safe(int flag) {
    int *data = (int *)malloc(10 * sizeof(int));
    if (flag) {
        free(data);
    }
    if (!flag) {
        *data = 7;
    }
}
"#;
    assert!(
        !has_rule(
            &scan_one("corr_safe.c", "c", c_uaf_safe),
            "maple/use-after-free"
        ),
        "Maple-MVM must prove opposite-polarity `!flag` branch safe"
    );

    // 2. C `#define` alias + immutable static + loop induction boundary jump OOB read
    let c_loop_oob = r#"
#define BUF_SMALL 50
static int staticFive = 5;
void loop_overread(void) {
    char *data = NULL;
    if (staticFive == 5) {
        data = (char *)malloc(BUF_SMALL);
        memset(data, 'A', 49);
    }
    char dest[100];
    memset(dest, 'C', 99);
    int n = strlen(dest);
    for (int i = 0; i < n; i++) {
        dest[i] = data[i];
    }
    free(data);
}
"#;
    assert!(
        has_rule(&scan_one("loop_oob.c", "c", c_loop_oob), "maple/oob-read"),
        "Maple-MVM must prove loop-induction OOB read across #define + staticFive"
    );

    // 3. W3C XPath 1.0 differential noninterference: `addslashes()` STILL vulnerable, digits regex SAFE
    let php_xpath_vuln = r#"<?php
$t = $_GET['u'];
$t = addslashes($t);
$q = sprintf("//User[@name='%s']", $t);
$xpath->query($q);
?>"#;
    assert!(
        has_rule(
            &scan_one("xpath_bad.php", "php", php_xpath_vuln),
            "maple/xpathi"
        ),
        "Maple-MVM must prove addslashes() bypass in W3C XPath 1.0"
    );

    // 4. PHP numeric coercion (`$t += 0`) certified zero-influence safe in HTML `<script>`
    let php_num_safe = r#"<!DOCTYPE html><html><head><script>
<?php
$t = $_GET['id'];
$t += 0;
echo "var x = \"" . $t . "\";";
?>
</script></head></html>"#;
    assert!(
        !has_rule(&scan_one("num_safe.php", "php", php_num_safe), "maple/xss"),
        "Maple-MVM must prove PHP numeric coercion `$t += 0` safe in <script>"
    );
}

#[test]
fn phase_a_wp_bidirectional_smt_witness_and_unsat_refutation() {
    // 1. Multi-branch coupled LIA must-fault witness end-to-end
    let c_lia = r#"
void f(int a, int b) {
    if (a > 10 && a < 20) {
        if (b == a + 5) {
            if (a + b == 31) {
                int y = 100 / (b - 18);
            }
        }
    }
}
"#;
    assert!(
        has_rule(&scan_one("lia.c", "c", c_lia), "maple/div-by-zero"),
        "WP+MVM must prove coupled LIA div-by-zero end-to-end"
    );

    // 2. Multi-branch string+length guarded SQLi witness end-to-end
    let py_route = r#"
@app.route("/search")
def route(role, token, q):
    if role == "admin" and len(token) >= 8 and token.startswith("tok_"):
        cursor.execute("SELECT * FROM u WHERE n='" + q + "'")
"#;
    assert!(
        has_rule(&scan_one("route.py", "python", py_route), "maple/sqli"),
        "WP+MVM must prove multi-branch string+length guarded SQLi end-to-end"
    );

    // 3. Correlated-branch PHP SQLi UNSAT-refuted end-to-end (suppresses 3-pass SAST!)
    let php_safe = r#"<?php
if ($mode == "A") {
    $val = "safe";
} else {
    $val = $_GET['x'];
}
if ($mode == "A") {
    mysqli_query($c, "SELECT * FROM u WHERE id=" . $val);
}
?>"#;
    assert!(
        !has_rule(&scan_one("corr_safe.php", "php", php_safe), "maple/sqli"),
        "WP UNSAT refutation must suppress correlated-branch safe PHP SQLi end-to-end"
    );

    // 4. Feasible tainted correlated branch MUST still fire SQLi end-to-end!
    let php_vuln = r#"<?php
if ($mode == "A") {
    $val = $_GET['x'];
} else {
    $val = "safe";
}
if ($mode == "A") {
    mysqli_query($c, "SELECT * FROM u WHERE id=" . $val);
}
?>"#;
    assert!(
        has_rule(&scan_one("corr_vuln.php", "php", php_vuln), "maple/sqli"),
        "feasible tainted correlated branch must fire SQLi end-to-end"
    );

    // 5. Dead-branch UNSAT div-by-zero suppressed end-to-end (suppresses CEGAR + SAST!)
    let c_dead = r#"
void dead(int x) {
    if (x > 10) {
        if (x < 5) {
            int z = 100 / 0;
        }
    }
}
"#;
    assert!(
        !has_rule(&scan_one("dead.c", "c", c_dead), "maple/div-by-zero"),
        "WP UNSAT refutation must suppress dead-branch div-by-zero end-to-end"
    );
}

#[test]
fn phase_b_whole_repo_ipc_memory_safety_and_custom_sanitizer_noninterference() {
    // 1. Cross-file C Use-After-Free across 3 files with full cross-file proof trace!
    let r_uaf = scan_many(
        &[
            (
                "alloc.c",
                "c",
                "#include <stdlib.h>\nint *alloc_buf(int n) { return (int *)malloc(n * sizeof(int)); }\n",
            ),
            (
                "free_util.c",
                "c",
                "#include <stdlib.h>\nvoid release_buf(int *p) { free(p); }\n",
            ),
            (
                "main.c",
                "c",
                "void entry() {\n    int *p = alloc_buf(10);\n    release_buf(p);\n    *p = 1;\n}\n",
            ),
        ],
        ScanConfig::default(),
    );
    let uaf = r_uaf
        .findings
        .iter()
        .find(|f| f.rule_id == "maple/use-after-free")
        .unwrap_or_else(|| {
            panic!(
                "expected cross-file maple/use-after-free, got: {:?}",
                r_uaf.findings
            )
        });
    assert!(
        uaf.trace.iter().any(|t| t.location.path == "alloc.c")
            && uaf.trace.iter().any(|t| t.location.path == "free_util.c")
            && uaf.trace.iter().any(|t| t.location.path == "main.c"),
        "expected 3-file UAF trace across alloc.c, free_util.c, main.c, got: {:?}",
        uaf.trace
    );

    // 2. Cross-file C Double-Free across 2 files
    let r_df = scan_many(
        &[
            (
                "free_util.c",
                "c",
                "#include <stdlib.h>\nvoid release_buf(int *p) { free(p); }\n",
            ),
            (
                "main.c",
                "c",
                "#include <stdlib.h>\nvoid entry() {\n    int *p = (int *)malloc(10 * sizeof(int));\n    release_buf(p);\n    free(p);\n}\n",
            ),
        ],
        ScanConfig::default(),
    );
    assert!(
        has_rule(&r_df, "maple/double-free"),
        "expected cross-file maple/double-free, got: {:?}",
        r_df.findings
    );

    // 3. Cross-file C NULL Dereference (TP) vs NULL-guarded (0 FP!)
    let r_null_bad = scan_many(
        &[
            ("prov.c", "c", "int *get_null() { return NULL; }\n"),
            ("use.c", "c", "void f() { int *p = get_null(); *p = 1; }\n"),
        ],
        ScanConfig::default(),
    );
    assert!(
        has_rule(&r_null_bad, "maple/null-deref"),
        "expected cross-file maple/null-deref, got: {:?}",
        r_null_bad.findings
    );
    let r_null_good = scan_many(
        &[
            ("prov.c", "c", "int *get_null() { return NULL; }\n"),
            (
                "use.c",
                "c",
                "void f() { int *p = get_null(); if (p != NULL) { *p = 1; } }\n",
            ),
        ],
        ScanConfig::default(),
    );
    assert!(
        !has_rule(&r_null_good, "maple/null-deref"),
        "NULL-guarded cross-file deref must emit 0 FPs, got: {:?}",
        r_null_good.findings
    );

    // 4. Cross-file C Divide-by-Zero (TP) vs zero-guarded (0 FP!)
    let r_div_bad = scan_many(
        &[
            ("math.c", "c", "int div_it(int d) { return 100 / d; }\n"),
            ("main.c", "c", "void f() { div_it(0); }\n"),
        ],
        ScanConfig::default(),
    );
    assert!(
        has_rule(&r_div_bad, "maple/div-by-zero"),
        "expected cross-file maple/div-by-zero, got: {:?}",
        r_div_bad.findings
    );
    let r_div_good = scan_many(
        &[
            (
                "math.c",
                "c",
                "int div_safe(int d) { if (d == 0) return 0; return 100 / d; }\n",
            ),
            ("main.c", "c", "void f() { div_safe(0); }\n"),
        ],
        ScanConfig::default(),
    );
    assert!(
        !has_rule(&r_div_good, "maple/div-by-zero"),
        "guarded cross-file div_safe(0) must emit 0 FPs, got: {:?}",
        r_div_good.findings
    );

    // 5. Cross-file C Buffer Overflow (TP) vs in-bounds (0 FP!)
    let r_bof = scan_many(
        &[
            ("buf.c", "c", "void write_at_20(int *b) { b[20] = 1; }\n"),
            (
                "main.c",
                "c",
                "#include <stdlib.h>\nvoid f() {\n    int *p = (int *)malloc(10 * sizeof(int));\n    write_at_20(p);\n    free(p);\n}\n",
            ),
        ],
        ScanConfig::default(),
    );
    assert!(
        has_rule(&r_bof, "maple/buffer-overflow"),
        "expected cross-file maple/buffer-overflow, got: {:?}",
        r_bof.findings
    );

    // 6a. Cross-file 3-hop SAFE handwritten custom sanitizer (PHP) -> 0 FPs!
    let r_php_safe = scan_many(
        &[
            (
                "clean.php",
                "php",
                "<?php\nfunction clean_digits($s) {\n    return preg_replace('/[^0-9]/', '', $s);\n}\n?>",
            ),
            (
                "db.php",
                "php",
                "<?php\nfunction run_query($conn, $id) {\n    return mysqli_query($conn, \"SELECT * FROM users WHERE id = '\" . $id . \"'\");\n}\n?>",
            ),
            (
                "index.php",
                "php",
                "<?php\nrequire_once 'clean.php';\nrequire_once 'db.php';\n$id = clean_digits($_GET['id']);\nrun_query($conn, $id);\n?>",
            ),
        ],
        ScanConfig::default(),
    );
    assert!(
        !has_rule(&r_php_safe, "maple/sqli"),
        "safe cross-file custom digits sanitizer must emit 0 SQLi FPs, got: {:?}",
        r_php_safe.findings
    );

    // 6b. Cross-file 3-hop BROKEN handwritten sanitizer (`addslashes` -> XPath 1.0) -> proves maple/xpathi!
    let r_php_bad = scan_many(
        &[
            (
                "bad_clean.php",
                "php",
                "<?php\nfunction bad_clean($s) {\n    return addslashes($s);\n}\n?>",
            ),
            (
                "xpath.php",
                "php",
                "<?php\nfunction run_xpath($xpath, $id) {\n    return $xpath->query(\"//u[@id='\" . $id . \"']\");\n}\n?>",
            ),
            (
                "index.php",
                "php",
                "<?php\nrequire_once 'bad_clean.php';\nrequire_once 'xpath.php';\n$id = bad_clean($_GET['id']);\nrun_xpath($xpath, $id);\n?>",
            ),
        ],
        ScanConfig::default(),
    );
    let xpath_f = r_php_bad
        .findings
        .iter()
        .find(|f| f.rule_id == "maple/xpathi")
        .unwrap_or_else(|| {
            panic!(
                "broken cross-file addslashes -> XPath must prove maple/xpathi, got: {:?}",
                r_php_bad.findings
            )
        });
    assert!(
        xpath_f.trace.len() >= 3,
        "expected multi-file XPath proof trace, got: {:?}",
        xpath_f.trace
    );

    // 7. Cross-file Isolation Anti-Contamination: unrelated dirs both defining `helper()` MUST NOT cross-link!
    let r_iso = scan_many(
        &[
            (
                "dir_a/util.c",
                "c",
                "#include <stdlib.h>\nvoid helper(int *p) { free(p); }\n",
            ),
            ("dir_b/util.c", "c", "void helper(int *p) { int x = 1; }\n"),
            (
                "dir_c/main.c",
                "c",
                "#include <stdlib.h>\nvoid caller() {\n    int *p = (int *)malloc(16);\n    helper(p);\n    *p = 42;\n    free(p);\n}\n",
            ),
        ],
        ScanConfig::default(),
    );
    assert!(
        !has_rule(&r_iso, "maple/use-after-free") && !has_rule(&r_iso, "maple/double-free"),
        "ambiguous helper() across unrelated directories must NOT cross-link or emit FPs, got: {:?}",
        r_iso.findings
    );
}
