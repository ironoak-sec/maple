//! End-to-end integration tests exercising `maple-dataflow` (Tomography + Twin Physics)
//! through the `maple-mir` abstract interpreter.

use maple_mir::{analyze_workspace_mir, lower_file_to_mir};

fn parse_mod(id: u32, lang: &'static str, path: &str, src: &str) -> maple_ir::MirModule {
    let mut p = ironoak::Parser::new(ironoak::Language::by_name(lang).expect("lang"));
    lower_file_to_mir(id, lang, path, &p.parse(src).expect("parse"), src)
}

fn scan(lang: &'static str, src: &str) -> Vec<u32> {
    let m = parse_mod(0, lang, "t", src);
    analyze_workspace_mir(&[m], &[None], 1)
        .findings
        .into_iter()
        .map(|f| f.rule_id)
        .collect()
}

#[test]
fn tomography_reconstructs_unseen_libraries_without_name_lists() {
    // 1. Return-Value Revealed Preference (JS): `acme_net.get(target)` -> `res.json(r.data)`
    let js_src = r#"
const acme_net = require('acme-totally-unseen-http');
async function handler(req, res) {
    const target = req.query.target;
    const reply = await acme_net.get(target);
    res.json(reply.data);
}
"#;
    let m_js = parse_mod(0, "javascript", "h.js", js_src);
    let r_js = analyze_workspace_mir(&[m_js], &[None], 1);
    assert!(
        r_js.findings.iter().any(|f| f.rule_id == 5),
        "Revealed Preference must reconstruct unseen HTTP client SSRF: {:?}",
        r_js.findings
    );

    // 2. Cross-File Inverse Radon Sharing (Python)
    let py_f1 = r#"
import zephyr_sdk
def health():
    zephyr_sdk.fetch("https://status.internal/ok")
"#;
    let py_f2 = r#"
import zephyr_sdk
def proxy(request):
    u = request.args["url"]
    zephyr_sdk.fetch(u)
"#;
    let m1 = parse_mod(0, "python", "health.py", py_f1);
    let m2 = parse_mod(1, "python", "proxy.py", py_f2);
    let r_py = analyze_workspace_mir(&[m1, m2], &[None, None], 1);
    assert!(
        r_py.findings
            .iter()
            .any(|f| f.file_id == 1 && f.rule_id == 5),
        "Cross-file Radon tomography must infer SSRF on bare variable: {:?}",
        r_py.findings
    );

    // 3. IANA URI-Scheme Constructor Projection (Python): `Server("ldap://...") -> Connection(srv)`
    let py_ldap = r#"
import acme_dir
def find_user(request):
    uid = request.args["uid"]
    srv = acme_dir.Server("ldap://dir.internal:389")
    conn = acme_dir.Connection(srv)
    conn.lookup("dc=corp,dc=local", "(uid=" + uid + ")")
"#;
    let m_ldap = parse_mod(0, "python", "dir.py", py_ldap);
    let r_ldap = analyze_workspace_mir(&[m_ldap], &[None], 1);
    assert!(
        r_ldap.findings.iter().any(|f| f.rule_id == 8),
        "IANA ldap:// constructor projection must infer LDAP channel: {:?}",
        r_ldap.findings
    );

    // 4. Return-Value HTTP Response Builder Back-Projection (Python)
    let py_resp = r#"
from zen_web import zen_reply, request
def greet():
    name = request.args.get("name")
    r = zen_reply("Hello " + name)
    r.set_cookie("seen", "1")
    return r
"#;
    let m_resp = parse_mod(0, "python", "greet.py", py_resp);
    let r_resp = analyze_workspace_mir(&[m_resp], &[None], 1);
    assert!(
        r_resp.findings.iter().any(|f| f.rule_id == 3),
        "Revealed Preference set_cookie back-projection must infer HTML response XSS: {:?}",
        r_resp.findings
    );

    // 5. Negative Control: plain local dictionary `d.get(user_key)` & logger NEVER falsely fire SSRF!
    let py_safe = r#"
def safe_lookup(request):
    k = request.args["k"]
    d = {"a": "1"}
    v = d.get(k)
    print("https://example.com")
    print(k)
    return v
"#;
    let m_safe = parse_mod(0, "python", "safe.py", py_safe);
    let r_safe = analyze_workspace_mir(&[m_safe], &[None], 1);
    assert!(
        r_safe.findings.is_empty(),
        "Local dict.get & print must NEVER trigger tomography FPs: {:?}",
        r_safe.findings
    );
}

#[test]
fn twin_physics_refutes_real_barriers_and_preserves_bypasses() {
    let py_safe = r#"
import urllib.request, re
from urllib.parse import urlparse
def fetch(request):
    raw = request.args["url"]
    data = (lambda v: v.strip())(raw)
    parsed = urlparse(data)
    if parsed.scheme not in ("http", "https") or re.search(r"[\x00-\x20\\]", data) or not re.fullmatch("^(api\\.prod\\.internal|cdn\\.pycdn\\.io)$", parsed.hostname or ""):
        return None
    return urllib.request.urlopen(data)
"#;
    let r_py_safe = scan("python", py_safe);
    assert!(
        !r_py_safe.contains(&5),
        "Strong Python urlparse+fullmatch barrier must be refuted by Twin Physics (got {:?})",
        r_py_safe
    );

    let py_bypass = r#"
import urllib.request, re
from urllib.parse import urlparse
def fetch_weak(request):
    raw = request.args["url"]
    parsed = urlparse(raw)
    if not re.search("api\\.prod\\.internal", parsed.hostname or ""):
        return None
    return urllib.request.urlopen(raw)
"#;
    assert!(
        scan("python", py_bypass).contains(&5),
        "Unanchored hostname regex bypass must NOT be refuted!"
    );

    let js_safe = r#"
const fs = require("fs");
function readItem(req, res) {
    const data = req.query.name;
    if (!/^(asc|desc|name|created)$/.test(String(data))) { res.status(400).end(); return; }
    res.send(fs.readFileSync("/var/app/data/" + data, "utf8"));
}
"#;
    assert!(
        !scan("javascript", js_safe).contains(&4),
        "JS regex allowlist on String(data) must be refuted by Twin Physics"
    );

    let rb_safe = r#"
def search_user(params)
    user_input = params[:uid].to_s
    unless user_input =~ /\A[a-zA-Z0-9 _.#%\-]+\z/
        return nil
    end
    ldap_url = URI("ldap://directory:1389")
    ldap = Net::LDAP.new(host: ldap_url.host)
    ldap.bind_as(base: "dc=example,dc=com", filter: "(uid=" + user_input + ")")
end
"#;
    assert!(
        !scan("ruby", rb_safe).contains(&8),
        "Ruby anchored regex barrier before LDAP must be refuted by Twin Physics"
    );

    let py_san = r#"
import re
def lookup(request):
    uid = request.args["uid"]
    cleaned = re.sub(r"[^a-zA-Z0-9_]", "", uid)
    return wire_exec("SELECT * FROM users WHERE name = '" + cleaned + "'")
"#;
    assert!(
        !scan("python", py_san).contains(&1),
        "Delta-AST=0 custom re.sub sanitizer must be refuted"
    );

    let php_bypass = r#"<?php
$u = $_GET['q'];
$s = htmlspecialchars($u, ENT_NOQUOTES);
echo '<a title="' . $s . '">link</a>';
?>"#;
    assert!(
        scan("php", php_bypass).contains(&3),
        "ENT_NOQUOTES attribute breakout MUST NOT be falsely refuted!"
    );

    let go_closure = r#"
package main
import ("io"; "net/http"; "strings")
func handle(w http.ResponseWriter, r *http.Request) {
    rawBytes, _ := io.ReadAll(r.Body)
    rawBody := string(rawBytes)
    capture := func() string { return strings.TrimSpace(rawBody) }
    data := capture()
    db.Raw("SELECT id, name FROM users WHERE name = '" + data + "'")
}
"#;
    assert!(
        scan("go", go_closure).contains(&1),
        "Lexical closure capture in Go must propagate taint to SQLi!"
    );
}
