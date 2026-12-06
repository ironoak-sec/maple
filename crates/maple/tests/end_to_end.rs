//! Full-pipeline end-to-end integration tests exercising all 5 Maple crates:
//! `maple-abi` + `maple-runtime` (assembly) + `maple-lower` + `maple-verify` + `maple`.

use std::fs;
use std::path::{Path, PathBuf};
use std::time::{SystemTime, UNIX_EPOCH};

use ironoak::{Language, Parser};
use maple::engine::format_display_path;
use maple::sarif::{format_json, format_sarif, format_text};
use maple::{RulePack, ScanConfig, Scanner, Severity};

struct TempWorkspace {
    dir: PathBuf,
}

impl TempWorkspace {
    fn new(tag: &str) -> Self {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let pid = std::process::id();
        let dir = std::env::temp_dir().join(format!("maple_e2e_{tag}_{pid}_{nanos}"));
        fs::create_dir_all(&dir).expect("create temp workspace");
        Self { dir }
    }

    fn write(&self, rel_path: &str, content: &str) {
        let full = self.dir.join(rel_path);
        if let Some(parent) = full.parent() {
            fs::create_dir_all(parent).expect("create parent dirs");
        }
        fs::write(&full, content).expect("write temp file");
    }

    fn path(&self) -> &Path {
        &self.dir
    }
}

impl Drop for TempWorkspace {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.dir);
    }
}

#[test]
fn cross_file_three_hop_taint_python() {
    let ws = TempWorkspace::new("3hop_py");
    ws.write(
        "handler.py",
        r#"from service import fetch_profile

@app.get("/profile")
def handle_profile(user_id):
    return fetch_profile(user_id)
"#,
    );
    ws.write(
        "service.py",
        r#"from repo import query_user

def fetch_profile(uid):
    return query_user(uid)
"#,
    );
    ws.write(
        "repo.py",
        r#"def query_user(uid):
    sql = "SELECT * FROM accounts WHERE id = '" + uid + "'"
    cursor.execute(sql)
    return uid
"#,
    );

    let scanner = Scanner::new(ScanConfig {
        packs: vec![RulePack::Sast],
        ..ScanConfig::default()
    });
    let report = scanner.scan_path(ws.path()).expect("scan succeeds");

    assert_eq!(report.stats.files_scanned, 3);
    assert_eq!(report.stats.files_parsed, 3);
    assert!(
        report.stats.cross_file_edges >= 2,
        "expected >= 2 cross-file summary edges, got {}",
        report.stats.cross_file_edges
    );

    let sqli: Vec<_> = report
        .findings
        .iter()
        .filter(|f| f.rule_id == "maple/sqli" && f.cwe == "CWE-89")
        .collect();
    assert!(
        !sqli.is_empty(),
        "expected cross-file 3-hop SQLi finding via compose_summaries + solve_cfg; findings = {:?}",
        report.findings
    );
    let f = sqli[0];
    assert_eq!(f.location.path, "handler.py");
    assert_eq!(f.location.start_line, 5);
    assert!(
        f.trace.len() >= 2,
        "expected multi-step taint trace for SARIF codeFlows, got {:?}",
        f.trace
    );

    // Negative control: sanitizing with `int()` in the middle hop kills the SQLi across files.
    let safe_ws = TempWorkspace::new("3hop_py_safe");
    safe_ws.write(
        "handler.py",
        r#"from service import fetch_profile

@app.get("/profile")
def handle_profile(user_id):
    return fetch_profile(user_id)
"#,
    );
    safe_ws.write(
        "service.py",
        r#"from repo import query_user

def fetch_profile(uid):
    clean = int(uid)
    return query_user(clean)
"#,
    );
    safe_ws.write(
        "repo.py",
        r#"def query_user(uid):
    sql = "SELECT * FROM accounts WHERE id = '" + uid + "'"
    cursor.execute(sql)
    return uid
"#,
    );
    let safe_report = scanner
        .scan_path(safe_ws.path())
        .expect("safe scan succeeds");
    assert!(
        !safe_report
            .findings
            .iter()
            .any(|f| f.rule_id == "maple/sqli"),
        "expected sanitized 3-hop chain to produce zero SQLi findings, got {:?}",
        safe_report.findings
    );
}

#[test]
fn constant_folding_dead_branch_precision_python_and_java() {
    let scanner = Scanner::new(ScanConfig {
        packs: vec![RulePack::Sast],
        ..ScanConfig::default()
    });

    // 7 * 42 - 86 = 294 - 86 = 208 > 200 is ALWAYS TRUE, so the `else` branch is dead.
    let py_dead_else = r#"
@app.get("/dead_else")
def dead_else(uid):
    if 7 * 42 - 86 > 200:
        q = "SELECT * FROM users WHERE id = 1"
        cursor.execute(q)
    else:
        q = "SELECT * FROM users WHERE id = '" + uid + "'"
        cursor.execute(q)
"#;
    let rep_py_dead = scanner
        .scan_in_memory(&[("dead_else.py".to_string(), "python", py_dead_else.into())])
        .expect("scan python dead else");
    assert!(
        !rep_py_dead
            .findings
            .iter()
            .any(|f| f.rule_id == "maple/sqli"),
        "dead else branch under `7 * 42 - 86 > 200` must produce 0 SQLi findings; got {:?}",
        rep_py_dead.findings
    );

    // Conversely, `7 * 42 - 86 > 200` makes the `then` branch LIVE -> must catch SQLi.
    let py_live_then = r#"
@app.get("/live_then")
def live_then(uid):
    if 7 * 42 - 86 > 200:
        q = "SELECT * FROM users WHERE id = '" + uid + "'"
        cursor.execute(q)
    else:
        cursor.execute("SELECT 1")
"#;
    let rep_py_live = scanner
        .scan_in_memory(&[("live_then.py".to_string(), "python", py_live_then.into())])
        .expect("scan python live then");
    assert!(
        rep_py_live
            .findings
            .iter()
            .any(|f| f.rule_id == "maple/sqli"),
        "live then branch under `7 * 42 - 86 > 200` must catch SQLi; got {:?}",
        rep_py_live.findings
    );

    // Java dead branch (`7 * 42 - 86 < 200` is FALSE -> `then` branch is unreachable).
    let java_dead = r#"
public class OrderController {
    public void doGet(HttpServletRequest request, HttpServletResponse response) throws Exception {
        String id = request.getParameter("id");
        String query;
        if (7 * 42 - 86 < 200) {
            query = "SELECT * FROM orders WHERE id = '" + id + "'";
            statement.executeQuery(query);
        } else {
            query = "SELECT * FROM orders WHERE id = 1";
            statement.executeQuery(query);
        }
    }
}
"#;
    let rep_java_dead = scanner
        .scan_in_memory(&[("OrderController.java".to_string(), "java", java_dead.into())])
        .expect("scan java dead branch");
    assert!(
        !rep_java_dead
            .findings
            .iter()
            .any(|f| f.rule_id == "maple/sqli"),
        "dead Java branch under `7 * 42 - 86 < 200` must produce 0 SQLi findings; got {:?}",
        rep_java_dead.findings
    );
}

#[test]
fn key_sensitive_map_precision() {
    let scanner = Scanner::new(ScanConfig {
        packs: vec![RulePack::Sast],
        ..ScanConfig::default()
    });

    // Safe key lookup: d["bad"] is tainted, d["good"] is safe -> querying d["good"] has 0 SQLi.
    let py_safe_key = r#"
@app.get("/safe_map")
def safe_map(user_input):
    d = {}
    d["bad"] = user_input
    d["good"] = "safe"
    q = "SELECT * FROM items WHERE name = '" + d["good"] + "'"
    cursor.execute(q)
"#;
    let safe_rep = scanner
        .scan_in_memory(&[("safe_map.py".to_string(), "python", py_safe_key.into())])
        .expect("scan safe map");
    assert!(
        !safe_rep.findings.iter().any(|f| f.rule_id == "maple/sqli"),
        "key-sensitive map lookup d[\"good\"] must produce 0 SQLi findings; got {:?}",
        safe_rep.findings
    );

    // Tainted key lookup: querying d["bad"] MUST catch SQLi.
    let py_bad_key = r#"
@app.get("/bad_map")
def bad_map(user_input):
    d = {}
    d["bad"] = user_input
    d["good"] = "safe"
    q = "SELECT * FROM items WHERE name = '" + d["bad"] + "'"
    cursor.execute(q)
"#;
    let bad_rep = scanner
        .scan_in_memory(&[("bad_map.py".to_string(), "python", py_bad_key.into())])
        .expect("scan bad map");
    assert!(
        bad_rep.findings.iter().any(|f| f.rule_id == "maple/sqli"),
        "key-sensitive map lookup d[\"bad\"] must catch SQLi; got {:?}",
        bad_rep.findings
    );
}

#[test]
fn bitmask_sanitizer_composition_html_escape_kills_xss_not_sqli() {
    let scanner = Scanner::new(ScanConfig {
        packs: vec![RulePack::Sast],
        ..ScanConfig::default()
    });

    let py_src = r#"
import html

@app.get("/search")
def search(user_input):
    escaped = html.escape(user_input)
    page = "<p>Results for " + escaped + "</p>"
    HttpResponse(page)
    sql = "SELECT * FROM docs WHERE title = '" + escaped + "'"
    cursor.execute(sql)
"#;
    let report = scanner
        .scan_in_memory(&[("search.py".to_string(), "python", py_src.into())])
        .expect("scan sanitizer composition");

    let has_xss = report.findings.iter().any(|f| f.rule_id == "maple/xss");
    let has_sqli = report.findings.iter().any(|f| f.rule_id == "maple/sqli");

    assert!(
        !has_xss,
        "html.escape must kill HAZ_XSS for plain HTML text; got {:?}",
        report.findings
    );
    assert!(
        has_sqli,
        "html.escape must NOT kill HAZ_SQLI; got {:?}",
        report.findings
    );
}

#[test]
fn secondary_ironoak_sql_bash_html_sink_verification() {
    let scanner = Scanner::new(ScanConfig {
        packs: vec![RulePack::Sast],
        ..ScanConfig::default()
    });

    // 1. Single-line Bash comment position (allows `; | & $ ` but excludes `\n`/`\r`)
    //    is proven AST-invariant by Ironoak's Bash differential parser -> suppressed!
    let py_bash_safe = r#"
import os
import re

@app.get("/ping_safe")
def ping_safe(host):
    if re.fullmatch(r"[a-zA-Z0-9.;|&$ ]+", host):
        cmd = "echo ok # " + host
        os.system(cmd)
"#;
    let rep_bash_safe = scanner
        .scan_in_memory(&[("bash_safe.py".to_string(), "python", py_bash_safe.into())])
        .expect("scan bash safe");
    assert!(
        !rep_bash_safe
            .findings
            .iter()
            .any(|f| f.rule_id == "maple/cmdi"),
        "Single-line Bash comment sink must be proven AST-invariant and suppressed; got {:?}",
        rep_bash_safe.findings
    );
    assert!(
        rep_bash_safe.stats.secondary_suppressed >= 1,
        "expected secondary_suppressed >= 1"
    );

    // 1a. Unsanitized Bash comment IS injectable via newline breakout (`\n id`)!
    let py_bash_comment_nl = r#"
import os

@app.get("/ping_comment_nl")
def ping_comment_nl(host):
    cmd = "echo ok # " + host
    os.system(cmd)
"#;
    let rep_bash_nl = scanner
        .scan_in_memory(&[(
            "bash_comment_nl.py".to_string(),
            "python",
            py_bash_comment_nl.into(),
        )])
        .expect("scan bash comment newline");
    assert!(
        rep_bash_nl
            .findings
            .iter()
            .any(|f| f.rule_id == "maple/cmdi"),
        "Unsanitized Bash comment must be flagged for newline breakout; got {:?}",
        rep_bash_nl.findings
    );

    // 1b. Single-quoted Bash interpolation is STILL injectable via quote breakout (`'; id; #'`)!
    let py_bash_single_quote = r#"
import os

@app.get("/ping_sq")
def ping_sq(host):
    cmd = "grep '" + host + "' /var/log/app.log"
    os.system(cmd)
"#;
    let rep_bash_sq = scanner
        .scan_in_memory(&[(
            "bash_sq.py".to_string(),
            "python",
            py_bash_single_quote.into(),
        )])
        .expect("scan bash single-quote");
    assert!(
        rep_bash_sq
            .findings
            .iter()
            .any(|f| f.rule_id == "maple/cmdi"),
        "single-quoted unsanitized Bash interpolation must remain flagged as quote-breakout injectable; got {:?}",
        rep_bash_sq.findings
    );

    // 2. Unquoted Bash argument is verified INJECTABLE -> caught and enriched!
    let py_bash_vuln = r#"
import os

@app.get("/ping_vuln")
def ping_vuln(host):
    cmd = "ls " + host
    os.system(cmd)
"#;
    let rep_bash_vuln = scanner
        .scan_in_memory(&[("bash_vuln.py".to_string(), "python", py_bash_vuln.into())])
        .expect("scan bash vuln");
    let cmdi = rep_bash_vuln
        .findings
        .iter()
        .find(|f| f.rule_id == "maple/cmdi")
        .expect("unquoted Bash sink must be caught");
    assert!(
        cmdi.message.contains("verified via Ironoak BASH AST"),
        "expected secondary-AST context enrichment in message: {}",
        cmdi.message
    );
    assert!(rep_bash_vuln.stats.secondary_verified >= 1);

    // 3. HTML `<script>` context bypasses `html.escape` -> flagged via secondary HTML AST verifier!
    let py_html_bypass = r#"
import html

@app.get("/script_ctx")
def script_ctx(name):
    safe = html.escape(name)
    out = "<script>var user = '" + safe + "';</script>"
    HttpResponse(out)
"#;
    let rep_html_bypass = scanner
        .scan_in_memory(&[("script_ctx.py".to_string(), "python", py_html_bypass.into())])
        .expect("scan html bypass");
    let xss = rep_html_bypass
        .findings
        .iter()
        .find(|f| f.rule_id == "maple/xss" && f.cwe == "CWE-79")
        .expect("html.escape inside <script> must STILL be flagged via secondary HTML verifier");
    assert!(
        xss.message.contains("Ironoak HTML AST"),
        "expected Ironoak HTML AST verification note: {}",
        xss.message
    );
    assert!(rep_html_bypass.stats.secondary_verified >= 1);

    // 4. Single-line SQL comment position (allows `' ; ( ) ` but excludes `\n`/`\r`)
    //    is proven AST-invariant by Ironoak's SQL differential parser -> suppressed!
    let py_sql_comment = r#"
import re

@app.get("/sql_comment")
def sql_comment(note):
    if re.fullmatch(r"[a-zA-Z0-9';() ]+", note):
        q = "SELECT * FROM items -- " + note
        cursor.execute(q)
"#;
    let rep_sql_comment = scanner
        .scan_in_memory(&[(
            "sql_comment.py".to_string(),
            "python",
            py_sql_comment.into(),
        )])
        .expect("scan sql comment");
    assert!(
        !rep_sql_comment
            .findings
            .iter()
            .any(|f| f.rule_id == "maple/sqli"),
        "Single-line SQL comment interpolation must be proven AST-invariant and suppressed; got {:?}",
        rep_sql_comment.findings
    );
    assert!(rep_sql_comment.stats.secondary_suppressed >= 1);

    // 4a. Unsanitized SQL line comment IS injectable via newline breakout (`\n OR 1=1`)!
    let py_sql_comment_nl = r#"
@app.get("/sql_comment_nl")
def sql_comment_nl(note):
    q = "SELECT * FROM items -- " + note
    cursor.execute(q)
"#;
    let rep_sql_comment_nl = scanner
        .scan_in_memory(&[(
            "sql_comment_nl.py".to_string(),
            "python",
            py_sql_comment_nl.into(),
        )])
        .expect("scan sql comment newline");
    assert!(
        rep_sql_comment_nl
            .findings
            .iter()
            .any(|f| f.rule_id == "maple/sqli"),
        "Unsanitized SQL line comment must be flagged for newline breakout; got {:?}",
        rep_sql_comment_nl.findings
    );
}

#[test]
fn aws_cdk_v2_variable_resolution_mutator_and_hardened() {
    let scanner = Scanner::new(ScanConfig {
        packs: vec![RulePack::AwsCdk],
        ..ScanConfig::default()
    });

    let vuln_cdk = r#"
import * as cdk from 'aws-cdk-lib';
import * as s3 from 'aws-cdk-lib/aws-s3';
import * as ec2 from 'aws-cdk-lib/aws-ec2';

export class InsecureStack extends cdk.Stack {
    constructor(scope: cdk.App, id: string) {
        super(scope, id);
        const ssl = false;
        new s3.Bucket(this, 'DataBucket', {
            blockPublicAccess: s3.BlockPublicAccess.BLOCK_ALL,
            encryption: s3.BucketEncryption.S3_MANAGED,
            enforceSSL: ssl,
        });

        const sg = new ec2.SecurityGroup(this, 'AppSg', { vpc });
        sg.addIngressRule(ec2.Peer.anyIpv4(), ec2.Port.tcp(22), 'open ssh');
    }
}
"#;
    let vuln_rep = scanner
        .scan_in_memory(&[("infra/stack.ts".to_string(), "typescript", vuln_cdk.into())])
        .expect("scan vulnerable CDK");
    let rule_ids: Vec<&str> = vuln_rep
        .findings
        .iter()
        .map(|f| f.rule_id.as_str())
        .collect();
    assert!(
        rule_ids.contains(&"MAPLE-CDK-003"),
        "expected MAPLE-CDK-003 via `const ssl = false` resolution; got {rule_ids:?}"
    );
    assert!(
        rule_ids.contains(&"MAPLE-CDK-004"),
        "expected MAPLE-CDK-004 via `sg.addIngressRule` mutator tracking; got {rule_ids:?}"
    );

    let hardened_cdk = r#"
import * as cdk from 'aws-cdk-lib';
import * as s3 from 'aws-cdk-lib/aws-s3';
import * as ec2 from 'aws-cdk-lib/aws-ec2';

export class HardenedStack extends cdk.Stack {
    constructor(scope: cdk.App, id: string) {
        super(scope, id);
        const ssl = true;
        new s3.Bucket(this, 'DataBucket', {
            blockPublicAccess: s3.BlockPublicAccess.BLOCK_ALL,
            encryption: s3.BucketEncryption.S3_MANAGED,
            enforceSSL: ssl,
        });

        const sg = new ec2.SecurityGroup(this, 'AppSg', { vpc });
        sg.addIngressRule(ec2.Peer.ipv4('10.0.0.0/8'), ec2.Port.tcp(443), 'internal https');
    }
}
"#;
    let hardened_rep = scanner
        .scan_in_memory(&[(
            "infra/hardened.ts".to_string(),
            "typescript",
            hardened_cdk.into(),
        )])
        .expect("scan hardened CDK");
    assert!(
        hardened_rep.findings.is_empty(),
        "hardened CDK stack must produce 0 findings; got {:?}",
        hardened_rep.findings
    );
}

#[test]
fn sarif_2_1_0_json_text_relative_uri_and_custom_ioq() {
    // 1. Verify relative URI convention for SARIF.
    assert_eq!(
        format_display_path(
            Path::new("corpora/cloud_stack"),
            Path::new("corpora/cloud_stack/ts/s3.ts")
        ),
        "corpora/cloud_stack/ts/s3.ts"
    );
    assert_eq!(
        format_display_path(
            Path::new("./corpora/cloud_stack"),
            Path::new("./corpora/cloud_stack/ts/s3.ts")
        ),
        "corpora/cloud_stack/ts/s3.ts"
    );
    assert_eq!(
        format_display_path(
            Path::new("/abs/workspace"),
            Path::new("/abs/workspace/src/app.py")
        ),
        "src/app.py"
    );

    // 2. Scan code with both a built-in SQLi finding and a custom `.ioq` rule.
    let py_src = r#"
@app.get("/items")
def get_item(item_id):
    q = "SELECT * FROM items WHERE id = '" + item_id + "'"
    cursor.execute(q)
    return legacy_danger_call(item_id)
"#;
    let ioq_rule = r#"
rule custom_legacy_call:
    severity high
    message "Deprecated dangerous API invoked (CWE-676)"
    match call where callee == "legacy_danger_call"
"#;

    let scanner = Scanner::new(ScanConfig {
        packs: vec![RulePack::Sast],
        ioq_inline: vec![ioq_rule.to_string()],
        min_severity: Severity::Low,
        ..ScanConfig::default()
    });
    let report = scanner
        .scan_in_memory(&[("api/items.py".to_string(), "python", py_src.into())])
        .expect("scan with SAST + custom .ioq");

    assert!(
        report.findings.iter().any(|f| f.rule_id == "maple/sqli"),
        "expected built-in maple/sqli finding"
    );
    assert!(
        report
            .findings
            .iter()
            .any(|f| f.rule_id == "ioq/custom_legacy_call" && f.cwe == "CWE-676"),
        "expected custom .ioq rule finding; got {:?}",
        report.findings
    );

    // 3. Validate SARIF 2.1.0 output parses cleanly with Ironoak's assembly JSON grammar!
    let sarif = format_sarif(&report);
    let mut json_parser = Parser::new(Language::json());
    let sarif_tree = json_parser
        .parse(&sarif)
        .expect("SARIF must parse as valid JSON");
    assert!(
        !sarif_tree.root().has_error(),
        "SARIF JSON must have zero syntax errors:\n{sarif}"
    );
    assert!(sarif.contains("\"version\": \"2.1.0\""));
    assert!(sarif.contains("https://json.schemastore.org/sarif-2.1.0.json"));
    assert!(sarif.contains("\"name\": \"Maple\""));
    assert!(sarif.contains("\"CWE-89\""));
    assert!(sarif.contains("\"external/cwe/cwe-89\""));
    assert!(sarif.contains("\"codeFlows\""));
    assert!(sarif.contains("\"threadFlows\""));
    assert!(sarif.contains("\"uri\": \"api/items.py\""));

    // 4. Validate JSON & Text formatters as well.
    let json_out = format_json(&report);
    let json_tree = json_parser
        .parse(&json_out)
        .expect("JSON report must parse cleanly");
    assert!(!json_tree.root().has_error());

    let text_out = format_text(&report);
    assert!(text_out.contains("maple/sqli"));
    assert!(text_out.contains("api/items.py"));
}

#[test]
fn unified_iac_dockerfile_hcl_k8s_and_cli_binary() {
    let ws = TempWorkspace::new("iac_cli");
    ws.write(
        "Dockerfile",
        "FROM ubuntu:latest\nENV AWS_SECRET_ACCESS_KEY=supersecretvalue123456\nRUN curl -s https://example.com/install.sh | sh\nUSER root\n",
    );
    ws.write(
        "main.tf",
        r#"resource "aws_security_group" "open_ssh" {
  ingress {
    from_port   = 22
    to_port     = 22
    protocol    = "tcp"
    cidr_blocks = ["0.0.0.0/0"]
  }
}
"#,
    );
    ws.write(
        "deploy.yaml",
        r#"apiVersion: apps/v1
kind: Deployment
metadata:
  name: web
spec:
  template:
    spec:
      containers:
        - name: app
          image: nginx:1.25
          securityContext:
            privileged: true
"#,
    );

    let scanner = Scanner::new(ScanConfig::default());
    let report = scanner.scan_path(ws.path()).expect("scan IaC workspace");
    let ids: Vec<&str> = report.findings.iter().map(|f| f.rule_id.as_str()).collect();
    assert!(
        ids.contains(&"MAPLE-DOCKER-001") && ids.contains(&"MAPLE-DOCKER-002"),
        "expected Dockerfile findings; got {ids:?}"
    );
    assert!(
        ids.contains(&"MAPLE-IAC-001"),
        "expected Terraform HCL open CIDR finding; got {ids:?}"
    );
    assert!(
        ids.contains(&"MAPLE-IAC-002"),
        "expected Kubernetes privileged container finding; got {ids:?}"
    );

    // Exercise the compiled `maple` CLI binary directly with `--format sarif` and `--fail-on high`.
    let bin = env!("CARGO_BIN_EXE_maple");
    let sarif_path = ws.path().join("out.sarif");
    let status = std::process::Command::new(bin)
        .args([
            "scan",
            ws.path().to_str().unwrap(),
            "-f",
            "sarif",
            "-o",
            sarif_path.to_str().unwrap(),
            "--fail-on",
            "high",
        ])
        .status()
        .expect("run maple binary");
    assert!(
        !status.success(),
        "expected --fail-on high to return non-zero exit code when high/critical findings exist"
    );
    let written = fs::read_to_string(&sarif_path).expect("read written sarif file");
    assert!(written.contains("\"version\": \"2.1.0\""));
    assert!(written.contains("MAPLE-IAC-001"));
}

#[test]
fn tagless_php_only_auto_detection_and_lang_aliases() {
    let ws = TempWorkspace::new("php_only");
    // Tagless PHP script (no `<?php` opening tag) — must auto-switch to `php_only`.
    ws.write(
        "tagless.php",
        r#"$id = $_GET['id'];
$sql = "SELECT * FROM users WHERE id = '" . $id . "'";
mysqli_query($conn, $sql);
"#,
    );
    // Standard tagged PHP script — must remain `php`.
    ws.write(
        "tagged.php",
        r#"<?php
$name = $_GET['name'];
echo "<div>" . $name . "</div>";
?>
"#,
    );

    // 1. Default scan auto-detects `php_only` for tagless and `php` for tagged.
    let scanner = Scanner::new(ScanConfig {
        packs: vec![RulePack::Sast],
        ..ScanConfig::default()
    });
    let report = scanner.scan_path(ws.path()).expect("scan php workspace");
    assert_eq!(report.stats.files_scanned, 2);
    assert_eq!(report.stats.files_parsed, 2);
    assert_eq!(report.stats.parse_errors, 0);
    assert_eq!(report.stats.language_counts.get("php_only"), Some(&1));
    assert_eq!(report.stats.language_counts.get("php"), Some(&1));

    let tagless_sqli = report
        .findings
        .iter()
        .find(|f| f.location.path == "tagless.php" && f.rule_id == "maple/sqli");
    assert!(
        tagless_sqli.is_some(),
        "tagless PHP script must parse via php_only and catch SQLi; findings = {:?}",
        report.findings
    );
    assert_eq!(tagless_sqli.unwrap().language, "php_only");

    // 2. `--lang php` matches both tagged and tagless `.php` files.
    let php_only_filter = Scanner::new(ScanConfig {
        languages: Some(vec!["php".to_string()]),
        packs: vec![RulePack::Sast],
        ..ScanConfig::default()
    });
    let rep_php = php_only_filter
        .scan_path(ws.path())
        .expect("scan with --lang php");
    assert_eq!(rep_php.stats.files_scanned, 2);
    assert!(
        rep_php
            .findings
            .iter()
            .any(|f| f.location.path == "tagless.php" && f.rule_id == "maple/sqli")
    );

    // 3. `--lang php_only` also matches `.php` files cleanly.
    let php_only_alias = Scanner::new(ScanConfig {
        languages: Some(vec!["php_only".to_string()]),
        packs: vec![RulePack::Sast],
        ..ScanConfig::default()
    });
    let rep_alias = php_only_alias
        .scan_path(ws.path())
        .expect("scan with --lang php_only");
    assert_eq!(rep_alias.stats.files_scanned, 2);
    assert!(
        rep_alias
            .findings
            .iter()
            .any(|f| f.location.path == "tagless.php" && f.rule_id == "maple/sqli")
    );
}

#[test]
fn parallel_pass1_and_pass3_bit_for_bit_determinism() {
    let files = vec![
        (
            "helpers.py".to_string(),
            "python",
            r#"import os

def run_sql_leaf(uid):
    q = "SELECT * FROM items WHERE id = '" + uid + "'"
    cursor.execute(q)
    return uid

def safe_sql_comment_leaf(note):
    q = "SELECT * FROM items -- " + note
    cursor.execute(q)

def safe_bash_comment_leaf(host):
    cmd = "echo ok # " + host
    os.system(cmd)

def vuln_bash_leaf(host):
    cmd = "ls " + host
    os.system(cmd)

def passthrough_leaf(x):
    return x
"#
            .to_string(),
        ),
        (
            "routes.py".to_string(),
            "python",
            r#"import html
from helpers import run_sql_leaf, safe_sql_comment_leaf, safe_bash_comment_leaf, vuln_bash_leaf, passthrough_leaf

@app.get("/a")
def route_a(user_id):
    mid = passthrough_leaf(user_id)
    return run_sql_leaf(mid)

@app.get("/b")
def route_b(note):
    safe_sql_comment_leaf(note)

@app.get("/c")
def route_c(host):
    safe_bash_comment_leaf(host)
    vuln_bash_leaf(host)

@app.get("/d")
def route_d(name):
    escaped = html.escape(name)
    out = "<script>var u = '" + escaped + "';</script>"
    HttpResponse(out)
"#
            .to_string(),
        ),
    ];

    let rep_single = Scanner::new(ScanConfig {
        packs: vec![RulePack::Sast],
        max_workers: 1,
        ..ScanConfig::default()
    })
    .scan_in_memory(&files)
    .expect("single-threaded scan");

    let rep_parallel = Scanner::new(ScanConfig {
        packs: vec![RulePack::Sast],
        max_workers: 4,
        ..ScanConfig::default()
    })
    .scan_in_memory(&files)
    .expect("multi-threaded scan");

    assert!(!rep_single.findings.is_empty());
    assert_eq!(rep_single.findings, rep_parallel.findings);
    assert_eq!(
        rep_single.stats.files_scanned,
        rep_parallel.stats.files_scanned
    );
    assert_eq!(
        rep_single.stats.functions_analyzed,
        rep_parallel.stats.functions_analyzed
    );
    assert_eq!(
        rep_single.stats.cross_file_edges,
        rep_parallel.stats.cross_file_edges
    );
    assert_eq!(
        rep_single.stats.secondary_verified,
        rep_parallel.stats.secondary_verified
    );
    assert_eq!(
        rep_single.stats.secondary_suppressed,
        rep_parallel.stats.secondary_suppressed
    );
}

#[test]
fn sibling_context_only_interprocedural_resolution_and_properties() {
    let ws = TempWorkspace::new("sibling_ctx");

    // Target directory: `src/controllers/` — imports from sibling `../helpers/`.
    ws.write(
        "src/controllers/UserController.java",
        r#"package com.acme.controllers;

import javax.servlet.http.HttpServletRequest;
import javax.servlet.http.HttpServletResponse;
import com.acme.helpers.QueryHelper;

public class UserController {
    public void doGet(HttpServletRequest request, HttpServletResponse response) throws Exception {
        String id = request.getParameter("id");
        QueryHelper.runUnsafeLookup(id);
    }
}
"#,
    );

    // Sibling helper directory: `src/helpers/` — imported by controller!
    // Contains both a cross-file SQLi sink (for summary extraction) and a direct weak-hash
    // finding (MD5) that MUST NOT be emitted because this file is `context_only = true`.
    ws.write(
        "src/helpers/QueryHelper.java",
        r#"package com.acme.helpers;

import java.security.MessageDigest;

public class QueryHelper {
    public static void runUnsafeLookup(String id) throws Exception {
        String sql = "SELECT * FROM accounts WHERE id = '" + id + "'";
        statement.executeQuery(sql);
        MessageDigest.getInstance("MD5");
    }
}
"#,
    );

    // Unrelated sibling directory NOT imported by target — must NOT be loaded or emit findings.
    ws.write(
        "src/unrelated/UnrelatedService.java",
        r#"package com.acme.unrelated;

import java.security.MessageDigest;

public class UnrelatedService {
    public void hashIt() throws Exception {
        MessageDigest.getInstance("MD5");
    }
}
"#,
    );

    // Sibling configuration properties file.
    ws.write(
        "src/resources/app.properties",
        "# Application config\ndb.mode = strict\n[security]\nissuer = \"acme-corp\"\n",
    );

    let controllers_dir = ws.path().join("src/controllers");
    let scanner = Scanner::new(ScanConfig {
        packs: vec![RulePack::Sast],
        ..ScanConfig::default()
    });
    let report = scanner
        .scan_path(&controllers_dir)
        .expect("scan controllers subdirectory");

    // `files_scanned` must ONLY count target files, never sibling context files.
    assert_eq!(report.stats.files_scanned, 1);
    assert_eq!(report.stats.files_parsed, 1);
    assert!(
        report.stats.cross_file_edges >= 1,
        "expected cross-directory call edge into sibling QueryHelper; stats = {:?}",
        report.stats
    );

    // Cross-directory SQLi in UserController.java must be detected via sibling summary!
    let sqli = report
        .findings
        .iter()
        .find(|f| f.rule_id == "maple/sqli" && f.location.path == "UserController.java");
    assert!(
        sqli.is_some(),
        "expected SQLi finding in UserController.java via sibling QueryHelper summary; findings = {:?}",
        report.findings
    );

    // ZERO findings may be emitted for context_only sibling files or unrelated siblings!
    assert!(
        report
            .findings
            .iter()
            .all(|f| f.location.path == "UserController.java"),
        "context_only sibling files must never emit findings; got {:?}",
        report.findings
    );
    assert!(
        !report
            .findings
            .iter()
            .any(|f| f.rule_id == "maple/weak-hash"),
        "direct findings in context_only sibling QueryHelper must be suppressed; got {:?}",
        report.findings
    );

    // Verify `ResourceProperties` parses `.properties` and `.ini` config files cleanly.
    let mut props = maple::engine::ResourceProperties::default();
    props.parse_into("# comment\ndb.mode = strict\n[security]\nissuer = \"acme-corp\"\n");
    assert_eq!(props.get("db.mode"), Some("strict"));
    assert_eq!(props.get("issuer"), Some("acme-corp"));
    assert_eq!(props.get("security.issuer"), Some("acme-corp"));

    // Verify Maven-style `src/main/java/.../controllers` discovers both sibling `helpers/`
    // and companion `src/main/resources/*.properties` (bounded & skipping target files).
    let maven_ws = TempWorkspace::new("sibling_maven");
    maven_ws.write(
        "src/main/java/com/acme/controllers/OrderServlet.java",
        r#"package com.acme.controllers;

import com.acme.helpers.*;

public class OrderServlet {
    public String handle(String raw) {
        Formatter fmt = FormatterFactory.create();
        return fmt.format(raw);
    }
}
"#,
    );
    maven_ws.write(
        "src/main/java/com/acme/helpers/Formatter.java",
        "package com.acme.helpers;\npublic interface Formatter { String format(String s); }\n",
    );
    maven_ws.write(
        "src/main/java/com/acme/helpers/FormatterFactory.java",
        "package com.acme.helpers;\npublic class FormatterFactory { public static Formatter create() { return new SafeFormatter(); } }\n",
    );
    maven_ws.write(
        "src/main/java/com/acme/helpers/SafeFormatter.java",
        "package com.acme.helpers;\npublic class SafeFormatter implements Formatter { public String format(String s) { return \"fixed\"; } }\n",
    );
    maven_ws.write(
        "src/main/resources/service.properties",
        "formatter.impl = SafeFormatter\n",
    );

    let maven_target = maven_ws.path().join("src/main/java/com/acme/controllers");
    let servlet_src = fs::read_to_string(maven_target.join("OrderServlet.java")).unwrap();
    let mut java_parser = Parser::new(Language::java());
    let servlet_tree = java_parser.parse(&servlet_src).expect("parse java servlet");
    let lowered_target = vec![maple_lower::lower_file(
        0,
        "OrderServlet.java",
        "java",
        &servlet_tree,
    )];
    let sib_ctx = maple::engine::discover_sibling_context_files(
        &maven_target,
        &lowered_target,
        &ScanConfig::default(),
    );
    assert_eq!(
        sib_ctx.source_files.len(),
        3,
        "expected all 3 sibling helper files via wildcard import; got {:?}",
        sib_ctx
            .source_files
            .iter()
            .map(|(p, _, _)| p)
            .collect::<Vec<_>>()
    );
    assert_eq!(
        sib_ctx.properties.get("formatter.impl"),
        Some("SafeFormatter")
    );
}

#[test]
fn single_file_sibling_resolution_with_python_local_import_and_root_bounds() {
    let ws = TempWorkspace::new("single_file_py_sib");

    // Project root marker stops ancestor climbing above `proj/`.
    ws.write("proj/pyproject.toml", "[project]\nname = \"demo\"\n");

    // Unrelated file outside the project root must NEVER be loaded.
    ws.write(
        "outside_repo/myapp/factory.py",
        "import hashlib\ndef run_query(uid):\n    hashlib.md5(uid.encode())\n",
    );

    // Target single file inside `proj/web/routes.py` using a function-local Python import!
    ws.write(
        "proj/web/routes.py",
        r#"from flask import Flask, request

app = Flask(__name__)

@app.route("/user")
def show_user():
    import myapp.factory
    uid = request.args.get("uid")
    return myapp.factory.lookup_user(uid)
"#,
    );

    // Sibling helper inside `proj/myapp/factory.py` (context-only: summary feeds SQLi into
    // `routes.py`, while its own direct weak-hash finding MUST be suppressed).
    ws.write(
        "proj/myapp/factory.py",
        r#"import hashlib

def lookup_user(uid):
    hashlib.md5(b"seed")
    sql = "SELECT * FROM users WHERE id = '" + uid + "'"
    cursor.execute(sql)
    return "ok"
"#,
    );

    // Unrelated directory inside `proj/` not matching imports must be skipped.
    ws.write(
        "proj/unrelated_dir/noise.py",
        "import hashlib\ndef noisy():\n    hashlib.md5(b'x')\n",
    );

    let routes_file = ws.path().join("proj/web/routes.py");
    let scanner = Scanner::new(ScanConfig {
        packs: vec![RulePack::Sast],
        ..ScanConfig::default()
    });
    let report = scanner
        .scan_path(&routes_file)
        .expect("scan single python file with local import");

    assert_eq!(report.stats.files_scanned, 1);
    assert_eq!(report.stats.files_parsed, 1);
    assert!(
        report.stats.cross_file_edges >= 1,
        "expected cross-file call edge from single-file target into sibling `myapp/factory.py`; stats = {:?}",
        report.stats
    );
    assert!(
        report
            .findings
            .iter()
            .any(|f| f.rule_id == "maple/sqli" && f.location.path == "routes.py"),
        "expected SQLi finding in routes.py via single-file sibling summary; findings = {:?}",
        report.findings
    );
    assert!(
        report
            .findings
            .iter()
            .all(|f| f.location.path == "routes.py"),
        "context_only sibling files must never emit findings; got {:?}",
        report.findings
    );
    assert!(
        !report
            .findings
            .iter()
            .any(|f| f.rule_id == "maple/weak-hash"),
        "direct weak-hash in sibling factory.py must stay suppressed; got {:?}",
        report.findings
    );

    // Scanning the project root directory itself must NOT climb into parent directories.
    let proj_root = ws.path().join("proj");
    let lowered_dummy = vec![{
        let mut py_parser = Parser::new(Language::python());
        let src = fs::read_to_string(&routes_file).unwrap();
        let tree = py_parser.parse(&src).expect("parse routes.py");
        maple_lower::lower_file(0, "web/routes.py", "python", &tree)
    }];
    let root_sib = maple::engine::discover_sibling_context_files(
        &proj_root,
        &lowered_dummy,
        &ScanConfig::default(),
    );
    assert!(
        root_sib.source_files.is_empty(),
        "scanning a project root directory must NOT climb above it for sibling files; got {:?}",
        root_sib
            .source_files
            .iter()
            .map(|(p, _, _)| p)
            .collect::<Vec<_>>()
    );
}

#[test]
fn remediation_arms_cover_rules_29_through_38() {
    let fallback = maple::sast_remediation(999);
    for rule_id in 29..=38 {
        let msg = maple::sast_remediation(rule_id);
        assert!(
            !msg.is_empty() && msg != fallback,
            "expected dedicated remediation text for rule_id {rule_id}"
        );
    }
}

#[test]
fn mnet_v3_auto_discovered_assertion_macro_suppresses_null_deref() {
    let scanner = Scanner::new(ScanConfig {
        packs: vec![RulePack::Sast],
        ..ScanConfig::default()
    });

    // Guarded: custom C assertion macro (zero hardcoded name) discovered via MNET0003
    // Pass 1.5 Graph+Structural assembly inference suppresses the guarded null-deref FP.
    let guarded_c = r#"
#include <stdlib.h>
#define custom_verify_invariant(cond) ((cond)?(void)0:(fail_trap(),abort()))

void fail_trap(void) {
    abort();
}

void worker_one(void) {
    int *ptr = (int *)malloc(sizeof(int));
    custom_verify_invariant(ptr != NULL);
    *ptr = 1;
    free(ptr);
}

void worker_two(void) {
    int *buf = (int *)malloc(sizeof(int));
    custom_verify_invariant(buf != NULL);
    *buf = 2;
    free(buf);
}

void worker_three(void) {
    int *slot = (int *)malloc(sizeof(int));
    custom_verify_invariant(slot != NULL);
    *slot = 3;
    free(slot);
}
"#;

    let guarded_report = scanner
        .scan_in_memory(&[("guarded.c".to_string(), "c", guarded_c.to_string())])
        .expect("scan guarded C file");
    let guarded_nulls: Vec<_> = guarded_report
        .findings
        .iter()
        .filter(|f| f.rule_id == "maple/null-deref")
        .collect();
    assert!(
        guarded_nulls.is_empty(),
        "MNET v3 auto-discovered assertion macro must suppress guarded null-deref findings; got {:?}",
        guarded_nulls
    );

    // Negative control: omitting the macro guard MUST still fire `maple/null-deref`.
    let unguarded_c = r#"
#include <stdlib.h>
#define custom_verify_invariant(cond) ((cond)?(void)0:(fail_trap(),abort()))

void fail_trap(void) {
    abort();
}

void worker_one(void) {
    int *ptr = (int *)malloc(sizeof(int));
    *ptr = 1;
    free(ptr);
}

void worker_two(void) {
    int *buf = (int *)malloc(sizeof(int));
    custom_verify_invariant(buf != NULL);
    *buf = 2;
    free(buf);
}

void worker_three(void) {
    int *slot = (int *)malloc(sizeof(int));
    custom_verify_invariant(slot != NULL);
    *slot = 3;
    free(slot);
}
"#;

    let unguarded_report = scanner
        .scan_in_memory(&[("unguarded.c".to_string(), "c", unguarded_c.to_string())])
        .expect("scan unguarded C file");
    assert!(
        unguarded_report
            .findings
            .iter()
            .any(|f| f.rule_id == "maple/null-deref"),
        "omitting the assertion macro must still fire maple/null-deref; findings = {:?}",
        unguarded_report.findings
    );
}

#[test]
fn mnet_v3_distributional_config_secret_vs_repo_enum_schema() {
    let scanner = Scanner::new(ScanConfig {
        packs: vec![RulePack::Sast, RulePack::Iac],
        ..ScanConfig::default()
    });

    let enum_vals = [
        "ALPHA_MODE",
        "BETA_MODE",
        "GAMMA_MODE",
        "DELTA_MODE",
        "EPSILON_MODE",
        "ZETA_MODE",
        "ETA_MODE",
        "THETA_MODE",
        "IOTA_MODE",
        "KAPPA_MODE",
    ];

    let mut files: Vec<(String, &'static str, String)> = enum_vals
        .iter()
        .enumerate()
        .map(|(idx, val)| {
            (
                format!("schema_{idx:02}.json"),
                "json",
                format!("{{\n  \"mode_id\": {idx},\n  \"token\": \"{val}\"\n}}\n"),
            )
        })
        .collect();

    // 10-file schema-enum repo: MNET0003 distributional config/secret model suppresses all 10 benign enum FPs.
    let clean_report = scanner
        .scan_in_memory(&files)
        .expect("scan benign JSON enum schema repo");
    let clean_cfg_secrets: Vec<_> = clean_report
        .findings
        .iter()
        .filter(|f| f.rule_id == "MAPLE-CFG-001")
        .collect();
    assert!(
        clean_cfg_secrets.is_empty(),
        "10 uppercase enum schema values for `token` must produce 0 MAPLE-CFG-001 findings; got {:?}",
        clean_cfg_secrets
    );

    // Add 11th file with a genuine high-entropy secret outlier: MUST still fire MAPLE-CFG-001!
    files.push((
        "prod_creds.json".to_string(),
        "json",
        "{\n  \"token\": \"k9Xp4mQ2vR8nL5wZ7yB3cF6hJ1dT0sA\"\n}\n".to_string(),
    ));
    let mixed_report = scanner
        .scan_in_memory(&files)
        .expect("scan mixed JSON schema + real secret repo");
    let mixed_cfg_secrets: Vec<_> = mixed_report
        .findings
        .iter()
        .filter(|f| f.rule_id == "MAPLE-CFG-001")
        .collect();
    assert_eq!(
        mixed_cfg_secrets.len(),
        1,
        "11th high-entropy token file must fire exactly 1 MAPLE-CFG-001 finding; got {:?}",
        mixed_cfg_secrets
    );
    assert_eq!(mixed_cfg_secrets[0].location.path, "prod_creds.json");
}

#[test]
fn mnet_v3_internal_sink_wrapper_vs_external_http_entrypoint() {
    let scanner = Scanner::new(ScanConfig {
        packs: vec![RulePack::Sast],
        ..ScanConfig::default()
    });

    // 12-file repo with an internal sink wrapper `run_raw_query(sql)` called by clean internal callers.
    let mut base_files: Vec<(String, &'static str, String)> = vec![
        (
            "core/query_runner.py".to_string(),
            "python",
            r#"def run_raw_query(sql):
    q = "SELECT * FROM records WHERE id = '" + sql + "'"
    cursor.execute(q)
"#
            .to_string(),
        ),
        (
            "jobs/report_a.py".to_string(),
            "python",
            "from core.query_runner import run_raw_query\n\ndef job_a():\n    return run_raw_query(\"active\")\n"
                .to_string(),
        ),
        (
            "jobs/report_b.py".to_string(),
            "python",
            "from core.query_runner import run_raw_query\n\ndef job_b():\n    return run_raw_query(\"archived\")\n"
                .to_string(),
        ),
        (
            "jobs/report_c.py".to_string(),
            "python",
            "from core.query_runner import run_raw_query\n\ndef job_c():\n    return run_raw_query(\"pending\")\n"
                .to_string(),
        ),
    ];
    for i in 0..8 {
        base_files.push((
            format!("modules/mod_{i:02}.py"),
            "python",
            format!("def helper_{i:02}(val):\n    return val\n"),
        ));
    }

    let clean_report = scanner
        .scan_in_memory(&base_files)
        .expect("scan 12-file internal wrapper repo");
    let clean_sqli: Vec<_> = clean_report
        .findings
        .iter()
        .filter(|f| f.rule_id == "maple/sqli")
        .collect();
    assert!(
        clean_sqli.is_empty(),
        "internal framework sink wrapper with only clean callers must suppress speculative param SQLi; got {:?}",
        clean_sqli
    );

    // Adding an HTTP handler passing `request.GET["q"]` into `run_raw_query` MUST still fire `maple/sqli`!
    let mut http_files = base_files;
    http_files.push((
        "web/search_view.py".to_string(),
        "python",
        r#"from core.query_runner import run_raw_query

@app.get("/search")
def search_view(request):
    q = request.GET["q"]
    return run_raw_query(q)
"#
        .to_string(),
    ));

    let http_report = scanner
        .scan_in_memory(&http_files)
        .expect("scan 13-file repo with HTTP entrypoint calling wrapper");
    let http_sqli: Vec<_> = http_report
        .findings
        .iter()
        .filter(|f| f.rule_id == "maple/sqli")
        .collect();
    assert!(
        !http_sqli.is_empty(),
        "HTTP handler passing request.GET[\"q\"] into run_raw_query must still fire maple/sqli; findings = {:?}",
        http_report.findings
    );
    assert!(
        http_sqli
            .iter()
            .any(|f| f.location.path == "web/search_view.py"),
        "expected maple/sqli finding reported at HTTP entrypoint web/search_view.py; got {:?}",
        http_sqli
    );
}

#[test]
fn primitive1_demand_driven_differential_ast_proofs() {
    let scanner = Scanner::new(ScanConfig {
        packs: vec![RulePack::Sast],
        ..ScanConfig::default()
    });

    // 1. Zero-catalog unknown external sinks + cross-file helper + cross-file OOP builder
    //    + HTTP HTML return + HTML escape bypass in `href`, PLUS prose/safe suppression!
    let files = vec![
        (
            "helpers.py".to_string(),
            "python",
            r#"def make_where(user_name):
    return f"WHERE name = '{user_name}'"
"#
            .to_string(),
        ),
        (
            "builder.py".to_string(),
            "python",
            r#"class QueryBuilder:
    def where_org(self, org):
        self.clause = f"WHERE org = '{org}'"
        return self

    def build(self):
        return f"SELECT * FROM accounts {self.clause}"
"#
            .to_string(),
        ),
        (
            "routes.py".to_string(),
            "python",
            r#"import html
from helpers import make_where
from builder import QueryBuilder

@app.get("/helper_sqli")
def helper_sqli(request):
    u = request.args["u"]
    w = make_where(u)
    q = "SELECT * FROM users " + w
    proprietary_wire_driver(q)

@app.get("/builder_sqli")
def builder_sqli(request):
    org = request.args["org"]
    b = QueryBuilder()
    b.where_org(org)
    q = b.build()
    proprietary_wire_driver(q)

@app.get("/http_return_xss")
def http_return_xss(request):
    who = request.args["who"]
    return f"<h1>Hello {who}</h1>"

@app.get("/http_return_safe")
def http_return_safe(request):
    who = html.escape(request.args["who"])
    return f"<h1>Hello {who}</h1>"

@app.get("/http_return_href_bypass")
def http_return_href_bypass(request):
    dest = html.escape(request.args["dest"])
    return f"<a href='{dest}'>go</a>"

@app.get("/prose_and_logs")
def prose_and_logs(request):
    item = request.args["item"]
    msg = f"Select an option from the menu: {item}"
    audit_emit(msg)
    status = f"Plain status: {item}"
    audit_emit(status)
"#
            .to_string(),
        ),
    ];

    let report = scanner
        .scan_in_memory(&files)
        .expect("scan primitive1 end-to-end");

    let route_hits: Vec<_> = report
        .findings
        .iter()
        .filter(|f| f.location.path == "routes.py")
        .collect();

    assert!(
        route_hits
            .iter()
            .any(|f| f.rule_id == "maple/sqli" && f.location.start_line == 10),
        "expected zero-catalog cross-file helper SQLi at routes.py:10; got {:?}",
        route_hits
    );
    assert!(
        route_hits
            .iter()
            .any(|f| f.rule_id == "maple/sqli" && f.location.start_line == 18),
        "expected zero-catalog cross-file OOP builder SQLi at routes.py:18; got {:?}",
        route_hits
    );
    assert!(
        route_hits
            .iter()
            .any(|f| f.rule_id == "maple/xss" && f.location.start_line == 23),
        "expected HTTP HTML return XSS at routes.py:23; got {:?}",
        route_hits
    );
    assert!(
        !route_hits.iter().any(|f| f.location.start_line == 28),
        "html.escape inside <h1> must be proven AST-invariant (safe) at routes.py:28; got {:?}",
        route_hits
    );
    assert!(
        route_hits
            .iter()
            .any(|f| f.rule_id == "maple/xss" && f.location.start_line == 33),
        "html.escape inside <a href> must still be caught via URI scheme bypass at routes.py:33; got {:?}",
        route_hits
    );
    assert!(
        !route_hits.iter().any(|f| f.location.start_line >= 35),
        "plain prose and non-HTML text return must produce 0 FPs; got {:?}",
        route_hits
    );
}

#[test]
fn primitive1_bidirectional_boundaries_wrong_slot_and_code_ast_proofs() {
    let scanner = Scanner::new(ScanConfig {
        packs: vec![RulePack::Sast],
        ..ScanConfig::default()
    });

    let files = vec![
        (
            "repo.py".to_string(),
            "python",
            r#"def find_users(where_clause):
    q = "SELECT * FROM users " + where_clause
    proprietary_driver(q)

def run_raw(sql):
    proprietary_driver(sql)
"#
            .to_string(),
        ),
        (
            "runner.py".to_string(),
            "python",
            r#"class QueryRunner:
    def where_org(self, org):
        self.clause = f"WHERE org = '{org}'"
        return self

    def execute(self):
        q = f"SELECT * FROM accounts {self.clause}"
        proprietary_driver(q)
"#
            .to_string(),
        ),
        (
            "routes.py".to_string(),
            "python",
            r#"import re
from repo import find_users, run_raw
from runner import QueryRunner

@app.get("/split_sqli")
def split_sqli(request):
    u = request.args["u"]
    w = f"WHERE name = '{u}'"
    find_users(w)

@app.get("/wrapper_sqli")
def wrapper_sqli(request):
    u = request.args["u"]
    q = f"SELECT * FROM orders WHERE id = '{u}'"
    run_raw(q)

@app.get("/oop_runner_sqli")
def oop_runner_sqli(request):
    org = request.args["org"]
    r = QueryRunner()
    r.where_org(org)
    r.execute()

@app.get("/join_sqli")
def join_sqli(request):
    tag = request.args["tag"]
    parts = ["SELECT * FROM items WHERE tag = '", tag, "'"]
    q = "".join(parts)
    proprietary_driver(q)

@app.get("/sql_escape_slots")
def sql_escape_slots(request):
    name = conn.escape_string(request.args["name"])
    q_safe = f"SELECT * FROM users WHERE name = '{name}'"
    cursor.execute(q_safe)
    uid = conn.escape_string(request.args["uid"])
    q_unquoted = f"SELECT * FROM users WHERE id = {uid}"
    cursor.execute(q_unquoted)

@app.get("/eval_slots")
def eval_slots(request):
    raw = request.args["raw"]
    eval(f"lookup('{raw}')")
    alnum = request.args["alnum"]
    if re.fullmatch(r"[a-zA-Z0-9_]+", alnum):
        eval(f"lookup('{alnum}')")
        eval(f"calc({alnum})")
    num = request.args["num"]
    if re.fullmatch(r"[0-9]+", num):
        eval(f"calc({num})")
"#
            .to_string(),
        ),
    ];

    let report = scanner
        .scan_in_memory(&files)
        .expect("scan primitive1 bidirectional & code AST proofs");

    let route_hits: Vec<_> = report
        .findings
        .iter()
        .filter(|f| f.location.path == "routes.py")
        .collect();

    assert!(
        route_hits
            .iter()
            .any(|f| f.rule_id == "maple/sqli" && f.location.start_line == 9),
        "expected split-boundary SQLi at routes.py:9; got {:?}",
        route_hits
    );
    assert!(
        route_hits
            .iter()
            .any(|f| f.rule_id == "maple/sqli" && f.location.start_line == 15),
        "expected wrapped external SQLi at routes.py:15; got {:?}",
        route_hits
    );
    assert!(
        route_hits
            .iter()
            .any(|f| f.rule_id == "maple/sqli" && f.location.start_line == 22),
        "expected OOP runner SQLi at routes.py:22; got {:?}",
        route_hits
    );
    assert!(
        route_hits
            .iter()
            .any(|f| f.rule_id == "maple/sqli" && f.location.start_line == 29),
        "expected IR-native list join SQLi at routes.py:29; got {:?}",
        route_hits
    );
    assert!(
        !route_hits
            .iter()
            .any(|f| f.rule_id == "maple/sqli" && f.location.start_line == 35),
        "escape_sql inside single-quoted SQL literal must be proven AST-invariant (routes.py:35); got {:?}",
        route_hits
    );
    assert!(
        route_hits
            .iter()
            .any(|f| f.rule_id == "maple/sqli" && f.location.start_line == 38),
        "escape_sql inside unquoted SQL WHERE id = {{uid}} must be caught (routes.py:38); got {:?}",
        route_hits
    );
    assert!(
        route_hits
            .iter()
            .any(|f| f.rule_id == "maple/code-injection" && f.location.start_line == 43),
        "raw eval(f\"lookup('{{raw}}')\") must be caught (routes.py:43); got {:?}",
        route_hits
    );
    assert!(
        !route_hits
            .iter()
            .any(|f| f.rule_id == "maple/code-injection" && f.location.start_line == 46),
        "[a-zA-Z0-9_] inside quoted eval(f\"lookup('{{alnum}}')\") must be proven AST-invariant (routes.py:46); got {:?}",
        route_hits
    );
    assert!(
        route_hits
            .iter()
            .any(|f| f.rule_id == "maple/code-injection" && f.location.start_line == 47),
        "[a-zA-Z0-9_] inside unquoted eval(f\"calc({{alnum}})\") must be caught via keyword AST mutation (routes.py:47); got {:?}",
        route_hits
    );
    assert!(
        !route_hits
            .iter()
            .any(|f| f.rule_id == "maple/code-injection" && f.location.start_line == 50),
        "[0-9]+ inside unquoted eval(f\"calc({{num}})\") must be proven AST-invariant (routes.py:50); got {:?}",
        route_hits
    );
}

#[test]
fn primitive1_zero_shadow_xpath_bash_and_extern_bridges() {
    let scanner = Scanner::new(ScanConfig::default());

    // 1. On-demand XPathI (rule 9) + CodeI (rule 10) quoted-slot breakout verification via pure IR
    let py_src = r#"
from lxml import etree

@app.get("/xpath-safe")
def xpath_safe(request):
    user = request.args.get("u")
    if "'" in user:
        return
    q = f"//account[@name='{user}']"
    tree = etree.fromstring("<root/>")
    tree.xpath(q)

@app.get("/xpath-vuln")
def xpath_vuln(request):
    user = request.args.get("u")
    if "'" in user:
        return
    q = f"//account[@id={user}]"
    tree = etree.fromstring("<root/>")
    tree.xpath(q)

@app.get("/eval-safe")
def eval_safe(request):
    user = request.args.get("u")
    if "'" in user or "\\" in user or "\n" in user or "\r" in user:
        return
    eval(f"lookup('{user}')")

@app.get("/eval-newline-breakout")
def eval_newline_breakout(request):
    user = request.args.get("u")
    if "'" in user or "\\" in user:
        return
    eval(f"lookup('{user}')")
"#;
    let rep_py = scanner
        .scan_in_memory(&[("guards.py".to_string(), "python", py_src.into())])
        .expect("scan guards.py");
    assert!(
        !rep_py
            .findings
            .iter()
            .any(|f| f.rule_id == "maple/xpathi" && f.location.start_line <= 12),
        "single-quoted XPath with `'` blocked must be suppressed via on-demand IR; got {:?}",
        rep_py.findings
    );
    assert!(
        rep_py
            .findings
            .iter()
            .any(|f| f.rule_id == "maple/xpathi" && f.location.start_line >= 18),
        "unquoted XPath with only `'` blocked must still fire; got {:?}",
        rep_py.findings
    );
    assert!(
        !rep_py
            .findings
            .iter()
            .any(|f| f.rule_id == "maple/code-injection" && f.location.start_line <= 28),
        "single-quoted eval with `'`, `\\`, `\\n`, `\\r` blocked must be proven AST-invariant; got {:?}",
        rep_py.findings
    );
    assert!(
        rep_py.findings.iter().any(|f| {
            f.rule_id == "maple/code-injection"
                && f.location.start_line >= 30
                && f.message.contains("Ironoak PYTHON AST")
        }),
        "single-quoted eval missing newline exclusion must still be flagged by differential Python AST prover; got {:?}",
        rep_py.findings
    );

    // 2. Bash `printf -v` + double-quoted interpolation emit pure IR concat for differential proof
    let sh_src = r#"#!/usr/bin/env bash
uid="$1"
printf -v q "SELECT * FROM items WHERE id = '%s'" "$uid"
sqlite3 app.db "$q"
"#;
    let rep_sh = scanner
        .scan_in_memory(&[("query.sh".to_string(), "bash", sh_src.into())])
        .expect("scan query.sh");
    assert!(
        rep_sh
            .findings
            .iter()
            .any(|f| f.rule_id == "maple/sqli" && f.message.contains("Ironoak SQL AST")),
        "Bash printf -v must be verified via Ironoak SQL AST from pure IR; got {:?}",
        rep_sh.findings
    );

    // 3. Bodiless TS `declare function` HTML shape + Rust `extern "C"` SQL shape via zero-catalog proof
    let ts_src = r#"
declare function mountFragment(markup: string): void;

export function renderCard(req: any, res: any) {
    const bio = req.query.bio;
    const html = "<div class='card'>" + bio + "</div>";
    mountFragment(html);
}
"#;
    let rep_ts = scanner
        .scan_in_memory(&[("card.ts".to_string(), "typescript", ts_src.into())])
        .expect("scan card.ts");
    assert!(
        rep_ts
            .findings
            .iter()
            .any(|f| f.rule_id == "maple/xss" && f.message.contains("Ironoak HTML AST")),
        "bodiless TS declare function must fire XSS via differential HTML AST proof; got {:?}",
        rep_ts.findings
    );

    let rs_src = r#"
extern "C" {
    fn raw_sql_bridge(q: *const u8);
}

#[actix_web::get("/lookup")]
pub fn lookup(name: String) {
    let sql = format!("SELECT * FROM records WHERE name = '{}'", name);
    let ptr = sql.as_ptr();
    raw_sql_bridge(ptr);
}
"#;
    let rep_rs = scanner
        .scan_in_memory(&[("bridge.rs".to_string(), "rust", rs_src.into())])
        .expect("scan bridge.rs");
    assert!(
        rep_rs
            .findings
            .iter()
            .any(|f| f.rule_id == "maple/sqli" && f.message.contains("Ironoak SQL AST")),
        "bodiless Rust extern \"C\" must fire SQLi via differential SQL AST proof; got {:?}",
        rep_rs.findings
    );
}

#[test]
fn compiler_laws_posix_free_fn_stdout_map_get_and_ssrf_authority() {
    let scanner = Scanner::new(ScanConfig {
        packs: vec![RulePack::Sast],
        ..ScanConfig::default()
    });

    // 1. C POSIX Free-Function Law:
    //    `mt->unlink(key, val)` is a struct function-pointer callback (NOT POSIX unlink),
    //    while free `unlink(user_path)` IS a POSIX path-traversal sink.
    let c_src = r#"
#include <unistd.h>

typedef struct ModuleType {
    void (*unlink)(const char *key, void *val);
} ModuleType;

int main(int argc, char **argv) {
    ModuleType *mt = get_module_type();
    char *user_path = argv[1];
    mt->unlink(user_path, 0);
    unlink(user_path);
    return 0;
}
"#;
    let rep_c = scanner
        .scan_in_memory(&[("module.c".to_string(), "c", c_src.into())])
        .expect("scan module.c");
    let c_path_hits: Vec<_> = rep_c
        .findings
        .iter()
        .filter(|f| f.rule_id == "maple/path-traversal")
        .collect();
    assert!(
        !c_path_hits.iter().any(|f| f.location.start_line == 11),
        "C struct callback mt->unlink(user_path, 0) must NOT fire path-traversal; got {:?}",
        c_path_hits
    );
    assert!(
        c_path_hits.iter().any(|f| f.location.start_line == 12),
        "C free POSIX unlink(user_path) MUST fire path-traversal; got {:?}",
        c_path_hits
    );

    // 2. Terminal stdout/stderr Stream Separation:
    //    `self.stdout.write(user_msg)` is CLI output (NOT HTTP XSS),
    //    while `response.write(user_msg)` IS an HTTP XSS sink.
    let py_stdout_src = r#"
class Command:
    @app.get("/cli-and-http")
    def handle(self, request, response):
        user_msg = request.args.get("msg")
        self.stdout.write(user_msg)
        response.write(user_msg)
"#;
    let rep_stdout = scanner
        .scan_in_memory(&[("cmd.py".to_string(), "python", py_stdout_src.into())])
        .expect("scan cmd.py");
    let xss_hits: Vec<_> = rep_stdout
        .findings
        .iter()
        .filter(|f| f.rule_id == "maple/xss")
        .collect();
    assert!(
        !xss_hits.iter().any(|f| f.location.start_line == 6),
        "self.stdout.write(user_msg) must NOT fire maple/xss; got {:?}",
        xss_hits
    );
    assert!(
        xss_hits.iter().any(|f| f.location.start_line == 7),
        "response.write(user_msg) MUST fire maple/xss; got {:?}",
        xss_hits
    );

    // 3. MNET Generic Accessor Guard:
    //    `renderState.styles.get(user_key)` is an in-memory Map/DOM lookup (NOT SSRF),
    //    while `fetch(user_url)` IS an SSRF sink.
    let js_src = r#"
export function handle(req, res) {
    const user_key = req.query.key;
    const user_url = req.query.url;
    const style = renderState.styles.get(user_key);
    fetch(user_url);
    return style;
}
"#;
    let rep_js = scanner
        .scan_in_memory(&[("render.js".to_string(), "javascript", js_src.into())])
        .expect("scan render.js");
    let js_ssrf_hits: Vec<_> = rep_js
        .findings
        .iter()
        .filter(|f| f.rule_id == "maple/ssrf")
        .collect();
    assert!(
        !js_ssrf_hits.iter().any(|f| f.location.start_line == 5),
        "renderState.styles.get(user_key) must NOT fire maple/ssrf; got {:?}",
        js_ssrf_hits
    );
    assert!(
        js_ssrf_hits.iter().any(|f| f.location.start_line == 6),
        "fetch(user_url) MUST fire maple/ssrf; got {:?}",
        js_ssrf_hits
    );

    // 4. RFC 3986 URL Authority/Origin Invariance for SSRF:
    //    - dynamic host `https://{host}/api` -> CAUGHT
    //    - static authority `https://api.example.com/v1/users/{uid}` -> SUPPRESSED (Case A)
    //    - static loopback + numeric port `http://127.0.0.1:{int(port)}/mcp` -> SUPPRESSED
    //    - static loopback + authority-breaker-excluded port -> SUPPRESSED (Case B)
    //    - static loopback + raw port `http://127.0.0.1:{raw_port}/mcp` -> CAUGHT (`@` host override)
    let py_ssrf_src = r##"
@app.get("/ssrf-cases")
def ssrf_cases(request):
    host = request.args.get("host")
    uid = request.args.get("uid")
    port = request.args.get("port")
    guarded_port = request.args.get("guarded_port")
    raw_port = request.args.get("raw_port")

    fetch(f"https://{host}/api")
    fetch(f"https://api.example.com/v1/users/{uid}")
    fetch(f"http://127.0.0.1:{int(port)}/mcp")
    fetch(f"http://127.0.0.1:{raw_port}/mcp")
    if "@" in guarded_port or "/" in guarded_port or "\\" in guarded_port or "?" in guarded_port or "#" in guarded_port:
        return
    fetch(f"http://127.0.0.1:{guarded_port}/mcp")
"##;
    let rep_ssrf = scanner
        .scan_in_memory(&[("ssrf.py".to_string(), "python", py_ssrf_src.into())])
        .expect("scan ssrf.py");
    let py_ssrf_hits: Vec<_> = rep_ssrf
        .findings
        .iter()
        .filter(|f| f.rule_id == "maple/ssrf")
        .collect();
    assert!(
        py_ssrf_hits.iter().any(|f| f.location.start_line == 10),
        "fetch(f\"https://{{host}}/api\") MUST fire maple/ssrf (line 10); got {:?}",
        py_ssrf_hits
    );
    assert!(
        !py_ssrf_hits.iter().any(|f| f.location.start_line == 11),
        "fetch(f\"https://api.example.com/v1/users/{{uid}}\") must be suppressed by static authority (line 11); got {:?}",
        py_ssrf_hits
    );
    assert!(
        !py_ssrf_hits.iter().any(|f| f.location.start_line == 12),
        "fetch(f\"http://127.0.0.1:{{int(port)}}/mcp\") must be suppressed (line 12); got {:?}",
        py_ssrf_hits
    );
    assert!(
        py_ssrf_hits.iter().any(|f| f.location.start_line == 13),
        "fetch(f\"http://127.0.0.1:{{raw_port}}/mcp\") MUST fire maple/ssrf because `@` can override host (line 13); got {:?}",
        py_ssrf_hits
    );
    assert!(
        py_ssrf_hits.iter().any(|f| f.location.start_line == 16),
        "fetch(f\"http://127.0.0.1:{{guarded_port}}/mcp\") MUST still fire maple/ssrf (attacker-controlled loopback port enables internal service SSRF, line 16); got {:?}",
        py_ssrf_hits
    );
    assert!(
        rep_ssrf.stats.secondary_suppressed >= 1,
        "expected Case A (static authority) SSRF hit to be suppressed; stats = {:?}",
        rep_ssrf.stats
    );
}

#[test]
fn primitive1_polyglot_all_classes_and_compiler_laws_e2e() {
    let scanner = Scanner::new(ScanConfig {
        packs: vec![RulePack::Sast],
        ..ScanConfig::default()
    });

    // 1. PHP: Body-Driven Closed-Delimiter Synthesis (concrete `'"'.str_replace('"','""',$x).'"'`
    //    AND symbolic `$this->q . str_replace($this->q, $this->q . $this->q, $x) . $this->q`
    //    under UNSEEN arbitrary function names, plus negative broken wrapper), `is_float`,
    //    Deser (`allowed_classes => false`, MAC gate), pure-IR LFI path containment
    //    (`dirname(__FILE__) . '/views/' . basename($p) . '.php'` vs raw `require`),
    //    RFC 3875 `$_SERVER['DOCUMENT_ROOT'] . '/index.php'`, and `assert(bool_expr)`.
    let php_src = r#"<?php
class Quoter {
    private string $q = '"';
    public function xyzzy_wrap_concrete($v) {
        if ($v !== '*') {
            return '"' . str_replace('"', '""', $v) . '"';
        }
        return $v;
    }
    public function xyzzy_wrap_symbolic($v) {
        return $this->q . str_replace($this->q, $this->q . $this->q, $v) . $this->q;
    }
    public function xyzzy_wrap_broken($v) {
        return '"' . $v . '"';
    }
}
function handle_request($db) {
    $q = new Quoter();
    $raw = $_GET['q'];
    $seed = $_GET['seed'];
    if (is_float($seed)) {
        $db->query("SET SEED {$seed}");
    }
    $db->query("ALTER DATABASE " . $q->xyzzy_wrap_concrete($raw));
    $db->query("ALTER DATABASE " . $q->xyzzy_wrap_symbolic($raw));
    $db->query("ALTER DATABASE " . $q->xyzzy_wrap_broken($raw));
    $db->query("SELECT * FROM users WHERE name = '" . $raw . "'");

    $blob = $_COOKIE['state'];
    $sig = $_COOKIE['sig'];
    $safe_obj = unserialize($blob, ['allowed_classes' => false]);
    if (hash_equals(hash_hmac('sha256', $blob, $secret), $sig)) {
        $verified = unserialize($blob);
    }
    $bad_obj = unserialize($blob);

    $page = $_GET['page'];
    $safe_page = basename($page);
    require_once dirname(__FILE__) . '/views/' . $safe_page . '.php';
    require_once $page;

    require_once $_SERVER['DOCUMENT_ROOT'] . '/index.php';
    assert(count($raw) == count($page));
}
"#;
    let rep_php = scanner
        .scan_in_memory(&[("handler.php".to_string(), "php", php_src.into())])
        .expect("scan handler.php");
    let php_sqli: Vec<_> = rep_php
        .findings
        .iter()
        .filter(|f| f.rule_id == "maple/sqli")
        .collect();
    assert!(
        !php_sqli.iter().any(|f| f.location.start_line == 22),
        "PHP is_float guard must suppress SQLi at line 22; got {:?}",
        php_sqli
    );
    assert!(
        !php_sqli.iter().any(|f| f.location.start_line == 24),
        "Body-driven concrete closed-delimiter wrapper `xyzzy_wrap_concrete` must suppress SQLi at line 24; got {:?}",
        php_sqli
    );
    assert!(
        !php_sqli.iter().any(|f| f.location.start_line == 25),
        "Body-driven symbolic closed-delimiter wrapper `xyzzy_wrap_symbolic` must suppress SQLi at line 25; got {:?}",
        php_sqli
    );
    assert!(
        php_sqli.iter().any(|f| f.location.start_line == 26),
        "Broken wrapper `xyzzy_wrap_broken` (missing str_replace) MUST still fire SQLi at line 26; got {:?}",
        php_sqli
    );
    assert!(
        php_sqli.iter().any(|f| f.location.start_line == 27),
        "PHP raw SQL interpolation MUST fire at line 27; got {:?}",
        php_sqli
    );
    let php_deser: Vec<_> = rep_php
        .findings
        .iter()
        .filter(|f| f.rule_id == "maple/unsafe-deserialization")
        .collect();
    assert!(
        !php_deser.iter().any(|f| f.location.start_line == 31),
        "PHP unserialize with allowed_classes => false must be safe at line 31; got {:?}",
        php_deser
    );
    assert!(
        !php_deser.iter().any(|f| f.location.start_line == 33),
        "PHP MAC-verified unserialize must be safe at line 33; got {:?}",
        php_deser
    );
    assert!(
        php_deser.iter().any(|f| f.location.start_line == 35),
        "PHP raw unserialize MUST fire at line 35; got {:?}",
        php_deser
    );
    let php_codei: Vec<_> = rep_php
        .findings
        .iter()
        .filter(|f| f.rule_id == "maple/code-injection")
        .collect();
    assert!(
        !php_codei.iter().any(|f| f.location.start_line == 39),
        "Pure-IR path containment on dirname(__FILE__) + basename() + .php must suppress LFI at line 39; got {:?}",
        php_codei
    );
    assert!(
        php_codei.iter().any(|f| f.location.start_line == 40),
        "raw require_once $page MUST fire at line 40; got {:?}",
        php_codei
    );
    assert!(
        !php_codei.iter().any(|f| f.location.start_line == 42),
        "RFC 3875 $_SERVER['DOCUMENT_ROOT'] . '/index.php' must be clean at line 42; got {:?}",
        php_codei
    );
    assert!(
        !php_codei.iter().any(|f| f.location.start_line == 43),
        "assert(bool_expr) must not fire CodeI at line 43; got {:?}",
        php_codei
    );

    // 2. Ruby: `instance_eval(&block)` safe, nested parentheseless polymorphic `cast_type.deserialize decrypt(v)`
    //    clean, and raw `eval("puts '" + params[:x] + "'")` caught!
    let rb_types = r#"class TypeA
  def deserialize(v)
    v.to_s
  end
end
class TypeB
  def deserialize(v)
    v.to_i
  end
end
"#;
    let rb_src = r#"class Controller
  def run_block(&block)
    instance_eval(&block)
  end

  def decode_col(cast_type, value)
    cast_type.deserialize decrypt(value)
  end

  def bad_eval
    x = params[:code]
    eval("puts '" + x + "'")
  end
end
"#;
    let rep_rb = scanner
        .scan_in_memory(&[
            ("types.rb".to_string(), "ruby", rb_types.into()),
            ("controller.rb".to_string(), "ruby", rb_src.into()),
        ])
        .expect("scan ruby");
    let rb_crits: Vec<_> = rep_rb
        .findings
        .iter()
        .filter(|f| f.location.path == "controller.rb")
        .collect();
    assert!(
        !rb_crits.iter().any(|f| f.location.start_line == 3),
        "Ruby instance_eval(&block) must be safe at line 3; got {:?}",
        rb_crits
    );
    assert!(
        !rb_crits.iter().any(|f| f.location.start_line == 7),
        "Ruby polymorphic cast_type.deserialize decrypt(value) must not forge Deser at line 7; got {:?}",
        rb_crits
    );
    assert!(
        rb_crits
            .iter()
            .any(|f| f.rule_id == "maple/code-injection" && f.location.start_line == 12),
        "Ruby raw eval interpolation MUST fire CodeI at line 12; got {:?}",
        rb_crits
    );

    // 3. Java Path Traversal: algebraic containment (`^[a-zA-Z0-9_-]+$` under `/var/uploads/` -> safe)
    //    AND Phi-Node Multi-Branch Soundness (`try { int } catch { raw }` -> STILL CAUGHT!).
    let java_path_src = r#"import java.nio.file.*;
import javax.servlet.http.*;
public class UploadController {
    public void handle(HttpServletRequest req) throws Exception {
        String raw = req.getHeader("X-File");
        String safe = req.getParameter("slug");
        if (safe.matches("^[a-zA-Z0-9_-]+$")) {
            Files.readAllBytes(Paths.get("/var/uploads/" + safe + ".txt"));
        }
        String data;
        try { data = String.valueOf(Integer.parseInt(raw)); }
        catch (NumberFormatException e) { data = raw; }
        Files.write(Paths.get("/var/uploads/" + data), "ok".getBytes());
    }
}
"#;
    let rep_java = scanner
        .scan_in_memory(&[(
            "UploadController.java".to_string(),
            "java",
            java_path_src.into(),
        )])
        .expect("scan UploadController.java");
    let java_paths: Vec<_> = rep_java
        .findings
        .iter()
        .filter(|f| f.rule_id == "maple/path-traversal")
        .collect();
    assert!(
        !java_paths.iter().any(|f| f.location.start_line == 8),
        "regex-confined /var/uploads/ + slug + .txt must be proven path-invariant at line 8; got {:?}",
        java_paths
    );
    assert!(
        java_paths.iter().any(|f| f.location.start_line == 13),
        "try/catch phi-node path traversal MUST still fire at line 13; got {:?}",
        java_paths
    );

    // 4. C `#ifdef`/`#elif`/`#else`/`#endif` mutually exclusive CFG arms: zero UAF / Double-Free FP!
    let c_preproc_src = r#"#include <stdlib.h>
void custom_free(void *ptr) {
    if (ptr == NULL) return;
#ifdef HAVE_CUSTOM_FREE
    free_custom(ptr);
#elif HAVE_MALLOC_SIZE
    free(ptr);
#else
    char *realptr = (char *)ptr - 8;
    size_t sz = *(size_t *)realptr;
    (void)sz;
    free(realptr);
#endif
}
"#;
    let rep_c = scanner
        .scan_in_memory(&[("alloc.c".to_string(), "c", c_preproc_src.into())])
        .expect("scan alloc.c");
    assert!(
        !rep_c.findings.iter().any(|f| matches!(
            f.rule_id.as_str(),
            "maple/use-after-free" | "maple/double-free"
        )),
        "mutually exclusive #ifdef/#elif/#else arms must never produce UAF/DF; got {:?}",
        rep_c.findings
    );
}

#[test]
fn wave2b_rta_jobrunner_must_never_shadow_cursor_execute() {
    let scanner = Scanner::new(ScanConfig {
        packs: vec![RulePack::Sast],
        ..ScanConfig::default()
    });
    let job_runner_py = r#"
class JobRunner:
    def execute(self, job_name):
        return len(job_name)
"#;
    let app_py = r#"
from flask import request
def search_users():
    name = request.args.get("name")
    cursor.execute("SELECT * FROM users WHERE name = '" + name + "'")
"#;
    let rep = scanner
        .scan_in_memory(&[
            ("jobs.py".to_string(), "python", job_runner_py.into()),
            ("app.py".to_string(), "python", app_py.into()),
        ])
        .expect("scan python files");
    assert!(
        rep.findings
            .iter()
            .any(|f| f.rule_id == "maple/sqli" && f.location.path == "app.py"),
        "Unrelated JobRunner.execute MUST NEVER shadow cursor.execute SQLi; got {:?}",
        rep.findings
    );
}

#[test]
fn wave2b_pass_through_constructor_wrapper_and_ast_unit_tests() {
    let scanner = Scanner::new(ScanConfig {
        packs: vec![RulePack::Sast],
        ..ScanConfig::default()
    });

    // 1. Java: `Classes.getClass` -> `Class.forName` (receiver token match -> suppressed),
    //    bare pass-through constructor `FileWrapper(String p)` -> suppressed,
    //    constructor WITH `Const + Hole` injection shape `BadQuery(String u)` -> MUST STILL FIRE,
    //    `@Test` method & `TestCase` subclass method -> unit-test suppressed!
    let java_src = r#"import java.io.File;
import java.sql.Statement;
public class Classes {
    public static Class<?> getClass(String name) throws Exception {
        return Class.forName(name);
    }
}
public class FileWrapper {
    public File f;
    public FileWrapper(String p) {
        this.f = new File(p);
    }
}
public class BadQuery {
    public BadQuery(Statement stmt, String user) throws Exception {
        stmt.execute("SELECT * FROM users WHERE name = '" + user + "'");
    }
}
public class SampleTests {
    @Test
    public void verifySql(Statement stmt, String user) throws Exception {
        stmt.execute("SELECT * FROM users WHERE name = '" + user + "'");
    }
}
public class LegacySuite extends TestCase {
    public void checkQuery(Statement stmt, String user) throws Exception {
        stmt.execute("SELECT * FROM users WHERE name = '" + user + "'");
    }
}
"#;
    let rep_java = scanner
        .scan_in_memory(&[("Helpers.java".to_string(), "java", java_src.into())])
        .expect("scan Helpers.java");

    assert!(
        !rep_java.findings.iter().any(|f| f.location.start_line == 5),
        "Classes.getClass -> Class.forName pass-through wrapper must be suppressed; got {:?}",
        rep_java.findings
    );
    assert!(
        !rep_java
            .findings
            .iter()
            .any(|f| f.location.start_line == 11),
        "Bare pass-through constructor FileWrapper(String p) must be suppressed; got {:?}",
        rep_java.findings
    );
    assert!(
        rep_java
            .findings
            .iter()
            .any(|f| f.rule_id == "maple/sqli" && f.location.start_line == 16),
        "Constructor BadQuery with Const+Hole SQLi shape MUST still fire at line 16; got {:?}",
        rep_java.findings
    );
    assert!(
        !rep_java
            .findings
            .iter()
            .any(|f| f.location.start_line == 22),
        "@Test annotated method must be recognized as unit test; got {:?}",
        rep_java.findings
    );
    assert!(
        !rep_java
            .findings
            .iter()
            .any(|f| f.location.start_line == 27),
        "TestCase subclass method must be recognized as unit test; got {:?}",
        rep_java.findings
    );

    // 2. Go: `*testing.T` parameter marks unit-test harness (not a public library API root).
    let go_src = r#"package demo
import (
    "os/exec"
    "testing"
)
func RunHelper(t *testing.T, arg string) {
    exec.Command("sh", "-c", "echo " + arg).Run()
}
func RealLibraryExec(arg string) {
    exec.Command("sh", "-c", "echo " + arg).Run()
}
"#;
    let rep_go = scanner
        .scan_in_memory(&[("helpers.go".to_string(), "go", go_src.into())])
        .expect("scan helpers.go");
    assert!(
        !rep_go.findings.iter().any(|f| f.location.start_line == 7),
        "Go *testing.T function must be recognized as unit test; got {:?}",
        rep_go.findings
    );
    assert!(
        rep_go
            .findings
            .iter()
            .any(|f| f.rule_id == "maple/cmdi" && f.location.start_line == 10),
        "Non-test Go library function with Const+Hole CMDi MUST still fire; got {:?}",
        rep_go.findings
    );
}

#[test]
fn wave2b_zero_catalog_html_excludes_consumers_but_keeps_renderers_and_http_returns() {
    let scanner = Scanner::new(ScanConfig {
        packs: vec![RulePack::Sast],
        ..ScanConfig::default()
    });

    let php_src = r#"<?php
function handle_req($fp, $parser) {
    $u = $_GET['name'];
    do_action("after_update", "<div>" . $u . "</div>");
    apply_filters("format_tag", "<span>" . $u . "</span>");
    xml_parse($parser, "<item>" . $u . "</item>");
    fwrite($fp, "<p>" . $u . "</p>");
    $proc = new CustomTagProcessor("<div>" . $u . "</div>");
    render_html("<div class='hi'>" . $u . "</div>");
}
"#;
    let rep_php = scanner
        .scan_in_memory(&[("views.php".to_string(), "php", php_src.into())])
        .expect("scan views.php");
    let php_xss: Vec<_> = rep_php
        .findings
        .iter()
        .filter(|f| f.rule_id == "maple/xss")
        .collect();
    for suppressed_line in [4u32, 5, 6, 7, 8] {
        assert!(
            !php_xss
                .iter()
                .any(|f| f.location.start_line == suppressed_line),
            "Non-rendering HTML consumer at line {suppressed_line} must not fire zero-catalog XSS; got {:?}",
            php_xss
        );
    }
    assert!(
        php_xss.iter().any(|f| f.location.start_line == 9),
        "Unknown rendering helper render_html MUST still fire zero-catalog XSS at line 9; got {:?}",
        php_xss
    );

    let py_src = r#"
from flask import request
@app.route("/hello")
def hello():
    name = request.args.get("name")
    soup = BeautifulSoup("<div>" + name + "</div>", "html.parser")
    return "<h1>" + name + "</h1>"
"#;
    let rep_py = scanner
        .scan_in_memory(&[("app.py".to_string(), "python", py_src.into())])
        .expect("scan app.py");
    let py_xss: Vec<_> = rep_py
        .findings
        .iter()
        .filter(|f| f.rule_id == "maple/xss")
        .collect();
    assert!(
        !py_xss.iter().any(|f| f.location.start_line == 6),
        "BeautifulSoup parser must not fire zero-catalog XSS at line 6; got {:?}",
        py_xss
    );
    assert!(
        py_xss.iter().any(|f| f.location.start_line == 7),
        "HTTP entrypoint HTML return MUST still fire XSS at line 7; got {:?}",
        py_xss
    );
}

#[test]
fn wave2b_interprocedural_boolean_validators_universal_vs_existential_and_overrides() {
    let scanner = Scanner::new(ScanConfig {
        packs: vec![RulePack::Sast],
        ..ScanConfig::default()
    });

    // 1. Python cross-file boolean validators (ZERO hardcoded names!):
    //    - `xyz_digits(s)`: single-expr anchored regex -> safe on TRUE branch, vulnerable on FALSE!
    //    - `xyz_leaky(s, bypass)`: has unconstrained `return True` -> MUST STILL FIRE!
    //    - `xyz_second(a, b)`: validates ONLY `b` (`param_idx = 1`), NOT `a` (`param_idx = 0`)!
    //    - `validate_sql(s)`: fake validator returning `len(s) > 0` -> MUST override generic
    //      catalog name guess and STILL FIRE!
    let validators_py = r#"
import re

def xyz_digits(s):
    return re.fullmatch(r'^[0-9]+$', s) is not None

def xyz_leaky(s, bypass):
    if bypass:
        return True
    if not re.fullmatch(r'^[0-9]+$', s):
        return False
    return True

def xyz_second(a, b):
    return re.fullmatch(r'^[0-9]+$', b) is not None

def validate_sql(s):
    return len(s) > 0
"#;
    let routes_py = r#"
from flask import request
from validators import xyz_digits, xyz_leaky, xyz_second, validate_sql

def handler(cursor, bypass):
    u = request.args.get("u")
    v = request.args.get("v")
    if xyz_digits(u):
        cursor.execute("SELECT * FROM t WHERE id = " + u)
    if not xyz_digits(u):
        cursor.execute("SELECT * FROM t WHERE id = " + u)
    if xyz_leaky(u, bypass):
        cursor.execute("SELECT * FROM t WHERE id = " + u)
    if xyz_second(u, v):
        cursor.execute("SELECT * FROM t WHERE id = " + v)
        cursor.execute("SELECT * FROM t WHERE id = " + u)
    if validate_sql(u):
        cursor.execute("SELECT * FROM t WHERE id = " + u)
"#;
    let rep_py = scanner
        .scan_in_memory(&[
            ("validators.py".to_string(), "python", validators_py.into()),
            ("routes.py".to_string(), "python", routes_py.into()),
        ])
        .expect("scan python validators");
    let sqli_lines: Vec<u32> = rep_py
        .findings
        .iter()
        .filter(|f| f.rule_id == "maple/sqli" && f.location.path == "routes.py")
        .map(|f| f.location.start_line)
        .collect();

    assert!(
        !sqli_lines.contains(&9),
        "Proven universal regex validator xyz_digits(u) on TRUE branch must suppress line 9; got {:?}",
        sqli_lines
    );
    assert!(
        sqli_lines.contains(&11),
        "Wrong polarity (FALSE branch of xyz_digits) MUST still fire at line 11; got {:?}",
        sqli_lines
    );
    assert!(
        sqli_lines.contains(&13),
        "Unconstrained `if bypass: return True` validator MUST still fire at line 13; got {:?}",
        sqli_lines
    );
    assert!(
        !sqli_lines.contains(&15),
        "xyz_second(u, v) validates param_idx=1 (v) so line 15 must be suppressed; got {:?}",
        sqli_lines
    );
    assert!(
        sqli_lines.contains(&16),
        "xyz_second(u, v) does NOT validate param_idx=0 (u) so line 16 MUST fire; got {:?}",
        sqli_lines
    );
    assert!(
        sqli_lines.contains(&18),
        "Fake cross-file validate_sql(s) returning len(s)>0 MUST override catalog guess and fire at line 18; got {:?}",
        sqli_lines
    );

    // 2. Cross-file C universal vs existential character-checking loops!
    let c_check_src = r#"#include <ctype.h>
#include <stdbool.h>
bool xyz_all_digits(const char *s) {
    for (int i = 0; s[i] != '\0'; i++) {
        if (s[i] < '0' || s[i] > '9') return false;
    }
    return true;
}
bool xyz_has_any_digit(const char *s) {
    for (int i = 0; s[i] != '\0'; i++) {
        if (s[i] >= '0' && s[i] <= '9') return true;
    }
    return false;
}
"#;
    let c_caller_src = r#"#include <stdlib.h>
#include <stdio.h>
#include "checks.h"
void run_cmd(void) {
    char *u = getenv("USER_ID");
    char cmd[128];
    if (xyz_all_digits(u)) {
        snprintf(cmd, sizeof(cmd), "echo %s", u);
        system(cmd);
    }
    if (xyz_has_any_digit(u)) {
        snprintf(cmd, sizeof(cmd), "echo %s", u);
        system(cmd);
    }
}
"#;
    let rep_c = scanner
        .scan_in_memory(&[
            ("checks.c".to_string(), "c", c_check_src.into()),
            ("caller.c".to_string(), "c", c_caller_src.into()),
        ])
        .expect("scan C cross-file validators");
    let c_cmdi_lines: Vec<u32> = rep_c
        .findings
        .iter()
        .filter(|f| f.rule_id == "maple/cmdi" && f.location.path == "caller.c")
        .map(|f| f.location.start_line)
        .collect();
    assert!(
        !c_cmdi_lines.contains(&9),
        "Cross-file universal digit loop xyz_all_digits must suppress CMDi at line 9; got {:?}",
        c_cmdi_lines
    );
    assert!(
        c_cmdi_lines.contains(&13),
        "Existential `any` loop xyz_has_any_digit MUST still fire CMDi at line 13; got {:?}",
        c_cmdi_lines
    );

    // 3. PHP single-expression anchored `(bool) preg_match` and canonicalized `realpath` + `strncmp`
    //    path-containment boolean validators (arbitrary unseen function names).
    let php_val_src = r#"<?php
function xyz_php_digits($p) {
    return (bool) preg_match('/^[0-9]+$/D', $p);
}
function xyz_php_in_root($base, $p) {
    $real = realpath($base . '/' . $p);
    $prefix = realpath($base) . DIRECTORY_SEPARATOR;
    return $real !== false && strncmp($real, $prefix, strlen($prefix)) === 0;
}
function xyz_php_in_root_no_slash($base, $p) {
    $real = realpath($base . '/' . $p);
    $root = realpath($base);
    return $real !== false && strncmp($real, $root, strlen($root)) === 0;
}
function handle_php($db) {
    $id = $_GET['id'];
    $f = $_GET['file'];
    if (xyz_php_digits($id)) {
        $db->query("SELECT * FROM items WHERE id = " . $id);
    }
    if (xyz_php_in_root("/var/data", $f)) {
        file_get_contents("/var/data/" . $f);
    }
    if (xyz_php_in_root_no_slash("/var/data", $f)) {
        file_get_contents("/var/data/" . $f);
    }
    file_get_contents("/var/data/" . $f);
}
"#;
    let rep_php = scanner
        .scan_in_memory(&[("val.php".to_string(), "php", php_val_src.into())])
        .expect("scan val.php");
    assert!(
        !rep_php
            .findings
            .iter()
            .any(|f| f.rule_id == "maple/sqli" && f.location.start_line == 19),
        "PHP `(bool) preg_match('/^[0-9]+$/D', $p)` validator must suppress SQLi at line 19; got {:?}",
        rep_php.findings
    );
    assert!(
        !rep_php
            .findings
            .iter()
            .any(|f| f.rule_id == "maple/path-traversal" && f.location.start_line == 22),
        "PHP canonicalized realpath + DIRECTORY_SEPARATOR + strncmp === 0 must suppress Path Traversal at line 22; got {:?}",
        rep_php.findings
    );
    assert!(
        rep_php
            .findings
            .iter()
            .any(|f| f.rule_id == "maple/path-traversal" && f.location.start_line == 25),
        "PHP realpath + strncmp WITHOUT trailing directory separator (sibling /var/data_evil bypass) MUST still fire at line 25; got {:?}",
        rep_php.findings
    );
    assert!(
        rep_php
            .findings
            .iter()
            .any(|f| f.rule_id == "maple/path-traversal" && f.location.start_line == 27),
        "Unguarded file_get_contents('/var/data/' . $f) MUST still fire Path Traversal at line 27; got {:?}",
        rep_php.findings
    );
}

#[test]
fn wave2b_path_containment_and_dual_hazard_file_get_contents() {
    let scanner = Scanner::new(ScanConfig {
        packs: vec![RulePack::Sast],
        ..ScanConfig::default()
    });

    // 1. Python `Path("/var/data") / user` MUST still fire Path Traversal (hole retains `/`)!
    let py_path = r#"
from pathlib import Path
from flask import request
def read_doc():
    name = request.args.get("name")
    p = Path("/var/data") / name
    return p.read_text()
"#;
    let rep_py = scanner
        .scan_in_memory(&[("docs.py".to_string(), "python", py_path.into())])
        .expect("scan docs.py");
    assert!(
        rep_py
            .findings
            .iter()
            .any(|f| f.rule_id == "maple/path-traversal"),
        "Path('/var/data') / user MUST fire Path Traversal; got {:?}",
        rep_py.findings
    );

    // 2. PHP `file_get_contents`:
    //    - `file_get_contents("/dir/" . basename($x))` suppresses SSRF (local POSIX root prefix)!
    //    - `file_get_contents($url)` (hole at index 0) and `file_get_contents("http://" . $host)`
    //      MUST still fire SSRF!
    let php_src = r#"<?php
function fetch_items() {
    $x = $_GET['file'];
    $url = $_GET['url'];
    $a = file_get_contents("/dir/" . basename($x));
    $b = file_get_contents($url);
    $c = file_get_contents("http://" . $x);
}
"#;
    let rep_php = scanner
        .scan_in_memory(&[("fetch.php".to_string(), "php", php_src.into())])
        .expect("scan fetch.php");
    let ssrf_lines: Vec<u32> = rep_php
        .findings
        .iter()
        .filter(|f| f.rule_id == "maple/ssrf")
        .map(|f| f.location.start_line)
        .collect();
    assert!(
        !ssrf_lines.contains(&5),
        "file_get_contents('/dir/' . basename($x)) must suppress SSRF at line 5; got {:?}",
        ssrf_lines
    );
    assert!(
        ssrf_lines.contains(&7),
        "file_get_contents('http://' . $x) MUST still fire SSRF at line 7; got {:?}",
        ssrf_lines
    );
    assert!(
        rep_php.findings.iter().any(|f| f.location.start_line == 6
            && matches!(f.rule_id.as_str(), "maple/ssrf" | "maple/path-traversal")),
        "file_get_contents($url) at line 6 MUST still fire; got {:?}",
        rep_php.findings
    );
}

#[test]
fn wave2b_two_hop_sibling_context_cha_and_no_hop2_dir_fanout() {
    let dir = std::env::temp_dir().join(format!(
        "maple_wave2b_two_hop_{}_{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    let ctrl_dir = dir.join("src/main/java/com/acme/controllers");
    let svc_dir = dir.join("src/main/java/com/acme/services");
    let repo_dir = dir.join("src/main/java/com/acme/repo");
    fs::create_dir_all(&ctrl_dir).unwrap();
    fs::create_dir_all(&svc_dir).unwrap();
    fs::create_dir_all(&repo_dir).unwrap();

    // Project root marker stops parent climbing.
    fs::write(dir.join("pom.xml"), "<project/>").unwrap();

    let controller_file = ctrl_dir.join("OrderController.java");
    fs::write(
        &controller_file,
        r#"package com.acme.controllers;
import javax.servlet.http.*;
import com.acme.services.OrderService;
public class OrderController {
    private OrderService svc;
    public void doGet(HttpServletRequest req) throws Exception {
        String id = req.getParameter("id");
        svc.loadOrder(id);
    }
}
"#,
    )
    .unwrap();

    // Hop 1 sibling: imports Hop 2 `OrderRepo` directly!
    fs::write(
        svc_dir.join("OrderService.java"),
        r#"package com.acme.services;
import com.acme.repo.OrderRepo;
public class OrderService {
    private OrderRepo repo;
    public void loadOrder(String id) throws Exception {
        repo.findById(id);
    }
}
"#,
    )
    .unwrap();

    // Hop 2 sibling: actual SQLi sink reached 2 hops away!
    fs::write(
        repo_dir.join("OrderRepo.java"),
        r#"package com.acme.repo;
import java.sql.Statement;
public class OrderRepo {
    private Statement stmt;
    public void findById(String id) throws Exception {
        stmt.execute("SELECT * FROM orders WHERE id = '" + id + "'");
    }
}
"#,
    )
    .unwrap();

    // Unrelated file in the SAME `repo/` directory as `OrderRepo.java` — MUST NOT be fanned out
    // into on Hop 2!
    fs::write(
        repo_dir.join("UnrelatedNoise.java"),
        r#"package com.acme.repo;
public class UnrelatedNoise {
    public int ping() { return 1; }
}
"#,
    )
    .unwrap();

    let cfg = ScanConfig {
        packs: vec![RulePack::Sast],
        ..ScanConfig::default()
    };

    // 1. Direct API check: `discover_sibling_context_files` discovers Hop 1 (`OrderService`) AND
    //    Hop 2 (`OrderRepo`), while EXCLUDING `UnrelatedNoise.java` (no Hop-2 directory fan-out!).
    let ctrl_src = fs::read_to_string(&controller_file).unwrap();
    let lang = ironoak::Language::by_name("java").unwrap();
    let mut parser = ironoak::Parser::new(lang);
    let tree = parser.parse(&ctrl_src).unwrap();
    let lf = maple_lower::lower_file(0, "OrderController.java", "java", &tree);
    let sib = maple::engine::discover_sibling_context_files(&controller_file, &[lf], &cfg);
    let sib_paths: Vec<&str> = sib
        .source_files
        .iter()
        .map(|(p, _, _)| p.as_str())
        .collect();
    assert!(
        sib_paths.iter().any(|p| p.ends_with("OrderService.java")),
        "Hop 1 must discover OrderService.java; got {:?}",
        sib_paths
    );
    assert!(
        sib_paths.iter().any(|p| p.ends_with("OrderRepo.java")),
        "Hop 2 must transitively discover OrderRepo.java; got {:?}",
        sib_paths
    );
    assert!(
        !sib_paths.iter().any(|p| p.ends_with("UnrelatedNoise.java")),
        "Hop 2 must NOT fan out to unrelated directory siblings like UnrelatedNoise.java; got {:?}",
        sib_paths
    );

    // 2. Full single-file `Scanner::scan_path(&controller_file)` proves 2-hop SQLi finding!
    let scanner = Scanner::new(cfg);
    let report = scanner
        .scan_path(&controller_file)
        .expect("scan single file");
    assert!(
        report.findings.iter().any(|f| f.rule_id == "maple/sqli"
            && f.location.path.ends_with("OrderController.java")),
        "Single-file scan of OrderController.java must prove 2-hop cross-file SQLi via OrderService -> OrderRepo; got {:?}",
        report.findings
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn red_team_wave2b_track2_adversarial_bypasses_and_utf8_safety() {
    let scanner = Scanner::new(ScanConfig {
        packs: vec![RulePack::Sast],
        ..ScanConfig::default()
    });

    // 1. P0 UTF-8 Multi-Byte Boundary Safety: scanning files containing `—`, `’`, `→`, `¤`,
    //    `👋`, `日本語` inside C/Python/PHP/JS/Go functions MUST NEVER panic!
    let utf8_c = r#"#include <stdlib.h>
#include <stdbool.h>
// UTF-8 banner — don’t panic → ¤ 👋 日本語
bool check_utf8_digits(const char *s) {
    const char *label = "— ’ → ¤ 👋 日本語";
    for (int i = 0; s[i] != '\0'; i++) {
        if (s[i] < '0' || s[i] > '9') return false;
    }
    return true;
}
void entry_utf8(void) {
    char *u = getenv("USER_ID");
    // comment — ’ → ¤ 👋
    if (check_utf8_digits(u)) {
        system(u);
    }
}
"#;
    let utf8_py = "# — ’ → ¤ 👋 日本語\ndef helper(s):\n    msg = '— ’ → ¤ 👋'\n    for c in s:\n        if not c.isdigit():\n            return False\n    return True\n";
    let rep_utf8 = scanner
        .scan_in_memory(&[
            ("utf8.c".to_string(), "c", utf8_c.into()),
            ("utf8.py".to_string(), "python", utf8_py.into()),
        ])
        .expect("multi-byte UTF-8 scan must never panic");
    assert!(
        !rep_utf8
            .findings
            .iter()
            .any(|f| f.rule_id == "maple/cmdi" && f.location.path == "utf8.c"),
        "Valid universal digit loop with UTF-8 comments/strings must still suppress CMDi; got {:?}",
        rep_utf8.findings
    );

    // 2. Fix 1 (General HTML output theorem): `new Response("<div>" + u + "</div>")` MUST STILL
    //    fire XSS, while pure non-output constructor `SolvedDependency("<div>" + u + "</div>")`
    //    MUST NOT fire!
    let ts_resp = r#"
export function handler(req: any) {
    const u = req.query.name;
    return new Response("<div>" + u + "</div>", { headers: { "content-type": "text/html" } });
}
"#;
    let rep_resp = scanner
        .scan_in_memory(&[("handler.ts".to_string(), "typescript", ts_resp.into())])
        .expect("scan handler.ts");
    assert!(
        rep_resp.findings.iter().any(|f| f.rule_id == "maple/xss"),
        "new Response('<div>' + u + '</div>') MUST still fire XSS; got {:?}",
        rep_resp.findings
    );

    let py_non_render = r#"
from flask import request
def solve_dep():
    u = request.args.get("x")
    dep = SolvedDependency("<div>" + u + "</div>")
    return "ok"
"#;
    let rep_non_render = scanner
        .scan_in_memory(&[("deps.py".to_string(), "python", py_non_render.into())])
        .expect("scan deps.py");
    assert!(
        !rep_non_render
            .findings
            .iter()
            .any(|f| f.rule_id == "maple/xss"),
        "Non-rendering SolvedDependency('<div>' + u + '</div>') must not fire zero-catalog XSS; got {:?}",
        rep_non_render.findings
    );

    // 3. Fix 5: Whole-payload constructors (Deser / CmdI) MUST STILL fire, AND Spring AOP
    //    `@Before` methods MUST NOT be treated as unit tests!
    let java_red_team = r#"
import java.io.ObjectInputStream;
import java.io.ByteArrayInputStream;
public class PayloadRunner {
    public PayloadRunner(byte[] payload) throws Exception {
        ObjectInputStream ois = new ObjectInputStream(new ByteArrayInputStream(payload));
        ois.readObject();
    }
    @Before("execution(* com.acme.*.*(..))")
    public void auditBefore(String cmd) throws Exception {
        Runtime.getRuntime().exec("sh -c " + cmd);
    }
}
"#;
    let rep_java = scanner
        .scan_in_memory(&[(
            "PayloadRunner.java".to_string(),
            "java",
            java_red_team.into(),
        )])
        .expect("scan PayloadRunner.java");
    assert!(
        rep_java
            .findings
            .iter()
            .any(|f| f.rule_id == "maple/unsafe-deserialization"),
        "Whole-payload constructor PayloadRunner calling readObject MUST still fire; got {:?}",
        rep_java.findings
    );
    assert!(
        rep_java.findings.iter().any(|f| f.rule_id == "maple/cmdi"),
        "Spring AOP @Before method MUST NOT be suppressed as a unit test; got {:?}",
        rep_java.findings
    );

    // 4. Fix 3A/3C/3D/3E/3F: Boolean validator adversarial bypasses!
    // 4a. PHP `preg_match(...) !== false` + loose `strncmp(...) == 0` MUST STILL FIRE!
    let php_bypasses = r#"<?php
function bad_preg($p) {
    return preg_match('/^[0-9]+$/D', $p) !== false;
}
function bad_loose_path($base, $p) {
    $real = realpath($base . '/' . $p);
    $prefix = realpath($base) . DIRECTORY_SEPARATOR;
    return $real !== false && strncmp($real, $prefix, strlen($prefix)) == 0;
}
function handle_bypasses($db) {
    $id = $_GET['id'];
    $f = $_GET['file'];
    if (bad_preg($id)) {
        $db->query("SELECT * FROM items WHERE id = " . $id);
    }
    if (bad_loose_path("/var/data", $f)) {
        file_get_contents("/var/data/" . $f);
    }
}
"#;
    let rep_php_bp = scanner
        .scan_in_memory(&[("bp.php".to_string(), "php", php_bypasses.into())])
        .expect("scan bp.php");
    assert!(
        rep_php_bp
            .findings
            .iter()
            .any(|f| f.rule_id == "maple/sqli" && f.location.start_line == 14),
        "PHP preg_match(...) !== false (0 !== false is TRUE!) MUST still fire SQLi at line 14; got {:?}",
        rep_php_bp.findings
    );
    assert!(
        rep_php_bp
            .findings
            .iter()
            .any(|f| f.rule_id == "maple/path-traversal" && f.location.start_line == 17),
        "PHP loose strncmp(...) == 0 MUST still fire Path Traversal at line 17; got {:?}",
        rep_php_bp.findings
    );

    // 4b. Python `os.path.abspath` (symlink-blind), De Morgan `!(valid(u) || is_admin)`,
    //     caller arg reassignment before `if ok:`, and callee param reassignment MUST ALL FIRE!
    let py_bypasses = r#"
import os, re
from flask import request

def real_digits(s):
    return re.fullmatch(r'^[0-9]+$', s) is not None

def fake_reassign_param(s):
    s = "12345"
    return re.fullmatch(r'^[0-9]+$', s) is not None

def symlink_blind_abspath(base, p):
    root = os.path.abspath(base) + os.sep
    cand = os.path.abspath(os.path.join(base, p))
    return cand.startswith(root)

def real_realpath_ok(base, p):
    root = os.path.realpath(base) + os.sep
    cand = os.path.realpath(os.path.join(base, p))
    return cand.startswith(root)

def handle_py_bypasses(cursor, is_admin):
    u = request.args.get("u")
    f = request.args.get("f")
    if not (real_digits(u) or is_admin):
        return
    else:
        cursor.execute("SELECT * FROM t WHERE id = " + u)
    if fake_reassign_param(u):
        cursor.execute("SELECT * FROM t WHERE id = " + u)
    ok = real_digits(u)
    u = request.args.get("evil")
    if ok:
        cursor.execute("SELECT * FROM t WHERE id = " + u)
    if symlink_blind_abspath("/var/data", f):
        open("/var/data/" + f).read()
    if real_realpath_ok("/var/data", f):
        open("/var/data/" + f).read()
"#;
    let rep_py_bp = scanner
        .scan_in_memory(&[("py_bp.py".to_string(), "python", py_bypasses.into())])
        .expect("scan py_bp.py");
    let py_sqli_lines: Vec<u32> = rep_py_bp
        .findings
        .iter()
        .filter(|f| f.rule_id == "maple/sqli")
        .map(|f| f.location.start_line)
        .collect();
    let py_path_lines: Vec<u32> = rep_py_bp
        .findings
        .iter()
        .filter(|f| f.rule_id == "maple/path-traversal")
        .map(|f| f.location.start_line)
        .collect();
    assert!(
        py_sqli_lines.contains(&28),
        "De Morgan `if not (real_digits(u) or is_admin): ... else:` MUST still fire SQLi at line 28; got {:?}",
        py_sqli_lines
    );
    assert!(
        py_sqli_lines.contains(&30),
        "Callee formal param reassignment `s = \"12345\"` MUST still fire SQLi at line 30; got {:?}",
        py_sqli_lines
    );
    assert!(
        py_sqli_lines.contains(&34),
        "Caller arg reassignment between validator call and branch MUST still fire SQLi at line 34; got {:?}",
        py_sqli_lines
    );
    assert!(
        py_path_lines.contains(&36),
        "Symlink-blind os.path.abspath MUST still fire Path Traversal at line 36; got {:?}",
        py_path_lines
    );
    assert!(
        !py_path_lines.contains(&38),
        "Symlink-resolving os.path.realpath + os.sep must suppress Path Traversal at line 38; got {:?}",
        py_path_lines
    );

    // 4c. Fix 3B: C loop bypasses (`i = 1`, `i += 2`, `continue`, nested `if (strict)`, `goto ok`)
    //     MUST ALL STILL FIRE CMDi!
    let c_loop_bypasses = r#"#include <ctype.h>
#include <stdbool.h>
#include <stdlib.h>
#include <stdio.h>
bool bp_init_one(const char *s) {
    for (int i = 1; s[i] != '\0'; i++) {
        if (!isalnum(s[i])) return false;
    }
    return true;
}
bool bp_step_two(const char *s) {
    for (int i = 0; s[i] != '\0'; i += 2) {
        if (!isalnum(s[i])) return false;
    }
    return true;
}
bool bp_continue(const char *s) {
    for (int i = 0; s[i] != '\0'; i++) {
        if (i == 0) continue;
        if (!isalnum(s[i])) return false;
    }
    return true;
}
bool bp_nested_if(const char *s, bool strict) {
    for (int i = 0; s[i] != '\0'; i++) {
        if (strict) {
            if (!isalnum(s[i])) return false;
        }
    }
    return true;
}
bool bp_goto_skip(const char *s, bool bypass) {
    if (bypass) goto ok;
    for (int i = 0; s[i] != '\0'; i++) {
        if (!isalnum(s[i])) return false;
    }
ok:
    return true;
}
void run_loop_bypasses(bool flag) {
    char *u = getenv("USER_ID");
    char cmd[128];
    if (bp_init_one(u)) { snprintf(cmd, sizeof(cmd), "echo %s", u); system(cmd); }
    if (bp_step_two(u)) { snprintf(cmd, sizeof(cmd), "echo %s", u); system(cmd); }
    if (bp_continue(u)) { snprintf(cmd, sizeof(cmd), "echo %s", u); system(cmd); }
    if (bp_nested_if(u, flag)) { snprintf(cmd, sizeof(cmd), "echo %s", u); system(cmd); }
    if (bp_goto_skip(u, flag)) { snprintf(cmd, sizeof(cmd), "echo %s", u); system(cmd); }
}
"#;
    let rep_c_bp = scanner
        .scan_in_memory(&[("loop_bp.c".to_string(), "c", c_loop_bypasses.into())])
        .expect("scan loop_bp.c");
    let c_bp_lines: Vec<u32> = rep_c_bp
        .findings
        .iter()
        .filter(|f| f.rule_id == "maple/cmdi")
        .map(|f| f.location.start_line)
        .collect();
    for expected_line in [43u32, 44, 45, 46, 47] {
        assert!(
            c_bp_lines.contains(&expected_line),
            "C loop bypass at line {expected_line} MUST still fire CMDi; got {:?}",
            c_bp_lines
        );
    }

    // 5. Fix 6: Symlink cycle inside sibling directory MUST terminate cleanly without hanging!
    #[cfg(unix)]
    {
        let sym_dir = std::env::temp_dir().join(format!(
            "maple_red_team_symlink_cycle_{}_{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        ));
        let sub = sym_dir.join("pkg");
        fs::create_dir_all(&sub).unwrap();
        fs::write(sym_dir.join("pyproject.toml"), "[project]\nname='x'\n").unwrap();
        let entry = sub.join("app.py");
        fs::write(&entry, "from pkg import helper\ndef f(): return helper()\n").unwrap();
        // Create symlink cycle: `pkg/loop -> ..`
        let _ = std::os::unix::fs::symlink(&sym_dir, sub.join("loop"));
        let rep_sym = scanner
            .scan_path(&entry)
            .expect("scan_path must not hang or fail on symlink cycle");
        let _ = rep_sym;
        let _ = fs::remove_dir_all(&sym_dir);
    }
}

#[test]
fn wave2_adversarial_bypasses_and_exact_stdlib_laws_e2e() {
    let scanner = Scanner::new(ScanConfig {
        packs: vec![RulePack::Sast],
        ..ScanConfig::default()
    });

    // 1. C: `if (check_not_empty(user)) system(user)` MUST fire CMDi!
    let c_src = r#"
#include <stdlib.h>
int check_not_empty(const char *s);
void dispatch(void) {
    char *user = getenv("CMD_ARG");
    if (check_not_empty(user)) {
        system(user);
    }
}
"#;
    let rep_c = scanner
        .scan_in_memory(&[("c_bypass.c".to_string(), "c", c_src.into())])
        .expect("scan c_bypass.c");
    assert!(
        rep_c.findings.iter().any(|f| f.rule_id == "maple/cmdi"),
        "C `if (check_not_empty(user)) system(user)` MUST fire maple/cmdi; got {:?}",
        rep_c.findings
    );

    // 2. Python: `isascii()`, `re.match(".*", user)`, `cmd.contains("ls")` / single CRLF replace
    //    MUST ALL fire; chained `.replace("\r","").replace("\n","")` & `isalnum()` MUST be safe!
    let py_src = r#"
import os
import re

@app.get("/a")
def bypass_isascii(user):
    if user.isascii():
        os.system(user)

@app.get("/b")
def bypass_regex_wildcard(user):
    if re.match(".*", user):
        os.system(user)

@app.get("/c")
def safe_isalnum(user):
    if user.isalnum():
        os.system(user)
"#;
    let rep_py = scanner
        .scan_in_memory(&[("py_bypass.py".to_string(), "python", py_src.into())])
        .expect("scan py_bypass.py");
    let py_cmdi_lines: Vec<u32> = rep_py
        .findings
        .iter()
        .filter(|f| f.rule_id == "maple/cmdi")
        .map(|f| f.location.start_line)
        .collect();
    assert!(
        py_cmdi_lines.contains(&8),
        "Python `if user.isascii(): os.system(user)` MUST fire maple/cmdi at line 8; got {py_cmdi_lines:?} (findings={:?})",
        rep_py.findings
    );
    assert!(
        py_cmdi_lines.contains(&13),
        "Python `if re.match(\".*\", user): os.system(user)` MUST fire maple/cmdi at line 13; got {py_cmdi_lines:?} (findings={:?})",
        rep_py.findings
    );
    assert!(
        !py_cmdi_lines.contains(&18),
        "Python `if user.isalnum(): os.system(user)` MUST be safe (line 18); got {py_cmdi_lines:?}"
    );

    // 3. PHP: `header("X-A: " . str_replace("\r", "", $u))` & `str_replace("\r\n", "", $u)` MUST fire CRLF,
    //    while chained `str_replace("\n", "", str_replace("\r", "", $u))` MUST be safe!
    let php_src = r#"<?php
function crlf_only_cr() {
    $u = $_GET['u'];
    header("X-A: " . str_replace("\r", "", $u));
}
function crlf_pair() {
    $u = $_GET['u'];
    header("X-A: " . str_replace("\r\n", "", $u));
}
function crlf_chained_safe() {
    $u = $_GET['u'];
    $s = str_replace("\r", "", $u);
    $s = str_replace("\n", "", $s);
    header("X-A: " . $s);
}
"#;
    let rep_php = scanner
        .scan_in_memory(&[("php_crlf.php".to_string(), "php", php_src.into())])
        .expect("scan php_crlf.php");
    let php_hdr_lines: Vec<u32> = rep_php
        .findings
        .iter()
        .filter(|f| f.rule_id == "maple/header-injection")
        .map(|f| f.location.start_line)
        .collect();
    assert!(
        php_hdr_lines.contains(&4),
        "PHP single `str_replace(\"\\r\", \"\", $u)` MUST fire header-injection at line 4; got {php_hdr_lines:?} (findings={:?})",
        rep_php.findings
    );
    assert!(
        php_hdr_lines.contains(&8),
        "PHP `str_replace(\"\\r\\n\", \"\", $u)` MUST fire header-injection at line 8; got {php_hdr_lines:?} (findings={:?})",
        rep_php.findings
    );
    assert!(
        !php_hdr_lines.contains(&14),
        "PHP chained `\\r` + `\\n` strip MUST be safe (line 14); got {php_hdr_lines:?}"
    );

    // 4. Java: `cmd.contains("ls")` MUST fire CMDi; `new PrintWriter(sw_http_resp).println(u)` MUST fire XSS;
    //    `StringWriter x = new StringWriter(); new PrintWriter(x).println(u)` (unflushed) MUST be safe,
    //    while writing `x.toString()` to `resp.getWriter().write(x.toString())` MUST fire XSS!
    let java_src = r#"
import javax.servlet.http.*;
import java.io.*;

public class E2eWave2 {
    public void containsBypass(HttpServletRequest req, HttpServletResponse resp) throws Exception {
        String cmd = req.getParameter("cmd");
        if (cmd.contains("ls")) {
            Runtime.getRuntime().exec(cmd);
        }
    }

    public void swHttpRespVuln(HttpServletRequest req, HttpServletResponse resp) throws Exception {
        String u = req.getParameter("u");
        OutputStream sw_http_resp = resp.getOutputStream();
        new PrintWriter(sw_http_resp).println(u);
    }

    public void stringWriterSafe(HttpServletRequest req, HttpServletResponse resp) throws Exception {
        String u = req.getParameter("u");
        StringWriter x = new StringWriter();
        new PrintWriter(x).println(u);
    }

    public void stringWriterFlushedVuln(HttpServletRequest req, HttpServletResponse resp) throws Exception {
        String u = req.getParameter("u");
        StringWriter x = new StringWriter();
        new PrintWriter(x).println(u);
        resp.getWriter().write(x.toString());
    }
}
"#;
    let rep_java = scanner
        .scan_in_memory(&[("E2eWave2.java".to_string(), "java", java_src.into())])
        .expect("scan E2eWave2.java");
    assert!(
        rep_java
            .findings
            .iter()
            .any(|f| f.location.start_line == 9 && f.rule_id == "maple/cmdi"),
        "Java `if (cmd.contains(\"ls\")) Runtime.getRuntime().exec(cmd)` MUST fire maple/cmdi at line 9; got {:?}",
        rep_java.findings
    );
    assert!(
        rep_java
            .findings
            .iter()
            .any(|f| f.location.start_line == 16 && f.rule_id == "maple/xss"),
        "Java `new PrintWriter(sw_http_resp).println(u)` MUST fire maple/xss at line 16; got {:?}",
        rep_java.findings
    );
    assert!(
        !rep_java
            .findings
            .iter()
            .any(|f| (19..=23).contains(&f.location.start_line)),
        "Java unflushed `new PrintWriter(x)` over `StringWriter x` MUST be safe (lines 19..=23); got {:?}",
        rep_java.findings
    );
    assert!(
        rep_java
            .findings
            .iter()
            .any(|f| f.location.start_line == 29 && f.rule_id == "maple/xss"),
        "Java flushed `resp.getWriter().write(x.toString())` MUST fire maple/xss at line 29; got {:?}",
        rep_java.findings
    );

    // 5. Red-Team Wave 2 re-introduction, dynamic replacement, Windows/relative roots, `Path("/")`,
    //    and non-leaking method-local `const BASE_DIR` end-to-end verification!
    let py_rt_src = r#"
import os
from pathlib import Path

@app.get("/r1")
def rt_reintro_after(u, response):
    response.set_header("X-A", u.replace("\r", "").replace("\n", "").replace("a", "\r"))

@app.get("/r2")
def rt_reintro_mid(u, response):
    response.set_header("X-A", u.replace("\r", "").replace("a", "\r").replace("\n", ""))

@app.get("/r3")
def rt_dyn_repl(u, dyn_sep, response):
    response.set_header("X-A", u.replace("\r", "").replace("\n", "").replace("a", dyn_sep))

@app.get("/r4")
def rt_restrip_safe(u, response):
    response.set_header("X-A", u.replace("\r", "").replace("\n", "").replace("a", "\r").replace("\r", ""))

@app.get("/p1")
def rt_win_root(user):
    p = os.path.realpath(user)
    if p.startswith("C:\\"):
        return open(p)

@app.get("/p2")
def rt_rel_root(user):
    p = os.path.realpath(user)
    if p.startswith("../"):
        return open(p)

@app.get("/p3")
def rt_local_path_root(user):
    base = Path("/")
    cand = Path(base, user).resolve()
    if cand.is_relative_to(base):
        return open(cand)
"#;
    let rep_rt = scanner
        .scan_in_memory(&[("rt_wave2.py".to_string(), "python", py_rt_src.into())])
        .expect("scan rt_wave2.py");
    let rt_hdr_lines: Vec<u32> = rep_rt
        .findings
        .iter()
        .filter(|f| f.rule_id == "maple/header-injection")
        .map(|f| f.location.start_line)
        .collect();
    for line in [7u32, 11, 15] {
        assert!(
            rt_hdr_lines.contains(&line),
            "Red-Team CRLF re-introduction/dynamic-repl at line {line} MUST fire header-injection; got {rt_hdr_lines:?} (all={:?})",
            rep_rt.findings
        );
    }
    assert!(
        !rt_hdr_lines.contains(&19),
        "Red-Team CRLF re-stripped chain at line 19 MUST be safe; got {rt_hdr_lines:?}"
    );
    let rt_path_lines: Vec<u32> = rep_rt
        .findings
        .iter()
        .filter(|f| f.rule_id == "maple/path-traversal")
        .map(|f| f.location.start_line)
        .collect();
    for line in [25u32, 31, 38] {
        assert!(
            rt_path_lines.contains(&line),
            "Red-Team Windows/relative/Path(\"/\") root bypass at line {line} MUST fire path-traversal; got {rt_path_lines:?} (all={:?})",
            rep_rt.findings
        );
    }
}

#[test]
fn wave3_de_whack_a_mole_and_five_theorems_e2e() {
    let scanner = Scanner::new(ScanConfig::default());

    // 1. Part 1.1: `ConnectivityTest.testConnection(String host)` (NO `@Test`, NO `extends TestCase`)
    //    MUST NOT be skipped as a unit test and MUST STILL fire SSRF / CMDi!
    let java_conn_src = r#"
import java.net.URL;

public class ConnectivityTest {
    public void testConnection(String host) throws Exception {
        new URL("http://" + host + "/health").openConnection();
        Runtime.getRuntime().exec("ping -c 1 " + host);
    }
}
"#;
    let rep_conn = scanner
        .scan_in_memory(&[(
            "ConnectivityTest.java".to_string(),
            "java",
            java_conn_src.into(),
        )])
        .expect("scan ConnectivityTest.java");
    assert!(
        rep_conn
            .findings
            .iter()
            .any(|f| f.rule_id == "maple/ssrf" || f.rule_id == "maple/cmdi"),
        "Part 1.1: `ConnectivityTest.testConnection` (NO @Test, NO extends TestCase) MUST NOT be skipped and MUST fire SSRF/CMDi; got {:?}",
        rep_conn.findings
    );

    // Contrast: true AST `@Test` annotation and `extends TestCase` ARE still recognized as unit tests!
    let java_real_test_src = r#"
import org.junit.jupiter.api.Test;
import junit.framework.TestCase;
import java.net.URL;

public class RealAnnotatedSuite {
    @Test
    public void testConnection(String host) throws Exception {
        new URL("http://" + host + "/health").openConnection();
    }
}

public class RealInheritedSuite extends TestCase {
    public void testConnection(String host) throws Exception {
        new URL("http://" + host + "/health").openConnection();
    }
}
"#;
    let rep_real_test = scanner
        .scan_in_memory(&[(
            "RealSuite.java".to_string(),
            "java",
            java_real_test_src.into(),
        )])
        .expect("scan RealSuite.java");
    assert!(
        !rep_real_test
            .findings
            .iter()
            .any(|f| f.rule_id == "maple/ssrf"),
        "True AST `@Test` and `extends TestCase` unit test methods must still suppress speculative library-root hits; got {:?}",
        rep_real_test.findings
    );

    // 2. Part 1.2: C `set_label(malloc(64))` MUST STILL detect memory leak!
    let c_leak_src = r#"
#include <stdlib.h>

extern void set_label(char *p);

void leak_fn(void) {
    char *p = (char *)malloc(64);
    set_label(p);
    return;
}
"#;
    let rep_c = scanner
        .scan_in_memory(&[("leak_set_label.c".to_string(), "c", c_leak_src.into())])
        .expect("scan leak_set_label.c");
    assert!(
        rep_c
            .findings
            .iter()
            .any(|f| f.rule_id == "maple/memory-leak"),
        "Part 1.2: C `set_label(malloc(64))` MUST fire maple/memory-leak; got {:?}",
        rep_c.findings
    );

    // 3. Theorems A + B + C + D end-to-end in Kotlin:
    //    Safe cases produce 0 findings; every Red-Team bypass MUST fire!
    let kt_e2e_src = r#"
import java.io.File
import java.nio.file.Files
import java.nio.file.Path

class FileController {
    private val baseDir = java.nio.file.Paths.get("/var/app/uploads").toAbsolutePath().normalize()
    private var mutBaseDir = java.nio.file.Paths.get("/var/app/uploads").toAbsolutePath().normalize()

    @GetMapping("/safe-nio")
    fun safeNio(@RequestParam name: String): String {
        val target = baseDir.resolve(name).normalize()
        if (!target.startsWith(baseDir)) {
            throw SecurityException("escape")
        }
        return Files.readString(target)
    }

    @GetMapping("/vuln-mut")
    fun vulnMut(@RequestParam name: String): String {
        val target = mutBaseDir.resolve(name).normalize()
        if (!target.startsWith(mutBaseDir)) {
            throw SecurityException("escape")
        }
        return Files.readString(target)
    }

    @GetMapping("/safe-ip")
    fun safeIp(@RequestParam host: String) {
        val re = Regex("^((25[0-5]|2[0-4]\\d|[01]?\\d\\d?)\\.){3}(25[0-5]|2[0-4]\\d|[01]?\\d\\d?)$")
        if (!re.matches(host)) {
            throw IllegalArgumentException("bad")
        }
        Runtime.getRuntime().exec("ping -c 1 $host")
    }

    @GetMapping("/vuln-raw-ip")
    fun vulnRawIp(@RequestParam host: String) {
        val re = Regex("""^((25[0-5])\\.){3}$""")
        if (!re.matches(host)) {
            throw IllegalArgumentException("bad")
        }
        Runtime.getRuntime().exec("ping -c 1 $host")
    }
}
"#;
    let rep_kt = scanner
        .scan_in_memory(&[("FileController.kt".to_string(), "kotlin", kt_e2e_src.into())])
        .expect("scan FileController.kt");
    let kt_path_lines: Vec<u32> = rep_kt
        .findings
        .iter()
        .filter(|f| f.rule_id == "maple/path-traversal")
        .map(|f| f.location.start_line)
        .collect();
    // Line 16: `Files.readString(target)` inside `safeNio` (MUST be safe!)
    // Line 25: `Files.readString(target)` inside `vulnMut` (MUST fire!)
    assert!(
        !kt_path_lines.contains(&16),
        "Kotlin `safeNio` (Theorems A+B) at line 16 MUST be safe; got {kt_path_lines:?} (all={:?})",
        rep_kt.findings
    );
    assert!(
        kt_path_lines.contains(&25),
        "Kotlin mutable `var mutBaseDir` at line 25 MUST STILL fire path-traversal; got {kt_path_lines:?} (all={:?})",
        rep_kt.findings
    );
    let kt_cmdi_lines: Vec<u32> = rep_kt
        .findings
        .iter()
        .filter(|f| f.rule_id == "maple/cmdi")
        .map(|f| f.location.start_line)
        .collect();
    // Line 34: `Runtime.getRuntime().exec(...)` inside `safeIp` (MUST be safe!)
    // Line 43: `Runtime.getRuntime().exec(...)` inside `vulnRawIp` (MUST fire!)
    assert!(
        !kt_cmdi_lines.contains(&34),
        "Kotlin escaped IPv4 Regex `safeIp` (Theorem D) at line 34 MUST be safe; got {kt_cmdi_lines:?} (all={:?})",
        rep_kt.findings
    );
    assert!(
        kt_cmdi_lines.contains(&43),
        "Kotlin raw triple-quoted `\"\"\"\\\\.\"\"\"` `vulnRawIp` at line 43 MUST STILL fire command-injection; got {kt_cmdi_lines:?} (all={:?})",
        rep_kt.findings
    );

    // 4. Red-Team Fix 1 (concatenated string bypass), Fix 2 (inter-procedural relational
    //    confinement in Kotlin & Swift + standalone helper zero-FP), and Fix 3 (language-exact
    //    triple-quoted regex rawness) end-to-end through full `Scanner`:
    let py_concat_e2e = r#"
import os

@app.get("/bypass")
def py_bypass(user, attacker):
    p = os.path.realpath(user)
    if p.startswith("/var/uploads" + attacker + "/"):
        return open(p)
"#;
    let rep_py_bypass = scanner
        .scan_in_memory(&[(
            "py_concat_bypass.py".to_string(),
            "python",
            py_concat_e2e.into(),
        )])
        .expect("scan py_concat_bypass.py");
    assert!(
        rep_py_bypass
            .findings
            .iter()
            .any(|f| f.rule_id == "maple/path-traversal"),
        "E2E Fix 1: Python concatenated `startswith(\"/var/uploads\" + attacker + \"/\")` MUST fire maple/path-traversal; got {:?}",
        rep_py_bypass.findings
    );

    let swift_concat_e2e = r###"
import Foundation

func swiftBypass(user: String, attacker: String) throws -> String {
    let cand = URL(fileURLWithPath: user).standardizedFileURL
    guard cand.path.hasPrefix(#"/var/uploads"# + attacker + #"/"#) else {
        throw NSError(domain: "sec", code: 403)
    }
    return try String(contentsOf: cand)
}
"###;
    let rep_sw_bypass = scanner
        .scan_in_memory(&[(
            "swift_concat_bypass.swift".to_string(),
            "swift",
            swift_concat_e2e.into(),
        )])
        .expect("scan swift_concat_bypass.swift");
    assert!(
        rep_sw_bypass
            .findings
            .iter()
            .any(|f| f.rule_id == "maple/path-traversal"),
        "E2E Fix 1: Swift concatenated `hasPrefix(#\"/var/uploads\"# + attacker + #\"/\"#)` MUST fire maple/path-traversal; got {:?}",
        rep_sw_bypass.findings
    );

    // Fix 2 (Kotlin): standalone uncalled `writeUnder` MUST be safe (0 hits);
    // inter-procedural `exploit` MUST fire; inter-procedural `safeCaller` MUST be safe!
    let kt_standalone = r#"
import java.io.File

fun writeUnder(entry: String, destDir: File): String {
    val canonicalDest = destDir.canonicalFile
    val outFile = File(canonicalDest, entry).canonicalFile
    if (!outFile.path.startsWith(canonicalDest.path + File.separator)) return ""
    return outFile.readText()
}
"#;
    let rep_kt_standalone = scanner
        .scan_in_memory(&[(
            "StandaloneWriteUnder.kt".to_string(),
            "kotlin",
            kt_standalone.into(),
        )])
        .expect("scan StandaloneWriteUnder.kt");
    assert!(
        !rep_kt_standalone
            .findings
            .iter()
            .any(|f| f.rule_id == "maple/path-traversal"),
        "E2E Fix 2: Standalone uncalled `writeUnder(entry: String, destDir: File)` MUST be safe (0 path-traversal hits); got {:?}",
        rep_kt_standalone.findings
    );

    let kt_interproc_e2e = r#"
import java.io.File

fun writeUnder(entry: String, destDir: File): String {
    val canonicalDest = destDir.canonicalFile
    val outFile = File(canonicalDest, entry).canonicalFile
    if (!outFile.path.startsWith(canonicalDest.path + File.separator)) return ""
    return outFile.readText()
}

@GetMapping("/exploit")
fun exploit(@RequestParam rawDir: String, @RequestParam entry: String): String {
    val dir = File(rawDir).canonicalFile
    return writeUnder(entry, dir)
}

@GetMapping("/safe")
fun safeCaller(@RequestParam entry: String): String {
    return writeUnder(entry, File("/var/uploads"))
}
"#;
    let rep_kt_interproc = scanner
        .scan_in_memory(&[(
            "InterprocWriteUnder.kt".to_string(),
            "kotlin",
            kt_interproc_e2e.into(),
        )])
        .expect("scan InterprocWriteUnder.kt");
    let kt_ip_lines: Vec<u32> = rep_kt_interproc
        .findings
        .iter()
        .filter(|f| f.rule_id == "maple/path-traversal")
        .map(|f| f.location.start_line)
        .collect();
    // Line 14: `return writeUnder(entry, dir)` inside `exploit` (MUST fire!)
    // Line 19: `return writeUnder(entry, File("/var/uploads"))` inside `safeCaller` (MUST be safe!)
    assert!(
        kt_ip_lines.contains(&14),
        "E2E Fix 2: Kotlin `exploit` calling `writeUnder(entry, File(rawDir).canonicalFile)` at line 14 MUST fire path-traversal; got {kt_ip_lines:?} (all={:?})",
        rep_kt_interproc.findings
    );
    assert!(
        !kt_ip_lines.contains(&19),
        "E2E Fix 2: Kotlin `safeCaller` calling `writeUnder(entry, File(\"/var/uploads\"))` at line 19 MUST be safe; got {kt_ip_lines:?}"
    );

    // Fix 2 (Swift): standalone `readUnder` safe, inter-procedural `exploit` fires, `safeCaller` safe!
    let swift_standalone = r#"
import Foundation

func readUnder(entry: String, baseDir: URL) throws -> String {
    let base = baseDir.standardizedFileURL
    let cand = base.appendingPathComponent(entry).standardizedFileURL
    guard cand.path.hasPrefix(base.path + "/") else {
        throw NSError(domain: "sec", code: 403)
    }
    return try String(contentsOf: cand)
}
"#;
    let rep_sw_standalone = scanner
        .scan_in_memory(&[(
            "StandaloneReadUnder.swift".to_string(),
            "swift",
            swift_standalone.into(),
        )])
        .expect("scan StandaloneReadUnder.swift");
    assert!(
        !rep_sw_standalone
            .findings
            .iter()
            .any(|f| f.rule_id == "maple/path-traversal"),
        "E2E Fix 2: Standalone uncalled Swift `readUnder(entry: String, baseDir: URL)` MUST be safe; got {:?}",
        rep_sw_standalone.findings
    );

    let swift_interproc_e2e = r#"
import Foundation

func readUnder(entry: String, baseDir: URL) throws -> String {
    let base = baseDir.standardizedFileURL
    let cand = base.appendingPathComponent(entry).standardizedFileURL
    guard cand.path.hasPrefix(base.path + "/") else {
        throw NSError(domain: "sec", code: 403)
    }
    return try String(contentsOf: cand)
}

func configure(_ app: Application) {
    app.get("exploit") { req in
        let rawDir = req.query["dir"] ?? ""
        let entry = req.query["entry"] ?? ""
        let dirUrl = URL(fileURLWithPath: rawDir)
        return try readUnder(entry: entry, baseDir: dirUrl)
    }
    app.get("safe") { req in
        let entry = req.query["entry"] ?? ""
        let safeUrl = URL(fileURLWithPath: "/var/uploads")
        return try readUnder(entry: entry, baseDir: safeUrl)
    }
}
"#;
    let rep_sw_interproc = scanner
        .scan_in_memory(&[(
            "InterprocReadUnder.swift".to_string(),
            "swift",
            swift_interproc_e2e.into(),
        )])
        .expect("scan InterprocReadUnder.swift");
    let sw_ip_lines: Vec<u32> = rep_sw_interproc
        .findings
        .iter()
        .filter(|f| f.rule_id == "maple/path-traversal")
        .map(|f| f.location.start_line)
        .collect();
    // Line 18: `return try readUnder(entry: entry, baseDir: dirUrl)` (MUST fire!)
    // Line 23: `return try readUnder(entry: entry, baseDir: safeUrl)` (MUST be safe!)
    assert!(
        sw_ip_lines.contains(&18),
        "E2E Fix 2: Swift `exploit` route passing `URL(fileURLWithPath: rawDir)` to `readUnder` at line 18 MUST fire path-traversal; got {sw_ip_lines:?} (all={:?})",
        rep_sw_interproc.findings
    );
    assert!(
        !sw_ip_lines.contains(&23),
        "E2E Fix 2: Swift `safe` route passing `URL(fileURLWithPath: \"/var/uploads\")` at line 23 MUST be safe; got {sw_ip_lines:?}"
    );

    // Fix 3: Python/Java triple-quoted `"""^[a-z0-9]+\\.txt$"""` (escaped -> `\.txt` -> SAFE)
    //        vs Kotlin triple-quoted `"""^[a-z0-9]+\\.txt$"""` (raw -> `\\` + wildcard `.` -> FIRES CMDi)!
    let py_triple_e2e = r#"
import os, re

@app.get("/py-triple")
def py_triple(name):
    if not re.fullmatch("""[a-z0-9]+\\.txt""", name):
        return "bad"
    os.system("cat " + name)
"#;
    let rep_py_triple = scanner
        .scan_in_memory(&[("py_triple.py".to_string(), "python", py_triple_e2e.into())])
        .expect("scan py_triple.py");
    assert!(
        !rep_py_triple
            .findings
            .iter()
            .any(|f| f.rule_id == "maple/cmdi"),
        "E2E Fix 3: Python escaped triple-quoted regex MUST be safe; got {:?}",
        rep_py_triple.findings
    );

    let kt_triple_e2e = r#"
class KtTriple {
    @GetMapping("/kt-triple")
    fun ktTriple(@RequestParam name: String) {
        val re = Regex("""^[a-z0-9]+\\.txt$""")
        if (!re.matches(name)) return
        Runtime.getRuntime().exec("cat $name")
    }
}
"#;
    let rep_kt_triple = scanner
        .scan_in_memory(&[("KtTriple.kt".to_string(), "kotlin", kt_triple_e2e.into())])
        .expect("scan KtTriple.kt");
    assert!(
        rep_kt_triple
            .findings
            .iter()
            .any(|f| f.rule_id == "maple/cmdi"),
        "E2E Fix 3: Kotlin raw triple-quoted `\"\"\"^[a-z0-9]+\\\\.txt$\"\"\"` MUST STILL fire maple/cmdi; got {:?}",
        rep_kt_triple.findings
    );
}

#[test]
fn wave7_ruby_kotlin_swift_flat_lowerer_e2e() {
    let scanner = Scanner::new(ScanConfig::default());

    // 1. Kotlin E2E: `.use { it.readObject() }`, `.apply { enableDefaultTyping() }`,
    //    `StringBuilder().apply { append(user) }`, `Template("inline", StringReader(x), cfg)` SSTI,
    //    `"redirect:$x"`, `replace(Regex("[\r\n]"), " ")` SAFE vs `replace(Regex("[\r]"), "")` FIRES!
    let kt_ssti_src = r#"
import freemarker.template.Configuration
import freemarker.template.Template
import java.io.StringReader
import java.io.StringWriter

class TemplateRenderer(private val cfg: Configuration) {
    fun renderCustom(userTemplate: String, model: Map<String, Any>): String {
        val tpl = Template("inline", StringReader(userTemplate), cfg)
        val out = StringWriter()
        tpl.process(model, out)
        return out.toString()
    }
}
"#;
    let rep_kt_ssti = scanner
        .scan_in_memory(&[(
            "TemplateRenderer.kt".to_string(),
            "kotlin",
            kt_ssti_src.into(),
        )])
        .expect("scan TemplateRenderer.kt");
    assert!(
        rep_kt_ssti
            .findings
            .iter()
            .any(|f| f.rule_id == "maple/ssti"),
        "Wave 7 E2E Kotlin FreeMarker Template(\"inline\", StringReader(userTemplate), cfg) MUST fire maple/ssti; got {:?}",
        rep_kt_ssti.findings
    );

    let kt_src = r#"
import com.fasterxml.jackson.databind.ObjectMapper
import io.ktor.server.application.*
import io.ktor.server.request.*
import io.ktor.server.routing.*
import java.io.ByteArrayInputStream
import java.io.ObjectInputStream
import org.slf4j.LoggerFactory
import org.springframework.stereotype.Controller
import org.springframework.web.bind.annotation.GetMapping
import org.springframework.web.bind.annotation.RequestParam

class CacheDeser {
    private val mapper = ObjectMapper().apply {
        enableDefaultTyping()
    }
}

fun Route.jobs() {
    post("/jobs") {
        val payload = call.receive<ByteArray>()
        ObjectInputStream(ByteArrayInputStream(payload)).use { it.readObject() }
    }
}

@Controller
class MixedController {
    private val log = LoggerFactory.getLogger(MixedController::class.java)

    @GetMapping("/sso")
    fun sso(@RequestParam returnTo: String): String {
        return "redirect:$returnTo"
    }

    @GetMapping("/log-safe")
    fun logSafe(@RequestParam note: String) {
        val clean = note.replace(Regex("[\r\n\t]"), " ").take(200)
        log.info("Audit: {}", clean)
    }

    @GetMapping("/log-vuln")
    fun logVuln(@RequestParam note: String) {
        val weak = note.replace(Regex("[\r]"), "")
        log.info("Audit: {}", weak)
    }
}
"#;
    let rep_kt = scanner
        .scan_in_memory(&[("Wave7Kt.kt".to_string(), "kotlin", kt_src.into())])
        .expect("scan Wave7Kt.kt");
    assert!(
        rep_kt
            .findings
            .iter()
            .filter(|f| f.rule_id == "maple/unsafe-deserialization")
            .count()
            >= 2,
        "Wave 7 E2E Kotlin `.apply {{ enableDefaultTyping() }}` AND `.use {{ it.readObject() }}` MUST BOTH fire maple/unsafe-deserialization; got {:?}",
        rep_kt.findings
    );
    assert!(
        rep_kt
            .findings
            .iter()
            .any(|f| f.rule_id == "maple/open-redirect"),
        "Wave 7 E2E Kotlin `return \"redirect:$returnTo\"` MUST fire maple/open-redirect; got {:?}",
        rep_kt.findings
    );
    let kt_log_lines: Vec<u32> = rep_kt
        .findings
        .iter()
        .filter(|f| f.rule_id == "maple/log-injection")
        .map(|f| f.location.start_line)
        .collect();
    assert_eq!(
        kt_log_lines.len(),
        1,
        "Wave 7 E2E Kotlin logSafe (`replace(Regex(\"[\\r\\n\\t]\"), \" \").take(200)`) MUST be safe while logVuln (`replace(Regex(\"[\\r]\"), \"\")`) MUST fire once; got {:?}",
        rep_kt.findings
    );

    // 2. Ruby E2E: auto-escaped `render inline:` / `erb` SAFE vs raw/concat/partial-escape bypasses MUST FIRE!
    let rb_src = r#"
class Wave7E2eController < ApplicationController
  def safe_render
    x = params[:q].to_s
    render inline: "<p><%= comment %></p>", locals: { comment: x }
  end

  def vuln_render_raw
    x = params[:q].to_s
    render inline: "<p><%= raw comment %></p>", locals: { comment: x }
  end

  def vuln_render_concat
    x = params[:q].to_s
    render inline: "<p>" + x + "</p>"
  end
end

class Wave7Sinatra < Sinatra::Base
  post "/safe_erb" do
    x = params[:q].to_s
    content_type :html
    erb "<p><%= Rack::Utils.escape_html(comment) %></p>", locals: { comment: x }
  end

  post "/vuln_erb_partial" do
    x = params[:q].to_s
    content_type :html
    erb "<p><%= h(a) + b %></p>", locals: { a: x, b: x }
  end
end
"#;
    let rep_rb = scanner
        .scan_in_memory(&[("wave7_e2e.rb".to_string(), "ruby", rb_src.into())])
        .expect("scan wave7_e2e.rb");
    let rb_xss_lines: Vec<u32> = rep_rb
        .findings
        .iter()
        .filter(|f| f.rule_id == "maple/xss")
        .map(|f| f.location.start_line)
        .collect();
    assert!(
        !rb_xss_lines.contains(&5) && !rb_xss_lines.contains(&23),
        "Wave 7 E2E Ruby auto-escaped `render inline:` (line 5) and fully-escaped `erb` (line 23) MUST be safe; got {:?}",
        rep_rb.findings
    );
    assert!(
        rb_xss_lines.contains(&10) && rb_xss_lines.contains(&15) && rb_xss_lines.contains(&29),
        "Wave 7 E2E Ruby raw ERB (line 10), concat inline (line 15), and partial-escape `h(a) + b` (line 29) MUST ALL fire maple/xss; got {:?}",
        rep_rb.findings
    );

    // 3. Swift E2E: `if let url = URL(string: raw)` -> `UIApplication.shared.open` & `NSWorkspace.shared.open`
    let sw_src = r#"
import Foundation
import UIKit

struct DeepLinkRouter {
    func forward(rawTarget: String) {
        if let url = URL(string: rawTarget) {
            UIApplication.shared.open(url, options: [:], completionHandler: nil)
        }
    }
    func forwardMac(rawTarget: String) {
        if let url = URL(string: rawTarget) {
            NSWorkspace.shared.open(url)
        }
    }
}
"#;
    let rep_sw = scanner
        .scan_in_memory(&[("DeepLinkRouter.swift".to_string(), "swift", sw_src.into())])
        .expect("scan DeepLinkRouter.swift");
    let sw_redir_count = rep_sw
        .findings
        .iter()
        .filter(|f| f.rule_id == "maple/open-redirect")
        .count();
    assert_eq!(
        sw_redir_count, 2,
        "Wave 7 E2E Swift `if let url = URL(string: raw)` into UIApplication.shared.open and NSWorkspace.shared.open MUST BOTH fire maple/open-redirect; got {:?}",
        rep_sw.findings
    );
}

#[test]
fn wave7_red_team_pack_erb_context_utf8_and_regex_flags_e2e() {
    let scanner = Scanner::new(ScanConfig::default());

    // 1. Bypass 1: Ruby `[hex_validated].pack("H*")` decodes hex into raw `<script>` / shell bytes!
    //    MUST STILL FIRE XSS & CMDi even after `\A[0-9a-fA-F]+\z` validation, while clean constant
    //    `["68656c6c6f"].pack("H*")` remains SAFE!
    let pack_src = r#"
class PackRedTeamController < ApplicationController
  def hex_pack_xss_and_cmdi
    hex = params[:payload].to_s
    return unless hex =~ /\A[0-9a-fA-F]+\z/
    decoded = [hex].pack("H*")
    send_data("<div>" + decoded + "</div>", type: "text/html")
    system("echo " + decoded)
  end

  def clean_const_pack_safe
    const_decoded = ["68656c6c6f"].pack("H*")
    send_data("<div>" + const_decoded + "</div>", type: "text/html")
    system("echo " + const_decoded)
  end
end
"#;
    let rep_pack = scanner
        .scan_in_memory(&[("pack_rt.rb".to_string(), "ruby", pack_src.into())])
        .expect("scan pack_rt.rb");
    let pack_xss_lines: Vec<u32> = rep_pack
        .findings
        .iter()
        .filter(|f| f.rule_id == "maple/xss")
        .map(|f| f.location.start_line)
        .collect();
    let pack_cmdi_lines: Vec<u32> = rep_pack
        .findings
        .iter()
        .filter(|f| f.rule_id == "maple/cmdi")
        .map(|f| f.location.start_line)
        .collect();
    assert!(
        pack_xss_lines.contains(&7) && pack_cmdi_lines.contains(&8),
        "Bypass 1: `[hex_validated].pack(\"H*\")` MUST STILL fire XSS (line 7) and CMDi (line 8); got {:?}",
        rep_pack.findings
    );
    assert!(
        !pack_xss_lines.contains(&13) && !pack_cmdi_lines.contains(&14),
        "Bypass 1 precision: clean constant `[\"68656c6c6f\"].pack(\"H*\")` MUST stay safe; got {:?}",
        rep_pack.findings
    );

    // 2. Bypass 2: Rails `render inline:` & Sinatra `erb` token-level ERB + HTML context bypasses!
    let erb_rt_src = r#"
class ErbRedTeamController < ApplicationController
  def render_two_space_raw
    data = params[:q].to_s
    render inline: "<p><%=  raw(data) %></p>", locals: { data: data }
  end

  def render_trim_tag_raw
    data = params[:q].to_s
    render inline: "<p><%-= raw(data) %></p>", locals: { data: data }
  end

  def render_code_tag_erbout
    data = params[:q].to_s
    render inline: "<p><% _erbout << data %></p>", locals: { data: data }
  end

  def render_script_context
    data = params[:q].to_s
    render inline: "<script>var x = '<%= data %>';</script>", locals: { data: data }
  end

  def render_href_context
    data = params[:q].to_s
    render inline: "<a href='<%= data %>'>x</a>", locals: { data: data }
  end
end

class ErbRedTeamSinatra < Sinatra::Base
  post "/erb_code_tag" do
    data = params[:q].to_s
    content_type :html
    erb "<p><% _erbout << data %></p>", locals: { data: data }
  end

  post "/erb_trim_output" do
    data = params[:q].to_s
    content_type :html
    erb "<%-= data %>", locals: { data: data }
  end

  post "/erb_href_escaped" do
    data = params[:q].to_s
    content_type :html
    erb "<a href='<%= h(data) %>'>x</a>", locals: { data: data }
  end
end
"#;
    let rep_erb = scanner
        .scan_in_memory(&[("erb_rt.rb".to_string(), "ruby", erb_rt_src.into())])
        .expect("scan erb_rt.rb");
    let erb_xss_lines: Vec<u32> = rep_erb
        .findings
        .iter()
        .filter(|f| f.rule_id == "maple/xss")
        .map(|f| f.location.start_line)
        .collect();
    for (line, label) in [
        (5u32, "render inline `<%=  raw(data) %>` (2 spaces)"),
        (10, "render inline `<%-= raw(data) %>` (trim tag)"),
        (15, "render inline `<% _erbout << data %>` (code tag)"),
        (
            20,
            "render inline `<script>var x = '<%= data %>';</script>`",
        ),
        (25, "render inline `<a href='<%= data %>'>x</a>`"),
        (33, "erb `<% _erbout << data %>` (code tag)"),
        (39, "erb `<%-= data %>` (trim output tag)"),
        (45, "erb `<a href='<%= h(data) %>'>x</a>` (href URL attr)"),
    ] {
        assert!(
            erb_xss_lines.contains(&line),
            "Bypass 2: {label} at line {line} MUST fire maple/xss; got {erb_xss_lines:?} (all={:?})",
            rep_erb.findings
        );
    }

    // 3. Bypass 3: UTF-8 safety (`# café`) + trailing `/x` flag MUST NOT be truncated!
    let utf8_flag_src = r#"
class Utf8FlagSinatra < Sinatra::Base
  post "/schema_x_flag" do
    data = params[:q].to_s
    schema = Dry::Schema.Params do
      # café résumé 日本語 comment before schema rule
      required(:value).filled(:string, format?: /\A[a-z]+ \z/x) # café trailing comment
    end
    unless schema.call(value: data).success?
      halt 400
      return
    end
    ldap = Net::LDAP.new(host: "dir")
    ldap.search(base: "dc=ex,dc=com", filter: "(cn=" + data + ")")
  end
end
"#;
    let rep_utf8 = scanner
        .scan_in_memory(&[("utf8_flag_rt.rb".to_string(), "ruby", utf8_flag_src.into())])
        .expect("scan utf8_flag_rt.rb");
    assert!(
        rep_utf8.findings.iter().any(|f| f.rule_id == "maple/ldapi"),
        "Bypass 3: Ruby schema with UTF-8 `# café` comment + `/x` flag MUST reject `/x` and fire maple/ldapi; got {:?}",
        rep_utf8.findings
    );
}

#[test]
fn wave8_rust_compiler_theorems_and_red_team_bypasses_e2e() {
    let scanner = Scanner::new(ScanConfig::default());

    // 1. Adversarial Red-Team Rust bypasses: EVERY ONE MUST FIRE!
    let vuln_rs = r#"
use axum::http::HeaderMap;
use axum::http::StatusCode;
use axum::response::IntoResponse;
use tokio::process::Command;

pub async fn bypass_parse_unwrap_or_else(headers: HeaderMap) -> impl IntoResponse {
    let raw = headers.get("x-id").and_then(|v| v.to_str().ok()).unwrap_or("").to_string();
    let data: String = raw.parse::<i64>().map(|n| n.to_string()).unwrap_or_else(|_| raw.clone());
    if let Ok(pkg) = sxd_document::parser::parse("<u/>") {
        let _ = sxd_xpath::evaluate_xpath(&pkg.as_document(), &format!("//u[@id='{}']", data));
    }
    StatusCode::OK
}

pub async fn bypass_bash_stdin_pipe(headers: HeaderMap) -> impl IntoResponse {
    let raw = headers.get("x-cmd").and_then(|v| v.to_str().ok()).unwrap_or("").to_string();
    if let Ok(mut interp) = Command::new("bash").arg("-s").stdin(std::process::Stdio::piped()).spawn() {
        if let Some(mut script) = interp.stdin.take() {
            script.write_all(format!("echo {}\n", raw).as_bytes()).await.ok();
        }
        interp.wait().await.ok();
    }
    StatusCode::OK
}

pub async fn bypass_command_new_tainted(headers: HeaderMap) -> impl IntoResponse {
    let bin = headers.get("x-bin").and_then(|v| v.to_str().ok()).unwrap_or("").to_string();
    Command::new(&bin).arg("x").output().await.ok();
    StatusCode::OK
}

pub async fn bypass_file_name_into_sqli(headers: HeaderMap) -> impl IntoResponse {
    let raw = headers.get("x-file").and_then(|v| v.to_str().ok()).unwrap_or("").to_string();
    let base = std::path::Path::new(&raw).file_name().and_then(|n| n.to_str()).unwrap_or("");
    let _ = diesel::sql_query(format!("SELECT * FROM docs WHERE name = '{}'", base));
    StatusCode::OK
}

pub async fn bypass_unanchored_regex(headers: HeaderMap) -> impl IntoResponse {
    let raw = headers.get("x-q").and_then(|v| v.to_str().ok()).unwrap_or("").to_string();
    static RE_WEAK: std::sync::LazyLock<regex::Regex> =
        std::sync::LazyLock::new(|| regex::Regex::new(r"[a-z]+").unwrap());
    if !RE_WEAK.is_match(&raw) { return StatusCode::BAD_REQUEST; }
    let _ = diesel::sql_query(format!("SELECT * FROM docs WHERE name = '{}'", raw));
    StatusCode::OK
}

pub async fn bypass_minijinja_safe_filter(headers: HeaderMap) -> impl IntoResponse {
    let raw = headers.get("x-bio").and_then(|v| v.to_str().ok()).unwrap_or("").to_string();
    let mut env = minijinja::Environment::new();
    env.add_template("bio.html", "<div>{{ bio|safe }}</div>").ok();
    let page = env.get_template("bio.html").and_then(|t| t.render(minijinja::context! { bio => raw })).unwrap_or_default();
    ([("content-type", "text/html")], page).into_response()
}

pub async fn bypass_weak_validator_derive(headers: HeaderMap) -> impl IntoResponse {
    let raw = headers.get("x-u").and_then(|v| v.to_str().ok()).unwrap_or("").to_string();
    fn weak_check(v: &str) -> Result<(), validator::ValidationError> {
        static RE_WEAK: std::sync::LazyLock<regex::Regex> =
            std::sync::LazyLock::new(|| regex::Regex::new("[a-z]+").unwrap());
        if RE_WEAK.is_match(v) { Ok(()) } else { Err(validator::ValidationError::new("e")) }
    }
    #[derive(validator::Validate)]
    struct WeakIn<'a> { #[validate(custom(function = "weak_check"))] value: &'a str }
    if (WeakIn { value: &raw }).validate().is_err() { return StatusCode::BAD_REQUEST; }
    if let Ok((_c, mut ldap)) = ldap3::LdapConnAsync::new("ldap://dir:1389").await {
        let _ = ldap.search("dc=ex,dc=com", ldap3::Scope::Subtree, &format!("(uid={})", raw), vec!["cn"]).await;
    }
    StatusCode::OK
}

pub async fn bypass_axum_redirect_temporary(headers: HeaderMap) -> impl IntoResponse {
    let raw = headers.get("x-next").and_then(|v| v.to_str().ok()).unwrap_or("").to_string();
    axum::response::Redirect::temporary(raw.as_str()).into_response()
}
"#;
    let rep_vuln = scanner
        .scan_in_memory(&[("wave8_vuln.rs".to_string(), "rust", vuln_rs.into())])
        .expect("scan wave8_vuln.rs");
    for (rule, label) in [
        ("maple/xpathi", "parse::<i64>().unwrap_or_else(|_| raw)"),
        ("maple/cmdi", "bash -s stdin pipe + Command::new(tainted)"),
        (
            "maple/sqli",
            "Path::file_name() into SQLi + unanchored regex",
        ),
        ("maple/xss", "minijinja |safe + Axum HTML tuple response"),
        ("maple/ldapi", "unanchored validator::Validate bypass"),
        ("maple/open-redirect", "axum::response::Redirect::temporary"),
    ] {
        assert!(
            rep_vuln.findings.iter().any(|f| f.rule_id == rule),
            "Wave 8 Red-Team bypass ({label}) MUST fire `{rule}`; got {:?}",
            rep_vuln.findings
        );
    }
    let cmdi_count = rep_vuln
        .findings
        .iter()
        .filter(|f| f.rule_id == "maple/cmdi")
        .count();
    assert_eq!(
        cmdi_count, 2,
        "Both bash-stdin pipe AND Command::new(tainted) MUST fire maple/cmdi; got {:?}",
        rep_vuln.findings
    );
    let sqli_count = rep_vuln
        .findings
        .iter()
        .filter(|f| f.rule_id == "maple/sqli")
        .count();
    assert_eq!(
        sqli_count, 2,
        "Both Path::file_name() into SQLi AND unanchored regex MUST fire maple/sqli; got {:?}",
        rep_vuln.findings
    );

    // 2. Provably Safe Rust cases: EVERY ONE MUST BE SUPPRESSED (0 findings)!
    let safe_rs = r#"
use axum::http::HeaderMap;
use axum::http::StatusCode;
use axum::response::IntoResponse;
use tokio::process::Command;

pub async fn safe_parse_f64_clean_fallback(headers: HeaderMap) -> impl IntoResponse {
    let raw = headers.get("x-id").and_then(|v| v.to_str().ok()).unwrap_or("").to_string();
    let coerced = raw.parse::<f64>().unwrap_or(0.0);
    let processed = coerced.to_string();
    if let Ok(pkg) = sxd_document::parser::parse("<u/>") {
        let _ = sxd_xpath::evaluate_xpath(&pkg.as_document(), &format!("//u[@id='{}']", processed));
    }
    StatusCode::OK
}

pub async fn safe_path_file_name_read(headers: HeaderMap) -> impl IntoResponse {
    let raw = headers.get("x-file").and_then(|v| v.to_str().ok()).unwrap_or("").to_string();
    let checked = format!(
        "/var/app/data/{}",
        std::path::Path::new(&raw).file_name().and_then(|n| n.to_str()).unwrap_or("")
    );
    let _ = tokio::fs::read_to_string(&checked).await;
    StatusCode::OK
}

pub async fn safe_direct_execve_echo(headers: HeaderMap) -> impl IntoResponse {
    let raw = headers.get("x-msg").and_then(|v| v.to_str().ok()).unwrap_or("").to_string();
    Command::new("echo").arg(&raw).output().await.ok();
    StatusCode::OK
}

pub async fn safe_parameterized_sqlx(headers: HeaderMap) -> impl IntoResponse {
    let raw = headers.get("x-id").and_then(|v| v.to_str().ok()).unwrap_or("").to_string();
    if let Ok(pool) = sqlx::PgPool::connect("postgres://app:app@localhost/db").await {
        let _ = sqlx::query("SELECT * FROM users WHERE id = $1").bind(&raw).execute(&pool).await;
    }
    StatusCode::OK
}

pub async fn safe_minijinja_autoescaped(headers: HeaderMap) -> impl IntoResponse {
    let raw = headers.get("x-bio").and_then(|v| v.to_str().ok()).unwrap_or("").to_string();
    let mut env = minijinja::Environment::new();
    env.add_template("bio.html", "<div>{{ bio }}</div>").ok();
    let page = env.get_template("bio.html").and_then(|t| t.render(minijinja::context! { bio => raw })).unwrap_or_default();
    ([("content-type", "text/html")], page).into_response()
}

pub async fn safe_anchored_regex_and_canonical_path(headers: HeaderMap) -> impl IntoResponse {
    let raw = headers.get("x-name").and_then(|v| v.to_str().ok()).unwrap_or("").to_string();
    static RE_SAFE: std::sync::LazyLock<regex::Regex> =
        std::sync::LazyLock::new(|| regex::Regex::new("^[a-zA-Z0-9_-]+$").unwrap());
    if !RE_SAFE.is_match(&raw) { return StatusCode::BAD_REQUEST; }
    let _ = diesel::sql_query(format!("SELECT * FROM docs WHERE name = '{}'", raw));
    let base = std::path::Path::new("/var/app/data");
    let cand = tokio::fs::canonicalize(base.join(&raw)).await.unwrap_or_default();
    if !cand.starts_with(base) { return StatusCode::FORBIDDEN; }
    let _ = tokio::fs::read_to_string(cand.to_string_lossy().to_string()).await;
    StatusCode::OK
}

pub async fn safe_body_proven_validator_derive(headers: HeaderMap) -> impl IntoResponse {
    let raw = headers.get("x-u").and_then(|v| v.to_str().ok()).unwrap_or("").to_string();
    fn strict_check(v: &str) -> Result<(), validator::ValidationError> {
        static RE_STRICT: std::sync::LazyLock<regex::Regex> =
            std::sync::LazyLock::new(|| regex::Regex::new("^[a-zA-Z0-9_-]+$").unwrap());
        if RE_STRICT.is_match(v) { Ok(()) } else { Err(validator::ValidationError::new("e")) }
    }
    #[derive(validator::Validate)]
    struct StrictIn<'a> { #[validate(custom(function = "strict_check"))] value: &'a str }
    if (StrictIn { value: &raw }).validate().is_err() { return StatusCode::BAD_REQUEST; }
    if let Ok((_c, mut ldap)) = ldap3::LdapConnAsync::new("ldap://dir:1389").await {
        let _ = ldap.search("dc=ex,dc=com", ldap3::Scope::Subtree, &format!("(uid={})", raw), vec!["cn"]).await;
    }
    StatusCode::OK
}
"#;
    let rep_safe = scanner
        .scan_in_memory(&[("wave8_safe.rs".to_string(), "rust", safe_rs.into())])
        .expect("scan wave8_safe.rs");
    assert!(
        rep_safe.findings.is_empty(),
        "All 7 provably safe Wave 8 Rust cases MUST emit 0 findings; got {:?}",
        rep_safe.findings
    );

    // 3. Cross-file Rust `crate::db_helpers::*` with `std::thread::spawn(move || ...)` + `rusqlite::Connection::query_row`
    let db_helpers_rs = r#"
pub fn fetch_user() -> String {
    std::thread::spawn(move || {
        if let Ok(conn) = rusqlite::Connection::open("/var/lib/app/app.db") {
            conn.query_row("SELECT name FROM users LIMIT 1", [], |row| row.get::<_, String>(0))
                .unwrap_or_default()
        } else {
            String::new()
        }
    })
    .join()
    .unwrap_or_default()
}
"#;
    let route_rs = r#"
pub async fn cross_file_route() {
    let name = crate::db_helpers::fetch_user();
    let _ = diesel::sql_query(format!("SELECT * FROM audit WHERE actor = '{}'", name));
}
"#;
    let rep_xfile = scanner
        .scan_in_memory(&[
            (
                "svc/db_helpers.rs".to_string(),
                "rust",
                db_helpers_rs.into(),
            ),
            ("svc/routes/audit.rs".to_string(), "rust", route_rs.into()),
        ])
        .expect("scan cross-file Rust");
    assert!(
        rep_xfile.findings.iter().any(|f| f.rule_id == "maple/sqli"),
        "Cross-file crate::db_helpers::fetch_user() -> diesel::sql_query MUST fire maple/sqli; got {:?}",
        rep_xfile.findings
    );
}

#[test]
fn wave8_rust_red_team_audit_bypasses_e2e() {
    let scanner = Scanner::new(ScanConfig::default());

    // Bypass 1a-1h: EVERY minijinja autoescape bypass & closure raw-concat bypass MUST fire `maple/xss`!
    let minijinja_bypasses: &[(&str, &str)] = &[
        (
            "mj_two_space_safe.rs",
            r#"
use axum::http::HeaderMap;
use axum::response::IntoResponse;
pub async fn h(headers: HeaderMap) -> impl IntoResponse {
    let raw = headers.get("x-bio").and_then(|v| v.to_str().ok()).unwrap_or("").to_string();
    let mut env = minijinja::Environment::new();
    env.add_template("p.html", "<div>{{ bio |  safe }}</div>").ok();
    let page = env.get_template("p.html").and_then(|t| t.render(minijinja::context! { bio => raw })).unwrap_or_default();
    ([("content-type", "text/html")], page).into_response()
}
"#,
        ),
        (
            "mj_two_space_autoescape_false.rs",
            r#"
use axum::http::HeaderMap;
use axum::response::IntoResponse;
pub async fn h(headers: HeaderMap) -> impl IntoResponse {
    let raw = headers.get("x-bio").and_then(|v| v.to_str().ok()).unwrap_or("").to_string();
    let mut env = minijinja::Environment::new();
    env.add_template("p.html", "{% autoescape  false %}<div>{{ bio }}</div>{% endautoescape %}").ok();
    let page = env.get_template("p.html").and_then(|t| t.render(minijinja::context! { bio => raw })).unwrap_or_default();
    ([("content-type", "text/html")], page).into_response()
}
"#,
        ),
        (
            "mj_href_leading_space.rs",
            r##"
use axum::http::HeaderMap;
use axum::response::IntoResponse;
pub async fn h(headers: HeaderMap) -> impl IntoResponse {
    let url = headers.get("x-url").and_then(|v| v.to_str().ok()).unwrap_or("").to_string();
    let mut env = minijinja::Environment::new();
    env.add_template("p.html", r#"<a href=" {{ url }}">link</a>"#).ok();
    let page = env.get_template("p.html").and_then(|t| t.render(minijinja::context! { url => url })).unwrap_or_default();
    ([("content-type", "text/html")], page).into_response()
}
"##,
        ),
        (
            "mj_unquoted_attr.rs",
            r#"
use axum::http::HeaderMap;
use axum::response::IntoResponse;
pub async fn h(headers: HeaderMap) -> impl IntoResponse {
    let url = headers.get("x-url").and_then(|v| v.to_str().ok()).unwrap_or("").to_string();
    let mut env = minijinja::Environment::new();
    env.add_template("p.html", "<a href={{ url }}>link</a>").ok();
    let page = env.get_template("p.html").and_then(|t| t.render(minijinja::context! { url => url })).unwrap_or_default();
    ([("content-type", "text/html")], page).into_response()
}
"#,
        ),
        (
            "mj_onclick_event_attr.rs",
            r##"
use axum::http::HeaderMap;
use axum::response::IntoResponse;
pub async fn h(headers: HeaderMap) -> impl IntoResponse {
    let x = headers.get("x-ev").and_then(|v| v.to_str().ok()).unwrap_or("").to_string();
    let mut env = minijinja::Environment::new();
    env.add_template("p.html", r#"<div onclick="{{ x }}">hi</div>"#).ok();
    let page = env.get_template("p.html").and_then(|t| t.render(minijinja::context! { x => x })).unwrap_or_default();
    ([("content-type", "text/html")], page).into_response()
}
"##,
        ),
        (
            "mj_style_raw_tag.rs",
            r#"
use axum::http::HeaderMap;
use axum::response::IntoResponse;
pub async fn h(headers: HeaderMap) -> impl IntoResponse {
    let css = headers.get("x-css").and_then(|v| v.to_str().ok()).unwrap_or("").to_string();
    let mut env = minijinja::Environment::new();
    env.add_template("p.html", "<style>{{ css }}</style>").ok();
    let page = env.get_template("p.html").and_then(|t| t.render(minijinja::context! { css => css })).unwrap_or_default();
    ([("content-type", "text/html")], page).into_response()
}
"#,
        ),
        (
            "mj_set_auto_escape_callback.rs",
            r#"
use axum::http::HeaderMap;
use axum::response::IntoResponse;
pub async fn h(headers: HeaderMap) -> impl IntoResponse {
    let raw = headers.get("x-bio").and_then(|v| v.to_str().ok()).unwrap_or("").to_string();
    let mut env = minijinja::Environment::new();
    env.add_template("p.html", "<div>{{ bio }}</div>").ok();
    env.set_auto_escape_callback(|_| minijinja::AutoEscape::None);
    let page = env.get_template("p.html").and_then(|t| t.render(minijinja::context! { bio => raw })).unwrap_or_default();
    ([("content-type", "text/html")], page).into_response()
}
"#,
        ),
        (
            "mj_closure_concat_raw_sibling.rs",
            r#"
use axum::http::HeaderMap;
use axum::response::IntoResponse;
pub async fn h(headers: HeaderMap) -> impl IntoResponse {
    let safe_bio = headers.get("x-bio").and_then(|v| v.to_str().ok()).unwrap_or("").to_string();
    let raw_user = headers.get("x-raw").and_then(|v| v.to_str().ok()).unwrap_or("").to_string();
    let mut env = minijinja::Environment::new();
    env.add_template("p.html", "<div>{{ bio }}</div>").ok();
    let page = env
        .get_template("p.html")
        .map(|t| format!("{}<p>{}</p>", t.render(minijinja::context! { bio => safe_bio }).unwrap_or_default(), raw_user))
        .unwrap_or_default();
    ([("content-type", "text/html")], page).into_response()
}
"#,
        ),
    ];
    for (fname, src) in minijinja_bypasses {
        let rep = scanner
            .scan_in_memory(&[((*fname).to_string(), "rust", (*src).into())])
            .expect("scan minijinja bypass");
        assert!(
            rep.findings.iter().any(|f| f.rule_id == "maple/xss"),
            "MiniJinja Red-Team bypass `{fname}` MUST fire `maple/xss`; got {:?}",
            rep.findings
        );
    }

    // Bypass 2a & 2b: validator::Validate early `return Ok(())` AND param shadowing MUST fire `maple/sqli`!
    let validator_bypasses: &[(&str, &str)] = &[
        (
            "val_early_return_ok.rs",
            r#"
use axum::http::{HeaderMap, StatusCode};
use axum::response::IntoResponse;
pub async fn h(headers: HeaderMap) -> impl IntoResponse {
    let raw = headers.get("x-u").and_then(|v| v.to_str().ok()).unwrap_or("").to_string();
    fn buggy_check(v: &str) -> Result<(), validator::ValidationError> {
        if v.starts_with("admin:") { return Ok(()); }
        static RE: std::sync::LazyLock<regex::Regex> =
            std::sync::LazyLock::new(|| regex::Regex::new(r"^[a-z]+$").unwrap());
        if RE.is_match(v) { Ok(()) } else { Err(validator::ValidationError::new("bad")) }
    }
    #[derive(validator::Validate)]
    struct In<'a> { #[validate(custom(function = "buggy_check"))] value: &'a str }
    if (In { value: &raw }).validate().is_err() { return StatusCode::BAD_REQUEST; }
    let _ = diesel::sql_query(format!("SELECT * FROM users WHERE name = '{}'", raw));
    StatusCode::OK
}
"#,
        ),
        (
            "val_param_shadowing.rs",
            r#"
use axum::http::{HeaderMap, StatusCode};
use axum::response::IntoResponse;
pub async fn h(headers: HeaderMap) -> impl IntoResponse {
    let raw = headers.get("x-u").and_then(|v| v.to_str().ok()).unwrap_or("").to_string();
    fn shadow_check(v: &str) -> Result<(), validator::ValidationError> {
        static RE: std::sync::LazyLock<regex::Regex> =
            std::sync::LazyLock::new(|| regex::Regex::new(r"^[a-z]+$").unwrap());
        let v = "abc";
        if RE.is_match(v) { Ok(()) } else { Err(validator::ValidationError::new("bad")) }
    }
    #[derive(validator::Validate)]
    struct In<'a> { #[validate(custom(function = "shadow_check"))] value: &'a str }
    if (In { value: &raw }).validate().is_err() { return StatusCode::BAD_REQUEST; }
    let _ = diesel::sql_query(format!("SELECT * FROM users WHERE name = '{}'", raw));
    StatusCode::OK
}
"#,
        ),
    ];
    for (fname, src) in validator_bypasses {
        let rep = scanner
            .scan_in_memory(&[((*fname).to_string(), "rust", (*src).into())])
            .expect("scan validator bypass");
        assert!(
            rep.findings.iter().any(|f| f.rule_id == "maple/sqli"),
            "Validator Red-Team bypass `{fname}` MUST fire `maple/sqli`; got {:?}",
            rep.findings
        );
    }

    // Bypass 3a & 3b: `canon.to_string_lossy().starts_with("/var/app/uploads")` (inline & bound) MUST fire `maple/path-traversal`!
    let path_prefix_bypasses: &[(&str, &str)] = &[
        (
            "path_to_string_lossy_inline.rs",
            r#"
use axum::http::{HeaderMap, StatusCode};
use axum::response::IntoResponse;
pub async fn h(headers: HeaderMap) -> impl IntoResponse {
    let raw = headers.get("x-f").and_then(|v| v.to_str().ok()).unwrap_or("").to_string();
    let base = std::path::Path::new("/var/app/uploads");
    let canon = tokio::fs::canonicalize(base.join(&raw)).await.unwrap_or_default();
    if !canon.to_string_lossy().starts_with("/var/app/uploads") {
        return StatusCode::FORBIDDEN;
    }
    let _ = tokio::fs::read_to_string(&canon).await;
    StatusCode::OK
}
"#,
        ),
        (
            "path_to_string_lossy_bound.rs",
            r#"
use axum::http::{HeaderMap, StatusCode};
use axum::response::IntoResponse;
pub async fn h(headers: HeaderMap) -> impl IntoResponse {
    let raw = headers.get("x-f").and_then(|v| v.to_str().ok()).unwrap_or("").to_string();
    let base = std::path::Path::new("/var/app/uploads");
    let canon = tokio::fs::canonicalize(base.join(&raw)).await.unwrap_or_default();
    let s = canon.to_string_lossy();
    if !s.starts_with("/var/app/uploads") {
        return StatusCode::FORBIDDEN;
    }
    let _ = tokio::fs::read_to_string(&canon).await;
    StatusCode::OK
}
"#,
        ),
    ];
    for (fname, src) in path_prefix_bypasses {
        let rep = scanner
            .scan_in_memory(&[((*fname).to_string(), "rust", (*src).into())])
            .expect("scan path prefix bypass");
        assert!(
            rep.findings
                .iter()
                .any(|f| f.rule_id == "maple/path-traversal"),
            "Path prefix-boundary bypass `{fname}` MUST fire `maple/path-traversal`; got {:?}",
            rep.findings
        );
    }

    // Bypass 4: Multipart field named `upload_path` calling `.file_name()` returns untrusted HTTP filename header -> MUST fire `maple/path-traversal`!
    let multipart_bypass_rs = r#"
use axum::http::StatusCode;
use axum::response::IntoResponse;
pub async fn h(mut multipart: axum::extract::Multipart) -> impl IntoResponse {
    if let Ok(Some(upload_path)) = multipart.next_field().await {
        if let Some(fname) = upload_path.file_name() {
            let _ = tokio::fs::read_to_string(format!("/var/app/data/{}", fname)).await;
        }
    }
    StatusCode::OK
}
"#;
    let rep_mp = scanner
        .scan_in_memory(&[(
            "multipart_upload_path_filename.rs".to_string(),
            "rust",
            multipart_bypass_rs.into(),
        )])
        .expect("scan multipart upload_path bypass");
    assert!(
        rep_mp
            .findings
            .iter()
            .any(|f| f.rule_id == "maple/path-traversal"),
        "Multipart `upload_path.file_name()` Red-Team bypass MUST fire `maple/path-traversal`; got {:?}",
        rep_mp.findings
    );
}

#[test]
fn wave9_c_cpp_theorems_and_red_team_bypasses_e2e() {
    let scanner = Scanner::new(ScanConfig::default());

    // 1. Provably SAFE C cases (must produce ZERO injection findings)
    let safe_c = r#"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <regex.h>
#include <unistd.h>

void safe_c_guards(int argc, char **argv) {
    const char *data = (argc > 1) ? argv[1] : "";
    regex_t re;
    const char *arg = data;
    if (regcomp(&re, "^[a-zA-Z0-9_-]+$", REG_EXTENDED) == 0) {
        if (regexec(&re, data, 0, NULL, 0) != 0) arg = "safe";
        regfree(&re);
    }
    char cmd1[256];
    snprintf(cmd1, sizeof(cmd1), "echo %s", arg);
    system(cmd1);

    const char *arg2 = data;
    if (strcmp(data, "a") != 0 && strcmp(data, "b") != 0) arg2 = "a";
    char cmd2[256];
    snprintf(cmd2, sizeof(cmd2), "echo %s", arg2);
    system(cmd2);

    const char *url = data;
    if (strncmp(data, "https://api.internal.svc/", 25) != 0 &&
        strncmp(data, "https://cdn.internal.svc/", 25) != 0) {
        url = "https://api.internal.svc/default";
    }
    CURL *c = curl_easy_init();
    curl_easy_setopt(c, CURLOPT_URL, url);

    execl("/bin/echo", "echo", data, (char *)NULL);
    xmlReaderForMemory(data, (int)strlen(data), "doc.xml", NULL, XML_PARSE_NONET);
}
"#;
    let rep_safe_c = scanner
        .scan_in_memory(&[("wave9_safe.c".to_string(), "c", safe_c.into())])
        .expect("scan wave9_safe.c");
    let safe_c_inj: Vec<_> = rep_safe_c
        .findings
        .iter()
        .filter(|f| {
            matches!(
                f.rule_id.as_str(),
                "maple/cmdi"
                    | "maple/sqli"
                    | "maple/ssrf"
                    | "maple/xxe"
                    | "maple/path-traversal"
                    | "maple/ldapi"
                    | "maple/xpathi"
            )
        })
        .collect();
    assert!(
        safe_c_inj.is_empty(),
        "Provably safe C regcomp/strcmp/strncmp-origin/execl-echo/NONET cases MUST have 0 injection findings; got {safe_c_inj:?}"
    );

    // 2. Provably SAFE C++ cases (must produce ZERO injection findings)
    let safe_cpp = r#"
#include <string>
#include <regex>
#include <cstdlib>

namespace httplib {
struct Request { std::string get_param_value(const std::string &k) const; };
struct Response { void set_content(const std::string &s, const std::string &ct); };
}

void safe_cpp_guards(const httplib::Request &req, httplib::Response &res) {
    std::string data = req.get_param_value("name");
    std::string arg = data;
    if (!std::regex_match(data, std::regex("[a-z0-9]+"))) arg = "safe";
    std::string cmd = std::string("echo ") + arg;
    std::system(cmd.c_str());

    std::string eq_arg = (data == "/bin/echo" || data == "/bin/cat") ? data : std::string("/bin/echo");
    std::system(eq_arg.c_str());

    std::string esc;
    for (char c : data) {
        if (c == '&') esc += "&amp;";
        else if (c == '<') esc += "&lt;";
        else if (c == '>') esc += "&gt;";
        else if (c == '"') esc += "&quot;";
        else if (c == '\'') esc += "&#39;";
        else esc.push_back(c);
    }
    res.set_content(std::string("<div title=\"") + esc + "\">" + esc + "</div>", "text/html");
    res.set_content(data, "text/plain");
}
"#;
    let rep_safe_cpp = scanner
        .scan_in_memory(&[("wave9_safe.cpp".to_string(), "cpp", safe_cpp.into())])
        .expect("scan wave9_safe.cpp");
    let safe_cpp_inj: Vec<_> = rep_safe_cpp
        .findings
        .iter()
        .filter(|f| {
            matches!(
                f.rule_id.as_str(),
                "maple/cmdi"
                    | "maple/xss"
                    | "maple/sqli"
                    | "maple/ssrf"
                    | "maple/open-redirect"
                    | "maple/path-traversal"
            )
        })
        .collect();
    assert!(
        safe_cpp_inj.is_empty(),
        "Provably safe C++ regex_match/eq-ternary/html-escape/text-plain cases MUST have 0 injection findings; got {safe_cpp_inj:?}"
    );

    // 3. Adversarial Red-Team C & C++ Bypasses (EVERY ONE MUST STILL FIRE!)
    let red_team_cases: &[(&str, &'static str, &str, &str)] = &[
        (
            "rt_regcomp_newline.c",
            "c",
            r#"
#include <stdlib.h>
#include <regex.h>
void f(int argc, char **argv) {
    const char *data = (argc > 1) ? argv[1] : "";
    regex_t re;
    const char *arg = data;
    if (regcomp(&re, "^[a-z]+$", REG_EXTENDED | REG_NEWLINE) == 0) {
        if (regexec(&re, data, 0, NULL, 0) != 0) arg = "safe";
        regfree(&re);
    }
    system(arg);
}
"#,
            "maple/cmdi",
        ),
        (
            "rt_regcomp_unanchored.c",
            "c",
            r#"
#include <stdlib.h>
#include <regex.h>
void f(int argc, char **argv) {
    const char *data = (argc > 1) ? argv[1] : "";
    regex_t re;
    const char *arg = data;
    if (regcomp(&re, "[a-z]+", REG_EXTENDED) == 0) {
        if (regexec(&re, data, 0, NULL, 0) != 0) arg = "safe";
        regfree(&re);
    }
    system(arg);
}
"#,
            "maple/cmdi",
        ),
        (
            "rt_use_unreassigned_data.c",
            "c",
            r#"
#include <stdlib.h>
#include <regex.h>
void f(int argc, char **argv) {
    const char *data = (argc > 1) ? argv[1] : "";
    regex_t re;
    const char *arg = data;
    if (regcomp(&re, "^[a-z]+$", REG_EXTENDED) == 0) {
        if (regexec(&re, data, 0, NULL, 0) != 0) arg = "safe";
        regfree(&re);
    }
    system(data);
}
"#,
            "maple/cmdi",
        ),
        (
            "rt_tainted_fallback.c",
            "c",
            r#"
#include <stdlib.h>
#include <regex.h>
void f(int argc, char **argv) {
    const char *data = (argc > 1) ? argv[1] : "";
    const char *other = getenv("QUERY_STRING");
    regex_t re;
    const char *arg = data;
    if (regcomp(&re, "^[a-z]+$", REG_EXTENDED) == 0) {
        if (regexec(&re, data, 0, NULL, 0) != 0) arg = other;
        regfree(&re);
    }
    system(arg);
}
"#,
            "maple/cmdi",
        ),
        (
            "rt_strncmp_prefix_cmdi.c",
            "c",
            r#"
#include <stdlib.h>
#include <string.h>
void f(int argc, char **argv) {
    const char *data = (argc > 1) ? argv[1] : "";
    const char *arg = data;
    if (strncmp(data, "safe", 4) != 0) arg = "safe";
    system(arg);
}
"#,
            "maple/cmdi",
        ),
        (
            "rt_strcmp_or_wrong_op.c",
            "c",
            r#"
#include <stdlib.h>
#include <string.h>
void f(int argc, char **argv) {
    const char *data = (argc > 1) ? argv[1] : "";
    if (strcmp(data, "a") != 0 || strcmp(data, "b") != 0) {
        system(data);
    }
}
"#,
            "maple/cmdi",
        ),
        (
            "rt_execl_sh_c.c",
            "c",
            r#"
#include <unistd.h>
void f(int argc, char **argv) {
    const char *data = (argc > 1) ? argv[1] : "";
    execl("/bin/sh", "sh", "-c", data, (char *)NULL);
}
"#,
            "maple/cmdi",
        ),
        (
            "rt_cpp_regex_search_unanchored.cpp",
            "cpp",
            r#"
#include <string>
#include <regex>
#include <cstdlib>
namespace httplib { struct Request { std::string get_param_value(const std::string &k) const; }; }
void f(const httplib::Request &req) {
    std::string data = req.get_param_value("cmd");
    if (!std::regex_search(data, std::regex("[a-z]+"))) return;
    std::system(data.c_str());
}
"#,
            "maple/cmdi",
        ),
        (
            "rt_cpp_set_content_html.cpp",
            "cpp",
            r#"
#include <string>
namespace httplib {
struct Request { std::string get_param_value(const std::string &k) const; };
struct Response { void set_content(const std::string &s, const std::string &ct); };
}
void f(const httplib::Request &req, httplib::Response &res) {
    std::string u = req.get_param_value("name");
    res.set_content(std::string("<div>") + u + "</div>", "text/html");
}
"#,
            "maple/xss",
        ),
        (
            "rt_cpp_regex_multiline.cpp",
            "cpp",
            r#"
#include <string>
#include <regex>
#include <cstdlib>
namespace httplib { struct Request { std::string get_param_value(const std::string &k) const; }; }
void f(const httplib::Request &req) {
    std::string data = req.get_param_value("cmd");
    static const std::regex re("^[a-z]+$", std::regex_constants::ECMAScript | std::regex_constants::multiline);
    if (!std::regex_match(data, re)) return;
    std::system(data.c_str());
}
"#,
            "maple/cmdi",
        ),
        (
            "rt_cpp_escape_loop_crlf_reintro.cpp",
            "cpp",
            r#"
#include <string>
namespace httplib {
struct Request { std::string get_param_value(const std::string &k) const; };
struct Response { void set_header(const std::string &k, const std::string &v); };
}
void f(const httplib::Request &req, httplib::Response &res) {
    std::string data = req.get_param_value("hdr");
    std::string out;
    for (char c : data) {
        if (c == '\r') out += "\n";
        else if (c == '\n') out += "";
        else out.push_back(c);
    }
    res.set_header("X-Custom", out);
}
"#,
            "maple/header-injection",
        ),
        (
            "rt_cpp_escape_loop_hex_lt_reintro.cpp",
            "cpp",
            r#"
#include <string>
namespace httplib {
struct Request { std::string get_param_value(const std::string &k) const; };
struct Response { void set_content(const std::string &s, const std::string &ct); };
}
void f(const httplib::Request &req, httplib::Response &res) {
    std::string data = req.get_param_value("q");
    std::string out;
    for (char c : data) {
        if (c == '&') out += "&amp;";
        else if (c == '<') out += "\x3c";
        else if (c == '>') out += "&gt;";
        else if (c == '"') out += "&quot;";
        else if (c == '\'') out += "&#x27;";
        else out.push_back(c);
    }
    res.set_content(out, "text/html");
}
"#,
            "maple/xss",
        ),
        (
            "rt_cpp_escape_loop_tainted_param_out.cpp",
            "cpp",
            r#"
#include <string>
namespace httplib {
struct Request { std::string get_param_value(const std::string &k) const; };
struct Response { void set_content(const std::string &s, const std::string &ct); };
}
std::string escape_into(std::string out, const std::string &data) {
    for (char c : data) {
        if (c == '&') out += "&amp;";
        else if (c == '<') out += "&lt;";
        else if (c == '>') out += "&gt;";
        else if (c == '"') out += "&quot;";
        else if (c == '\'') out += "&#x27;";
        else out.push_back(c);
    }
    return out;
}
void f(const httplib::Request &req, httplib::Response &res) {
    std::string prefix = req.get_param_value("prefix");
    std::string data = req.get_param_value("q");
    std::string html = escape_into(prefix, data);
    res.set_content(html, "text/html");
}
"#,
            "maple/xss",
        ),
        (
            "rt_cpp_escape_loop_ref_param_out_sink.cpp",
            "cpp",
            r#"
#include <string>
namespace httplib {
struct Request { std::string get_param_value(const std::string &k) const; };
struct Response { void set_content(const std::string &s, const std::string &ct); };
}
void escape_into(std::string &out, const std::string &data, httplib::Response &res) {
    for (char c : data) {
        if (c == '&') out += "&amp;";
        else if (c == '<') out += "&lt;";
        else if (c == '>') out += "&gt;";
        else if (c == '"') out += "&quot;";
        else if (c == '\'') out += "&#x27;";
        else out.push_back(c);
    }
    res.set_content(out, "text/html");
}
void f(const httplib::Request &req, httplib::Response &res) {
    std::string out = req.get_param_value("prefix");
    std::string data = req.get_param_value("q");
    escape_into(out, data, res);
}
"#,
            "maple/xss",
        ),
        (
            "rt_cpp_regex_egrep_flag.cpp",
            "cpp",
            r#"
#include <string>
#include <regex>
#include <cstdlib>
namespace httplib { struct Request { std::string get_param_value(const std::string &k) const; }; }
void f(const httplib::Request &req) {
    std::string data = req.get_param_value("cmd");
    static const std::regex re("^[a-z]+$", std::regex::egrep);
    if (!std::regex_match(data, re)) return;
    std::system(data.c_str());
}
"#,
            "maple/cmdi",
        ),
        (
            "rt_cpp_regex_basic_flag.cpp",
            "cpp",
            r#"
#include <string>
#include <regex>
#include <cstdlib>
namespace httplib { struct Request { std::string get_param_value(const std::string &k) const; }; }
void f(const httplib::Request &req) {
    std::string data = req.get_param_value("cmd");
    if (!std::regex_match(data, std::regex("^[a-z]+$", std::regex::basic))) return;
    std::system(data.c_str());
}
"#,
            "maple/cmdi",
        ),
        (
            "rt_c_strncmp_empty_host_port.c",
            "c",
            r#"
#include <stdlib.h>
#include <string.h>
typedef void CURL;
void curl_easy_setopt(CURL *c, int opt, const char *val);
#define CURLOPT_URL 10002
void f(CURL *c) {
    const char *url = getenv("QUERY_STRING");
    if (!url) return;
    if (strncmp(url, "https://:8080/", 14) == 0) {
        curl_easy_setopt(c, CURLOPT_URL, url);
    }
}
"#,
            "maple/ssrf",
        ),
        (
            "rt_c_strncmp_embedded_nul.c",
            "c",
            r#"
#include <stdlib.h>
#include <string.h>
typedef void CURL;
void curl_easy_setopt(CURL *c, int opt, const char *val);
#define CURLOPT_URL 10002
void f(CURL *c) {
    const char *url = getenv("QUERY_STRING");
    if (!url) return;
    if (strncmp(url, "https://\0example.com/", 21) == 0) {
        curl_easy_setopt(c, CURLOPT_URL, url);
    }
}
"#,
            "maple/ssrf",
        ),
    ];

    for &(fname, lang, src, expected_rule) in red_team_cases {
        let rep = scanner
            .scan_in_memory(&[(fname.to_string(), lang, src.into())])
            .unwrap_or_else(|e| panic!("scan {fname}: {e}"));
        assert!(
            rep.findings.iter().any(|f| f.rule_id == expected_rule),
            "Red-Team bypass `{fname}` MUST fire `{expected_rule}`; got {:?}",
            rep.findings
        );
    }
}

#[test]
fn wave10_derived_parse_pcre_bash_and_cross_language_guards_e2e() {
    let scanner = Scanner::new(ScanConfig::default());

    // -------------------------------------------------------------------------
    // A. Provably safe cases across C#, Java, Python, Go, PHP, Bash, JS, TS
    // -------------------------------------------------------------------------
    let safe_cases: &[(&str, &str, &str)] = &[
        (
            "safe_cs_try_parse_null_guard.cs",
            "csharp",
            r#"
using System;
using System.CodeDom.Compiler;
using System.Web;
class C {
    void Handle(HttpRequest req) {
        string data = req.QueryString["n"];
        int? parsedNum = null;
        try {
            parsedNum = int.Parse(data);
        } catch (FormatException) {}
        if (parsedNum != null) {
            CodeDomProvider.CreateProvider("CSharp").CompileAssemblyFromSource(null, "return (1 + " + data + ");");
        }
    }
}
"#,
        ),
        (
            "safe_java_try_valueof_null_guard.java",
            "java",
            r#"
import javax.servlet.http.HttpServletRequest;
import javax.xml.xpath.*;
class C {
    void handle(HttpServletRequest req) throws Exception {
        String data = req.getParameter("id");
        Integer parsed = null;
        try {
            parsed = Integer.valueOf(data);
        } catch (NumberFormatException e) {}
        if (parsed != null) {
            XPathFactory.newInstance().newXPath().compile("/u[@id='" + data + "']");
        }
    }
}
"#,
        ),
        (
            "safe_python_try_int_none_guard.py",
            "python",
            r#"
import sqlite3
def handle(request):
    data = request.GET.get("id", "")
    parsed = None
    try:
        parsed = int(data)
    except ValueError:
        pass
    if parsed is not None:
        sqlite3.connect(":memory:").execute("SELECT * FROM t WHERE id = '" + data + "'")
"#,
        ),
        (
            "safe_go_strconv_atoi_err_nil.go",
            "go",
            r#"
package main
import (
    "database/sql"
    "net/http"
    "strconv"
)
func handle(w http.ResponseWriter, r *http.Request, db *sql.DB) {
    data := r.URL.Query().Get("id")
    if _, err := strconv.Atoi(data); err == nil {
        db.Query("SELECT * FROM users WHERE id = '" + data + "'")
    }
}
"#,
        ),
        (
            "safe_python_set_allowlist_and_fullmatch.py",
            "python",
            r#"
import re
from pathlib import Path
import sqlite3
def handle(request):
    data = request.GET.get("f", "")
    allowed = {'config.json', 'index.html', 'readme.md'}
    if data not in allowed:
        return
    Path('/var/app/data/' + data).write_text('ok')
def handle_order(request):
    col = request.GET.get("col", "")
    if not re.fullmatch("^(asc|desc|name|created)$", str(col)):
        return
    sqlite3.connect(":memory:").execute("SELECT * FROM users ORDER BY " + str(col))
"#,
        ),
        (
            "safe_php_pcre_delim_d_and_elvis_url.php",
            "php",
            r#"<?php
function handle_cmd() {
    $data = $_GET['id'];
    if (!preg_match('#^[a-z0-9]+$#D', $data)) { return; }
    exec('echo ' . $data);
}
function handle_url() {
    $data = $_GET['url'];
    $scheme = strtolower((string) parse_url($data, PHP_URL_SCHEME));
    $host = parse_url($data, PHP_URL_HOST) ?: '';
    if (!in_array($scheme, ['http', 'https'], true) || preg_match('/[\x00-\x20\\\\]/', (string) $data) || !preg_match('#^(api\\.example\\.com|cdn\\.example\\.com)$#', $host)) {
        return;
    }
    file_get_contents((string) $data);
}
"#,
        ),
        (
            "safe_java_equals_demorgan_and_uri_create.java",
            "java",
            r#"
import javax.servlet.http.HttpServletRequest;
import javax.xml.xpath.*;
import java.net.Socket;
class C {
    record User(@NotNull @Pattern(regexp = "^[a-z]+$") String groups) { String f() { return foo(); } }
    void handleBool(HttpServletRequest req) throws Exception {
        String data = req.getParameter("flag");
        if (!("true".equals(data) || "false".equals(data))) { return; }
        XPathFactory.newInstance().newXPath().compile("/u[@flag='" + data + "']");
    }
    void handleUri(HttpServletRequest req) throws Exception {
        String data = req.getParameter("u");
        java.net.URI parsed = java.net.URI.create(data);
        String parsedHost = parsed.getHost() == null ? "" : parsed.getHost();
        if (!parsedHost.matches("^(api\\.example\\.com|cdn\\.example\\.com)$")) { return; }
        new Socket(parsedHost, 80).close();
    }
    void handleRecord(HttpServletRequest req) throws Exception {
        String data = req.getParameter("u");
        jakarta.validation.Validator v = jakarta.validation.Validation.buildDefaultValidatorFactory().getValidator();
        if (!v.validate(new User(data)).isEmpty()) { return; }
        XPathFactory.newInstance().newXPath().compile("/u[@name='" + data + "']");
    }
}
"#,
        ),
        (
            "safe_ts_replace_g_execfile_and_libxml_as.ts",
            "typescript",
            r#"
import { Request, Response } from "express";
import * as childProcess from "child_process";
import * as libxmljs from "libxmljs";
export function handle(req: Request, res: Response) {
    const data = String(req.query.q || "");
    const safeHtml = data.replace(/&/g,"&amp;").replace(/</g,"&lt;").replace(/>/g,"&gt;").replace(/"/g,"&quot;").replace(/'/g,"&#x27;");
    res.send("<section>" + safeHtml + "</section>");
    childProcess.execFile("echo", [String(data)], (_err, stdout) => console.log(stdout));
    libxmljs.parseXml(data, { noent: false, dtdload: false, nonet: true } as libxmljs.XMLParseOptions);
}
"#,
        ),
    ];

    for &(fname, lang, src) in safe_cases {
        let rep = scanner
            .scan_in_memory(&[(fname.to_string(), lang, src.into())])
            .unwrap_or_else(|e| panic!("scan {fname}: {e}"));
        let p1: Vec<_> = rep
            .findings
            .iter()
            .filter(|f| {
                !matches!(
                    f.rule_id.as_str(),
                    "maple/weak-hash" | "maple/weak-cipher" | "maple/insecure-cookie"
                )
            })
            .collect();
        assert!(
            p1.is_empty(),
            "Provably safe `{fname}` must have 0 P1 findings; got {p1:?}"
        );
    }

    // -------------------------------------------------------------------------
    // B. Adversarial Red-Team Bypasses (EVERY SINGLE ONE MUST STILL FIRE!)
    // -------------------------------------------------------------------------
    let bypass_cases: &[(&str, &str, &str, &str)] = &[
        (
            "rt10_cs_non_null_before_try.cs",
            "csharp",
            r#"
using System;
using System.CodeDom.Compiler;
using System.Web;
class C {
    void Handle(HttpRequest req) {
        string data = req.QueryString["n"];
        int? parsedNum = 0;
        try { parsedNum = int.Parse(data); } catch (FormatException) {}
        if (parsedNum != null) {
            CodeDomProvider.CreateProvider("CSharp").CompileAssemblyFromSource(null, "return (1 + " + data + ");");
        }
    }
}
"#,
            "maple/code-injection",
        ),
        (
            "rt10_cs_catch_sets_default.cs",
            "csharp",
            r#"
using System;
using System.CodeDom.Compiler;
using System.Web;
class C {
    void Handle(HttpRequest req) {
        string data = req.QueryString["n"];
        int? parsedNum = null;
        try { parsedNum = int.Parse(data); } catch (FormatException) { parsedNum = 0; }
        if (parsedNum != null) {
            CodeDomProvider.CreateProvider("CSharp").CompileAssemblyFromSource(null, "return (1 + " + data + ");");
        }
    }
}
"#,
            "maple/code-injection",
        ),
        (
            "rt10_cs_data_mutated_after_parse.cs",
            "csharp",
            r#"
using System;
using System.CodeDom.Compiler;
using System.Web;
class C {
    void Handle(HttpRequest req) {
        string data = req.QueryString["n"];
        string evil = req.QueryString["evil"];
        int? parsedNum = null;
        try { parsedNum = int.Parse(data); } catch (FormatException) {}
        data = evil;
        if (parsedNum != null) {
            CodeDomProvider.CreateProvider("CSharp").CompileAssemblyFromSource(null, "return (1 + " + data + ");");
        }
    }
}
"#,
            "maple/code-injection",
        ),
        (
            "rt10_php_pcre_no_d_modifier_cmdi.php",
            "php",
            r#"<?php
function f() {
    $data = $_GET['id'];
    if (!preg_match('#^[a-z0-9]+$#', $data)) { return; }
    exec('echo ' . $data);
}
"#,
            "maple/cmdi",
        ),
        (
            "rt10_php_multibyte_crlf_regex.php",
            "php",
            r#"<?php
function f() {
    $data = $_GET['h'];
    if (preg_match('/\r\n/', $data)) { return; }
    header('X-Test: ' . $data);
}
"#,
            "maple/header-injection",
        ),
        (
            "rt10_bash_quoted_regex_rhs.sh",
            "bash",
            r#"#!/bin/bash
f() {
    data="$QUERY_STRING"
    _re='^[a-z0-9]+$'
    if [[ ! "$data" =~ "$_re" ]]; then exit 1; fi
    eval echo "$data"
}
"#,
            "maple/cmdi",
        ),
        (
            "rt10_js_replace_missing_g_flag.js",
            "javascript",
            r#"
function handle(req, res) {
    const data = String(req.query.q || "");
    const broken = data.replace(/</, "&lt;").replace(/>/, "&gt;").replace(/"/, "&quot;").replace(/'/, "&#x27;");
    res.send("<section>" + broken + "</section>");
}
"#,
            "maple/xss",
        ),
        (
            "rt10_ts_execfile_shell_true.ts",
            "typescript",
            r#"
import { Request } from "express";
import * as childProcess from "child_process";
export function handle(req: Request) {
    const data = String(req.query.q || "");
    childProcess.execFile("echo", [data], { shell: true }, () => {});
}
"#,
            "maple/cmdi",
        ),
        (
            "rt10_ts_libxml_noent_true_as.ts",
            "typescript",
            r#"
import { Request } from "express";
import * as libxmljs from "libxmljs";
export function handle(req: Request) {
    const data = String(req.body.xml || "");
    libxmljs.parseXml(data, { noent: true, nonet: true } as libxmljs.XMLParseOptions);
}
"#,
            "maple/xxe",
        ),
        (
            "rt10_java_demorgan_partial_equals.java",
            "java",
            r#"
import javax.servlet.http.HttpServletRequest;
import javax.xml.xpath.*;
class C {
    void handle(HttpServletRequest req, boolean isAdmin) throws Exception {
        String data = req.getParameter("flag");
        if (!("true".equals(data) || isAdmin)) { return; }
        XPathFactory.newInstance().newXPath().compile("/u[@flag='" + data + "']");
    }
}
"#,
            "maple/xpathi",
        ),
        // Audit #1: `is_inline_js_callback` bypasses (`getOpts(() => ...)`, `asyncGetOpts(() => ...)`, IIFEs)
        (
            "rt10_js_execfile_getopts_arrow.js",
            "javascript",
            r#"
const child_process = require("child_process");
function handle(req) {
    const user = String(req.query.q || "");
    child_process.execFile("ls", [user], getOpts(() => ({ shell: true })));
}
"#,
            "maple/cmdi",
        ),
        (
            "rt10_js_execfile_asyncgetopts_arrow.js",
            "javascript",
            r#"
const child_process = require("child_process");
function handle(req) {
    const user = String(req.query.q || "");
    child_process.execFile("ls", [user], asyncGetOpts(() => ({ shell: true })));
}
"#,
            "maple/cmdi",
        ),
        (
            "rt10_js_execfile_fn_iife.js",
            "javascript",
            r#"
const child_process = require("child_process");
function handle(req) {
    const user = String(req.query.q || "");
    child_process.execFile("ls", [user], (function(){ return { shell: true }; })());
}
"#,
            "maple/cmdi",
        ),
        (
            "rt10_js_execfile_unwrapped_fn_iife.js",
            "javascript",
            r#"
const child_process = require("child_process");
function handle(req) {
    const user = String(req.query.q || "");
    child_process.execFile("ls", [user], function(){ return { shell: true }; }());
}
"#,
            "maple/cmdi",
        ),
        (
            "rt10_js_execfile_arrow_iife.js",
            "javascript",
            r#"
const child_process = require("child_process");
function handle(req) {
    const user = String(req.query.q || "");
    child_process.execFile("ls", [user], (() => ({ shell: true }))());
}
"#,
            "maple/cmdi",
        ),
        // Audit #2: Negative denylist `/A` (PHP PCRE_ANCHORED), `/y` (JS sticky), and 5-arg `preg_match(..., $off)`
        (
            "rt10_php_denylist_pcre_anchored_flag.php",
            "php",
            r#"<?php
function f() {
    $x = $_GET['h'];
    if (preg_match('/[\r\n]/A', $x)) { return; }
    header('X-Val: ' . $x);
}
"#,
            "maple/header-injection",
        ),
        (
            "rt10_js_denylist_sticky_y_flag.js",
            "javascript",
            r#"
function f(req, res) {
    const x = String(req.query.h || "");
    if (/[\r\n]/y.test(x)) { return; }
    res.setHeader("X-Val", x);
}
"#,
            "maple/header-injection",
        ),
        (
            "rt10_php_denylist_5arg_offset.php",
            "php",
            r#"<?php
function f() {
    $x = $_GET['h'];
    $off = 4;
    if (preg_match('/[\r\n]/', $x, $m, 0, $off)) { return; }
    header('X-Val: ' . $x);
}
"#,
            "maple/header-injection",
        ),
        // Audit #3: Bash RFC 3986 URL origin bypasses (`^https?://.*$`, quoted `"*@*"`, broken `sed`)
        (
            "rt10_bash_ssrf_wildcard_url_re.sh",
            "bash",
            r#"#!/bin/bash
f() {
    data="$HTTP_HOST"
    _url_re='^https?://.*$'
    if [[ ! "$data" =~ $_url_re ]]; then exit 1; fi
    _authority=$(printf '%s' "$data" | sed -E 's|^[a-zA-Z]+://||; s|[/?#].*||')
    _host="${_authority%%:*}"
    _host_re='^(api\.example\.com|cdn\.example\.com)$'
    if [[ "$_authority" == *@* || ! "$_host" =~ $_host_re ]]; then exit 1; fi
    curl -s -- "$data"
}
"#,
            "maple/ssrf",
        ),
        (
            "rt10_bash_ssrf_quoted_at_glob.sh",
            "bash",
            r#"#!/bin/bash
f() {
    data="$HTTP_HOST"
    _url_re='^https?://[^[:space:]\]+$'
    if [[ ! "$data" =~ $_url_re ]]; then exit 1; fi
    _authority=$(printf '%s' "$data" | sed -E 's|^[a-zA-Z]+://||; s|[/?#].*||')
    _host="${_authority%%:*}"
    _host_re='^(api\.example\.com|cdn\.example\.com)$'
    if [[ "$_authority" == "*@*" || ! "$_host" =~ $_host_re ]]; then exit 1; fi
    curl -s -- "$data"
}
"#,
            "maple/ssrf",
        ),
        (
            "rt10_bash_ssrf_broken_sed.sh",
            "bash",
            r#"#!/bin/bash
f() {
    data="$HTTP_HOST"
    _url_re='^https?://[^[:space:]\]+$'
    if [[ ! "$data" =~ $_url_re ]]; then exit 1; fi
    _authority=$(printf '%s' "$data" | sed 's|://||; s|[/?#]|_|')
    _host="${_authority%%:*}"
    _host_re='^(api\.example\.com|cdn\.example\.com)$'
    if [[ "$_authority" == *@* || ! "$_host" =~ $_host_re ]]; then exit 1; fi
    curl -s -- "$data"
}
"#,
            "maple/ssrf",
        ),
        // Audit #4: Java record `@Pattern` with `groups = ...` MUST still fire!
        (
            "rt10_java_record_pattern_groups.java",
            "java",
            r#"
import javax.servlet.http.HttpServletRequest;
import javax.xml.xpath.*;
class C {
    record Bad(@Pattern(regexp = "^[a-z]+$", groups = MyGroup.class) String name) {}
    void handle(HttpServletRequest req) throws Exception {
        String data = req.getParameter("u");
        jakarta.validation.Validator v = jakarta.validation.Validation.buildDefaultValidatorFactory().getValidator();
        if (!v.validate(new Bad(data)).isEmpty()) { return; }
        XPathFactory.newInstance().newXPath().compile("/u[@name='" + data + "']");
    }
}
"#,
            "maple/xpathi",
        ),
    ];

    for &(fname, lang, src, expected_rule) in bypass_cases {
        let rep = scanner
            .scan_in_memory(&[(fname.to_string(), lang, src.into())])
            .unwrap_or_else(|e| panic!("scan {fname}: {e}"));
        assert!(
            rep.findings.iter().any(|f| f.rule_id == expected_rule),
            "Wave 10 Red-Team bypass `{fname}` MUST fire `{expected_rule}`; got {:?}",
            rep.findings
        );
    }
}

#[test]
fn wave11_closures_getters_records_anon_classes_and_multi_return_e2e() {
    let scanner = Scanner::new(ScanConfig::default());

    // Positive vulnerable cases across all 6 target languages (JS, TS, Python, PHP, Java, Go)
    let vuln_cases: &[(&str, &str, &str, &str)] = &[
        (
            "w11_js_curried_getter.js",
            "javascript",
            r#"
const cp = require("child_process");
function handle(req) {
  const raw = req.query.cmd;
  const make = (v) => () => v;
  const box = { get value() { const t = make(raw)(); return t; } };
  cp.exec(box.value);
}
"#,
            "maple/cmdi",
        ),
        (
            "w11_ts_typed_arrow_promise.ts",
            "typescript",
            r#"
import * as cp from "child_process";
export const handle = async (req: any): Promise<void> => {
  const raw = (req.query.cmd as string) || "";
  const wrap = (v: string): string => v.trim();
  const resolved = await new Promise<string>((resolve) => { resolve(wrap(raw)); });
  cp.exec(resolved);
};
"#,
            "maple/cmdi",
        ),
        (
            "w11_py_iife_pop_comp.py",
            "python",
            r#"
import os
def handle(request):
    raw = request.GET.get("cmd")
    pending = list((lambda v: v.strip())(raw).split(","))
    items = [x for x in [pending.pop(0)]]
    os.system(items[0])
"#,
            "maple/cmdi",
        ),
        (
            "w11_php_anon_class_closure.php",
            "php",
            r#"<?php
function handle() {
    $raw = $_GET['cmd'];
    $fn = function (string $v): string { return trim($v); };
    $box = new class($fn($raw)) {
        public function __construct(private string $v) {}
        public function get(): string { return $this->v; }
    };
    system(vsprintf('%1$s', [$box->get()]));
}
"#,
            "maple/cmdi",
        ),
        (
            "W11JavaRecordAnonOptional.java",
            "java",
            r#"
import jakarta.servlet.http.HttpServletRequest;
import java.util.*;
import java.util.function.*;
public class W11JavaRecordAnonOptional {
    record Box(String clean, String dirty) {}
    public void handle(HttpServletRequest req) throws Exception {
        String raw = Optional.ofNullable(req.getParameter("cmd")).map(String::trim).orElse("");
        Box box = new Box("safe", raw);
        Supplier<String> s = new Supplier<String>() {
            public String get() { return box.dirty(); }
        };
        Runtime.getRuntime().exec(s.get());
    }
}
"#,
            "maple/cmdi",
        ),
        (
            "w11_go_multi_ret_closure.go",
            "go",
            r#"
package main
import (
    "net/http"
    "os/exec"
    "strings"
)
func split(v string) (string, string) { return "safe", v }
func handle(r *http.Request) {
    raw := r.URL.Query().Get("cmd")
    apply := func(v string) string { return strings.TrimSpace(v) }
    _, dirty := split(apply(raw))
    exec.Command("sh", "-c", dirty)
}
"#,
            "maple/cmdi",
        ),
        // Red-Team Pass 1 Audit Regression Bypasses (MUST ALL FIRE!)
        (
            "w11_rt_php_anon_getter_mutation.php",
            "php",
            r#"<?php
function handle() {
    $box = new class("safe") {
        public function __construct(private string $v) {}
        public function get(): string { $this->v = $_GET['cmd']; return $this->v; }
    };
    system($box->get());
}
"#,
            "maple/cmdi",
        ),
        (
            "w11_rt_php_anon_getter_sink.php",
            "php",
            r#"<?php
function handle() {
    $box = new class($_GET['cmd']) {
        public function __construct(private string $v) {}
        public function get(): string { system($this->v); return $this->v; }
    };
    $box->get();
}
"#,
            "maple/cmdi",
        ),
        (
            "w11_rt_py_nested_comp_in_list.py",
            "python",
            r#"
import os
def handle(request):
    raw = request.GET.get("cmd")
    items = ["safe", [y for y in [raw]]]
    os.system(items[1][0])
"#,
            "maple/cmdi",
        ),
        (
            "w11_rt_py_nested_comp_in_dict.py",
            "python",
            r#"
import os
def handle(request):
    raw = request.GET.get("cmd")
    d = {"a": "safe", "b": [y for y in [raw]]}
    os.system(d["b"][0])
"#,
            "maple/cmdi",
        ),
        (
            "w11_rt_js_map_third_arg_array.js",
            "javascript",
            r#"
const cp = require("child_process");
function handle(req) {
  const raw = req.query.cmd;
  const out = [raw].map((_, __, arr) => arr[0]);
  cp.exec(out[0]);
}
"#,
            "maple/cmdi",
        ),
    ];

    for &(fname, lang, src, expected_rule) in vuln_cases {
        let rep = scanner
            .scan_in_memory(&[(fname.to_string(), lang, src.into())])
            .unwrap_or_else(|e| panic!("scan {fname}: {e}"));
        assert!(
            rep.findings.iter().any(|f| f.rule_id == expected_rule),
            "Wave 11 vuln E2E `{fname}` MUST fire `{expected_rule}`; got {:?}",
            rep.findings
        );
    }

    // Adversarial precision (SAFE) cases across all 6 target languages — MUST produce 0 findings!
    let safe_cases: &[(&str, &str, &str)] = &[
        (
            "w11_js_safe.js",
            "javascript",
            r#"
const cp = require("child_process");
function handle(req) {
  const raw = req.query.cmd;
  const f = (v) => "safe";
  const make = (v) => () => "safe";
  const box = { get value() { return "safe"; }, get() { return "safe"; }, dirty: raw };
  const { value } = box;
  cp.exec(f(raw));
  cp.exec(make(raw)());
  cp.exec(value);
  cp.exec(box.get());
}
"#,
        ),
        (
            "w11_py_safe.py",
            "python",
            r#"
import os
def handle(request):
    raw = request.GET.get("cmd")
    def f(v): return "safe"
    os.system(f(raw))
    os.system((lambda v: "safe")(raw))
    os.system(["safe" for x in [raw]][0])
"#,
        ),
        (
            "w11_php_safe.php",
            "php",
            r#"<?php
function handle() {
    $raw = $_GET['cmd'];
    $box = new class($raw, "safe") {
        public function __construct(private string $dirty, private string $clean) {}
        public function getConst(): string { return "safe"; }
        public function getClean(): string { return $this->clean; }
    };
    system($box->getConst());
    system($box->getClean());
    $fn = function (string $v): string { return escapeshellarg($v); };
    system("ls " . $fn($raw));
}
"#,
        ),
        (
            "W11JavaSafe.java",
            "java",
            r#"
import jakarta.servlet.http.HttpServletRequest;
import java.util.*;
import java.util.function.*;
public class W11JavaSafe {
    record Box(String clean, String dirty) {}
    public void handle(HttpServletRequest req) throws Exception {
        String raw = req.getParameter("cmd");
        Box box = new Box("safe", raw);
        Runtime.getRuntime().exec(box.clean());
        String d = Optional.ofNullable(raw).map(v -> "safe").orElse("");
        Runtime.getRuntime().exec(d);
        Supplier<String> s = new Supplier<String>() {
            public String get() { return "safe"; }
        };
        Runtime.getRuntime().exec(s.get());
    }
}
"#,
        ),
        (
            "w11_go_safe.go",
            "go",
            r#"
package main
import (
    "net/http"
    "os/exec"
)
func split(v string) (string, string) { return "safe", v }
func handle(r *http.Request) {
    raw := r.URL.Query().Get("cmd")
    clean, _ := split(raw)
    exec.Command("sh", "-c", clean)
    f := func(v string) string { return "safe" }
    exec.Command("sh", "-c", f(raw))
}
"#,
        ),
    ];

    for &(fname, lang, src) in safe_cases {
        let rep = scanner
            .scan_in_memory(&[(fname.to_string(), lang, src.into())])
            .unwrap_or_else(|e| panic!("scan {fname}: {e}"));
        assert!(
            rep.findings.is_empty(),
            "Wave 11 safe E2E `{fname}` MUST produce 0 findings; got {:?}",
            rep.findings
        );
    }
}

#[test]
fn wave12_break_join_uri_charset_and_python_adjacent_fstrings_e2e() {
    let scanner = Scanner::new(ScanConfig::default());

    // 1. Positive + Adversarial Bypass E2E cases (MUST ALL FIRE!)
    let vuln_cases: &[(&str, &str, &str, &str)] = &[
        (
            "W12JavaBreakBase64Path.java",
            "java",
            "maple/path-traversal",
            r#"
import javax.servlet.http.Cookie;
import javax.servlet.http.HttpServletRequest;
import java.io.File;
import java.net.URLDecoder;
import org.apache.commons.codec.binary.Base64;
public class W12JavaBreakBase64Path {
    public void doPost(HttpServletRequest request) throws Exception {
        Cookie[] cookies = request.getCookies();
        String param = "noCookie";
        if (cookies != null) {
            for (Cookie c : cookies) {
                if (c.getName().equals("target")) {
                    param = URLDecoder.decode(c.getValue(), "UTF-8");
                    break;
                }
            }
        }
        String bar = new String(Base64.decodeBase64(Base64.encodeBase64(param.getBytes())));
        File f = new File(new File("/var/app/files"), bar);
        f.exists();
    }
}
"#,
        ),
        (
            "W12JavaFiveArgUri.java",
            "java",
            "maple/path-traversal",
            r#"
import javax.servlet.http.HttpServletRequest;
import java.io.File;
import java.net.URI;
public class W12JavaFiveArgUri {
    public void doPost(HttpServletRequest request) throws Exception {
        String bar = request.getParameter("file");
        URI fileURI = new URI("file", null, "/var/app/files/" + bar, null, null);
        File target = new File(fileURI);
        target.exists();
    }
}
"#,
        ),
        (
            "W12JavaFiveArgUriHostSpoofRedirect.java",
            "java",
            "maple/open-redirect",
            r#"
import javax.servlet.http.HttpServletRequest;
import javax.servlet.http.HttpServletResponse;
import java.net.URI;
public class W12JavaFiveArgUriHostSpoofRedirect {
    public void doGet(HttpServletRequest request, HttpServletResponse response) throws Exception {
        String rawPath = request.getParameter("next");
        URI u = new URI("https", "allowed.example", rawPath, null, null);
        if ("allowed.example".equals(u.getHost())) {
            response.sendRedirect(rawPath);
        }
    }
}
"#,
        ),
        (
            "W12KotlinFiveArgUriHostSpoofSsrf.kt",
            "kotlin",
            "maple/ssrf",
            r#"
import java.net.URI
import java.net.URL
fun handle(rawPath: String) {
    val u = URI("https", "allowed.example", rawPath, null, null)
    if (u.host == "allowed.example") {
        URL(rawPath).openConnection()
    }
}
"#,
        ),
        (
            "W12JavaBreakJdbcEmptyBind.java",
            "java",
            "maple/sqli",
            r#"
import javax.servlet.http.Cookie;
import javax.servlet.http.HttpServletRequest;
import java.net.URLDecoder;
import org.springframework.jdbc.core.JdbcTemplate;
public class W12JavaBreakJdbcEmptyBind {
    public void doPost(HttpServletRequest request, JdbcTemplate jdbc) throws Exception {
        Cookie[] cookies = request.getCookies();
        String param = "noCookie";
        if (cookies != null) {
            for (Cookie c : cookies) {
                if (c.getName().equals("target")) {
                    param = URLDecoder.decode(c.getValue(), "UTF-8");
                    break;
                }
            }
        }
        String sql = "SELECT username FROM users WHERE password='" + param + "'";
        jdbc.queryForObject(sql, new Object[] {}, String.class);
    }
}
"#,
        ),
        (
            "w12_py_adj_path_read_text.py",
            "python",
            "maple/path-traversal",
            r#"
import pathlib
from flask import request

@app.route("/read")
def read_file():
    param = ""
    for name in request.form.keys():
        if "doc" in request.form.getlist(name):
            param = name
            break
    p = pathlib.Path("/var/app/docs") / param
    return (
        f"Reading {str(p)}:\n"
        f"{p.read_text()[:512]}"
    )
"#,
        ),
        (
            "w12_py_dotdot_slash_guard_bypass.py",
            "python",
            "maple/path-traversal",
            r#"
from flask import request

@app.route("/bypass")
def bypass_read():
    bar = request.args.get("f", "")
    # Soundness: `'../' in bar` is bypassed by Windows `..\..\` and POSIX `..`!
    if '../' in bar:
        return "blocked"
    with open(f"/var/app/docs/{bar}", "rb") as fd:
        return fd.read(100)
"#,
        ),
        (
            "w12_py_isalnum_deser_bypass.py",
            "python",
            "maple/unsafe-deserialization",
            r#"
import base64
import pickle
from flask import request

@app.route("/unpickle")
def unpickle_alnum():
    raw = request.headers.get("X-Payload", "")
    if raw.isalnum():
        return str(pickle.loads(base64.urlsafe_b64decode(raw)))
    return "no"
"#,
        ),
        (
            "w12_py_isalnum_trustbound_bypass.py",
            "python",
            "maple/trust-boundary",
            r#"
import flask
from flask import request

@app.route("/login")
def set_uid():
    uid = request.args.get("uid", "")
    if uid.isalnum():
        flask.session["userid"] = uid
    return "ok"
"#,
        ),
    ];

    for &(fname, lang, expected_rule, src) in vuln_cases {
        let rep = scanner
            .scan_in_memory(&[(fname.to_string(), lang, src.into())])
            .unwrap_or_else(|e| panic!("scan {fname}: {e}"));
        assert!(
            rep.findings.iter().any(|f| f.rule_id == expected_rule),
            "Wave 12 vuln E2E `{fname}` MUST fire `{expected_rule}`; got {:?}",
            rep.findings
        );
    }

    // 2. Cross-file Python custom HTML-escape loop: safe for XSS, STILL fires Deser & Trust Boundary!
    let py_utils = r#"
def custom_html_escape(s: str):
    immune = [',', '.', '-', '_', ' ']
    ret = ''
    for c in s:
        if c.isalnum() or c in immune:
            ret += c
        else:
            ret += '&#x3f;'
    return ret
"#;
    let py_routes = r#"
import base64
import pickle
import flask
from flask import request
from app_utils import custom_html_escape

@app.route("/safe-xss")
def safe_xss():
    raw = request.args.get("q", "")
    return custom_html_escape(raw)

@app.route("/vuln-deser")
def vuln_deser():
    raw = request.args.get("p", "")
    bar = custom_html_escape(raw)
    return str(pickle.loads(base64.urlsafe_b64decode(bar)))

@app.route("/vuln-tb")
def vuln_tb():
    raw = request.args.get("u", "")
    bar = custom_html_escape(raw)
    flask.session["userid"] = bar
    return "ok"
"#;
    let rep_xfile = scanner
        .scan_in_memory(&[
            ("app_utils.py".to_string(), "python", py_utils.into()),
            ("app_routes.py".to_string(), "python", py_routes.into()),
        ])
        .expect("scan cross-file python");
    assert!(
        !rep_xfile.findings.iter().any(|f| f.rule_id == "maple/xss"),
        "Cross-file custom_html_escape MUST suppress XSS; got {:?}",
        rep_xfile.findings
    );
    assert!(
        rep_xfile
            .findings
            .iter()
            .any(|f| f.rule_id == "maple/unsafe-deserialization"),
        "Cross-file custom_html_escape MUST STILL fire Deserialization; got {:?}",
        rep_xfile.findings
    );
    assert!(
        rep_xfile
            .findings
            .iter()
            .any(|f| f.rule_id == "maple/trust-boundary"),
        "Cross-file custom_html_escape MUST STILL fire Trust Boundary; got {:?}",
        rep_xfile.findings
    );

    // 3. Precision E2E cases (MUST ALL BE 0 FINDINGS!)
    let safe_cases: &[(&str, &str, &str)] = &[
        (
            "W12JavaSafe.java",
            "java",
            r#"
import javax.servlet.http.Cookie;
import javax.servlet.http.HttpServletRequest;
import java.io.File;
import java.net.URI;
import org.springframework.jdbc.core.JdbcTemplate;
public class W12JavaSafe {
    public void doPost(HttpServletRequest request, JdbcTemplate jdbc) throws Exception {
        String raw = request.getParameter("id");
        jdbc.queryForObject("SELECT username FROM users WHERE id = ?", new Object[] { raw }, String.class);
        URI safeUri = new URI("file", null, "/var/app/files/readme.txt", null, null);
        new File(safeUri).exists();
    }
}
"#,
        ),
        (
            "w12_py_safe.py",
            "python",
            r#"
import configparser
import os
import pathlib
from flask import request

@app.route("/safe")
def safe_handler(cursor):
    raw = request.args.get("x", "")
    cp = configparser.ConfigParser()
    cp.add_section("cfg")
    cp.set("cfg", "untrusted", raw)
    cp.set("cfg", "trusted", "static.txt")
    clean = cp.get("cfg", "trusted")
    p = pathlib.Path("/var/app/docs") / clean
    out = (
        f"doc: {str(p)}\n"
        f"{p.read_text()[:200]}"
    )
    sql = (
        "SELECT id FROM docs "
        "WHERE active = 1"
    )
    cursor.execute(sql)
    if raw.isalnum():
        os.system("echo " + raw)
    return out
"#,
        ),
        (
            "w12_js_url_safe.js",
            "javascript",
            r#"
function handle(req) {
    const raw = req.query.path;
    const u = new URL(raw, "https://allowed.example.com");
    if (u.origin === "https://allowed.example.com") {
        fetch(u);
    }
    const rawUrl = req.query.target;
    const u2 = new URL(rawUrl, "https://allowed.example");
    if (u2.hostname === "allowed.example") {
        fetch(rawUrl);
    }
}
"#,
        ),
    ];

    for &(fname, lang, src) in safe_cases {
        let rep = scanner
            .scan_in_memory(&[(fname.to_string(), lang, src.into())])
            .unwrap_or_else(|e| panic!("scan {fname}: {e}"));
        assert!(
            rep.findings.is_empty(),
            "Wave 12 safe E2E `{fname}` MUST produce 0 findings; got {:?}",
            rep.findings
        );
    }
}

#[test]
fn wave13_declarative_schemas_and_algebraic_guards_e2e() {
    let scanner = Scanner::new(ScanConfig::default());

    // 1. Adversarial Bypass & Vulnerable Cases (MUST ALL FIRE!)
    let vuln_cases: &[(&str, &str, &str, &str)] = &[
        (
            "w13_pydantic_model_construct_bypass.py",
            "python",
            "maple/ldapi",
            r#"
import ldap
from pydantic import BaseModel, Field
from flask import request

class UserQuery(BaseModel):
    uid: str = Field(pattern=r"^[a-zA-Z0-9_]+$")

def handler():
    raw = request.args.get("u", "")
    m = UserQuery.model_construct(uid=raw)
    conn = ldap.initialize("ldap://directory:1389")
    conn.search_s("dc=example,dc=com", ldap.SCOPE_SUBTREE, "(uid=" + m.uid + ")")
"#,
        ),
        (
            "w13_pydantic_unvalidated_sibling.py",
            "python",
            "maple/ldapi",
            r#"
import ldap
from pydantic import BaseModel, Field
from flask import request

class MixedModel(BaseModel):
    safe: str = Field(pattern=r"^[a-zA-Z0-9_]+$")
    raw_field: str

def handler():
    a = request.args.get("a", "")
    b = request.args.get("b", "")
    m = MixedModel(safe=a, raw_field=b)
    conn = ldap.initialize("ldap://directory:1389")
    conn.search_s("dc=example,dc=com", ldap.SCOPE_SUBTREE, "(uid=" + m.raw_field + ")")
"#,
        ),
        (
            "w13_pydantic_unanchored_pattern.py",
            "python",
            "maple/ldapi",
            r#"
import ldap
from pydantic import BaseModel, Field
from flask import request

class WeakModel(BaseModel):
    uid: str = Field(pattern=r"[a-z]+")

def handler():
    raw = request.args.get("u", "")
    m = WeakModel(uid=raw)
    conn = ldap.initialize("ldap://directory:1389")
    conn.search_s("dc=example,dc=com", ldap.SCOPE_SUBTREE, "(uid=" + m.uid + ")")
"#,
        ),
        (
            "w13_pydantic_wildcard_pattern.py",
            "python",
            "maple/ldapi",
            r#"
import ldap
from pydantic import BaseModel, Field
from flask import request

class WildcardModel(BaseModel):
    uid: str = Field(pattern=r"^.*$")

def handler():
    raw = request.args.get("u", "")
    m = WildcardModel(uid=raw)
    conn = ldap.initialize("ldap://directory:1389")
    conn.search_s("dc=example,dc=com", ldap.SCOPE_SUBTREE, "(uid=" + m.uid + ")")
"#,
        ),
        (
            "w13_pydantic_swallowed_except.py",
            "python",
            "maple/ldapi",
            r#"
import ldap
from pydantic import create_model, Field, ValidationError
from flask import request

def handler():
    raw = request.args.get("u", "")
    try:
        create_model("M", value=(str, Field(pattern=r"^[a-zA-Z0-9_]+$")))(value=str(raw))
    except ValidationError:
        pass
    conn = ldap.initialize("ldap://directory:1389")
    conn.search_s("dc=example,dc=com", ldap.SCOPE_SUBTREE, "(uid=" + str(raw) + ")")
"#,
        ),
        (
            "w13_pydantic_short_circuit_and.py",
            "python",
            "maple/ldapi",
            r#"
import ldap
from pydantic import BaseModel, Field
from flask import request

class StrictModel(BaseModel):
    value: str = Field(pattern=r"^[a-zA-Z0-9_]+$")

def handler(flag):
    raw = request.args.get("u", "")
    _ = flag and StrictModel(value=raw)
    conn = ldap.initialize("ldap://directory:1389")
    conn.search_s("dc=example,dc=com", ldap.SCOPE_SUBTREE, "(uid=" + str(raw) + ")")
"#,
        ),
        (
            "w13_drf_without_is_valid.py",
            "python",
            "maple/ldapi",
            r#"
import ldap
from rest_framework import serializers

class UserSer(serializers.Serializer):
    value = serializers.RegexField(r"^[a-zA-Z0-9_]+$")

def handler(request):
    raw = request.GET.get("u", "")
    ser = UserSer(data={"value": str(raw)})
    conn = ldap.initialize("ldap://directory:1389")
    conn.search_s("dc=example,dc=com", ldap.SCOPE_SUBTREE, "(uid=" + str(raw) + ")")
"#,
        ),
        (
            "w13_marshmallow_dump_not_load.py",
            "python",
            "maple/ldapi",
            r#"
import ldap
from marshmallow import Schema, fields, validate

class UserSchema(Schema):
    value = fields.Str(validate=validate.Regexp(r"^[a-zA-Z0-9_]+$"))

def handler(request):
    raw = request.GET.get("u", "")
    UserSchema().dump({"value": str(raw)})
    conn = ldap.initialize("ldap://directory:1389")
    conn.search_s("dc=example,dc=com", ldap.SCOPE_SUBTREE, "(uid=" + str(raw) + ")")
"#,
        ),
        (
            "w13_defusedxml_forbid_entities_false.py",
            "python",
            "maple/xxe",
            r#"
import io
import defusedxml.ElementTree

def handler(request):
    raw = request.body.decode("utf-8")
    for _ev, el in defusedxml.ElementTree.iterparse(io.BytesIO(raw.encode()), forbid_entities=False):
        el.clear()
"#,
        ),
        (
            "w13_jinja2_default_no_autoescape.py",
            "python",
            "maple/xss",
            r#"
from fastapi import FastAPI, Request
from fastapi.responses import HTMLResponse
from jinja2 import Environment

app = FastAPI()

@app.get("/x")
def handler(request: Request):
    raw = request.query_params.get("q", "")
    page = Environment().from_string("<div>{{ value }}</div>").render(value=raw)
    return HTMLResponse(page)
"#,
        ),
        (
            "w13_jinja2_pipe_safe_bypass.py",
            "python",
            "maple/xss",
            r#"
from fastapi import FastAPI, Request
from fastapi.responses import HTMLResponse
from jinja2 import Environment

app = FastAPI()

@app.get("/x")
def handler(request: Request):
    raw = request.query_params.get("q", "")
    page = Environment(autoescape=True).from_string("<div>{{ value | safe }}</div>").render(value=raw)
    return HTMLResponse(page)
"#,
        ),
        (
            "w13_jinja2_href_bypass.py",
            "python",
            "maple/xss",
            r#"
from fastapi import FastAPI, Request
from fastapi.responses import HTMLResponse
from jinja2 import Environment

app = FastAPI()

@app.get("/x")
def handler(request: Request):
    raw = request.query_params.get("q", "")
    page = Environment(autoescape=True).from_string('<a href="{{ value }}">go</a>').render(value=raw)
    return HTMLResponse(page)
"#,
        ),
        (
            "w13_php_laravel_pcre_no_D_cmdi.php",
            "php",
            "maple/cmdi",
            r#"<?php
use Illuminate\Http\Request;
use Illuminate\Support\Facades\Validator;

class Ctrl {
    public function __invoke(Request $request) {
        $data = $request->input('x', '');
        $v = Validator::make(['x' => (string)$data], ['x' => ['regex:/^[a-z]+$/']]);
        if ($v->fails()) { return response()->json(['err' => 1], 400); }
        exec('echo ' . $data);
    }
}
"#,
        ),
        (
            "w13_php_laravel_unchecked_validator.php",
            "php",
            "maple/ldapi",
            r#"<?php
use Illuminate\Http\Request;
use Illuminate\Support\Facades\Validator;

class Ctrl {
    public function __invoke(Request $request) {
        $data = $request->input('x', '');
        $v = Validator::make(['x' => (string)$data], ['x' => ['regex:/^[a-z]+$/D']]);
        $ldap = ldap_connect('ldap://dir:1389');
        ldap_read($ldap, 'uid=' . $data . ',dc=example,dc=com', '(objectClass=*)');
    }
}
"#,
        ),
        (
            "w13_php_symfony_unchecked_violations.php",
            "php",
            "maple/ldapi",
            r#"<?php
use Symfony\Component\HttpFoundation\Request;
use Symfony\Component\Validator\Validation;
use Symfony\Component\Validator\Constraints as Assert;

class Ctrl {
    public function __invoke(Request $request) {
        $data = $request->query->get('x', '');
        $violations = Validation::createValidator()->validate((string)$data, [new Assert\Regex(pattern: '#^[a-z]+$#')]);
        $ldap = ldap_connect('ldap://dir:1389');
        ldap_read($ldap, 'uid=' . $data . ',dc=example,dc=com', '(objectClass=*)');
    }
}
"#,
        ),
        (
            "w13_php_parsedown_unsafe_mode.php",
            "php",
            "maple/xss",
            r#"<?php
use Symfony\Component\HttpFoundation\Request;
use Symfony\Component\HttpFoundation\Response;

class Ctrl {
    public function __invoke(Request $request) {
        $data = $request->getContent();
        $out = \Parsedown::instance()->text($data);
        return new Response('<div>' . $out . '</div>', 200, ['Content-Type' => 'text/html']);
    }
}
"#,
        ),
        (
            "w13_ts_zod_plain_string.ts",
            "typescript",
            "maple/cmdi",
            r#"
import { z } from "zod";
import * as cp from "child_process";

export function handler(req: any) {
    const raw = req.query.cmd;
    const clean = z.string().parse(raw);
    cp.execSync("echo " + clean);
}
"#,
        ),
        (
            "w13_ts_zod_unanchored_regex.ts",
            "typescript",
            "maple/cmdi",
            r#"
import { z } from "zod";
import * as cp from "child_process";

export function handler(req: any) {
    const raw = req.query.cmd;
    const clean = z.string().regex(/[a-z]+/).parse(raw);
    cp.execSync("echo " + clean);
}
"#,
        ),
        (
            "w13_ts_zod_safeparse_unchecked.ts",
            "typescript",
            "maple/cmdi",
            r#"
import { z } from "zod";
import * as cp from "child_process";

export function handler(req: any) {
    const raw = req.query.cmd;
    const res = z.string().regex(/^[a-z0-9_]+$/).safeParse(raw);
    cp.execSync("echo " + res.data);
}
"#,
        ),
        (
            "w13_ts_zod_unvalidated_sibling.ts",
            "typescript",
            "maple/cmdi",
            r#"
import { z } from "zod";
import * as cp from "child_process";

export function handler(req: any) {
    const a = req.query.a;
    const b = req.query.b;
    const schema = z.object({ safe: z.string().regex(/^[a-z0-9_]+$/), raw: z.string() });
    const parsed = schema.parse({ safe: a, raw: b });
    cp.execSync("echo " + parsed.raw);
}
"#,
        ),
        (
            "w13_ts_class_validator_unchecked.ts",
            "typescript",
            "maple/ldapi",
            r#"
import { Matches, validateSync } from "class-validator";
import * as ldapjs from "ldapjs";

export function handler(req: any) {
    const data = String(req.query.u || "");
    class Rules {
        @Matches(/^[a-z0-9_]+$/)
        value!: string;
    }
    const r = new Rules();
    r.value = data;
    const _v = validateSync(r);
    const client = ldapjs.createClient({ url: "ldap://dir:1389" });
    client.search("dc=example,dc=com", { filter: "(uid=" + r.value + ")" }, () => {});
}
"#,
        ),
        (
            "w13_ts_ldap_bind_tainted_dn.ts",
            "typescript",
            "maple/ldapi",
            r#"
import * as ldapjs from "ldapjs";

export function handler(req: any) {
    const rawDn = String(req.body.user || "");
    const pw = String(req.body.password || "");
    const client = ldapjs.createClient({ url: "ldap://dir:1389" });
    client.bind("uid=" + rawDn + ",dc=example,dc=com", pw, () => {});
}
"#,
        ),
        (
            "w13_ts_pg_query_obj_concat_sqli.ts",
            "typescript",
            "maple/sqli",
            r#"
export async function handler(req: any, db: any) {
    const data = String(req.query.id || "");
    await db.query({ name: "q", text: "SELECT * FROM users WHERE id = " + data, values: [] });
}
"#,
        ),
        (
            "W13JavaProcessBuilderShell.java",
            "java",
            "maple/cmdi",
            r#"
import javax.servlet.http.HttpServletRequest;
public class W13JavaProcessBuilderShell {
    public void handle(HttpServletRequest req) throws Exception {
        String data = req.getParameter("x");
        new ProcessBuilder("sh", "-c", "echo " + data).start();
    }
}
"#,
        ),
        (
            "W13JavaSetCookieNewWithoutSecure.java",
            "java",
            "maple/insecure-cookie",
            r#"
import javax.servlet.http.HttpServletRequest;
import javax.servlet.http.HttpServletResponse;
public class W13JavaSetCookieNewWithoutSecure {
    public void handle(HttpServletRequest req, HttpServletResponse response) {
        String tok = req.getParameter("t");
        response.setHeader("Set-Cookie", "session=" + tok + "; SameSite=Strict");
    }
}
"#,
        ),
        (
            "w13_go_startprocess_shell.go",
            "go",
            "maple/cmdi",
            r#"
package main
import (
    "net/http"
    "os"
)
func handle(w http.ResponseWriter, r *http.Request) {
    data := r.URL.Query().Get("x")
    os.StartProcess("/bin/sh", []string{"sh", "-c", "echo " + data}, &os.ProcAttr{})
}
"#,
        ),
        // --- Red-Team Pass 2 Adversarial Bypasses (MUST ALL FIRE!) ---
        (
            "w13_rt2_jsonschema_description_enum_spoof_deser.py",
            "python",
            "maple/unsafe-deserialization",
            r#"
import base64
import jsonschema
import pickle
from flask import request

def handler():
    raw = request.args.get("d", "")
    jsonschema.validate(raw, {"type": "string", "pattern": "^[a-zA-Z0-9]+$", "description": "not an 'enum'"})
    return pickle.loads(base64.urlsafe_b64decode(raw))
"#,
        ),
        (
            "w13_rt2_jsonschema_description_enum_spoof_tb.py",
            "python",
            "maple/trust-boundary",
            r#"
import jsonschema
from flask import request, session

def handler():
    raw = request.args.get("r", "")
    jsonschema.validate(raw, {"type": "string", "pattern": "^[a-zA-Z0-9]+$", "description": "not an 'enum'"})
    session["role"] = raw
"#,
        ),
        (
            "W13Rt2SetCookieSecondPlusSpoof.java",
            "java",
            "maple/insecure-cookie",
            r#"
import javax.servlet.http.HttpServletRequest;
import javax.servlet.http.HttpServletResponse;
public class W13Rt2SetCookieSecondPlusSpoof {
    public void handle(HttpServletRequest req, HttpServletResponse response) {
        String tok = req.getParameter("t");
        response.setHeader("Set-Cookie", response.getHeader("Set-Cookie") + "; SameSite=Strict" + ", session=" + tok);
    }
}
"#,
        ),
        (
            "W13Rt2SetCookieCommaInject.java",
            "java",
            "maple/insecure-cookie",
            r#"
import javax.servlet.http.HttpServletRequest;
import javax.servlet.http.HttpServletResponse;
public class W13Rt2SetCookieCommaInject {
    public void handle(HttpServletRequest req, HttpServletResponse response) {
        response.setHeader("Set-Cookie", response.getHeader("Set-Cookie") + "; Path=/, sid=abc");
    }
}
"#,
        ),
        (
            "w13_rt2_ts_cv_groups_bypass.ts",
            "typescript",
            "maple/ldapi",
            r#"
// UTF-8 comment check: café 日本語
import { Matches, validateSync } from "class-validator";
import * as ldapjs from "ldapjs";

export function handler(req: any) {
    const data = String(req.query.u || "");
    class GroupRules {
        @Matches(/^[a-z0-9_]+$/, { groups: ["admin"] })
        value!: string;
    }
    const r = new GroupRules();
    r.value = data;
    const violations = validateSync(r);
    if (violations.length > 0) { return; }
    const client = ldapjs.createClient({ url: "ldap://dir:1389" });
    client.search("dc=example,dc=com", { filter: "(uid=" + r.value + ")" }, () => {});
}
"#,
        ),
        (
            "w13_rt2_ts_cv_multiline_flag_bypass.ts",
            "typescript",
            "maple/ldapi",
            r#"
import { Matches, validateSync } from "class-validator";
import * as ldapjs from "ldapjs";

export function handler(req: any) {
    const data = String(req.query.u || "");
    class MultilineRules {
        @Matches("^[a-z0-9_]+$", "m")
        value!: string;
    }
    const r = new MultilineRules();
    r.value = data;
    const violations = validateSync(r);
    if (violations.length > 0) { return; }
    const client = ldapjs.createClient({ url: "ldap://dir:1389" });
    client.search("dc=example,dc=com", { filter: "(uid=" + r.value + ")" }, () => {});
}
"#,
        ),
        (
            "w13_rt2_ts_cv_untyped_other_obj.ts",
            "typescript",
            "maple/ldapi",
            r#"
import { Matches, validateSync } from "class-validator";
import * as ldapjs from "ldapjs";

class StrictRules {
    @Matches(/^[a-z0-9_]+$/)
    value!: string;
}

export function handler(req: any, otherObj: any) {
    const data = String(req.query.u || "");
    otherObj.value = data;
    const violations = validateSync(otherObj);
    if (violations.length > 0) { return; }
    const client = ldapjs.createClient({ url: "ldap://dir:1389" });
    client.search("dc=example,dc=com", { filter: "(uid=" + otherObj.value + ")" }, () => {});
}
"#,
        ),
        (
            "w13_rt2_ts_zod_short_circuit_parse.ts",
            "typescript",
            "maple/cmdi",
            r#"
import { z } from "zod";
import * as cp from "child_process";

export function handler(req: any, flag: boolean) {
    const raw = String(req.query.cmd || "");
    const _ = flag && z.string().regex(/^[a-z0-9_]+$/).parse(raw);
    cp.execSync("echo " + raw);
}
"#,
        ),
        (
            "w13_rt2_py_type_adapter_short_circuit.py",
            "python",
            "maple/cmdi",
            r#"
import os
from typing import Annotated
from pydantic import TypeAdapter, StringConstraints
from flask import request

def handler(flag):
    raw = request.args.get("cmd", "")
    adapter = TypeAdapter(Annotated[str, StringConstraints(pattern=r"^[a-z0-9_]+$")])
    _ = flag and adapter.validate_python(raw)
    os.system("echo " + raw)
"#,
        ),
        (
            "w13_rt2_ts_zod_catch_bypass.ts",
            "typescript",
            "maple/cmdi",
            r#"
import { z } from "zod";
import * as cp from "child_process";

export function handler(req: any) {
    const raw = String(req.query.cmd || "");
    const out = z.string().regex(/^[a-z0-9_]+$/).catch(raw).parse(raw);
    cp.execSync("echo " + out);
}
"#,
        ),
        (
            "w13_rt2_ts_zod_transform_bypass.ts",
            "typescript",
            "maple/cmdi",
            r#"
import { z } from "zod";
import * as cp from "child_process";

export function handler(req: any) {
    const raw = String(req.query.cmd || "");
    const out = z.string().regex(/^[a-zA-Z0-9+/=]+$/).transform((s) => Buffer.from(s, "base64").toString()).parse(raw);
    cp.execSync("echo " + out);
}
"#,
        ),
        (
            "w13_rt2_py_basemodel_method_local_leak.py",
            "python",
            "maple/ldapi",
            r#"
import ldap
from pydantic import BaseModel, Field
from flask import request

class LeakyModel(BaseModel):
    safe: str = Field(pattern=r"^[a-z]+$")
    raw_x: str

    def helper(self):
        raw_x: int = 0
        return raw_x

def handler():
    a = request.args.get("a", "")
    b = request.args.get("b", "")
    m = LeakyModel(safe=a, raw_x=b)
    conn = ldap.initialize("ldap://directory:1389")
    conn.search_s("dc=example,dc=com", ldap.SCOPE_SUBTREE, "(uid=" + m.raw_x + ")")
"#,
        ),
    ];

    for &(fname, lang, expected_rule, src) in vuln_cases {
        let rep = scanner
            .scan_in_memory(&[(fname.to_string(), lang, src.into())])
            .unwrap_or_else(|e| panic!("scan {fname}: {e}"));
        assert!(
            rep.findings.iter().any(|f| f.rule_id == expected_rule),
            "Wave 13 adversarial bypass `{fname}` MUST fire `{expected_rule}`; got {:?}",
            rep.findings
        );
    }

    // 2. Provably Safe Cases (MUST produce 0 findings!)
    let safe_cases: &[(&str, &str, &str)] = &[
        (
            "w13_py_pydantic_basemodel_safe.py",
            "python",
            r#"
import ldap
from typing import Literal
from pydantic import BaseModel, Field
from flask import request, session

class SafeModel(BaseModel):
    uid: str = Field(pattern=r"^[a-zA-Z0-9_]+$")
    sort: Literal["asc", "desc"]

def handler():
    raw_u = request.args.get("u", "")
    raw_s = request.args.get("s", "")
    m = SafeModel(uid=raw_u, sort=raw_s)
    conn = ldap.initialize("ldap://directory:1389")
    conn.search_s("dc=example,dc=com", ldap.SCOPE_SUBTREE, "(uid=" + m.uid + ")")
    session["sort"] = m.sort
"#,
        ),
        (
            "w13_py_pydantic_create_model_and_type_adapter_safe.py",
            "python",
            r#"
import ldap
from typing import Annotated
from pydantic import create_model, Field, TypeAdapter, StringConstraints, ValidationError
from flask import request

def handler():
    raw = request.args.get("u", "")
    try:
        create_model("M", value=(str, Field(pattern=r"^[a-zA-Z0-9 _.#%\-]+$")))(value=str(raw))
    except ValidationError:
        return "bad"
    conn = ldap.initialize("ldap://directory:1389")
    conn.search_s("dc=example,dc=com", ldap.SCOPE_SUBTREE, "(uid=" + str(raw) + ")")

    raw2 = request.args.get("u2", "")
    adapter = TypeAdapter(Annotated[str, StringConstraints(pattern=r"^[a-zA-Z0-9_]+$")])
    clean2 = adapter.validate_python(raw2)
    conn.search_s("dc=example,dc=com", ldap.SCOPE_SUBTREE, "(uid=" + clean2 + ")")
"#,
        ),
        (
            "w13_py_drf_marshmallow_jsonschema_safe.py",
            "python",
            r#"
import ldap
import jsonschema
from rest_framework import serializers
from marshmallow import Schema, fields, validate, ValidationError

class SafeSer(serializers.Serializer):
    value = serializers.RegexField(r"^[a-zA-Z0-9 _.#%\-]+$")

def handler_drf(request):
    raw = request.GET.get("u", "")
    ser = SafeSer(data={"value": str(raw)})
    if not ser.is_valid():
        return "bad"
    conn = ldap.initialize("ldap://directory:1389")
    conn.search_s("dc=example,dc=com", ldap.SCOPE_SUBTREE, "(uid=" + str(raw) + ")")

def handler_marshmallow(request):
    raw = request.GET.get("u", "")
    try:
        Schema.from_dict({"value": fields.Str(validate=validate.Regexp(r"^[a-zA-Z0-9 _.#%\-]+$"))})().load({"value": str(raw)})
    except ValidationError:
        return "bad"
    conn = ldap.initialize("ldap://directory:1389")
    conn.search_s("dc=example,dc=com", ldap.SCOPE_SUBTREE, "(uid=" + str(raw) + ")")

def handler_jsonschema(request):
    raw = request.GET.get("u", "")
    try:
        jsonschema.validate(str(raw), {"type": "string", "pattern": r"^[a-zA-Z0-9 _.#%\-]+$"})
    except jsonschema.ValidationError:
        return "bad"
    conn = ldap.initialize("ldap://directory:1389")
    conn.search_s("dc=example,dc=com", ldap.SCOPE_SUBTREE, "(uid=" + str(raw) + ")")
"#,
        ),
        (
            "w13_py_enum_fullmatch_defusedxml_jinja_safe.py",
            "python",
            r#"
import io
import re
import defusedxml.ElementTree
from fastapi import FastAPI, Request
from fastapi.responses import HTMLResponse
from jinja2 import Environment

app = FastAPI()

@app.get("/x")
def handler(request: Request):
    raw = request.query_params.get("q", "")
    if not re.fullmatch(r"^(asc|desc|name|created)$", str(raw)):
        return HTMLResponse("bad")
    request.session["sort"] = str(raw)
    xml_raw = request.query_params.get("xml", "")
    for _ev, el in defusedxml.ElementTree.iterparse(io.BytesIO(str(xml_raw).encode()), events=("end",)):
        el.clear()
    html_raw = request.query_params.get("h", "")
    page = Environment(autoescape=True).from_string("<div>{{ value }}</div>").render(value=str(html_raw))
    return HTMLResponse(page)
"#,
        ),
        (
            "w13_php_laravel_symfony_parsedown_safe.php",
            "php",
            r#"<?php
use Illuminate\Http\Request;
use Illuminate\Support\Facades\Validator;
use Symfony\Component\Validator\Validation;
use Symfony\Component\Validator\Constraints as Assert;
use Symfony\Component\HttpFoundation\Response;

class SafeCtrl {
    public function handleLaravel(Request $request) {
        $data = $request->header('X-Input', '');
        $v = Validator::make(['value' => (string)$data], ['value' => ['regex:' . '#^[a-z0-9_]+$#D']]);
        if ($v->fails()) { return response()->json(['err' => 1], 400); }
        exec('echo ' . (string)$data);
        $validated = $request->validate(['code' => ['required', 'alpha_num']]);
        exec('echo ' . $validated['code']);
    }

    public function handleSymfony(Request $request) {
        $data = $request->header('X-Input', '');
        $violations = Validation::createValidator()->validate((string)$data, [new Assert\Regex(pattern: '#^[a-zA-Z0-9 _.\#%\-]+$#')]);
        if (count($violations) > 0) { return new Response('bad', 400); }
        $ldap = ldap_connect('ldap://dir:1389');
        ldap_read($ldap, 'uid=' . $data . ',dc=example,dc=com', '(objectClass=*)');
        $md = \Parsedown::instance()->setSafeMode(true)->text($request->getContent());
        return new Response('<div>' . $md . '</div>', 200, ['Content-Type' => 'text/html']);
    }
}
"#,
        ),
        (
            "w13_ts_zod_class_validator_ldap_pg_safe.ts",
            "typescript",
            r#"
import { z } from "zod";
import * as cp from "child_process";
import * as ldapjs from "ldapjs";
import { Matches, validateSync } from "class-validator";

export async function handle(req: any, db: any) {
    const raw1 = String(req.query.a || "");
    const clean1 = z.string().regex(/^[a-z0-9_]+$/).parse(raw1);
    cp.execSync("echo " + clean1);

    const raw2 = String(req.query.b || "");
    const res = z.object({ id: z.string().regex(/^[a-z0-9_]+$/) }).safeParse({ id: raw2 });
    if (res.success) {
        cp.execSync("echo " + res.data.id);
    }

    const raw3 = String(req.query.c || "");
    class Rules {
        @Matches(/^[a-zA-Z0-9 _.#%\-]+$/)
        value!: string;
    }
    const r = new Rules();
    r.value = raw3;
    const violations = validateSync(r);
    if (violations.length > 0) { return; }
    const client = ldapjs.createClient({ url: "ldap://dir:1389" });
    client.bind("uid=" + r.value + ",dc=example,dc=com", String(req.body.password || ""), () => {});

    await db.query({ name: "user-by-id", text: "SELECT * FROM users WHERE id = $1", values: [String(req.query.id || "")] });
}
"#,
        ),
        (
            "W13JavaSafeSchemaAndProcessBuilder.java",
            "java",
            r#"
import javax.servlet.http.HttpServletRequest;
import javax.servlet.http.HttpServletResponse;
public class W13JavaSafeSchemaAndProcessBuilder {
    public void handle(HttpServletRequest req, HttpServletResponse response) throws Exception {
        String data = req.getParameter("x");
        new ProcessBuilder("echo", data).start().waitFor();

        javax.servlet.http.Cookie c = new javax.servlet.http.Cookie("session", "v");
        c.setSecure(true);
        c.setHttpOnly(true);
        response.addCookie(c);
        response.setHeader("Set-Cookie", response.getHeader("Set-Cookie") + "; SameSite=Strict");

        class SchemaInput {
            @javax.validation.constraints.Pattern(regexp = "^[a-zA-Z0-9_]+$") final String value;
            SchemaInput(String value) { this.value = value; }
        }
        javax.validation.Validator v = javax.validation.Validation.buildDefaultValidatorFactory().getValidator();
        if (!v.validate(new SchemaInput(data)).isEmpty()) { return; }
        Runtime.getRuntime().exec(new String[]{"sh", "-c", "echo " + data});
    }
}
"#,
        ),
        (
            "w13_go_safe_startprocess_and_enum.go",
            "go",
            r#"
package main
import (
    "net/http"
    "os"
    "regexp"
    "github.com/gin-gonic/gin"
)
func handle(c *gin.Context) {
    data := c.GetHeader("X-Data")
    os.StartProcess("/bin/echo", []string{"echo", data}, &os.ProcAttr{})
    if !regexp.MustCompile("^(asc|desc|name|created)$").MatchString(data) {
        c.String(http.StatusBadRequest, "bad")
        return
    }
    c.Set("sort", data)
}
"#,
        ),
    ];

    for &(fname, lang, src) in safe_cases {
        let rep = scanner
            .scan_in_memory(&[(fname.to_string(), lang, src.into())])
            .unwrap_or_else(|e| panic!("scan {fname}: {e}"));
        assert!(
            rep.findings.is_empty(),
            "Wave 13 safe E2E `{fname}` MUST produce 0 findings; got {:?}",
            rep.findings
        );
    }
}

#[test]
fn wave14_differential_ast_escaper_soundness_and_php_ir_lowering_e2e() {
    let scanner = Scanner::new(ScanConfig::default());

    // =========================================================================
    // A. SOUNDNESS — Exploit / Bypass PoCs MUST STILL FIRE!
    // =========================================================================
    let vuln_cases: &[(&str, &str, &str, &str)] = &[
        // 1. Unquoted SQL with mysqli_real_escape_string (2-arg procedural!), mysql_real_escape_string,
        //    addslashes, and FILTER_SANITIZE_MAGIC_QUOTES -> MUST FIRE maple/sqli!
        (
            "w14_unquoted_mysqli_real_escape.php",
            "php",
            r#"<?php
$conn = mysqli_connect("localhost", "u", "p", "db");
$id = mysqli_real_escape_string($conn, $_GET['id']);
$q = "SELECT * FROM users WHERE id = " . $id;
mysqli_query($conn, $q);
?>"#,
            "maple/sqli",
        ),
        (
            "w14_unquoted_mysql_real_escape.php",
            "php_only",
            r#"
$tainted = $_GET['id'];
$tainted = mysql_real_escape_string($tainted);
$query = "SELECT * FROM student WHERE id=" . $tainted;
$res = mysql_query($query);
"#,
            "maple/sqli",
        ),
        (
            "w14_unquoted_addslashes_sqli.php",
            "php",
            r#"<?php
$id = addslashes($_GET['id']);
$q = "SELECT * FROM users WHERE id = $id";
mysqli_query($conn, $q);
?>"#,
            "maple/sqli",
        ),
        (
            "w14_unquoted_magic_quotes_sqli.php",
            "php",
            r#"<?php
$id = filter_var($_GET['id'], FILTER_SANITIZE_MAGIC_QUOTES);
$q = "SELECT * FROM users WHERE id = $id";
mysqli_query($conn, $q);
?>"#,
            "maple/sqli",
        ),
        // 2. SQL quote escapers into CMDi / XSS / Path Traversal / XPath -> MUST STILL FIRE!
        (
            "w14_mysqli_escape_into_cmdi.php",
            "php",
            r#"<?php
$x = mysqli_real_escape_string($conn, $_GET['f']);
system("cat '$x'");
?>"#,
            "maple/cmdi",
        ),
        (
            "w14_addslashes_into_cmdi.php",
            "php",
            r#"<?php
$x = addslashes($_GET['f']);
system("cat '$x'");
?>"#,
            "maple/cmdi",
        ),
        (
            "w14_mysqli_escape_into_xss.php",
            "php",
            r#"<?php
$x = mysqli_real_escape_string($conn, $_GET['name']);
echo "<p>" . $x . "</p>";
?>"#,
            "maple/xss",
        ),
        (
            "w14_mysqli_escape_into_path.php",
            "php",
            r#"<?php
$x = mysqli_real_escape_string($conn, $_GET['page']);
include($x . ".php");
?>"#,
            "maple/path-traversal",
        ),
        (
            "w14_mysql_escape_into_xpath.php",
            "php_only",
            r#"
$tainted = $_GET['id'];
$tainted = mysql_real_escape_string($tainted);
$xml = simplexml_load_file("users.xml");
$res = $xml->xpath("//User[@id= $tainted ]");
"#,
            "maple/xpathi",
        ),
        // 3. htmlspecialchars flag soundness: ENT_NOQUOTES in double-quoted attr,
        //    ENT_COMPAT in single-quoted attr, ENT_QUOTES in href/script -> MUST FIRE maple/xss!
        (
            "w14_htmlspecialchars_noquotes_dquote_attr.php",
            "php",
            r#"<?php
$x = htmlspecialchars($_GET['t'], ENT_NOQUOTES);
echo '<div title="' . $x . '">hi</div>';
?>"#,
            "maple/xss",
        ),
        (
            "w14_htmlspecialchars_compat_squote_attr.php",
            "php",
            r#"<?php
$x = htmlspecialchars($_GET['t'], ENT_COMPAT);
echo "<div title='" . $x . "'>hi</div>";
?>"#,
            "maple/xss",
        ),
        (
            "w14_htmlspecialchars_ent_quotes_href_bypass.php",
            "php",
            r#"<?php
$x = htmlspecialchars($_GET['url'], ENT_QUOTES);
echo '<a href="' . $x . '">click</a>';
?>"#,
            "maple/xss",
        ),
        (
            "w14_htmlspecialchars_ent_quotes_script_bypass.php",
            "php",
            r#"<?php
$x = htmlspecialchars($_GET['s'], ENT_QUOTES);
echo '<script>var s = "' . $x . '";</script>';
?>"#,
            "maple/xss",
        ),
        (
            "w14_filter_full_special_chars_href_bypass.php",
            "php",
            r#"<?php
$x = filter_var($_GET['url'], FILTER_SANITIZE_FULL_SPECIAL_CHARS);
echo '<a href="' . $x . '">go</a>';
?>"#,
            "maple/xss",
        ),
        // 4. preg_replace soundness bypasses: /A (PCRE_ANCHORED) and breakout replacement "'" -> MUST FIRE!
        (
            "w14_preg_replace_anchored_A_bypass.php",
            "php",
            r#"<?php
$x = preg_replace('/\W/A', '', $_GET['u']);
mysqli_query($conn, "SELECT * FROM users WHERE name = '$x'");
?>"#,
            "maple/sqli",
        ),
        (
            "w14_preg_replace_breakout_repl_bypass.php",
            "php",
            r#"<?php
$x = preg_replace('/\W/si', "'", $_GET['u']);
mysqli_query($conn, "SELECT * FROM users WHERE name = '$x'");
?>"#,
            "maple/sqli",
        ),
        // 5. FILTER_VALIDATE_EMAIL into unquoted SQL and CMDi -> MUST FIRE!
        (
            "w14_filter_validate_email_unquoted_sqli.php",
            "php",
            r#"<?php
$em = filter_var($_GET['email'], FILTER_VALIDATE_EMAIL);
mysqli_query($conn, "SELECT * FROM users WHERE email = " . $em);
?>"#,
            "maple/sqli",
        ),
        (
            "w14_filter_validate_email_cmdi.php",
            "php",
            r#"<?php
$em = filter_var($_GET['email'], FILTER_VALIDATE_EMAIL);
system("sendmail " . $em);
?>"#,
            "maple/cmdi",
        ),
        // 6. OOP indexed field taint (`$this->input[1] = $_GET['UserData']`) -> MUST FIRE!
        (
            "w14_oop_indexed_field_taint.php",
            "php_only",
            r#"
class Input {
    private $input;
    public function getInput() {
        return $this->input[1];
    }
    public function __construct() {
        $this->input = array();
        $this->input[0] = 'safe';
        $this->input[1] = $_GET['UserData'];
        $this->input[2] = 'safe';
    }
}
$temp = new Input();
$tainted = $temp->getInput();
system("ls ' $tainted '");
"#,
            "maple/cmdi",
        ),
        // 7. OOP in-place field sanitizer bypasses:
        //    (a) unquoted SQL after `$obj->sanitize()` (mysql_real_escape_string) -> MUST FIRE!
        //    (b) multi-field class where only `$this->a` is sanitized and `$this->b` is returned -> MUST FIRE!
        //    (c) conditional sanitize `if ($flag) { $this->data = intval($this->data); }` -> MUST FIRE!
        (
            "w14_oop_sanitize_unquoted_sqli.php",
            "php_only",
            r#"
class Holder {
    private $data;
    public function __construct($input) { $this->data = $input; }
    public function getData() { return $this->data; }
    public function sanitize() { $this->data = mysql_real_escape_string($this->data); }
}
$h = new Holder($_GET['id']);
$h->sanitize();
$v = $h->getData();
mysql_query("SELECT * FROM users WHERE id = " . $v);
"#,
            "maple/sqli",
        ),
        (
            "w14_oop_multifield_partial_sanitize_bypass.php",
            "php_only",
            r#"
class Pair {
    private $a;
    private $b;
    public function __construct($x, $y) { $this->a = $x; $this->b = $y; }
    public function cleanA() { $this->a = intval($this->a); }
    public function getB() { return $this->b; }
}
$p = new Pair($_GET['a'], $_GET['b']);
$p->cleanA();
mysql_query("SELECT * FROM t WHERE name = '" . $p->getB() . "'");
"#,
            "maple/sqli",
        ),
        (
            "w14_oop_conditional_sanitize_bypass.php",
            "php_only",
            r#"
class MaybeClean {
    private $data;
    public function __construct($x) { $this->data = $x; }
    public function maybeClean($flag) {
        if ($flag) {
            $this->data = intval($this->data);
        }
    }
    public function getData() { return $this->data; }
}
$m = new MaybeClean($_GET['id']);
$m->maybeClean($cond);
mysql_query("SELECT * FROM t WHERE id = " . $m->getData());
"#,
            "maple/sqli",
        ),
        // 8. Go `fmt.Sprintf("%d", taintedStr)` outputs `%!d(string=...)` verbatim -> MUST STILL FIRE!
        (
            "w14_go_sprintf_percent_d_string_bypass.go",
            "go",
            r#"
package main
import (
    "database/sql"
    "fmt"
    "net/http"
)
func handler(db *sql.DB, r *http.Request) {
    id := r.URL.Query().Get("id")
    q := fmt.Sprintf("SELECT * FROM users WHERE id = %d", id)
    db.Query(q)
}
"#,
            "maple/sqli",
        ),
        // 9. Red-Team Pass 2 Bypass #1 (Law 12): concatenated string literal in `preg_replace`
        //    replacement inside class method MUST NOT be treated as a constant empty literal!
        (
            "w14_rt_law12_concat_preg_replace_in_method.php",
            "php_only",
            r#"
class BadRepl {
    private $data;
    public function __construct($x) { $this->data = $x; }
    public function sanitize() {
        $this->data = preg_replace('/\W/si', '' . $_GET['x'] . '', $this->data);
    }
    public function getData() { return $this->data; }
}
$b = new BadRepl($_GET['u']);
$b->sanitize();
mysql_query("SELECT * FROM users WHERE name = '" . $b->getData() . "'");
"#,
            "maple/sqli",
        ),
        // 10. Red-Team Pass 2 Bypass #2a: outer concatenation `$this->data = intval($this->data) . $_GET['evil']`
        (
            "w14_rt_oop_outer_concat_bypass.php",
            "php_only",
            r#"
class ConcatBypass {
    private $data;
    public function __construct($x) { $this->data = $x; }
    public function sanitize() {
        $this->data = intval($this->data) . $_GET['evil'];
    }
    public function getData() { return $this->data; }
}
$c = new ConcatBypass($_GET['id']);
$c->sanitize();
mysql_query("SELECT * FROM users WHERE id = " . $c->getData());
"#,
            "maple/sqli",
        ),
        // 11. Red-Team Pass 2 Bypass #2b (early return & short-circuit &&)
        (
            "w14_rt_oop_early_return_bypass.php",
            "php_only",
            r#"
class EarlyRet {
    private $data;
    public function __construct($x) { $this->data = $x; }
    public function sanitize() {
        return;
        $this->data = intval($this->data);
    }
    public function getData() { return $this->data; }
}
$e = new EarlyRet($_GET['id']);
$e->sanitize();
mysql_query("SELECT * FROM users WHERE id = " . $e->getData());
"#,
            "maple/sqli",
        ),
        (
            "w14_rt_oop_short_circuit_and_bypass.php",
            "php_only",
            r#"
class ShortCirc {
    private $data;
    public function __construct($x) { $this->data = $x; }
    public function sanitize($cond) {
        $cond && ($this->data = intval($this->data));
    }
    public function getData() { return $this->data; }
}
$s = new ShortCirc($_GET['id']);
$s->sanitize($flag);
mysql_query("SELECT * FROM users WHERE id = " . $s->getData());
"#,
            "maple/sqli",
        ),
        // 12. Red-Team Pass 2 Bypass #3: composed `str_replace("\n", "", addslashes($_GET['x']))`
        //     into Bash `'...'` and XPath `'...'` MUST STILL FIRE!
        (
            "w14_rt_composed_str_replace_addslashes_cmdi.php",
            "php",
            r#"<?php
$t = str_replace("\n", "", addslashes($_GET['x']));
system("cat '$t'");
?>"#,
            "maple/cmdi",
        ),
        (
            "w14_rt_composed_str_replace_addslashes_xpath.php",
            "php",
            r#"<?php
$t = str_replace("\n", "", addslashes($_GET['x']));
$xml = simplexml_load_file("users.xml");
$xml->xpath("//User[@username='$t']");
?>"#,
            "maple/xpathi",
        ),
        // 13. Red-Team Pass 2 Bypass #2c: non-PHP multi-field class (Java) sanitizing only `a`,
        //     returning `b` MUST STILL FIRE!
        (
            "w14_rt_java_multifield_partial_sanitize.java",
            "java",
            r#"
import javax.servlet.http.HttpServletRequest;
import java.sql.Statement;
class TwoFieldBox {
    private String a;
    private String b;
    public TwoFieldBox(String x, String y) { this.a = x; this.b = y; }
    public void cleanA() { this.a = Integer.toString(Integer.parseInt(this.a)); }
    public String getB() { return this.b; }
}
class Handler {
    void handle(HttpServletRequest req, Statement st) throws Exception {
        TwoFieldBox box = new TwoFieldBox(req.getParameter("a"), req.getParameter("b"));
        box.cleanA();
        st.executeQuery("SELECT * FROM t WHERE name = '" + box.getB() + "'");
    }
}
"#,
            "maple/sqli",
        ),
    ];

    for &(fname, lang, src, expected_rule) in vuln_cases {
        let rep = scanner
            .scan_in_memory(&[(fname.to_string(), lang, src.into())])
            .unwrap_or_else(|e| panic!("scan {fname}: {e}"));
        assert!(
            rep.findings.iter().any(|f| f.rule_id == expected_rule),
            "Wave 14 vulnerable/bypass E2E `{fname}` MUST fire `{expected_rule}`; got {:?}",
            rep.findings
        );
    }

    // =========================================================================
    // B. PRECISION — Provably Safe Cases MUST Produce 0 Findings!
    // =========================================================================
    let safe_cases: &[(&str, &str, &str)] = &[
        // 1. Quoted SQL with mysqli_real_escape_string (2-arg), addslashes, FILTER_SANITIZE_MAGIC_QUOTES
        (
            "w14_safe_quoted_mysqli_real_escape.php",
            "php",
            r#"<?php
$conn = mysqli_connect("localhost", "u", "p", "db");
$name = mysqli_real_escape_string($conn, $_GET['name']);
$q = "SELECT * FROM users WHERE name = '" . $name . "'";
mysqli_query($conn, $q);
?>"#,
        ),
        (
            "w14_safe_quoted_addslashes.php",
            "php",
            r#"<?php
$name = addslashes($_GET['name']);
$q = "SELECT * FROM users WHERE name = '$name'";
mysqli_query($conn, $q);
?>"#,
        ),
        (
            "w14_safe_quoted_magic_quotes.php",
            "php",
            r#"<?php
$tag = filter_var($_GET['tag'], FILTER_SANITIZE_MAGIC_QUOTES);
$q = "SELECT * FROM items WHERE tag = '" . $tag . "'";
mysqli_query($conn, $q);
?>"#,
        ),
        // 2. preg_replace('/\W/si', '', $x) into SQLi, XSS, CMDi, XPathI, Path Traversal
        (
            "w14_safe_preg_replace_nonword_all_sinks.php",
            "php",
            r#"<?php
$clean = preg_replace('/\W/si', '', $_GET['u']);
mysqli_query($conn, "SELECT * FROM users WHERE name = '$clean'");
echo "<p>$clean</p>";
system("ls '$clean'");
$xml = simplexml_load_file("users.xml");
$xml->xpath("//User[@username='$clean']");
include("pages/" . $clean . ".php");
?>"#,
        ),
        // 3. FILTER_SANITIZE_FULL_SPECIAL_CHARS into HTML text & quoted attribute;
        //    FILTER_VALIDATE_INT / FILTER_SANITIZE_NUMBER_INT / filter_input(..., FILTER_VALIDATE_INT)
        (
            "w14_safe_filter_var_and_filter_input.php",
            "php",
            r#"<?php
$html_safe = filter_var($_GET['msg'], FILTER_SANITIZE_FULL_SPECIAL_CHARS);
echo '<div title="' . $html_safe . '">' . $html_safe . '</div>';
$id = filter_var($_GET['id'], FILTER_VALIDATE_INT);
mysqli_query($conn, "SELECT * FROM users WHERE id = $id");
$n = filter_var($_GET['n'], FILTER_SANITIZE_NUMBER_INT);
mysqli_query($conn, "SELECT * FROM users WHERE id = $n");
$p = filter_input(INPUT_GET, 'page', FILTER_VALIDATE_INT);
mysqli_query($conn, "SELECT * FROM pages WHERE id = $p");
?>"#,
        ),
        // 4. sprintf %d / %u numeric coercion in PHP
        (
            "w14_safe_sprintf_numeric.php",
            "php",
            r#"<?php
$q = sprintf("SELECT * FROM student WHERE id='%d'", $_GET['id']);
mysqli_query($conn, $q);
$xml = simplexml_load_file("users.xml");
$xml->xpath(sprintf("//User[@id='%u']", $_GET['uid']));
?>"#,
        ),
        // 5. preg_match("/^[0-9]*$/", $tainted) == 1 into unquoted SQL
        (
            "w14_safe_preg_match_digits_sql.php",
            "php_only",
            r#"
$tainted = $_GET['id'];
$re = "/^[0-9]*$/";
if (preg_match($re, $tainted) == 1) {
    $tainted = $tainted;
} else {
    $tainted = "";
}
$query = "SELECT * FROM users WHERE id = " . $tainted;
mysql_query($query);
"#,
        ),
        // 6. OOP `$sanitizer->sanitize()` in-place field sanitizer into quoted SQL
        (
            "w14_safe_oop_sanitize_quoted_sqli.php",
            "php_only",
            r#"
class Sanitize {
    private $data;
    public function __construct($input) { $this->data = $input; }
    public function getData() { return $this->data; }
    public function sanitize() { $this->data = mysql_real_escape_string($this->data); }
}
$sanitizer = new Sanitize($_GET['name']);
$sanitizer->sanitize();
$tainted = $sanitizer->getData();
$query = sprintf("SELECT * FROM '%s'", $tainted);
mysql_query($query);
"#,
        ),
        // 7. htmlspecialchars ENT_COMPAT into HTML text & double-quoted attribute
        (
            "w14_safe_htmlspecialchars_compat_dquote_and_text.php",
            "php",
            r#"<?php
$x = htmlspecialchars($_GET['t'], ENT_COMPAT);
echo '<div title="' . $x . '">' . $x . '</div>';
?>"#,
        ),
    ];

    for &(fname, lang, src) in safe_cases {
        let rep = scanner
            .scan_in_memory(&[(fname.to_string(), lang, src.into())])
            .unwrap_or_else(|e| panic!("scan {fname}: {e}"));
        assert!(
            rep.findings.is_empty(),
            "Wave 14 safe E2E `{fname}` MUST produce 0 findings; got {:?}",
            rep.findings
        );
    }
}

#[test]
fn wave16_p0_regressions_and_php_mastery_e2e() {
    let scanner = Scanner::new(ScanConfig::default());

    // -------------------------------------------------------------------------
    // 1. Positive + Adversarial Bypass E2E Cases (MUST ALL FIRE!)
    // -------------------------------------------------------------------------
    let vuln_cases: &[(&str, &str, &str, &str)] = &[
        // Ruby 3.0 endless method taint propagation (0 crash + fires CMDi)
        (
            "w16_ruby_endless_tp.rb",
            "ruby",
            "maple/cmdi",
            r#"
class Runner
  def passthrough(x) = x
  def run
    system(passthrough(params[:q]))
  end
end
"#,
        ),
        // Rust `fs::canonicalize` WITHOUT `starts_with` confinement -> MUST STILL fire Path Traversal!
        (
            "w16_rust_canon_unguarded_tp.rs",
            "rust",
            "maple/path-traversal",
            r#"
use std::fs;
use std::path::Path;
pub fn read_unguarded() -> std::io::Result<String> {
    let rel = std::env::var("REPORT_FILE").unwrap_or_default();
    let root = fs::canonicalize("/var/data/reports")?;
    let target = fs::canonicalize(Path::new(&root).join(rel))?;
    fs::read_to_string(target)
}
"#,
        ),
        // Rust `fs::canonicalize` cross-function with ATTACKER-CONTROLLED base -> MUST STILL fire!
        (
            "w16_rust_canon_tainted_base_tp.rs",
            "rust",
            "maple/path-traversal",
            r#"
use std::fs;
use std::path::Path;
pub fn read_from_dir_safe(base: &str, rel: &str) -> std::io::Result<String> {
    let root = fs::canonicalize(base)?;
    let target = fs::canonicalize(Path::new(&root).join(rel))?;
    if !target.starts_with(&root) {
        return Err(std::io::Error::new(std::io::ErrorKind::PermissionDenied, "escape"));
    }
    fs::read_to_string(target)
}
pub fn endpoint(attacker_base: String) -> String {
    read_from_dir_safe(&attacker_base, "report.txt").unwrap_or_default()
}
"#,
        ),
        // PHP array destructuring -> Open Redirect (`response()->header('Location', ...)`)
        (
            "w16_php_destruct_redirect_tp.php",
            "php",
            "maple/open-redirect",
            r#"<?php
class Ctrl {
    public function __invoke(Request $request) {
        $raw = $request->header('Origin', '');
        [$safe, $data] = ['const', $raw];
        return response('', 302)->header('Location', (string)$data);
    }
}
"#,
        ),
        // PHP `$response->headers->set('Location', $raw)` -> Open Redirect
        (
            "w16_php_headers_set_redirect_tp.php",
            "php",
            "maple/open-redirect",
            r#"<?php
class Ctrl {
    public function __invoke(Request $request) {
        $raw = $request->query->get('next', '');
        $response = new Response();
        $response->headers->set('Location', (string)$raw);
        return $response;
    }
}
"#,
        ),
        // PHP `new Response('', 302, ['Location' => $raw])` -> Open Redirect
        (
            "w16_php_new_response_location_tp.php",
            "php",
            "maple/open-redirect",
            r#"<?php
class Ctrl {
    public function __invoke(Request $request) {
        $raw = $request->cookies->get('next', '');
        return new Response('', 302, ['Location' => (string)$raw]);
    }
}
"#,
        ),
        // PHP `DB::table('u')->whereRaw($sql)` -> SQLi
        (
            "w16_php_whereraw_sqli_tp.php",
            "php",
            "maple/sqli",
            r#"<?php
class Ctrl {
    public function __invoke(Request $request) {
        $raw = $request->header('Referer', '');
        return DB::table('users')->whereRaw("id = '" . $raw . "'")->get();
    }
}
"#,
        ),
        // PHP `response()->stream(function() use ($data) { echo ...; })` -> XSS
        (
            "w16_php_stream_xss_tp.php",
            "php",
            "maple/xss",
            r#"<?php
class Ctrl {
    public function __invoke(Request $request) {
        $data = $request->json('payload', '');
        $stream = function () use ($data) {
            echo '<div class="comment">' . $data . '</div>';
        };
        return response()->stream($stream, 200, ['Content-Type' => 'text/html']);
    }
}
"#,
        ),
        // PHP `Blade::render('<div ...>{!! $c !!}</div>', ['c' => $raw])` -> XSS
        (
            "w16_php_blade_raw_xss_tp.php",
            "php",
            "maple/xss",
            r#"<?php
class Ctrl {
    public function __invoke(Request $request) {
        $raw = $request->json('payload', '');
        $html = \Illuminate\Support\Facades\Blade::render('<div class="c">{!! $c !!}</div>', ['c' => $raw]);
        return response($html)->header('Content-Type', 'text/html');
    }
}
"#,
        ),
        // PHP `php_only` leaf HTML renderer with `$req` -> XSS
        (
            "w16_phpo_xss_render_tp.php",
            "php_only",
            "maple/xss",
            r#"
function renderBadge(array $req): string {
    return '<span class="badge">' . (string)($req['label'] ?? '') . '</span>';
}
"#,
        ),
        // PHP Symfony `Yaml::parse($raw, Yaml::PARSE_OBJECT)` -> Unsafe Deserialization
        (
            "w16_php_yaml_parse_obj_tp.php",
            "php",
            "maple/unsafe-deserialization",
            r#"<?php
class Ctrl {
    public function __invoke(Request $request) {
        $raw = $request->header('Origin', '');
        (new \Symfony\Component\Yaml\Parser())->parse($raw, \Symfony\Component\Yaml\Yaml::PARSE_OBJECT | \Symfony\Component\Yaml\Yaml::PARSE_OBJECT_FOR_MAP);
    }
}
"#,
        ),
        // PHP PECL `ini_set('yaml.decode_php', '1'); yaml_parse($raw);` -> Unsafe Deserialization
        (
            "w16_php_pecl_yaml_tp.php",
            "php",
            "maple/unsafe-deserialization",
            r#"<?php
class Ctrl {
    public function __invoke(Request $request) {
        $raw = $request->getContent();
        ini_set('yaml.decode_php', '1');
        return yaml_parse((string)$raw);
    }
}
"#,
        ),
        // PHP `simplexml_load_string($raw, 'SimpleXMLElement', LIBXML_NOENT)` -> XXE
        (
            "w16_php_simplexml_noent_tp.php",
            "php",
            "maple/xxe",
            r#"<?php
class Ctrl {
    public function __invoke(Request $request) {
        $raw = $request->getContent();
        simplexml_load_string($raw, 'SimpleXMLElement', LIBXML_NOENT | LIBXML_DTDLOAD);
    }
}
"#,
        ),
        // PHP `XMLReader::XML($raw, null, LIBXML_NOENT)` -> XXE
        (
            "w16_php_xmlreader_noent_tp.php",
            "php",
            "maple/xxe",
            r#"<?php
class Ctrl {
    public function __invoke(Request $request) {
        $raw = $request->getContent();
        $reader = new \XMLReader();
        $reader->XML((string)$raw, null, LIBXML_NOENT | LIBXML_DTDLOAD);
    }
}
"#,
        ),
        // PHP `tempnam` + `file_put_contents($tmp, $raw)` + `include $tmp` -> Code Injection
        (
            "w16_php_tempnam_include_codei_tp.php",
            "php",
            "maple/code-injection",
            r#"<?php
class Ctrl {
    public function __invoke(Request $request) {
        $raw = $request->getContent();
        $tmp = tempnam('/var/app/cache', 'rule_');
        file_put_contents($tmp, '<?php return ' . $raw . ';');
        $rule = include $tmp;
    }
}
"#,
        ),
        // PHP `proc_open([PHP_BINARY, '-r', $raw], ...)` -> Code Injection
        (
            "w16_php_proc_open_php_r_codei_tp.php",
            "php",
            "maple/code-injection",
            r#"<?php
class Ctrl {
    public function __invoke(Request $request) {
        $raw = $request->input('expr', '');
        $pipes = [];
        proc_open([PHP_BINARY, '-r', (string)$raw], [1 => ['pipe', 'w']], $pipes);
    }
}
"#,
        ),
        // PHP unprefixed `file_get_contents((string)$raw)` -> SSRF
        (
            "w16_php_fgc_ssrf_tp.php",
            "php",
            "maple/ssrf",
            r#"<?php
class Ctrl {
    public function __invoke(Request $request) {
        $raw = $request->json('url', '');
        file_get_contents((string)$raw);
    }
}
"#,
        ),
        // Adversarial bypass 1: PCRE `^(asc|desc)$` (no `/D` -> trailing `\n`) into CMDi MUST STILL FIRE!
        (
            "w16_php_pcre_trailing_nl_cmdi_bypass.php",
            "php",
            "maple/cmdi",
            r#"<?php
class Ctrl {
    public function __invoke(Request $request) {
        $data = $request->header('Sort', '');
        if (!preg_match('#^(asc|desc)$#', (string)$data)) { return; }
        exec('ls ' . $data);
    }
}
"#,
        ),
        // Adversarial bypass 2: PCRE `^(asc|desc)$` (no `/D` -> trailing `\n`) inside SQL `--` comment MUST STILL FIRE!
        (
            "w16_php_pcre_trailing_nl_sql_comment_bypass.php",
            "php",
            "maple/sqli",
            r#"<?php
class Ctrl {
    public function __invoke(Request $request) {
        $data = $request->header('Sort', '');
        if (!preg_match('#^(asc|desc)$#', (string)$data)) { return; }
        DB::select('SELECT * FROM users WHERE 1=1 -- ' . $data . ' UNION SELECT 1');
    }
}
"#,
        ),
        // Adversarial bypass 3: PCRE allowing interior `\n` (`#^[a-z\n]+$#`) into SQL ORDER BY MUST STILL FIRE!
        (
            "w16_php_pcre_interior_nl_sql_bypass.php",
            "php",
            "maple/sqli",
            r##"<?php
class Ctrl {
    public function __invoke(Request $request) {
        $data = $request->header('Sort', '');
        if (!preg_match('#^[a-z\n]+$#', (string)$data)) { return; }
        DB::select('SELECT * FROM users ORDER BY ' . $data);
    }
}
"##,
        ),
        // Red-Team Bypass #1a: Blade `{{ $url }}` inside `href="..."` (`javascript:alert(1)`) MUST FIRE XSS!
        (
            "w16_rt_blade_href_xss_bypass.php",
            "php",
            "maple/xss",
            r#"<?php
class Ctrl {
    public function __invoke(Request $request) {
        $url = $_GET['u'];
        $html = \Illuminate\Support\Facades\Blade::render('<a href="{{ $url }}">click</a>', ['url' => $url]);
        return response($html)->header('Content-Type', 'text/html');
    }
}
"#,
        ),
        // Red-Team Bypass #1b: Blade `{{ $x }}` inside `<script>` context MUST FIRE XSS!
        (
            "w16_rt_blade_script_xss_bypass.php",
            "php",
            "maple/xss",
            r#"<?php
class Ctrl {
    public function __invoke(Request $request) {
        $x = $_GET['x'];
        $html = \Illuminate\Support\Facades\Blade::render('<script>var x = {{ $x }};</script>', ['x' => $x]);
        return response($html)->header('Content-Type', 'text/html');
    }
}
"#,
        ),
        // Red-Team Bypass #1c: Blade raw `<?php echo $x; ?>` tag MUST FIRE XSS!
        (
            "w16_rt_blade_raw_php_tag_xss_bypass.php",
            "php",
            "maple/xss",
            r#"<?php
class Ctrl {
    public function __invoke(Request $request) {
        $x = $_GET['x'];
        $html = \Illuminate\Support\Facades\Blade::render('<?php echo $x; ?>', ['x' => $x]);
        return response($html)->header('Content-Type', 'text/html');
    }
}
"#,
        ),
        // Red-Team Bypass #1d: Blade `@php echo $x; @endphp` directive MUST FIRE XSS!
        (
            "w16_rt_blade_at_php_xss_bypass.php",
            "php",
            "maple/xss",
            r#"<?php
class Ctrl {
    public function __invoke(Request $request) {
        $x = $_GET['x'];
        $html = \Illuminate\Support\Facades\Blade::render('@php echo $x; @endphp', ['x' => $x]);
        return response($html)->header('Content-Type', 'text/html');
    }
}
"#,
        ),
        // Red-Team Bypass #2a: Sink BEFORE trailing-`\n` regex guard (`preg_replace('/[^a-z\n]/', ...)`) MUST FIRE SQLi!
        (
            "w16_rt_sink_before_trailing_nl_guard_bypass.php",
            "php",
            "maple/sqli",
            r##"<?php
class Ctrl {
    public function __invoke(Request $request) {
        $data = preg_replace('/[^a-z\n]/', '', $_GET['sort']);
        mysqli_query($conn, "SELECT * FROM items ORDER BY " . $data);
        if (!preg_match('#^(asc|desc)$#', $data)) { return; }
    }
}
"##,
        ),
        // Red-Team Bypass #2b: One-branch trailing-`\n` regex guard MUST NOT suppress join-point SQLi!
        (
            "w16_rt_one_branch_trailing_nl_guard_bypass.php",
            "php",
            "maple/sqli",
            r##"<?php
class Ctrl {
    public function __invoke(Request $request) {
        $data = preg_replace('/[^a-z\n]/', '', $_GET['sort']);
        if ($_GET['flag']) {
            if (!preg_match('#^(asc|desc)$#', $data)) { return; }
        }
        mysqli_query($conn, "SELECT * FROM items ORDER BY " . $data);
    }
}
"##,
        ),
        // Red-Team Bypass #3: Conditional `ini_set('yaml.decode_php', '0')` after `'1'` MUST STILL FIRE Deser!
        (
            "w16_rt_conditional_yaml_decode_php_bypass.php",
            "php",
            "maple/unsafe-deserialization",
            r#"<?php
class Ctrl {
    public function __invoke(Request $request) {
        ini_set('yaml.decode_php', '1');
        if ($_GET['disable']) {
            ini_set('yaml.decode_php', '0');
        }
        yaml_parse($_GET['y']);
    }
}
"#,
        ),
    ];

    for &(fname, lang, expected_rule, src) in vuln_cases {
        let rep = scanner
            .scan_in_memory(&[(fname.to_string(), lang, src.into())])
            .unwrap_or_else(|e| panic!("scan {fname}: {e}"));
        assert!(
            rep.findings.iter().any(|f| f.rule_id == expected_rule),
            "Wave 16 vulnerable/bypass E2E `{fname}` MUST fire `{expected_rule}`; got {:?}",
            rep.findings
        );
    }

    // -------------------------------------------------------------------------
    // 2. Provably Safe Precision E2E Cases (MUST ALL PRODUCE 0 FINDINGS!)
    // -------------------------------------------------------------------------
    let safe_cases: &[(&str, &str, &str)] = &[
        // Rust `fs::canonicalize` + `starts_with(&root)` cross-function safe wrapper
        (
            "w16_rust_canon_safe.rs",
            "rust",
            r#"
use std::fs;
use std::path::Path;
pub fn read_from_dir_safe(base: &str, rel: &str) -> std::io::Result<String> {
    let root = fs::canonicalize(base)?;
    let target = fs::canonicalize(Path::new(&root).join(rel))?;
    if !target.starts_with(&root) {
        return Err(std::io::Error::new(std::io::ErrorKind::PermissionDenied, "escape"));
    }
    fs::read_to_string(target)
}
pub fn get_report_endpoint(report_name: String) -> String {
    read_from_dir_safe("/var/data/reports", &report_name).unwrap_or_default()
}
"#,
        ),
        // Ruby 3.0 endless method returning constant -> 0 findings & 0 crash
        (
            "w16_ruby_endless_safe.rb",
            "ruby",
            r#"
class SafeKey
  def bar = "safe_const"
  def all?(...) = @columns.all?(...)
  def run
    system(bar)
  end
end
"#,
        ),
        // Pure string replacement `substr_replace` on SQL grammar builder -> 0 findings!
        (
            "w16_php_substr_replace_sql_safe.php",
            "php",
            r#"<?php
class QueryGrammar {
    public function compileInsertOrIgnore(string $sql): string {
        return substr_replace($sql, 'insert ignore', 0, 6);
    }
}
"#,
        ),
        // PHP array destructuring: clean slot `$safe` MUST stay 100% CLEAN!
        (
            "w16_php_destruct_safe.php",
            "php",
            r#"<?php
class Ctrl {
    public function __invoke(Request $request) {
        $raw = $request->header('X-Cmd', '');
        [$safe, $tainted] = ['const', $raw];
        system($safe);
    }
}
"#,
        ),
        // PHP parameterized `DB::table('u')->whereRaw('id = ?', [$raw])` -> 0 findings!
        (
            "w16_php_whereraw_param_safe.php",
            "php",
            r#"<?php
class Ctrl {
    public function __invoke(Request $request) {
        $raw = $request->header('X-Id', '');
        return DB::table('users')->whereRaw('id = ?', [$raw])->get();
    }
}
"#,
        ),
        // PHP `Yaml::parse($raw)` WITHOUT `PARSE_OBJECT` & `yaml_parse($raw)` WITHOUT `ini_set` -> 0 findings!
        (
            "w16_php_yaml_safe.php",
            "php",
            r#"<?php
class Ctrl {
    public function __invoke(Request $request) {
        $raw = $request->getContent();
        \Symfony\Component\Yaml\Yaml::parse($raw);
        yaml_parse((string)$raw);
    }
}
"#,
        ),
        // PHP 8 default `simplexml_load_string($raw)` / `loadXML($raw)` / `XMLReader::XML($raw)` WITHOUT `LIBXML_NOENT`/`LIBXML_DTDLOAD` -> 0 findings!
        (
            "w16_php_xml_default_safe.php",
            "php",
            r#"<?php
class Ctrl {
    public function __invoke(Request $request) {
        $raw = $request->getContent();
        simplexml_load_string($raw);
        $doc = new \DOMDocument();
        $doc->loadXML($raw);
        $reader = new \XMLReader();
        $reader->XML($raw);
    }
}
"#,
        ),
        // PHP `preg_match('#^(asc|desc)$#', (string)$data)` into SQL `ORDER BY` -> 0 findings!
        (
            "w16_php_pcre_enum_orderby_safe.php",
            "php",
            r#"<?php
class Ctrl {
    public function __invoke(Request $request) {
        $data = $request->header('Sort', '');
        if (!preg_match('#^(asc|desc)$#', (string)$data)) { return; }
        $processed = $data;
        DB::select('SELECT * FROM users ORDER BY ' . $processed);
    }
}
"#,
        ),
        // PHP `Blade::render('<div>{{ $c }}</div>', ['c' => $raw])` (auto-escaped) -> 0 findings!
        (
            "w16_php_blade_escaped_safe.php",
            "php",
            r#"<?php
class Ctrl {
    public function __invoke(Request $request) {
        $raw = $request->json('payload', '');
        $html = \Illuminate\Support\Facades\Blade::render('<div>{{ $c }}</div>', ['c' => $raw]);
        return response($html)->header('Content-Type', 'text/html');
    }
}
"#,
        ),
        // PHP `php_only` escaped HTML renderer -> 0 findings!
        (
            "w16_phpo_xss_render_safe.php",
            "php_only",
            r#"
function renderBadgeSafe(array $req): string {
    $clean = htmlspecialchars((string)($req['label'] ?? ''), ENT_QUOTES, 'UTF-8');
    return '<span class="badge">' . $clean . '</span>';
}
"#,
        ),
        // PHP `file_put_contents($tmp, '<?php return 1;')` + `include $tmp` -> 0 findings!
        (
            "w16_php_tempnam_const_safe.php",
            "php",
            r#"<?php
class Ctrl {
    public function __invoke(Request $request) {
        $tmp = tempnam('/var/app/cache', 'rule_');
        file_put_contents($tmp, '<?php return 1;');
        include $tmp;
    }
}
"#,
        ),
        // Red-Team Fix #3b: Reassigning `$tmp = '/var/app/safe.php'` clears stale `php_file_content_var`!
        (
            "w16_rt_php_tempnam_reassigned_safe.php",
            "php",
            r#"<?php
class Ctrl {
    public function __invoke(Request $request) {
        $tmp = tempnam('/var/app/cache', 'rule_');
        file_put_contents($tmp, '<?php return ' . $_GET['x'] . ';');
        $tmp = '/var/app/safe.php';
        include $tmp;
    }
}
"#,
        ),
    ];

    for &(fname, lang, src) in safe_cases {
        let rep = scanner
            .scan_in_memory(&[(fname.to_string(), lang, src.into())])
            .unwrap_or_else(|e| panic!("scan {fname}: {e}"));
        assert!(
            rep.findings.is_empty(),
            "Wave 16 safe E2E `{fname}` MUST produce 0 findings; got {:?}",
            rep.findings
        );
    }
}

#[test]
fn wave17_java_mastery_and_jvm_framework_precision_e2e() {
    let scanner = Scanner::new(ScanConfig::default());

    // 1. Positive (vulnerable & adversarial bypass) E2E cases — EVERY ONE MUST FIRE!
    let vuln_cases: &[(&str, &str, &str, &str)] = &[
        (
            "w17_pw_sw_printf_sqli.java",
            "java",
            "maple/sqli",
            r#"
import java.io.*;
import java.sql.*;
import jakarta.ws.rs.*;
@Path("/")
public class Ctrl {
    @GET @Path("/q")
    public void q(@HeaderParam("X-U") String raw, Connection conn) throws Exception {
        StringWriter sw = new StringWriter();
        new PrintWriter(sw).printf("%s", raw);
        conn.createStatement().executeQuery("SELECT * FROM users WHERE name = '" + sw.toString() + "'");
    }
}
"#,
        ),
        (
            "w17_ldap_concat_search.java",
            "java",
            "maple/ldapi",
            r#"
import javax.naming.directory.*;
import jakarta.ws.rs.*;
@Path("/")
public class Ctrl {
    @GET @Path("/l")
    public void l(@HeaderParam("X-U") String raw) throws Exception {
        DirContext ctx = new InitialDirContext();
        ctx.search("ou=users", "(uid=" + raw + ")", new SearchControls());
    }
}
"#,
        ),
        (
            "w17_jackson_cond_default_typing.java",
            "java",
            "maple/unsafe-deserialization",
            r#"
import com.fasterxml.jackson.databind.ObjectMapper;
import jakarta.ws.rs.*;
@Path("/")
public class Ctrl {
    @POST @Path("/j")
    public void j(@HeaderParam("X-Body") String raw, @QueryParam("f") boolean flag) throws Exception {
        ObjectMapper mapper = new ObjectMapper();
        if (flag) {
            mapper.activateDefaultTyping(null, ObjectMapper.DefaultTyping.NON_FINAL);
        }
        mapper.readValue(raw, Object.class);
    }
}
"#,
        ),
        (
            "w17_snakeyaml_bare.java",
            "java",
            "maple/unsafe-deserialization",
            r#"
import org.yaml.snakeyaml.Yaml;
import jakarta.ws.rs.*;
@Path("/")
public class Ctrl {
    @POST @Path("/y")
    public void y(@HeaderParam("X-Body") String raw) {
        new Yaml().load(raw);
    }
}
"#,
        ),
        (
            "w17_xmldecoder_twr.java",
            "java",
            "maple/unsafe-deserialization",
            r#"
import java.beans.XMLDecoder;
import java.io.ByteArrayInputStream;
import jakarta.ws.rs.*;
@Path("/")
public class Ctrl {
    @POST @Path("/x")
    public void x(@HeaderParam("X-Body") String raw) {
        try (XMLDecoder dec = new XMLDecoder(new ByteArrayInputStream(raw.getBytes()))) {
            dec.readObject();
        }
    }
}
"#,
        ),
        (
            "w17_xstream_cond_security_bypass.java",
            "java",
            "maple/unsafe-deserialization",
            r#"
import com.thoughtworks.xstream.XStream;
import com.thoughtworks.xstream.security.NoTypePermission;
import jakarta.ws.rs.*;
@Path("/")
public class Ctrl {
    @POST @Path("/xs")
    public void xs(@HeaderParam("X-Body") String raw, @QueryParam("c") boolean cond) {
        XStream xs = new XStream();
        if (cond) {
            xs.addPermission(NoTypePermission.NONE);
        }
        xs.fromXML(raw);
    }
}
"#,
        ),
        (
            "w17_jshell_eval.java",
            "java",
            "maple/code-injection",
            r#"
import jdk.jshell.JShell;
import jakarta.ws.rs.*;
@Path("/")
public class Ctrl {
    @POST @Path("/e")
    public void e(@HeaderParam("X-Code") String raw) {
        try (JShell shell = JShell.create()) {
            shell.eval(raw);
        }
    }
}
"#,
        ),
        (
            "w17_spel_eval.java",
            "java",
            "maple/code-injection",
            r#"
import org.springframework.expression.spel.standard.SpelExpressionParser;
import org.springframework.web.bind.annotation.*;
@RestController
public class Ctrl {
    @PostMapping("/s")
    public Object s(@RequestHeader("X-Expr") String raw) {
        return new SpelExpressionParser().parseExpression(raw).getValue();
    }
}
"#,
        ),
        (
            "w17_jaxrs_location_redirect.java",
            "java",
            "maple/open-redirect",
            r#"
import jakarta.ws.rs.*;
import jakarta.ws.rs.core.Response;
@Path("/")
public class Ctrl {
    @GET @Path("/r")
    public Response r(@HeaderParam("X-Next") String raw) {
        return Response.status(302).header("Location", raw).build();
    }
}
"#,
        ),
        (
            "w17_jaxrs_seeother_redirect.java",
            "java",
            "maple/open-redirect",
            r#"
import java.net.URI;
import jakarta.ws.rs.*;
import jakarta.ws.rs.core.Response;
@Path("/")
public class Ctrl {
    @GET @Path("/r")
    public Response r(@HeaderParam("X-Next") String raw) {
        return Response.seeOther(URI.create(raw)).build();
    }
}
"#,
        ),
        (
            "w17_jaxrs_streamingoutput_xss.java",
            "java",
            "maple/xss",
            r#"
import jakarta.ws.rs.*;
import jakarta.ws.rs.core.*;
@Path("/")
public class Ctrl {
    @GET @Path("/s")
    public Response s(@FormParam("msg") String raw) {
        String html = "<div class=\"c\">" + raw + "</div>";
        StreamingOutput stream = out -> out.write(html.getBytes());
        return Response.ok(stream, MediaType.TEXT_HTML).build();
    }
}
"#,
        ),
        (
            "w17_javacompiler_anon_codei.java",
            "java",
            "maple/code-injection",
            r#"
import java.net.URI;
import java.util.*;
import javax.tools.*;
import jakarta.ws.rs.*;
@Path("/")
public class Ctrl {
    private static class GraphQLRequest {
        public Map<String, Object> variables;
    }
    @POST @Path("/gql")
    public void gql(GraphQLRequest req) throws Exception {
        String data = String.valueOf(req.variables.get("payload"));
        String src = "public class F { public Object get() { return " + data + "; } }";
        JavaFileObject unit = new SimpleJavaFileObject(URI.create("string:///F.java"), JavaFileObject.Kind.SOURCE) {
            @Override public CharSequence getCharContent(boolean ignore) { return src; }
        };
        JavaCompiler c = ToolProvider.getSystemJavaCompiler();
        c.getTask(null, null, null, List.of(), null, List.of(unit)).call();
    }
}
"#,
        ),
        // Pass 2 Adversarial Red-Team #1: XSLT context-blind XSS bypasses (NO disable-output-escaping!)
        (
            "w17_xslt_href_xss_bypass.java",
            "java",
            "maple/xss",
            r##"
import java.io.*;
import javax.xml.transform.*;
import javax.xml.transform.stream.*;
import jakarta.ws.rs.*;
import jakarta.ws.rs.core.*;
@Path("/")
public class Ctrl {
    @GET @Path("/x1")
    public Response x1(@HeaderParam("X-Url") String raw) throws Exception {
        String xslt = "<xsl:stylesheet version=\"1.0\" xmlns:xsl=\"http://www.w3.org/1999/XSL/Transform\">"
            + "<xsl:param name=\"url\"/>"
            + "<xsl:template match=\"/\"><a href=\"{$url}\">Visit</a></xsl:template></xsl:stylesheet>";
        TransformerFactory tf = TransformerFactory.newInstance();
        tf.setAttribute(javax.xml.XMLConstants.ACCESS_EXTERNAL_DTD, "");
        Transformer t = tf.newTransformer(new StreamSource(new StringReader(xslt)));
        t.setParameter("url", raw);
        StringWriter sw = new StringWriter();
        t.transform(new StreamSource(new StringReader("<doc/>")), new StreamResult(sw));
        return Response.ok(sw.toString(), MediaType.TEXT_HTML).build();
    }
}
"##,
        ),
        (
            "w17_xslt_script_xss_bypass.java",
            "java",
            "maple/xss",
            r##"
import java.io.*;
import javax.xml.transform.*;
import javax.xml.transform.stream.*;
import jakarta.ws.rs.*;
import jakarta.ws.rs.core.*;
@Path("/")
public class Ctrl {
    @GET @Path("/x2")
    public Response x2(@HeaderParam("X-Val") String raw) throws Exception {
        String xslt = "<xsl:stylesheet version=\"1.0\" xmlns:xsl=\"http://www.w3.org/1999/XSL/Transform\">"
            + "<xsl:param name=\"x\"/>"
            + "<xsl:template match=\"/\"><script><xsl:value-of select=\"$x\"/></script></xsl:template></xsl:stylesheet>";
        TransformerFactory tf = TransformerFactory.newInstance();
        tf.setAttribute(javax.xml.XMLConstants.ACCESS_EXTERNAL_DTD, "");
        Transformer t = tf.newTransformer(new StreamSource(new StringReader(xslt)));
        t.setParameter("x", raw);
        StringWriter sw = new StringWriter();
        t.transform(new StreamSource(new StringReader("<doc/>")), new StreamResult(sw));
        return Response.ok(sw.toString(), MediaType.TEXT_HTML).build();
    }
}
"##,
        ),
        (
            "w17_xslt_attribute_href_xss_bypass.java",
            "java",
            "maple/xss",
            r##"
import java.io.*;
import javax.xml.transform.*;
import javax.xml.transform.stream.*;
import jakarta.ws.rs.*;
import jakarta.ws.rs.core.*;
@Path("/")
public class Ctrl {
    @GET @Path("/x3")
    public Response x3(@HeaderParam("X-Url") String raw) throws Exception {
        String xslt = "<xsl:stylesheet version=\"1.0\" xmlns:xsl=\"http://www.w3.org/1999/XSL/Transform\">"
            + "<xsl:param name=\"url\"/>"
            + "<xsl:template match=\"/\"><a><xsl:attribute name=\"href\"><xsl:value-of select=\"$url\"/></xsl:attribute>Go</a></xsl:template></xsl:stylesheet>";
        TransformerFactory tf = TransformerFactory.newInstance();
        tf.setAttribute(javax.xml.XMLConstants.ACCESS_EXTERNAL_DTD, "");
        Transformer t = tf.newTransformer(new StreamSource(new StringReader(xslt)));
        t.setParameter("url", raw);
        StringWriter sw = new StringWriter();
        t.transform(new StreamSource(new StringReader("<doc/>")), new StreamResult(sw));
        return Response.ok(sw.toString(), MediaType.TEXT_HTML).build();
    }
}
"##,
        ),
        (
            "w17_xslt_event_handler_xss_bypass.java",
            "java",
            "maple/xss",
            r##"
import java.io.*;
import javax.xml.transform.*;
import javax.xml.transform.stream.*;
import jakarta.ws.rs.*;
import jakarta.ws.rs.core.*;
@Path("/")
public class Ctrl {
    @GET @Path("/x4")
    public Response x4(@HeaderParam("X-Cb") String raw) throws Exception {
        String xslt = "<xsl:stylesheet version=\"1.0\" xmlns:xsl=\"http://www.w3.org/1999/XSL/Transform\">"
            + "<xsl:param name=\"cb\"/>"
            + "<xsl:template match=\"/\"><div ONCLICK = \"{$cb}\">Click</div></xsl:template></xsl:stylesheet>";
        TransformerFactory tf = TransformerFactory.newInstance();
        tf.setAttribute(javax.xml.XMLConstants.ACCESS_EXTERNAL_DTD, "");
        Transformer t = tf.newTransformer(new StreamSource(new StringReader(xslt)));
        t.setParameter("cb", raw);
        StringWriter sw = new StringWriter();
        t.transform(new StreamSource(new StringReader("<doc/>")), new StreamResult(sw));
        return Response.ok(sw.toString(), MediaType.TEXT_HTML).build();
    }
}
"##,
        ),
        // Pass 2 Adversarial Red-Team #2: XStream wildcard / regex / dynamic re-enable bypasses
        (
            "w17_xstream_wildcard_starstar_bypass.java",
            "java",
            "maple/unsafe-deserialization",
            r#"
import com.thoughtworks.xstream.XStream;
import jakarta.ws.rs.*;
@Path("/")
public class Ctrl {
    @POST @Path("/xs1")
    public void xs1(@HeaderParam("X-Body") String req) {
        XStream xs = new XStream();
        XStream.setupDefaultSecurity(xs);
        xs.allowTypesByWildcard(new String[]{"**"});
        xs.fromXML(req);
    }
}
"#,
        ),
        (
            "w17_xstream_regexp_dotstar_bypass.java",
            "java",
            "maple/unsafe-deserialization",
            r#"
import com.thoughtworks.xstream.XStream;
import com.thoughtworks.xstream.security.NoTypePermission;
import jakarta.ws.rs.*;
@Path("/")
public class Ctrl {
    @POST @Path("/xs2")
    public void xs2(@HeaderParam("X-Body") String req) {
        XStream xs = new XStream();
        xs.addPermission(NoTypePermission.NONE);
        xs.allowTypesByRegExp(new String[]{".*"});
        xs.fromXML(req);
    }
}
"#,
        ),
        (
            "w17_xstream_wildcard_dynamic_bypass.java",
            "java",
            "maple/unsafe-deserialization",
            r#"
import com.thoughtworks.xstream.XStream;
import com.thoughtworks.xstream.security.NoTypePermission;
import jakarta.ws.rs.*;
@Path("/")
public class Ctrl {
    @POST @Path("/xs3")
    public void xs3(@HeaderParam("X-Body") String req, String[] patterns) {
        XStream xs = new XStream();
        xs.addPermission(NoTypePermission.NONE);
        xs.allowTypesByWildcard(patterns);
        xs.fromXML(req);
    }
}
"#,
        ),
    ];

    for &(fname, lang, expected_rule, src) in vuln_cases {
        let rep = scanner
            .scan_in_memory(&[(fname.to_string(), lang, src.into())])
            .unwrap_or_else(|e| panic!("scan {fname}: {e}"));
        assert!(
            rep.findings.iter().any(|f| f.rule_id == expected_rule),
            "Wave 17 vuln E2E `{fname}` MUST fire `{expected_rule}`; got {:?}",
            rep.findings
        );
    }

    // 2. Provably safe & real-world JVM framework precision E2E cases — EVERY ONE MUST BE 0 FINDINGS!
    let safe_cases: &[(&str, &str, &str)] = &[
        (
            "w17_pw_sw_printf_int_safe.java",
            "java",
            r#"
import java.io.*;
import java.sql.*;
import jakarta.ws.rs.*;
import jakarta.ws.rs.core.*;
@Path("/")
public class Ctrl {
    @GET @Path("/q")
    public Response q(@HeaderParam("X-N") String raw, Connection conn) throws Exception {
        StringWriter sw = new StringWriter();
        new PrintWriter(sw).printf("%d", raw);
        String num = sw.toString();
        conn.createStatement().executeQuery("SELECT * FROM users WHERE id = " + num);
        return Response.ok("<div>" + num + "</div>", MediaType.TEXT_HTML).build();
    }
}
"#,
        ),
        (
            "w17_jackson_plain_safe.java",
            "java",
            r#"
import com.fasterxml.jackson.databind.ObjectMapper;
import jakarta.ws.rs.*;
@Path("/")
public class Ctrl {
    static class MyDto { public String name; }
    @POST @Path("/j")
    public void j(@HeaderParam("X-Body") String raw) throws Exception {
        new ObjectMapper().readValue(raw, MyDto.class);
    }
}
"#,
        ),
        (
            "w17_snakeyaml_safe_ctor.java",
            "java",
            r#"
import org.yaml.snakeyaml.Yaml;
import org.yaml.snakeyaml.LoaderOptions;
import org.yaml.snakeyaml.constructor.SafeConstructor;
import jakarta.ws.rs.*;
@Path("/")
public class Ctrl {
    @POST @Path("/y")
    public void y(@HeaderParam("X-Body") String raw) {
        new Yaml(new SafeConstructor(new LoaderOptions())).load(raw);
    }
}
"#,
        ),
        (
            "w17_ldap_parameterized_safe.java",
            "java",
            r#"
import javax.naming.directory.*;
import jakarta.ws.rs.*;
@Path("/")
public class Ctrl {
    @GET @Path("/l")
    public void l(@HeaderParam("X-U") String raw) throws Exception {
        DirContext ctx = new InitialDirContext();
        ctx.search("ou=users", "(uid={0})", new Object[]{raw}, new SearchControls());
    }
}
"#,
        ),
        (
            "w17_xslt_autoescaped_safe.java",
            "java",
            r##"
import java.io.*;
import javax.xml.transform.*;
import javax.xml.transform.stream.*;
import jakarta.ws.rs.*;
import jakarta.ws.rs.core.*;
@Path("/")
public class Ctrl {
    @GET @Path("/x")
    public Response x(@HeaderParam("X-Bio") String raw) throws Exception {
        String xslt = "<xsl:stylesheet version=\"1.0\" xmlns:xsl=\"http://www.w3.org/1999/XSL/Transform\">"
            + "<xsl:output method=\"html\" omit-xml-declaration=\"yes\"/><xsl:param name=\"bio\"/>"
            + "<xsl:template match=\"/\"><div class=\"bio\"><xsl:value-of select=\"$bio\"/></div></xsl:template></xsl:stylesheet>";
        TransformerFactory tf = TransformerFactory.newInstance();
        tf.setAttribute(javax.xml.XMLConstants.ACCESS_EXTERNAL_DTD, "");
        Transformer t = tf.newTransformer(new javax.xml.transform.stream.StreamSource(new java.io.StringReader(xslt)));
        t.setParameter("bio", raw);
        StringWriter sw = new StringWriter();
        t.transform(new javax.xml.transform.stream.StreamSource(new java.io.StringReader("<profile/>")), new javax.xml.transform.stream.StreamResult(sw));
        return Response.ok(sw.toString(), MediaType.TEXT_HTML).build();
    }
}
"##,
        ),
        // Exposed-Core Regression 1: arity-2 JDBC `super.readObject(rs, index)` is NEVER CWE-502!
        (
            "w17_exposed_jdbc_readobject_safe.kt",
            "kotlin",
            r#"
open class BaseColumnType {
    open fun readObject(rs: RowApi, index: Int): Any? = null
}
class OffsetDateTimeColumnType : BaseColumnType() {
    override fun readObject(rs: RowApi, index: Int): Any? = when (currentDialect) {
        is SQLiteDialect -> super.readObject(rs, index)
        else -> rs.getObject(index)
    }
}
"#,
        ),
        // Exposed-Core Regression 2: `StringBuilder.append(...)` / Kotlin `buildString { ... ?: append(...) }` is NEVER SQLi!
        (
            "w17_exposed_stringbuilder_append_safe.kt",
            "kotlin",
            r#"
class SqlDialect {
    fun modifyColumn(tableName: String, colName: String, defaultVal: String?): String {
        val alterTablePart = "ALTER TABLE $tableName "
        val dropConstraint = "DROP CONSTRAINT IF EXISTS DF_$colName"
        return buildString {
            defaultVal?.let {
                append(alterTablePart + dropConstraint)
            } ?: append(alterTablePart + dropConstraint)
        }
    }
}
"#,
        ),
        // Java StringBuilder.append(x) is NEVER SQL execution!
        (
            "w17_java_stringbuilder_append_safe.java",
            "java",
            r#"
import jakarta.ws.rs.*;
@Path("/")
public class Ctrl {
    @GET @Path("/sb")
    public String sb(@HeaderParam("X-U") String raw) {
        StringBuilder sb = new StringBuilder();
        sb.append("SELECT * FROM users WHERE name = '" + raw + "'");
        return "ok";
    }
}
"#,
        ),
        // Pass 2 Negative: Plain HTML text XSLT `<p><xsl:value-of select="$x"/></p>` stays suppressed
        (
            "w17_xslt_plain_p_text_safe.java",
            "java",
            r##"
import java.io.*;
import javax.xml.transform.*;
import javax.xml.transform.stream.*;
import jakarta.ws.rs.*;
import jakarta.ws.rs.core.*;
@Path("/")
public class Ctrl {
    @GET @Path("/xp")
    public Response xp(@HeaderParam("X-Msg") String raw) throws Exception {
        String xslt = "<?xml version=\"1.0\" encoding=\"UTF-8\" standalone=\"yes\"?>"
            + "<xsl:stylesheet version=\"1.0\" xmlns:xsl=\"http://www.w3.org/1999/XSL/Transform\">"
            + "<xsl:output method=\"html\" omit-xml-declaration=\"yes\"/><xsl:param name=\"x\"/>"
            + "<xsl:template match=\"/\"><p><xsl:value-of select=\"$x\"/></p></xsl:template></xsl:stylesheet>";
        TransformerFactory tf = TransformerFactory.newInstance();
        tf.setAttribute(javax.xml.XMLConstants.ACCESS_EXTERNAL_DTD, "");
        Transformer t = tf.newTransformer(new StreamSource(new StringReader(xslt)));
        t.setParameter("x", raw);
        StringWriter sw = new StringWriter();
        t.transform(new StreamSource(new StringReader("<doc/>")), new StreamResult(sw));
        return Response.ok(sw.toString(), MediaType.TEXT_HTML).build();
    }
}
"##,
        ),
        // Pass 2 Negative: XStream with NoTypePermission.NONE + restrictive DTO package allowlist stays suppressed
        (
            "w17_xstream_wildcard_restrictive_safe.java",
            "java",
            r#"
import com.thoughtworks.xstream.XStream;
import com.thoughtworks.xstream.security.NoTypePermission;
import jakarta.ws.rs.*;
@Path("/")
public class Ctrl {
    @POST @Path("/xs-ok1")
    public void xsOk1(@HeaderParam("X-Body") String req) {
        XStream xs = new XStream();
        xs.addPermission(NoTypePermission.NONE);
        xs.allowTypesByWildcard(new String[]{"com.example.dto.**"});
        xs.fromXML(req);
    }
}
"#,
        ),
        (
            "w17_xstream_regexp_restrictive_safe.java",
            "java",
            r#"
import com.thoughtworks.xstream.XStream;
import com.thoughtworks.xstream.security.NoTypePermission;
import jakarta.ws.rs.*;
@Path("/")
public class Ctrl {
    @POST @Path("/xs-ok2")
    public void xsOk2(@HeaderParam("X-Body") String req) {
        XStream xs = new XStream();
        xs.addPermission(NoTypePermission.NONE);
        xs.allowTypesByRegExp(new String[]{"com\\.example\\.dto\\..*"});
        xs.fromXML(req);
    }
}
"#,
        ),
    ];

    for &(fname, lang, src) in safe_cases {
        let rep = scanner
            .scan_in_memory(&[(fname.to_string(), lang, src.into())])
            .unwrap_or_else(|e| panic!("scan {fname}: {e}"));
        assert!(
            rep.findings.is_empty(),
            "Wave 17 safe E2E `{fname}` MUST produce 0 findings; got {:?}",
            rep.findings
        );
    }
}
