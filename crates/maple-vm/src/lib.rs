//! **Maple-MVM**: Polyglot Concolic HIR Micro-Execution Virtual Machine
//! and Differential Noninterference Oracle.
//!
//! Zero third-party dependencies, `#![forbid(unsafe_code)]`, bounded linear-time
//! execution directly over [`ironoak_hir::HirFile`] across all 23 Ironoak languages.

#![forbid(unsafe_code)]

pub mod iac_vm;
pub mod ipc;
pub mod oracle;
pub mod payload;
pub mod smt;
pub mod solver;
pub mod stdlib;
pub mod summary;
pub mod value;
pub mod vm;
pub mod wp;

pub use iac_vm::{IacVmFinding, evaluate_declarative_world};
pub use ipc::{IpcFinding, IpcOutcome, analyze_workspace_ipc};
pub use oracle::{NoninterferenceWitness, SinkGrammar, check_noninterference};
pub use payload::{analyze_raw_html_payload, analyze_raw_sql_payload};
pub use summary::{
    CallArgVal, OutParamEffect, ParamEffect, ParamSinkSummary, ParamStrTransfer, RetEffect,
    VmCallSite, VmFileSummary, VmFuncSummary, VmImport, extract_file_summary,
};
pub use value::AllocKind;
pub use vm::{
    HostContextLookup, HostSinkWrapper, VmFinding, VmOutcome, analyze_hir_file_with_host,
    execute_hir_file, execute_hir_file_with_host,
};

#[cfg(test)]
mod tests {
    use ironoak::{Language, Parser};
    use ironoak_hir::lower_to_hir;

    use super::*;

    fn run_vm(lang_name: &'static str, src: &str) -> Vec<VmFinding> {
        let lang = Language::by_name(lang_name).expect("supported ironoak language");
        let mut parser = Parser::new(lang);
        let tree = parser.parse(src).expect("parse ok");
        let hir = lower_to_hir(lang_name, &tree, src);
        execute_hir_file(&hir, src)
    }

    #[test]
    fn test_correlated_branch_uaf_vs_safe() {
        // VULNERABLE: `if (flag)` frees `data`, second `if (flag)` uses `data` -> correlated witness!
        let vuln = r#"
void bad(int flag) {
    int *data = NULL;
    if (flag) {
        data = (int *)malloc(10 * sizeof(int));
        free(data);
    }
    if (flag) {
        *data = 42;
    }
}
"#;
        let f_vuln = run_vm("c", vuln);
        assert!(
            f_vuln.iter().any(|f| f.rule_id == 23),
            "expected correlated UAF witness, got: {f_vuln:?}"
        );

        // SAFE: `if (flag)` frees `data`, `if (!flag)` uses `data` -> zero FPs!
        let safe = r#"
void good(int flag) {
    int *data = (int *)malloc(10 * sizeof(int));
    if (flag) {
        free(data);
    }
    if (!flag) {
        *data = 42;
    }
}
"#;
        let f_safe = run_vm("c", safe);
        assert!(
            !f_safe.iter().any(|f| f.rule_id == 23),
            "correlated `!flag` branch must NOT trigger UAF FP, got: {f_safe:?}"
        );
    }

    #[test]
    fn test_c_define_alias_and_immutable_static_buffer_overflow() {
        let vuln = r#"
#define SNPRINTF snprintf
static int staticFive = 5;

void bad() {
    char *data = NULL;
    if (staticFive == 5) {
        data = (char *)malloc(50);
    }
    char source[100];
    memset(source, 'A', 99);
    SNPRINTF(data, 100, "%s", source);
    free(data);
}
"#;
        let f_vuln = run_vm("c", vuln);
        assert!(
            f_vuln.iter().any(|f| f.rule_id == 26),
            "expected live buffer overflow witness via #define + staticFive, got: {f_vuln:?}"
        );
    }

    #[test]
    fn test_loop_induction_boundary_jump_oob_read() {
        let vuln = r#"
void bad() {
    char *data = (char *)malloc(50);
    memset(data, 'A', 49);
    char dest[100];
    memset(dest, 'C', 99);
    int destLen = strlen(dest);
    for (int i = 0; i < destLen; i++) {
        dest[i] = data[i];
    }
    free(data);
}
"#;
        let f_vuln = run_vm("c", vuln);
        assert!(
            f_vuln.iter().any(|f| f.rule_id == 27),
            "expected live OOB read via loop induction jump at i=50, got: {f_vuln:?}"
        );
    }

    #[test]
    fn test_uninitialized_alloca_read_cwe457() {
        let vuln = r#"
#define ALLOCA alloca
void bad() {
    int *data = (int *)ALLOCA(10 * sizeof(int));
    int x = data[0];
}
"#;
        let f_vuln = run_vm("c", vuln);
        assert!(
            f_vuln.iter().any(|f| f.rule_id == 38),
            "expected live uninitialized alloca read (CWE-457), got: {f_vuln:?}"
        );
    }

    #[test]
    fn test_differential_xpath_addslashes_bypass_vs_regex_safe() {
        // W3C XPath 1.0: backslash `\` is NOT an escape char, so `addslashes()` STILL breaks XPath!
        let vuln_php = r#"<?php
$t = $_GET['u'];
$t = addslashes($t);
$q = sprintf("//User[@name='%s']", $t);
$xpath->query($q);
?>"#;
        let f_vuln = run_vm("php", vuln_php);
        assert!(
            f_vuln.iter().any(|f| f.rule_id == 9),
            "addslashes() must be proven VULNERABLE in XPath 1.0 by differential oracle, got: {f_vuln:?}"
        );

        // Anchored digits-only regex -> proven SAFE by live regex execution + differential oracle!
        let safe_php = r#"<?php
$t = $_GET['u'];
if (preg_match("/^[0-9]+$/", $t) == 1) {
    $q = sprintf("//User[@id='%s']", $t);
    $xpath->query($q);
}
?>"#;
        let f_safe = run_vm("php", safe_php);
        assert!(
            !f_safe.iter().any(|f| f.rule_id == 9),
            "anchored numeric regex guard must be proven SAFE, got: {f_safe:?}"
        );

        // Bogus wildcard regex `/^.*$/` -> full probe passes live regex and breaks XPath!
        let bogus_php = r#"<?php
$t = $_GET['u'];
if (preg_match("/^.*$/", $t) == 1) {
    $q = sprintf("//User[@name='%s']", $t);
    $xpath->query($q);
}
?>"#;
        let f_bogus = run_vm("php", bogus_php);
        assert!(
            f_bogus.iter().any(|f| f.rule_id == 9),
            "bogus `/^.*$/` regex must be proven VULNERABLE, got: {f_bogus:?}"
        );
    }

    #[test]
    fn test_differential_css_vs_html_body_host_context() {
        // Exact same PHP code (`htmlentities($t, ENT_QUOTES)`):
        // Safe in HTML <body>, VULNERABLE in CSS <style> (`;` / `}` / `url(` survive htmlentities!)
        let php = r#"<?php
$t = $_GET['c'];
$t = htmlentities($t, ENT_QUOTES);
echo "body { color: " . $t . "; }";
?>"#;
        let lang = Language::by_name("php").unwrap();
        let mut parser = Parser::new(lang);
        let tree = parser.parse(php).unwrap();
        let hir = lower_to_hir("php", &tree, php);

        let body_wrap = |_pos: u32| {
            Some(HostSinkWrapper {
                prefix: "<div>".to_string(),
                suffix: "</div>".to_string(),
            })
        };
        let f_body = execute_hir_file_with_host(&hir, php, Some(&body_wrap));
        assert!(
            !f_body.iter().any(|f| f.rule_id == 3),
            "htmlentities in HTML <div> must be SAFE, got: {f_body:?}"
        );

        let style_wrap = |_pos: u32| {
            Some(HostSinkWrapper {
                prefix: "<style>".to_string(),
                suffix: "</style>".to_string(),
            })
        };
        let f_style = execute_hir_file_with_host(&hir, php, Some(&style_wrap));
        assert!(
            f_style.iter().any(|f| f.rule_id == 3),
            "htmlentities in CSS <style> must be proven VULNERABLE, got: {f_style:?}"
        );
    }

    #[test]
    fn test_live_custom_handwritten_sanitizer_zero_fp() {
        // Custom hand-written string replacement that no static sanitizer list knows about:
        // Strips quotes and HTML angle brackets -> proven SAFE in SQL `'...'` by LIVE EXECUTION!
        let safe_py = r#"
def search(request):
    uid = request.args["id"]
    uid = uid.replace("'", "")
    uid = uid.replace("\\", "")
    sql = "SELECT * FROM users WHERE id = '" + uid + "'"
    cursor.execute(sql)
"#;
        let f_safe = run_vm("python", safe_py);
        assert!(
            !f_safe.iter().any(|f| f.rule_id == 1),
            "custom quote-stripping code must be proven SAFE by live execution, got: {f_safe:?}"
        );
    }

    #[test]
    fn test_interprocedural_oop_method_and_field_execution() {
        let vuln_php = r#"<?php
class Input {
    public function getInput() {
        return $_GET['UserData'];
    }
}
$obj = new Input();
$t = $obj->getInput();
$q = "(uid=" . $t . ")";
ldap_search($ds, "o=org", $q);
?>"#;
        let f_vuln = run_vm("php", vuln_php);
        assert!(
            f_vuln.iter().any(|f| f.rule_id == 8),
            "expected live interprocedural OOP LDAP injection witness, got: {f_vuln:?}"
        );
    }

    #[test]
    fn test_v2_logical_complement_realloc_struct_array_and_go_zero_struct() {
        // 1. Complementary predicates `globalFive != 5` vs `globalFive == 5` must NEVER contradict!
        let c_comp_safe = r#"
extern int globalFive;
void good(void) {
    unsigned int data = 0;
    if (globalFive != 5) {
        data = 0;
    } else {
        data = 2;
    }
    if (globalFive == 5) {
        data = data - 1;
    }
}
"#;
        let f1 = run_vm("c", c_comp_safe);
        assert!(
            !f1.iter().any(|f| f.rule_id == 31),
            "complementary `!=` and `==` branches must not contradict, got: {f1:?}"
        );

        // 2. ISO C `realloc(NULL, 100 * sizeof(int))` + write + `free` must have 0 FPs!
        let c_realloc_safe = r#"
void good_realloc(void) {
    int *data = (int *)realloc(NULL, 100 * sizeof(int));
    if (data != NULL) {
        data[0] = 5;
        int x = data[0];
        free(data);
    }
}
"#;
        let f2 = run_vm("c", c_realloc_safe);
        assert!(
            f2.is_empty(),
            "valid realloc+write+free must be clean, got: {f2:?}"
        );

        // 3. Struct-array element field write (`data[i].intOne = i`) must NOT trigger uninit FP!
        let c_struct_arr = r#"
void init_arr(void) {
    twoIntsStruct data[10];
    for (int i = 0; i < 10; i++) {
        data[i].intOne = i;
    }
}
"#;
        let f3 = run_vm("c", c_struct_arr);
        assert!(
            !f3.iter().any(|f| f.rule_id == 38),
            "struct-array element write must not fire uninit FP, got: {f3:?}"
        );

        // 4. Go zero-value struct `var req Payload; req.Name` must NOT fire NULL deref!
        let go_zero = r#"
package main
func handle() {
    var req MyPayload
    _ = req.Name
}
"#;
        let f4 = run_vm("go", go_zero);
        assert!(
            !f4.iter().any(|f| f.rule_id == 22),
            "Go zero-value struct must not fire NULL deref, got: {f4:?}"
        );
    }

    #[test]
    fn test_v2_validator_guided_email_probe_and_payload_and_iac_oracles() {
        // Validator-guided email probe: RFC 5322 email allows `'` in local-part -> breaks XPath `'...'`!
        let php_email = r#"<?php
$t = $_GET['email'];
if (filter_var($t, FILTER_VALIDATE_EMAIL)) {
    $q = sprintf("//User[@email='%s']", $t);
    $xpath->query($q);
}
?>"#;
        let f_email = run_vm("php", php_email);
        assert!(
            f_email.iter().any(|f| f.rule_id == 9),
            "validator-guided concolic email probe must break XPath, got: {f_email:?}"
        );

        // Raw SQL active-payload folding oracle
        assert!(analyze_raw_sql_payload("' OR '1'='1").is_some());
        assert!(analyze_raw_sql_payload("1 UNION SELECT user,password FROM users--").is_some());
        assert!(analyze_raw_sql_payload("O'Brien").is_none());
        assert!(analyze_raw_sql_payload("SELECT id, name FROM users WHERE id = $1;").is_none());

        // Raw WHATWG HTML5/SVG/MathML active-content oracle
        assert!(analyze_raw_html_payload("<svg/onload=alert(1)>").is_some());
        assert!(analyze_raw_html_payload("<a href=\"&#106;avascript:alert(1)\">x</a>").is_some());
        assert!(analyze_raw_html_payload("<!-- <script>alert(1)</script> -->").is_none());
        assert!(analyze_raw_html_payload("<p>Hello <b>world</b></p>").is_none());

        // Evaluative IaC World-State VM
        let oapi_bad = "swagger: '2.0'\nschemes:\n  - http\npaths:\n  /users:\n    get:\n      responses: {}\n";
        let iac_f = evaluate_declarative_world("yaml", oapi_bad);
        assert!(iac_f.iter().any(|f| f.rule_id == "MAPLE-IAC-006"));
        assert!(iac_f.iter().any(|f| f.rule_id == "MAPLE-IAC-012"));

        let oapi_good = "swagger: '2.0'\nschemes:\n  - https\nsecurity:\n  - apiKey: []\npaths:\n  /users:\n    get:\n      responses: {}\n";
        assert!(evaluate_declarative_world("yaml", oapi_good).is_empty());
    }

    #[test]
    fn test_red_team_p0_crash_immunity() {
        // 1. Deeply nested regex (12,000 parens) must NOT stack-overflow (`MAX_REGEX_DEPTH` cap).
        let deep = format!("/{}a{}/", "(".repeat(12_000), ")".repeat(12_000));
        assert!(solver::CompiledRegex::compile(&deep, false).is_none());

        // 2. Regex replace_all on multi-byte UTF-8 emoji must NOT panic on non-char-boundary.
        let rx = solver::CompiledRegex::compile("/^a/", false).expect("compile /^a/");
        assert_eq!(rx.replace_all("🔥hello", "b"), "🔥hello");
        let rx_dot = solver::CompiledRegex::compile("/./", false).expect("compile /./");
        let rep = rx_dot.replace_all("🔥", "x");
        assert!(!rep.is_empty());

        // 3. End-to-end PHP preg_replace with UTF-8 emoji & huge regex must never panic.
        let php_utf8 = "<?php\n$x = preg_replace('/^a/', 'b', '🔥');\necho $x;\n?>";
        let _ = run_vm("php", php_utf8);
    }

    #[test]
    fn test_red_team_p1_benign_zero_fp_and_p2_payload_iac_bypasses() {
        // P1: Benign full HTML document with `<script src=...>` must emit ZERO findings.
        let benign_html = "<!DOCTYPE html><html><head><script src=\"/static/app.js\"></script></head><body><h1>Hello</h1></body></html>";
        assert!(
            analyze_raw_html_payload(benign_html).is_none(),
            "benign full HTML doc must not fire XSS FP"
        );

        // P2: Leading-zero numeric HTML entity (`&#00000000106;` == 'j') MUST be caught!
        let zero_pad_xss = "<a href=\"&#00000000106;avascript:alert(1)\">click</a>";
        assert!(
            analyze_raw_html_payload(zero_pad_xss).is_some(),
            "leading-zero padded HTML entity javascript: URI must be caught"
        );

        // P1: Benign single-line SQL DML query must emit ZERO findings.
        let benign_sql = "SELECT id, name FROM users WHERE active = 1 AND role = 'admin';";
        assert!(
            analyze_raw_sql_payload(benign_sql).is_none(),
            "benign static single-line SELECT must not fire SQLi FP"
        );
        // True literal tautology inside DML query MUST still be caught!
        assert!(
            analyze_raw_sql_payload("SELECT * FROM users WHERE id = 1 OR 1=1").is_some(),
            "literal tautology OR 1=1 inside SELECT must still be caught"
        );

        // P1: CloudFormation JSON with extra whitespace around `:` (`"StorageEncrypted":   true`) -> 0 FP!
        let cfn_good = r#"{
  "AWSTemplateFormatVersion": "2010-09-09",
  "Resources": {
    "DB": {
      "Type": "AWS::RDS::DBInstance",
      "Properties": {
        "StorageEncrypted":   true
      }
    }
  }
}"#;
        let cfn_findings = evaluate_declarative_world("json", cfn_good);
        assert!(
            cfn_findings.is_empty(),
            "whitespace-formatted CloudFormation StorageEncrypted: true must emit 0 FPs, got: {cfn_findings:?}"
        );

        // P2: OpenAPI `security: []` MUST still trigger MAPLE-IAC-012!
        let oapi_empty_sec =
            "openapi: '3.0.0'\nsecurity: []\npaths:\n  /admin:\n    get:\n      responses: {}\n";
        let oapi_f = evaluate_declarative_world("yaml", oapi_empty_sec);
        assert!(
            oapi_f.iter().any(|f| f.rule_id == "MAPLE-IAC-012"),
            "OpenAPI `security: []` must trigger MAPLE-IAC-012, got: {oapi_f:?}"
        );

        // P2: Terraform `terraform fmt` aligned `storage_encrypted   =   false` MUST trigger MAPLE-IAC-003!
        let tf_aligned = r#"
resource "aws_db_instance" "bad" {
  identifier          = "prod"
  storage_encrypted   =   false
}
"#;
        let tf_f = evaluate_declarative_world("hcl", tf_aligned);
        assert!(
            tf_f.iter().any(|f| f.rule_id == "MAPLE-IAC-003"),
            "aligned Terraform `storage_encrypted   =   false` must trigger MAPLE-IAC-003, got: {tf_f:?}"
        );
    }

    #[test]
    fn test_red_team_p2_vm_semantic_bypasses() {
        // 1. String-equality branch flipping (`$mode === 'secret_debug_mode'`) + 2-input witness!
        let php_branch = r#"<?php
$mode = $_GET['mode'];
$id = $_GET['id'];
if ($mode === 'secret_debug_mode') {
    $xpath->query("//u[@id='" . $id . "']");
}
?>"#;
        let f_branch = run_vm("php", php_branch);
        assert!(
            f_branch.iter().any(|f| f.rule_id == 9),
            "string-equality branch flip must synthesize multi-input XPath witness, got: {f_branch:?}"
        );

        // 2. C pointer-to-local deref write (`*p = 0; 100 / x`) -> CWE-369 div-by-zero!
        let c_varref = r#"
void test_div() {
    int x = 1;
    int *p = &x;
    *p = 0;
    int y = 100 / x;
}
"#;
        let f_varref = run_vm("c", c_varref);
        assert!(
            f_varref.iter().any(|f| f.rule_id == 28),
            "C `*p = 0; 100 / x` must prove divide-by-zero via VarRef write, got: {f_varref:?}"
        );

        // 3. C indirect function pointer call (`fn_t fp = do_free; fp(p); *p = 1;`) -> CWE-416 UAF!
        let c_fnptr = r#"
#include <stdlib.h>
void do_free(int *q) {
    free(q);
}
void test_fnptr() {
    int *p = (int *)malloc(sizeof(int));
    fn_t fp = do_free;
    fp(p);
    *p = 1;
}
"#;
        let f_fnptr = run_vm("c", c_fnptr);
        assert!(
            f_fnptr.iter().any(|f| f.rule_id == 23),
            "C indirect function pointer free + deref must prove UAF, got: {f_fnptr:?}"
        );

        // 4. JS Express route closure (`app.get('/q', (req, res) => { db.query("... " + req.query.id); })`) -> SQLi!
        let js_closure = r#"
app.get('/q', (req, res) => {
    db.query("SELECT * FROM users WHERE id = " + req.query.id);
});
"#;
        let f_js = run_vm("javascript", js_closure);
        assert!(
            f_js.iter().any(|f| f.rule_id == 1),
            "JS Express route closure must execute and prove SQLi, got: {f_js:?}"
        );
    }

    fn run_vm_outcome(lang_name: &'static str, src: &str) -> VmOutcome {
        let lang = Language::by_name(lang_name).expect("supported ironoak language");
        let mut parser = Parser::new(lang);
        let tree = parser.parse(src).expect("parse ok");
        let hir = lower_to_hir(lang_name, &tree, src);
        analyze_hir_file_with_host(&hir, src, None)
    }

    #[test]
    fn test_phase_a_wp_coupled_lia_witness_and_unguarded_helper_zero_fp() {
        // 1. Multi-branch coupled LIA must-fault witness: WP solves a=13, b=18 -> MVM proves rule 28!
        let c_must = r#"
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
        let f_must = run_vm("c", c_must);
        assert!(
            f_must.iter().any(|f| f.rule_id == 28),
            "expected WP+MVM to prove coupled LIA div-by-zero (rule 28), got: {f_must:?}"
        );

        // 2. Zero-FP unguarded helper: MUST emit 0 findings!
        let c_helper = "int helper(int x) { return 100 / x; }";
        let f_helper = run_vm("c", c_helper);
        assert!(
            f_helper.is_empty(),
            "unguarded helper `100 / x` must emit 0 findings, got: {f_helper:?}"
        );
    }

    #[test]
    fn test_phase_a_wp_multibranch_string_length_guarded_sqli_witness() {
        // 3. Multi-branch string+length guarded SQLi witness: WP solves role="admin", token="tok_aaaa"
        // while leaving `q` free for Forward MVM Differential Noninterference!
        let py_route = r#"
@app.route("/search")
def route(role, token, q):
    if role == "admin" and len(token) >= 8 and token.startswith("tok_"):
        cursor.execute("SELECT * FROM u WHERE n='" + q + "'")
"#;
        let f_py = run_vm("python", py_route);
        assert!(
            f_py.iter().any(|f| f.rule_id == 1),
            "expected WP+MVM to prove multi-branch string+length guarded SQLi (rule 1), got: {f_py:?}"
        );
    }

    #[test]
    fn test_phase_a_wp_unsat_refutations_and_soundness_negatives() {
        // 4a. Correlated-branch PHP SQLi safe -> refuted_safe contains rule 1 AND 0 findings!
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
        let o_php_safe = run_vm_outcome("php", php_safe);
        assert!(
            o_php_safe.certified_safe.iter().any(|(rid, _)| *rid == 1),
            "expected correlated-branch safe PHP SQLi in certified_safe, got: {:?}",
            o_php_safe.certified_safe
        );
        assert!(
            o_php_safe.findings.is_empty(),
            "correlated-branch safe PHP SQLi must emit 0 findings, got: {:?}",
            o_php_safe.findings
        );

        // 4b. Java constant-folded ternary safe -> refuted_safe contains rule 1 AND 0 findings!
        let java_safe = r#"
class Bench {
    void f(String param) {
        int num = 86;
        String bar = (7 * 42) - num > 200 ? "safe" : param;
        stmt.execute(bar);
    }
}
"#;
        let o_java_safe = run_vm_outcome("java", java_safe);
        assert!(
            o_java_safe.certified_safe.iter().any(|(rid, _)| *rid == 1),
            "expected Java ternary safe SQLi in certified_safe, got: {:?}",
            o_java_safe.certified_safe
        );
        assert!(
            o_java_safe.findings.is_empty(),
            "Java ternary safe SQLi must emit 0 findings, got: {:?}",
            o_java_safe.findings
        );

        // 4c. Dead branch UNSAT -> 0 findings & certified_safe contains rule 28!
        let c_dead = r#"
void dead(int x) {
    if (x > 10) {
        if (x < 5) {
            int z = 100 / 0;
        }
    }
}
"#;
        let o_dead = run_vm_outcome("c", c_dead);
        assert!(
            o_dead.certified_safe.iter().any(|(rid, _)| *rid == 28),
            "dead branch div0 must be in certified_safe, got: {:?}",
            o_dead.certified_safe
        );
        assert!(
            o_dead.findings.is_empty(),
            "dead branch div0 must emit 0 findings, got: {:?}",
            o_dead.findings
        );

        // 4d. Guarded bounds UNSAT -> 0 findings & certified_safe contains 26 & 27!
        let c_bounds = r#"
void bounds(int n) {
    if (n >= 0 && n < 10) {
        int buf[10];
        buf[n] = 1;
    }
}
"#;
        let o_bounds = run_vm_outcome("c", c_bounds);
        assert!(
            o_bounds.certified_safe.iter().any(|(rid, _)| *rid == 26)
                && o_bounds.certified_safe.iter().any(|(rid, _)| *rid == 27),
            "guarded bounds must be in certified_safe, got: {:?}",
            o_bounds.certified_safe
        );
        assert!(
            o_bounds.findings.is_empty(),
            "guarded bounds must emit 0 findings, got: {:?}",
            o_bounds.findings
        );

        // 4e. Guarded NULL deref UNSAT -> 0 findings & certified_safe contains 22!
        let c_null = r#"
void ptr_ok(int *p) {
    if (p != NULL) {
        *p = 1;
    }
}
"#;
        let o_null = run_vm_outcome("c", c_null);
        assert!(
            o_null.certified_safe.iter().any(|(rid, _)| *rid == 22),
            "guarded null deref must be in certified_safe, got: {:?}",
            o_null.certified_safe
        );
        assert!(
            o_null.findings.is_empty(),
            "guarded null deref must emit 0 findings, got: {:?}",
            o_null.findings
        );

        // 5a. Soundness negative: feasible tainted correlated branch MUST NOT refute and MUST emit rule 1!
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
        let o_php_vuln = run_vm_outcome("php", php_vuln);
        assert!(
            !o_php_vuln.certified_safe.iter().any(|(rid, _)| *rid == 1),
            "feasible tainted correlated branch must NOT be certified_safe"
        );
        assert!(
            o_php_vuln.findings.iter().any(|f| f.rule_id == 1),
            "feasible tainted correlated branch must prove SQLi (rule 1), got: {:?}",
            o_php_vuln.findings
        );

        // 5b. Soundness negative: loop mutating `$val` MUST NOT falsely refute and MUST prove rule 1!
        let php_loop = r#"<?php
$val = "safe";
for ($i = 0; $i < 10; $i++) {
    $val = $_GET['x'];
}
mysqli_query($c, "SELECT * FROM u WHERE id=" . $val);
?>"#;
        let o_php_loop = run_vm_outcome("php", php_loop);
        assert!(
            !o_php_loop.certified_safe.iter().any(|(rid, _)| *rid == 1),
            "loop-mutated `$val` must NOT be falsely certified_safe"
        );
        assert!(
            o_php_loop.findings.iter().any(|f| f.rule_id == 1),
            "loop-mutated `$val` must prove SQLi (rule 1), got: {:?}",
            o_php_loop.findings
        );
    }
}
