//! **Maple-MVM**: Polyglot Concolic HIR Micro-Execution Virtual Machine
//! and Differential Noninterference Oracle.
//!
//! Zero third-party dependencies, `#![forbid(unsafe_code)]`, bounded linear-time
//! execution directly over [`ironoak_hir::HirFile`] across all 23 Ironoak languages.

#![forbid(unsafe_code)]

pub mod oracle;
pub mod solver;
pub mod stdlib;
pub mod value;
pub mod vm;

pub use oracle::{NoninterferenceWitness, SinkGrammar, check_noninterference};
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
}
