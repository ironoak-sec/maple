//! **Maple-VM**: Pure Formal Verification Foundations — Combined SMT Micro-Solver,
//! Universal Differential Noninterference Oracle, Raw SQL/HTML5 Active-Payload Oracles,
//! and Evaluative Declarative IaC World-State VM.
//!
//! Zero third-party dependencies, `#![forbid(unsafe_code)]`, bounded linear-time execution.

#![forbid(unsafe_code)]

mod iac_polarity;
pub mod iac_vm;
pub mod oracle;
pub mod payload;
pub mod smt;

pub use iac_vm::{IacVmFinding, evaluate_declarative_world};
pub use oracle::{NoninterferenceWitness, SinkGrammar, check_noninterference};
pub use payload::{analyze_raw_html_payload, analyze_raw_sql_payload};

/// Proof-carrying vulnerability witness emitted by Maple formal oracles.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VmFinding {
    /// Canonical Maple built-in SAST `rule_id` (`1..=39`).
    pub rule_id: u32,
    /// Exact UTF-8 byte span `(start, end)` of the fault or sink operation.
    pub span: (u32, u32),
    /// Concrete counterexample input & trace proving the fault or AST divergence.
    pub witness: String,
    /// Human-readable diagnostic including the concrete witness.
    pub message: String,
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_payload_and_iac_oracles() {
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
    fn test_benign_zero_fp_and_payload_iac_bypasses() {
        // Benign full HTML document with `<script src=...>` must emit ZERO findings.
        let benign_html = "<!DOCTYPE html><html><head><script src=\"/static/app.js\"></script></head><body><h1>Hello</h1></body></html>";
        assert!(
            analyze_raw_html_payload(benign_html).is_none(),
            "benign full HTML doc must not fire XSS FP"
        );

        // Leading-zero numeric HTML entity (`&#00000000106;` == 'j') MUST be caught!
        let zero_pad_xss = "<a href=\"&#00000000106;avascript:alert(1)\">click</a>";
        assert!(
            analyze_raw_html_payload(zero_pad_xss).is_some(),
            "leading-zero padded HTML entity javascript: URI must be caught"
        );

        // Benign single-line SQL DML query must emit ZERO findings.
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

        // CloudFormation JSON with extra whitespace around `:` (`"StorageEncrypted":   true`) -> 0 FP!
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

        // OpenAPI `security: []` MUST still trigger MAPLE-IAC-012!
        let oapi_empty_sec =
            "openapi: '3.0.0'\nsecurity: []\npaths:\n  /admin:\n    get:\n      responses: {}\n";
        let oapi_f = evaluate_declarative_world("yaml", oapi_empty_sec);
        assert!(
            oapi_f.iter().any(|f| f.rule_id == "MAPLE-IAC-012"),
            "OpenAPI `security: []` must trigger MAPLE-IAC-012, got: {oapi_f:?}"
        );

        // Terraform `terraform fmt` aligned `storage_encrypted   =   false` MUST trigger MAPLE-IAC-003!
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
    fn test_differential_noninterference_oracle() {
        // SQL injection: quote breakout diverges AST; safe literal does not.
        assert!(
            check_noninterference(
                SinkGrammar::Sql,
                "SELECT * FROM users WHERE name = 'alice'",
                "SELECT * FROM users WHERE name = '' OR 1=1--'",
            )
            .is_some()
        );
        assert!(
            check_noninterference(
                SinkGrammar::Sql,
                "SELECT * FROM users WHERE name = 'alice'",
                "SELECT * FROM users WHERE name = 'bob'",
            )
            .is_none()
        );

        // XPath 1.0: backslash does NOT escape single quotes.
        assert!(
            check_noninterference(
                SinkGrammar::XPath,
                "//User[@name='alice']",
                "//User[@name='\\' or \\'1\\'=\\'1']",
            )
            .is_some()
        );

        // HTML vs CSS context divergence.
        assert!(
            check_noninterference(
                SinkGrammar::Html,
                "<div>alice</div>",
                "<div>&lt;svg onload=alert(1)&gt;</div>",
            )
            .is_none()
        );
        assert!(
            check_noninterference(
                SinkGrammar::Html,
                "<style>body { color: alice; }</style>",
                "<style>body { color: a;background:url(x)};alert(1)//; }</style>",
            )
            .is_some()
        );
    }
}
