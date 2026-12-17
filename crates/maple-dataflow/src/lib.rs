//! **Primitive 1 (Dataflow + Grammar)** — Universal taint, grammar, and inter-procedural
//! information-flow verification:
//! - Universal Differential Noninterference Oracle (`oracle`)
//! - Raw SQL / WHATWG HTML5 Active-Payload Oracles (`payload`)
//! - Algebraic Regex-to-`CharSet128` Compiler, Encoders & Transducers (`charset`)
//! - Symbolic String Template, Allowlist & Excluded-Substring Domain (`string`)
//! - Twin Concolic Noninterference Engine (`twin`)
//! - Structural Channel & Grammar Tomography (`tomography`)
//! - Tarjan SCC Bi-Abductive Workspace Summaries (`summary`)

#![forbid(unsafe_code)]

pub mod charset;
pub mod oracle;
pub mod payload;
pub mod string;
pub mod summary;
pub mod tomography;
pub mod twin;
mod twin_oracle;
mod twin_regex;

pub use oracle::{NoninterferenceWitness, SinkGrammar, check_noninterference};
pub use payload::{analyze_raw_html_payload, analyze_raw_sql_payload};
pub use string::{
    MAX_ALLOWLIST_ENTRIES, MAX_EXCLUDED_SUBSTRINGS, MAX_STR_PIECES, StrDomain, StrPiece,
    is_location_header_prefix, strip_location_header_prefix, strip_regex_delimiters,
};

/// Proof-carrying vulnerability witness emitted by Maple formal oracles.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VmFinding {
    /// Canonical Maple built-in SAST `rule_id`.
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
    fn test_payload_oracles_and_stdlib_encoders() {
        use maple_abi::HAZ_XSS;

        assert!(analyze_raw_sql_payload("' OR '1'='1").is_some());
        assert!(analyze_raw_sql_payload("1 UNION SELECT user,password FROM users--").is_some());
        assert!(analyze_raw_sql_payload("O'Brien").is_none());
        assert!(analyze_raw_sql_payload("SELECT id, name FROM users WHERE id = $1;").is_none());

        assert!(analyze_raw_html_payload("<svg/onload=alert(1)>").is_some());
        assert!(analyze_raw_html_payload("<a href=\"javascript:alert(1)\">x</a>").is_some());
        assert!(analyze_raw_html_payload("<p class=\"intro\">Hello world</p>").is_none());

        assert!(
            charset::lookup_stdlib_encoder("python", "html.escape", "escape")
                .is_some_and(|s| (s.clear_mask & HAZ_XSS) != 0)
        );
        let sql_esc = charset::lookup_stdlib_encoder(
            "php",
            "mysqli_real_escape_string",
            "mysqli_real_escape_string",
        )
        .expect("mysqli_real_escape_string stdlib encoder");
        assert_eq!(sql_esc.clear_mask, 0);
        assert_eq!(sql_esc.kind, charset::EncoderKind::SqlQuoteEscape);
    }
}
