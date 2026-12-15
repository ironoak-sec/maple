//! Declarative Security Catalog, Algebraic Regex-to-`CharSet128` Compiler,
//! and HTML Host-Document Context Map.

#![forbid(unsafe_code)]

pub mod boundary;
pub mod catalog;
pub mod charset;
pub mod host_context;

pub use catalog::{RuleInfo, SAST_RULES, TemplateSyntax, all_sast_rules, rule_by_id};

#[cfg(test)]
mod tests {
    use std::collections::HashSet;

    use maple_abi::HAZ_XSS;

    use super::*;

    #[test]
    fn test_all_sast_rules_integrity() {
        let rules = all_sast_rules();
        assert_eq!(rules.len(), 41);
        let mut ids = HashSet::new();
        for (i, r) in rules.iter().enumerate() {
            let expected_id = (i + 1) as u32;
            assert_eq!(r.rule_id, expected_id);
            assert!(ids.insert(r.id), "duplicate rule id {}", r.id);
            assert_eq!(rule_by_id(expected_id), Some(r));
        }
        assert_eq!(rule_by_id(1).unwrap().id, "maple/sqli");
        assert_eq!(rule_by_id(39).unwrap().id, "maple/resource-exhaustion");
        assert_eq!(rule_by_id(40).unwrap().id, "maple/uncontrolled-allocation");
        assert_eq!(rule_by_id(41).unwrap().id, "maple/resource-leak");
        assert_eq!(rule_by_id(42), None);
    }

    #[test]
    fn test_process_boundary_abi_and_stdlib_encoders() {
        assert!(catalog::lookup_process_source_expr("php", "$_GET").is_some());
        assert!(catalog::lookup_process_source_expr("javascript", "process.argv").is_some());
        assert!(
            catalog::lookup_os_io_source("java", "req.getParameter", "getParameter", true)
                .is_some()
        );
        assert!(
            catalog::lookup_os_io_source("java", "map.get", "get", false).is_none(),
            "non-request receiver `.get()` must NOT be treated as an OS I/O source"
        );
        assert!(
            catalog::lookup_os_exec_sink("javascript", "child_process.exec", "exec", false)
                .is_some_and(|s| s.rule_id == 2)
        );
        assert!(
            catalog::lookup_os_exec_sink("java", "System.out.println", "println", true).is_none(),
            "stdout receiver must NOT be treated as an HTTP output sink"
        );
        assert!(
            charset::lookup_stdlib_encoder("python", "html.escape", "escape")
                .is_some_and(|s| (s.clear_mask & HAZ_XSS) != 0)
        );
        // SQL quote escape MUST NOT clear HAZ_SQLI directly!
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
