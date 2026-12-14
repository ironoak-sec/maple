//! Declarative Security Catalog, Algebraic Regex-to-`CharSet128` Compiler,
//! and HTML Host-Document Context Map.

#![forbid(unsafe_code)]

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
    fn test_all_38_sast_rules_integrity() {
        let rules = all_sast_rules();
        assert_eq!(rules.len(), 39);
        let mut ids = HashSet::new();
        for (i, r) in rules.iter().enumerate() {
            let expected_id = (i + 1) as u32;
            assert_eq!(r.rule_id, expected_id);
            assert!(ids.insert(r.id), "duplicate rule id {}", r.id);
            assert_eq!(rule_by_id(expected_id), Some(r));
        }
        assert_eq!(rule_by_id(1).unwrap().id, "maple/sqli");
        assert_eq!(rule_by_id(39).unwrap().id, "maple/resource-exhaustion");
        assert_eq!(rule_by_id(40), None);
    }

    #[test]
    fn test_catalog_declarative_lookups() {
        assert!(catalog::lookup_source_expr("php", "$_GET").is_some());
        assert!(catalog::lookup_source_expr("javascript", "req.query").is_some());
        assert!(catalog::lookup_source_call("java", "req.getParameter", "getParameter").is_some());
        assert!(
            catalog::lookup_sink("python", "cursor.execute", "execute", Some("cursor"), None)
                .is_some_and(|s| s.rule_id == 1)
        );
        assert!(
            catalog::lookup_sink("javascript", "child_process.exec", "exec", None, None)
                .is_some_and(|s| s.rule_id == 2)
        );
        assert!(
            catalog::lookup_sanitizer("python", "html.escape", "escape")
                .is_some_and(|s| (s.clear_mask & HAZ_XSS) != 0)
        );
        // SQL quote escape MUST NOT clear HAZ_SQLI directly!
        let sql_esc = catalog::lookup_sanitizer(
            "php",
            "mysqli_real_escape_string",
            "mysqli_real_escape_string",
        )
        .expect("mysqli_real_escape_string catalog entry");
        assert_eq!(sql_esc.clear_mask, 0);
        assert_eq!(
            sql_esc.charset_effect,
            catalog::CharsetEffect::AfterSqlEscape
        );
    }
}
