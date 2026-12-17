//! General Ironoak-CST static security analyzers for `asm`, `html`, `sql`,
//! `toml`, and application-configuration `json`.
//!
//! All checks operate directly over Ironoak concrete syntax trees (with comment
//! nodes / comment trivia excluded) and emit [`IacFinding`] records backed by
//! [`IacRuleMeta`] descriptors so the host engine can render findings uniformly
//! in SARIF, JSON, and text output.

mod asm;
mod asm_helpers;
mod catalog;
mod config;
mod helpers;
mod html;
mod json;
mod sql;
mod sql_checks;
mod sql_lexer;
mod toml;

use ironoak::Tree;

use crate::iac::IacFinding;

pub use catalog::{POLYGLOT_STATIC_RULES, all_polyglot_static_rules};

/// Runs general CST-backed static security checks for `asm`, `html`, `sql`,
/// `toml`, and application-configuration `json`.
///
/// For `"json"`, CloudFormation, Azure ARM, Kubernetes, and Terraform JSON
/// manifests are skipped so they never produce duplicate findings or false
/// positives alongside [`crate::iac::analyze_iac_file`].
pub fn analyze_polyglot_static_file(lang: &str, tree: &Tree<'_>) -> Vec<IacFinding> {
    let source = tree.source();
    let mut findings = Vec::new();
    match lang {
        "asm" => asm::analyze_asm(tree, source, &mut findings),
        "html" => html::analyze_html(tree, source, &mut findings),
        "sql" => sql::analyze_sql(tree, source, &mut findings),
        "toml" => toml::analyze_toml(tree, source, &mut findings),
        "json" => json::analyze_json(tree, source, &mut findings),
        _ => return findings,
    }

    findings.sort_by(|a, b| {
        a.line
            .cmp(&b.line)
            .then(a.byte_span.0.cmp(&b.byte_span.0))
            .then(a.rule_id.cmp(b.rule_id))
    });
    findings.dedup_by(|a, b| {
        a.rule_id == b.rule_id
            && a.line == b.line
            && a.byte_span == b.byte_span
            && a.message == b.message
    });
    findings
}
