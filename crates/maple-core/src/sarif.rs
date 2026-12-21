//! Output formatters for Maple v4: Text, Compact JSON, and SARIF 2.1.0.

use std::collections::BTreeMap;

use crate::{ScanReport, ViolationKind};

/// Formats a [`ScanReport`] as human-readable text.
pub fn format_text(report: &ScanReport) -> String {
    let mut out = String::new();
    for f in &report.findings {
        out.push_str(&format!(
            "[{}] {} ({} / {}) @ {}:{}\n  Rule    : {}\n  Detail  : {}\n  Code    : {}\n",
            f.severity().as_str(),
            f.rule_id(),
            f.cwe(),
            f.layer().as_str(),
            f.file,
            f.line,
            f.certificate.rule_tag,
            f.certificate.message,
            f.snippet.trim(),
        ));
    }
    out.push_str(&format!(
        "\nMaple v4 DE-WPDS summary: {} certified finding(s) | {} file(s) | {} function(s) | {} ms\n",
        report.findings.len(),
        report.files_scanned,
        report.functions_analyzed,
        report.elapsed_ms,
    ));
    out
}

/// Formats a [`ScanReport`] as compact JSON.
pub fn format_json(report: &ScanReport) -> String {
    let mut out = String::from("{\n  \"stats\": {\n");
    out.push_str(&format!(
        "    \"files_scanned\": {},\n    \"functions_analyzed\": {},\n    \"certified_findings\": {},\n    \"elapsed_ms\": {}\n  }},\n  \"findings\": [",
        report.files_scanned,
        report.functions_analyzed,
        report.findings.len(),
        report.elapsed_ms,
    ));
    for (idx, f) in report.findings.iter().enumerate() {
        if idx > 0 {
            out.push(',');
        }
        out.push_str("\n    {\n");
        out.push_str(&format!(
            "      \"rule_id\": {},\n      \"rule_tag\": {},\n      \"cwe\": {},\n      \"layer\": {},\n      \"severity\": {},\n      \"file\": {},\n      \"line\": {},\n      \"message\": {},\n      \"snippet\": {}\n    }}",
            json_str(f.rule_id()),
            json_str(&f.certificate.rule_tag),
            json_str(f.cwe()),
            json_str(f.layer().as_str()),
            json_str(f.severity().as_str()),
            json_str(&f.file),
            f.line,
            json_str(&f.certificate.message),
            json_str(f.snippet.trim()),
        ));
    }
    if !report.findings.is_empty() {
        out.push('\n');
    }
    out.push_str("  ]\n}\n");
    out
}

/// Formats a [`ScanReport`] as SARIF 2.1.0 (compatible with GitHub Code Scanning & `evaluate.py`).
pub fn format_sarif(report: &ScanReport) -> String {
    let mut rules: BTreeMap<&'static str, ViolationKind> = BTreeMap::new();
    for f in &report.findings {
        rules.entry(f.rule_id()).or_insert(f.violation());
    }

    let mut out = String::with_capacity(report.findings.len() * 280 + 1024);
    out.push_str(
        "{\n  \"$schema\": \"https://json.schemastore.org/sarif-2.1.0.json\",\n  \"version\": \"2.1.0\",\n  \"runs\": [\n    {\n      \"tool\": {\n        \"driver\": {\n          \"name\": \"Maple\",\n          \"version\": \"0.4.0\",\n          \"informationUri\": \"https://github.com/ironoak-sec/maple\",\n          \"rules\": [",
    );

    for (idx, (&rid, &kind)) in rules.iter().enumerate() {
        if idx > 0 {
            out.push(',');
        }
        out.push_str("\n            {\n");
        out.push_str(&format!(
            "              \"id\": {},\n              \"shortDescription\": {{ \"text\": {} }},\n              \"defaultConfiguration\": {{ \"level\": {} }},\n              \"properties\": {{ \"tags\": [\"security\", {}] }}\n            }}",
            json_str(rid),
            json_str(kind.short_description()),
            json_str(kind.severity().sarif_level()),
            json_str(kind.cwe()),
        ));
    }

    out.push_str("\n          ]\n        }\n      },\n      \"results\": [");

    for (idx, f) in report.findings.iter().enumerate() {
        if idx > 0 {
            out.push(',');
        }
        out.push_str("\n        {\n");
        out.push_str(&format!(
            "          \"ruleId\": {},\n          \"level\": {},\n          \"message\": {{ \"text\": {} }},\n          \"properties\": {{ \"cwe\": {}, \"layer\": {}, \"ruleTag\": {} }},\n          \"locations\": [\n            {{\n              \"physicalLocation\": {{\n                \"artifactLocation\": {{ \"uri\": {} }},\n                \"region\": {{ \"startLine\": {} }}\n              }}\n            }}\n          ]\n        }}",
            json_str(f.rule_id()),
            json_str(f.severity().sarif_level()),
            json_str(&format!("[{}] {}", f.cwe(), f.certificate.message)),
            json_str(f.cwe()),
            json_str(f.layer().as_str()),
            json_str(&f.certificate.rule_tag),
            json_str(&f.file),
            f.line.max(1),
        ));
    }

    if !report.findings.is_empty() {
        out.push('\n');
    }
    out.push_str("      ]\n    }\n  ]\n}\n");
    out
}

fn json_str(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}
