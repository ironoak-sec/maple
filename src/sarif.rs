//! Zero-dependency SARIF 2.1.0, JSON, and human-readable text formatters.

use std::collections::BTreeMap;
use std::fmt::Write;

use crate::{Finding, RuleMeta, ScanReport, VERSION};

const SARIF_SCHEMA: &str = "https://json.schemastore.org/sarif-2.1.0.json";
const INFORMATION_URI: &str = "https://github.com/ironoak-sec/maple";

/// Formats a [`ScanReport`] as a spec-compliant SARIF 2.1.0 JSON document.
pub fn to_sarif(report: &ScanReport) -> String {
    let mut rules_by_id: BTreeMap<&str, &RuleMeta> = BTreeMap::new();
    for meta in &report.rules {
        rules_by_id.insert(meta.id.as_str(), meta);
    }

    // Collect rule definitions for all rules that fired (plus any custom rules that fired).
    let mut active_rule_ids: BTreeMap<&str, Option<&RuleMeta>> = BTreeMap::new();
    for f in &report.findings {
        active_rule_ids
            .entry(f.rule_id.as_str())
            .or_insert_with(|| rules_by_id.get(f.rule_id.as_str()).copied());
    }

    let mut out = String::with_capacity(2048 + report.findings.len() * 512);
    out.push_str("{\n");
    let _ = writeln!(out, "  \"$schema\": \"{}\",", escape_json(SARIF_SCHEMA));
    out.push_str("  \"version\": \"2.1.0\",\n");
    out.push_str("  \"runs\": [\n");
    out.push_str("    {\n");
    out.push_str("      \"tool\": {\n");
    out.push_str("        \"driver\": {\n");
    out.push_str("          \"name\": \"Maple\",\n");
    let _ = writeln!(out, "          \"version\": \"{}\",", escape_json(VERSION));
    let _ = writeln!(
        out,
        "          \"informationUri\": \"{}\",",
        escape_json(INFORMATION_URI)
    );
    out.push_str("          \"rules\": [");

    for (idx, (rid, meta_opt)) in active_rule_ids.iter().enumerate() {
        if idx > 0 {
            out.push(',');
        }
        out.push('\n');
        if let Some(meta) = meta_opt {
            write_sarif_rule(&mut out, meta);
        } else if let Some(sample) = report.findings.iter().find(|f| f.rule_id == *rid) {
            let synthetic = RuleMeta {
                id: sample.rule_id.clone(),
                name: sample.rule_name.clone(),
                short_description: sample.message.clone(),
                help: sample.message.clone(),
                severity: sample.severity,
                confidence: sample.confidence,
                cwes: sample.cwes.clone(),
                languages: vec![sample.language.clone()],
                pack: crate::RulePack::CustomIoq,
            };
            write_sarif_rule(&mut out, &synthetic);
        }
    }
    if !active_rule_ids.is_empty() {
        out.push_str("\n          ");
    }
    out.push_str("]\n");
    out.push_str("        }\n");
    out.push_str("      },\n");
    out.push_str("      \"results\": [");

    for (idx, finding) in report.findings.iter().enumerate() {
        if idx > 0 {
            out.push(',');
        }
        out.push('\n');
        write_sarif_result(&mut out, finding);
    }
    if !report.findings.is_empty() {
        out.push_str("\n      ");
    }
    out.push_str("]\n");
    out.push_str("    }\n");
    out.push_str("  ]\n");
    out.push_str("}\n");
    out
}

fn write_sarif_rule(out: &mut String, meta: &RuleMeta) {
    out.push_str("            {\n");
    let _ = writeln!(out, "              \"id\": \"{}\",", escape_json(&meta.id));
    let _ = writeln!(
        out,
        "              \"name\": \"{}\",",
        escape_json(&meta.name)
    );
    let _ = writeln!(
        out,
        "              \"shortDescription\": {{ \"text\": \"{}\" }},",
        escape_json(&meta.short_description)
    );
    let _ = writeln!(
        out,
        "              \"help\": {{ \"text\": \"{}\" }},",
        escape_json(&meta.help)
    );
    let _ = writeln!(
        out,
        "              \"defaultConfiguration\": {{ \"level\": \"{}\" }},",
        meta.severity.sarif_level()
    );
    out.push_str("              \"properties\": {\n");
    let _ = writeln!(
        out,
        "                \"security-severity\": \"{}\",",
        meta.severity.sarif_security_score()
    );
    let _ = writeln!(
        out,
        "                \"precision\": \"{}\",",
        meta.confidence.as_str()
    );
    out.push_str("                \"tags\": [\"security\"");
    for cwe in &meta.cwes {
        let norm = normalize_cwe_tag(cwe);
        let _ = write!(out, ", \"{}\", \"external/cwe/{}\"", cwe, norm);
    }
    out.push_str("]\n");
    out.push_str("              }\n");
    out.push_str("            }");
}

fn write_sarif_result(out: &mut String, f: &Finding) {
    out.push_str("        {\n");
    let _ = writeln!(
        out,
        "          \"ruleId\": \"{}\",",
        escape_json(&f.rule_id)
    );
    let _ = writeln!(
        out,
        "          \"level\": \"{}\",",
        f.severity.sarif_level()
    );
    let _ = writeln!(
        out,
        "          \"message\": {{ \"text\": \"{}\" }},",
        escape_json(&f.message)
    );
    out.push_str("          \"locations\": [\n");
    out.push_str("            {\n");
    out.push_str("              \"physicalLocation\": {\n");
    let _ = writeln!(
        out,
        "                \"artifactLocation\": {{ \"uri\": \"{}\" }},",
        escape_json(&normalize_uri(&f.location.path))
    );
    out.push_str("                \"region\": {\n");
    let _ = writeln!(
        out,
        "                  \"startLine\": {},",
        f.location.start_line.max(1)
    );
    let _ = writeln!(
        out,
        "                  \"startColumn\": {},",
        f.location.start_col.max(1)
    );
    let _ = writeln!(
        out,
        "                  \"endLine\": {},",
        f.location.end_line.max(f.location.start_line.max(1))
    );
    let _ = write!(
        out,
        "                  \"endColumn\": {}",
        f.location.end_col.max(1)
    );
    if let Some(ref snip) = f.snippet {
        out.push_str(",\n");
        let _ = write!(
            out,
            "                  \"snippet\": {{ \"text\": \"{}\" }}",
            escape_json(snip)
        );
    }
    out.push_str("\n                }\n");
    out.push_str("              }\n");
    out.push_str("            }\n");
    out.push_str("          ],\n");

    if !f.trace.is_empty() {
        out.push_str("          \"codeFlows\": [\n");
        out.push_str("            {\n");
        out.push_str("              \"threadFlows\": [\n");
        out.push_str("                {\n");
        out.push_str("                  \"locations\": [");
        for (i, step) in f.trace.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            out.push_str("\n                    {\n");
            out.push_str("                      \"location\": {\n");
            out.push_str("                        \"physicalLocation\": {\n");
            let _ = writeln!(
                out,
                "                          \"artifactLocation\": {{ \"uri\": \"{}\" }},",
                escape_json(&normalize_uri(&step.location.path))
            );
            let _ = writeln!(
                out,
                "                          \"region\": {{ \"startLine\": {}, \"startColumn\": {} }}",
                step.location.start_line.max(1),
                step.location.start_col.max(1)
            );
            out.push_str("                        },\n");
            let _ = writeln!(
                out,
                "                        \"message\": {{ \"text\": \"{}\" }}",
                escape_json(&step.message)
            );
            out.push_str("                      }\n");
            out.push_str("                    }");
        }
        out.push_str("\n                  ]\n");
        out.push_str("                }\n");
        out.push_str("              ]\n");
        out.push_str("            }\n");
        out.push_str("          ],\n");
    }

    out.push_str("          \"properties\": {\n");
    let _ = writeln!(
        out,
        "            \"severity\": \"{}\",",
        f.severity.as_str()
    );
    let _ = writeln!(
        out,
        "            \"confidence\": \"{}\",",
        f.confidence.as_str()
    );
    let _ = writeln!(
        out,
        "            \"language\": \"{}\",",
        escape_json(&f.language)
    );
    out.push_str("            \"cwes\": [");
    for (i, cwe) in f.cwes.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        let _ = write!(out, "\"{}\"", escape_json(cwe));
    }
    out.push_str("]\n");
    out.push_str("          }\n");
    out.push_str("        }");
}

/// Formats a [`ScanReport`] as compact JSON for scripts and pipelines.
pub fn to_json(report: &ScanReport) -> String {
    let mut out = String::with_capacity(1024 + report.findings.len() * 256);
    out.push_str("{\n");
    let _ = writeln!(out, "  \"tool\": \"maple\",");
    let _ = writeln!(out, "  \"version\": \"{}\",", escape_json(VERSION));
    out.push_str("  \"stats\": {\n");
    let _ = writeln!(
        out,
        "    \"files_scanned\": {},",
        report.stats.files_scanned
    );
    let _ = writeln!(out, "    \"parse_errors\": {},", report.stats.parse_errors);
    let _ = writeln!(out, "    \"findings\": {},", report.findings.len());
    let _ = writeln!(out, "    \"elapsed_ms\": {}", report.stats.elapsed_ms);
    out.push_str("  },\n");
    out.push_str("  \"findings\": [");
    for (idx, f) in report.findings.iter().enumerate() {
        if idx > 0 {
            out.push(',');
        }
        out.push_str("\n    {\n");
        let _ = writeln!(out, "      \"rule_id\": \"{}\",", escape_json(&f.rule_id));
        let _ = writeln!(out, "      \"severity\": \"{}\",", f.severity.as_str());
        let _ = writeln!(out, "      \"confidence\": \"{}\",", f.confidence.as_str());
        let _ = writeln!(out, "      \"language\": \"{}\",", escape_json(&f.language));
        let _ = writeln!(
            out,
            "      \"path\": \"{}\",",
            escape_json(&normalize_uri(&f.location.path))
        );
        let _ = writeln!(out, "      \"line\": {},", f.location.start_line);
        let _ = writeln!(out, "      \"column\": {},", f.location.start_col);
        out.push_str("      \"cwes\": [");
        for (i, cwe) in f.cwes.iter().enumerate() {
            if i > 0 {
                out.push_str(", ");
            }
            let _ = write!(out, "\"{}\"", escape_json(cwe));
        }
        out.push_str("],\n");
        let _ = writeln!(out, "      \"message\": \"{}\"", escape_json(&f.message));
        out.push_str("    }");
    }
    if !report.findings.is_empty() {
        out.push_str("\n  ");
    }
    out.push_str("]\n");
    out.push_str("}\n");
    out
}

/// Formats a [`ScanReport`] as concise human-readable terminal diagnostics.
pub fn to_text(report: &ScanReport) -> String {
    let mut out = String::new();
    for f in &report.findings {
        let cwes = if f.cwes.is_empty() {
            String::new()
        } else {
            format!(" [{}]", f.cwes.join(", "))
        };
        let _ = writeln!(
            out,
            "{}:{}:{}: [{}] {}{}: {}",
            f.location.path,
            f.location.start_line,
            f.location.start_col,
            f.severity.as_str().to_ascii_uppercase(),
            f.rule_id,
            cwes,
            f.message
        );
        for step in &f.trace {
            let _ = writeln!(
                out,
                "    -> {}:{}: {}",
                step.location.path, step.location.start_line, step.message
            );
        }
    }
    let _ = writeln!(
        out,
        "\nMaple scanned {} file(s) in {} ms ({} finding(s)).",
        report.stats.files_scanned,
        report.stats.elapsed_ms,
        report.findings.len()
    );
    out
}

fn normalize_uri(path: &str) -> String {
    path.replace('\\', "/")
}

fn normalize_cwe_tag(cwe: &str) -> String {
    cwe.trim().to_ascii_lowercase()
}

pub(crate) fn escape_json(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out
}
