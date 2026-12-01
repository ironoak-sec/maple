//! Zero-dependency SARIF 2.1.0, JSON, and human-readable terminal formatters.

use std::collections::BTreeMap;
use std::fmt::Write as _;

use crate::{Finding, Location, RuleMeta, ScanReport, Severity, VERSION, builtin_rules};

/// Renders a [`ScanReport`] as standards-compliant SARIF 2.1.0 JSON.
///
/// Includes:
/// - `tool.driver.rules` with `CWE-XXX` and `external/cwe/cwe-xxx` tags plus `security-severity`
/// - `results` with exact 1-based `physicalLocation.region` coordinates & snippets
/// - `codeFlows` / `threadFlows` for intra- and inter-procedural taint traces
pub fn format_sarif(report: &ScanReport) -> String {
    let catalog: BTreeMap<&'static str, RuleMeta> =
        builtin_rules().into_iter().map(|r| (r.id, r)).collect();

    // Collect distinct rule descriptors referenced in findings (sorted deterministically).
    let mut active_rules: BTreeMap<&str, (&Finding, Option<&RuleMeta>)> = BTreeMap::new();
    for f in &report.findings {
        active_rules
            .entry(f.rule_id.as_str())
            .or_insert_with(|| (f, catalog.get(f.rule_id.as_str())));
    }

    let mut out = String::with_capacity(4096 + report.findings.len() * 512);
    out.push_str("{\n");
    out.push_str("  \"$schema\": \"https://json.schemastore.org/sarif-2.1.0.json\",\n");
    out.push_str("  \"version\": \"2.1.0\",\n");
    out.push_str("  \"runs\": [\n");
    out.push_str("    {\n");
    out.push_str("      \"tool\": {\n");
    out.push_str("        \"driver\": {\n");
    out.push_str("          \"name\": \"Maple\",\n");
    out.push_str("          \"version\": ");
    push_json_str(&mut out, VERSION);
    out.push_str(",\n");
    out.push_str("          \"informationUri\": \"https://github.com/ironoak-sec/maple\",\n");
    out.push_str("          \"rules\": [");

    for (idx, (rule_id, (sample, meta))) in active_rules.iter().enumerate() {
        if idx > 0 {
            out.push(',');
        }
        out.push_str("\n            {\n");
        out.push_str("              \"id\": ");
        push_json_str(&mut out, rule_id);
        out.push_str(",\n");

        let name = meta.map(|m| m.name).unwrap_or(sample.rule_name.as_str());
        let desc = meta
            .map(|m| m.description)
            .unwrap_or(sample.message.as_str());
        let help = meta
            .map(|m| m.remediation)
            .unwrap_or(sample.remediation.as_str());
        let sev = meta.map(|m| m.severity).unwrap_or(sample.severity);
        let cwe = meta.map(|m| m.cwe).unwrap_or(sample.cwe.as_str());
        let pack = meta.map(|m| m.pack).unwrap_or(sample.pack);

        out.push_str("              \"name\": ");
        push_json_str(&mut out, name);
        out.push_str(",\n");

        out.push_str("              \"shortDescription\": { \"text\": ");
        push_json_str(&mut out, name);
        out.push_str(" },\n");

        out.push_str("              \"fullDescription\": { \"text\": ");
        push_json_str(&mut out, desc);
        out.push_str(" },\n");

        out.push_str("              \"help\": { \"text\": ");
        push_json_str(&mut out, help);
        out.push_str(" },\n");

        out.push_str("              \"defaultConfiguration\": { \"level\": ");
        push_json_str(&mut out, sev.sarif_level());
        out.push_str(" },\n");

        out.push_str("              \"properties\": {\n");
        out.push_str("                \"security-severity\": ");
        push_json_str(&mut out, sev.security_severity_score());
        out.push_str(",\n");
        out.push_str("                \"precision\": \"high\",\n");
        out.push_str("                \"tags\": [\"security\", ");
        push_json_str(&mut out, pack.as_str());
        if let Some((upper_cwe, ext_tag)) = cwe_tags(cwe) {
            out.push_str(", ");
            push_json_str(&mut out, &upper_cwe);
            out.push_str(", ");
            push_json_str(&mut out, &ext_tag);
        }
        out.push_str("]\n");
        out.push_str("              }\n");
        out.push_str("            }");
    }

    if !active_rules.is_empty() {
        out.push_str("\n          ");
    }
    out.push_str("]\n");
    out.push_str("        }\n");
    out.push_str("      },\n");

    // Results array
    out.push_str("      \"results\": [");
    for (idx, f) in report.findings.iter().enumerate() {
        if idx > 0 {
            out.push(',');
        }
        out.push_str("\n        {\n");
        out.push_str("          \"ruleId\": ");
        push_json_str(&mut out, &f.rule_id);
        out.push_str(",\n");
        out.push_str("          \"level\": ");
        push_json_str(&mut out, f.severity.sarif_level());
        out.push_str(",\n");
        out.push_str("          \"message\": { \"text\": ");
        push_json_str(&mut out, &f.message);
        out.push_str(" },\n");

        // Primary physical location
        out.push_str("          \"locations\": [\n");
        out.push_str("            {\n");
        out.push_str("              \"physicalLocation\": ");
        push_sarif_physical_location(&mut out, &f.location, Some(f.snippet.as_str()), 14);
        out.push('\n');
        out.push_str("            }\n");
        out.push_str("          ],\n");

        // Taint codeFlows (when trace is present)
        if !f.trace.is_empty() {
            out.push_str("          \"codeFlows\": [\n");
            out.push_str("            {\n");
            out.push_str("              \"threadFlows\": [\n");
            out.push_str("                {\n");
            out.push_str("                  \"locations\": [");
            for (step_idx, step) in f.trace.iter().enumerate() {
                if step_idx > 0 {
                    out.push(',');
                }
                out.push_str("\n                    {\n");
                out.push_str("                      \"location\": {\n");
                out.push_str("                        \"physicalLocation\": ");
                push_sarif_physical_location(&mut out, &step.location, step.snippet.as_deref(), 24);
                out.push_str(",\n");
                out.push_str("                        \"message\": { \"text\": ");
                push_json_str(&mut out, &step.message);
                out.push_str(" }\n");
                out.push_str("                      }\n");
                out.push_str("                    }");
            }
            out.push_str("\n                  ]\n");
            out.push_str("                }\n");
            out.push_str("              ]\n");
            out.push_str("            }\n");
            out.push_str("          ],\n");
        }

        // Result properties
        out.push_str("          \"properties\": {\n");
        out.push_str("            \"severity\": ");
        push_json_str(&mut out, f.severity.as_str());
        out.push_str(",\n");
        out.push_str("            \"confidence\": ");
        push_json_str(&mut out, f.confidence.as_str());
        out.push_str(",\n");
        out.push_str("            \"pack\": ");
        push_json_str(&mut out, f.pack.as_str());
        out.push_str(",\n");
        out.push_str("            \"language\": ");
        push_json_str(&mut out, f.language);
        if let Some((upper_cwe, ext_tag)) = cwe_tags(&f.cwe) {
            out.push_str(",\n");
            out.push_str("            \"cwe\": ");
            push_json_str(&mut out, &upper_cwe);
            out.push_str(",\n");
            out.push_str("            \"tags\": [");
            push_json_str(&mut out, &upper_cwe);
            out.push_str(", ");
            push_json_str(&mut out, &ext_tag);
            out.push(']');
        }
        out.push_str("\n          }\n");
        out.push_str("        }");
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

/// Renders a [`ScanReport`] as structured JSON.
pub fn format_json(report: &ScanReport) -> String {
    let mut out = String::with_capacity(2048 + report.findings.len() * 384);
    out.push_str("{\n");
    out.push_str("  \"tool\": \"maple\",\n");
    out.push_str("  \"version\": ");
    push_json_str(&mut out, VERSION);
    out.push_str(",\n");
    out.push_str("  \"target\": ");
    push_json_str(&mut out, &report.target);
    out.push_str(",\n");

    // Stats
    let s = &report.stats;
    out.push_str("  \"stats\": {\n");
    let _ = writeln!(out, "    \"files_scanned\": {},", s.files_scanned);
    let _ = writeln!(out, "    \"files_parsed\": {},", s.files_parsed);
    let _ = writeln!(out, "    \"parse_errors\": {},", s.parse_errors);
    let _ = writeln!(out, "    \"functions_analyzed\": {},", s.functions_analyzed);
    let _ = writeln!(out, "    \"cross_file_edges\": {},", s.cross_file_edges);
    let _ = writeln!(out, "    \"secondary_verified\": {},", s.secondary_verified);
    let _ = writeln!(
        out,
        "    \"secondary_suppressed\": {},",
        s.secondary_suppressed
    );
    let _ = writeln!(out, "    \"bytes_scanned\": {},", s.bytes_scanned);
    let _ = writeln!(out, "    \"elapsed_ms\": {},", s.elapsed_ms);
    out.push_str("    \"languages\": {");
    for (i, (lang, count)) in s.language_counts.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        push_json_str(&mut out, lang);
        let _ = write!(out, ": {count}");
    }
    out.push_str("}\n");
    out.push_str("  },\n");

    // Findings
    out.push_str("  \"findings\": [");
    for (idx, f) in report.findings.iter().enumerate() {
        if idx > 0 {
            out.push(',');
        }
        out.push_str("\n    {\n");
        out.push_str("      \"rule_id\": ");
        push_json_str(&mut out, &f.rule_id);
        out.push_str(",\n");
        out.push_str("      \"rule_name\": ");
        push_json_str(&mut out, &f.rule_name);
        out.push_str(",\n");
        out.push_str("      \"cwe\": ");
        push_json_str(&mut out, &f.cwe);
        out.push_str(",\n");
        out.push_str("      \"severity\": ");
        push_json_str(&mut out, f.severity.as_str());
        out.push_str(",\n");
        out.push_str("      \"confidence\": ");
        push_json_str(&mut out, f.confidence.as_str());
        out.push_str(",\n");
        out.push_str("      \"pack\": ");
        push_json_str(&mut out, f.pack.as_str());
        out.push_str(",\n");
        out.push_str("      \"language\": ");
        push_json_str(&mut out, f.language);
        out.push_str(",\n");
        out.push_str("      \"location\": {\n");
        out.push_str("        \"path\": ");
        push_json_str(&mut out, &f.location.path);
        out.push_str(",\n");
        let _ = writeln!(out, "        \"start_line\": {},", f.location.start_line);
        let _ = writeln!(out, "        \"start_col\": {},", f.location.start_col);
        let _ = writeln!(out, "        \"end_line\": {},", f.location.end_line);
        let _ = writeln!(out, "        \"end_col\": {}", f.location.end_col);
        out.push_str("      },\n");
        out.push_str("      \"message\": ");
        push_json_str(&mut out, &f.message);
        out.push_str(",\n");
        out.push_str("      \"remediation\": ");
        push_json_str(&mut out, &f.remediation);
        out.push_str(",\n");
        out.push_str("      \"snippet\": ");
        push_json_str(&mut out, &f.snippet);
        out.push_str(",\n");
        out.push_str("      \"trace\": [");
        for (ti, step) in f.trace.iter().enumerate() {
            if ti > 0 {
                out.push(',');
            }
            out.push_str("\n        {\n");
            out.push_str("          \"path\": ");
            push_json_str(&mut out, &step.location.path);
            out.push_str(",\n");
            let _ = writeln!(out, "          \"line\": {},", step.location.start_line);
            let _ = writeln!(out, "          \"col\": {},", step.location.start_col);
            out.push_str("          \"message\": ");
            push_json_str(&mut out, &step.message);
            out.push_str("\n        }");
        }
        if !f.trace.is_empty() {
            out.push_str("\n      ");
        }
        out.push_str("]\n");
        out.push_str("    }");
    }
    if !report.findings.is_empty() {
        out.push_str("\n  ");
    }
    out.push_str("]\n");
    out.push_str("}\n");
    out
}

/// Renders a [`ScanReport`] as readable terminal diagnostics.
pub fn format_text(report: &ScanReport) -> String {
    let mut out = String::new();
    let _ = writeln!(
        out,
        "Maple v{VERSION} — scanned {} ({} files, {} functions, {} cross-file edges, {} ms)",
        report.target,
        report.stats.files_scanned,
        report.stats.functions_analyzed,
        report.stats.cross_file_edges,
        report.stats.elapsed_ms,
    );

    if report.findings.is_empty() {
        out.push_str("\nNo security findings detected.\n");
        return out;
    }

    let mut counts = [0usize; 5];
    for f in &report.findings {
        match f.severity {
            Severity::Critical => counts[0] += 1,
            Severity::High => counts[1] += 1,
            Severity::Medium => counts[2] += 1,
            Severity::Low => counts[3] += 1,
            Severity::Info => counts[4] += 1,
        }
    }
    let _ = writeln!(
        out,
        "Found {} issue(s): {} critical, {} high, {} medium, {} low, {} info\n",
        report.findings.len(),
        counts[0],
        counts[1],
        counts[2],
        counts[3],
        counts[4],
    );

    for f in &report.findings {
        let cwe_part = if f.cwe.is_empty() {
            String::new()
        } else {
            format!(" [{}]", f.cwe)
        };
        let _ = writeln!(
            out,
            "[{}] {}{} ({}:{})",
            f.severity.as_str(),
            f.rule_id,
            cwe_part,
            f.location.path,
            f.location.start_line,
        );
        let _ = writeln!(out, "  {}", f.message);
        if !f.snippet.is_empty() {
            let _ = writeln!(out, "  | {}: {}", f.location.start_line, f.snippet);
        }
        for (i, step) in f.trace.iter().enumerate() {
            let _ = writeln!(
                out,
                "  trace[{}] {}:{}:{} — {}",
                i + 1,
                step.location.path,
                step.location.start_line,
                step.location.start_col,
                step.message,
            );
        }
        out.push('\n');
    }

    out
}

// -----------------------------------------------------------------------------
// Internal JSON & SARIF Helpers
// -----------------------------------------------------------------------------

fn push_sarif_physical_location(
    out: &mut String,
    loc: &Location,
    snippet: Option<&str>,
    indent: usize,
) {
    let pad = " ".repeat(indent);
    let pad2 = " ".repeat(indent + 2);
    let pad4 = " ".repeat(indent + 4);

    out.push_str("{\n");
    let _ = write!(out, "{pad2}\"artifactLocation\": {{ \"uri\": ");
    push_json_str(out, &loc.path);
    out.push_str(" },\n");
    let _ = writeln!(out, "{pad2}\"region\": {{");
    let _ = writeln!(out, "{pad4}\"startLine\": {},", loc.start_line.max(1));
    let _ = writeln!(out, "{pad4}\"startColumn\": {},", loc.start_col.max(1));
    let _ = writeln!(
        out,
        "{pad4}\"endLine\": {},",
        loc.end_line.max(loc.start_line.max(1))
    );
    let has_snippet = snippet.is_some_and(|s| !s.is_empty());
    let _ = write!(out, "{pad4}\"endColumn\": {}", loc.end_col.max(1));
    if let Some(s) = snippet
        && has_snippet
    {
        out.push_str(",\n");
        let _ = write!(out, "{pad4}\"snippet\": {{ \"text\": ");
        push_json_str(out, s);
        out.push_str(" }\n");
    } else {
        out.push('\n');
    }
    let _ = writeln!(out, "{pad2}}}");
    let _ = write!(out, "{pad}}}");
}

/// Returns `(CWE-89, external/cwe/cwe-89)` if `cwe` is a valid CWE tag.
fn cwe_tags(cwe: &str) -> Option<(String, String)> {
    let trimmed = cwe.trim();
    if trimmed.is_empty() {
        return None;
    }
    let upper = trimmed.to_ascii_uppercase();
    let lower = trimmed.to_ascii_lowercase();
    if upper.starts_with("CWE-") && upper[4..].bytes().all(|b| b.is_ascii_digit()) {
        Some((upper, format!("external/cwe/{lower}")))
    } else {
        None
    }
}

/// Escapes and appends `s` as a valid RFC 8259 JSON string literal.
pub fn push_json_str(out: &mut String, s: &str) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\u{08}' => out.push_str("\\b"),
            '\u{0C}' => out.push_str("\\f"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
}
