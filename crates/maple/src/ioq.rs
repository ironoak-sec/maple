//! Bridge for optional user-supplied `.ioq` declarative Ironoak IR query/taint rule packs.
//!
//! Evaluates `.ioq` files via `ironoak_ir::eval_dsl` over the already-parsed
//! [`ironoak_ir::WorkspaceIr`] and maps results into Maple [`Finding`] records.

use std::collections::HashMap;
use std::fs;
use std::path::PathBuf;

use ironoak_ir::{EvalReport, MatchRow, Span, WorkspaceIr, eval_dsl};

use crate::engine::extract_snippet;
use crate::{Confidence, Finding, Location, RulePack, Severity, TaintStepRecord};

/// Evaluates all configured `.ioq` rule files and inline `.ioq` rule strings over `workspace`.
pub fn evaluate_ioq_rules(
    workspace: &WorkspaceIr,
    rule_paths: &[PathBuf],
    inline_rules: &[String],
    file_sources: &HashMap<&str, (&str, &[u32])>,
) -> Result<Vec<Finding>, String> {
    let mut findings = Vec::new();

    for path in rule_paths {
        let src = fs::read_to_string(path)
            .map_err(|e| format!("failed to read .ioq rules file '{}': {e}", path.display()))?;
        let reports = eval_dsl(workspace, &src)
            .map_err(|e| format!("failed to evaluate .ioq file '{}': {e}", path.display()))?;
        convert_reports(&reports, file_sources, &mut findings);
    }

    for (idx, src) in inline_rules.iter().enumerate() {
        let reports = eval_dsl(workspace, src)
            .map_err(|e| format!("failed to evaluate inline .ioq rule #{idx}: {e}"))?;
        convert_reports(&reports, file_sources, &mut findings);
    }

    Ok(findings)
}

fn convert_reports(
    reports: &[EvalReport],
    file_sources: &HashMap<&str, (&str, &[u32])>,
    out: &mut Vec<Finding>,
) {
    for report in reports {
        let severity = report
            .severity
            .map(Severity::from_dsl)
            .unwrap_or(Severity::Medium);
        let base_msg = report
            .message
            .as_deref()
            .filter(|m| !m.is_empty())
            .unwrap_or(&report.name);
        let cwe = extract_cwe(base_msg).unwrap_or_default();
        let rule_id = format!("ioq/{}", report.name);

        for row in &report.matches {
            out.push(row_to_finding(
                &rule_id,
                &report.name,
                &cwe,
                severity,
                base_msg,
                row,
                file_sources,
            ));
        }
    }
}

fn row_to_finding(
    rule_id: &str,
    rule_name: &str,
    cwe: &str,
    severity: Severity,
    base_msg: &str,
    row: &MatchRow,
    file_sources: &HashMap<&str, (&str, &[u32])>,
) -> Finding {
    let loc = span_to_location(&row.path, row.span);
    let snippet = file_sources
        .get(row.path.as_str())
        .map(|(src, offsets)| extract_snippet(src, offsets, loc.start_line))
        .unwrap_or_default();

    let trace: Vec<TaintStepRecord> = row
        .trace
        .iter()
        .map(|step| {
            let step_loc = span_to_location(&row.path, step.span);
            let step_snip = file_sources
                .get(row.path.as_str())
                .map(|(src, offsets)| extract_snippet(src, offsets, step_loc.start_line))
                .filter(|s| !s.is_empty());
            TaintStepRecord {
                location: step_loc,
                message: if step.description.is_empty() {
                    format!("tainted value `{}`", step.variable)
                } else {
                    format!("{}: `{}`", step.description, step.variable)
                },
                snippet: step_snip,
            }
        })
        .collect();

    let mut message = base_msg.to_string();
    if !row.fields.is_empty() && !row.trace.is_empty() {
        // Keep base message crisp for flow rules; trace carries step details.
    } else if !row.fields.is_empty() {
        let details: Vec<String> = row
            .fields
            .iter()
            .filter(|(_, v)| !v.is_empty())
            .take(3)
            .map(|(k, v)| format!("{k}={v}"))
            .collect();
        if !details.is_empty() {
            message = format!("{base_msg} ({})", details.join(", "));
        }
    }

    Finding {
        rule_id: rule_id.to_string(),
        rule_name: rule_name.to_string(),
        cwe: cwe.to_string(),
        severity,
        confidence: Confidence::Medium,
        pack: RulePack::Ioq,
        language: row.language,
        location: loc,
        message,
        remediation: "Review and remediate the matched custom .ioq security policy violation."
            .to_string(),
        snippet,
        trace,
    }
}

fn span_to_location(path: &str, span: Span) -> Location {
    Location {
        path: path.to_string(),
        start_line: span.start_line.max(1),
        start_col: span.start_col.max(1),
        end_line: span.end_line.max(span.start_line.max(1)),
        end_col: span.end_col.max(1),
        start_byte: span.start_byte,
        end_byte: span.end_byte,
    }
}

/// Extracts an explicit `CWE-NNN` identifier if present in a rule message.
fn extract_cwe(text: &str) -> Option<String> {
    let bytes = text.as_bytes();
    let mut i = 0;
    while i + 4 < bytes.len() {
        if (bytes[i] == b'C' || bytes[i] == b'c')
            && (bytes[i + 1] == b'W' || bytes[i + 1] == b'w')
            && (bytes[i + 2] == b'E' || bytes[i + 2] == b'e')
            && bytes[i + 3] == b'-'
        {
            let start = i + 4;
            let mut end = start;
            while end < bytes.len() && bytes[end].is_ascii_digit() {
                end += 1;
            }
            if end > start {
                return Some(format!("CWE-{}", &text[start..end]));
            }
        }
        i += 1;
    }
    None
}
