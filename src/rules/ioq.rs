//! Bridge for running custom Ironoak IR Query & Rule DSL (`.ioq`) files inside Maple.

use ironoak_ir::{Severity as IrSeverity, WorkspaceIr, eval_dsl};

use crate::{Confidence, Finding, Location, RuleMeta, RulePack, Severity, TaintStepRecord};

/// Evaluates an `.ioq` rule program over the lowered [`WorkspaceIr`] and converts matches
/// into Maple [`Finding`]s and [`RuleMeta`] entries.
pub fn evaluate_ioq_rules(
    workspace: &WorkspaceIr,
    dsl_source: &str,
) -> Result<(Vec<RuleMeta>, Vec<Finding>), String> {
    let reports = eval_dsl(workspace, dsl_source).map_err(|e| e.to_string())?;
    let mut metas = Vec::new();
    let mut findings = Vec::new();

    for report in reports {
        if !report.is_rule {
            continue;
        }
        let severity = map_severity(report.severity);
        let rule_id = format!("MAPLE-IOQ-{}", report.name);
        let msg = report
            .message
            .clone()
            .unwrap_or_else(|| format!("Custom .ioq rule `{}` matched", report.name));
        let cwes = extract_cwes_from_text(&msg);

        metas.push(RuleMeta {
            id: rule_id.clone(),
            name: report.name.clone(),
            short_description: msg.clone(),
            help: format!("Custom Ironoak .ioq rule `{}`: {}", report.name, msg),
            severity,
            confidence: Confidence::High,
            cwes: cwes.clone(),
            languages: vec!["polyglot".to_string()],
            pack: RulePack::CustomIoq,
        });

        for row in report.matches {
            let trace = row
                .trace
                .iter()
                .map(|step| TaintStepRecord {
                    location: Location::from_span(row.path.clone(), step.span),
                    message: step.description.clone(),
                })
                .collect();

            findings.push(Finding {
                rule_id: rule_id.clone(),
                rule_name: report.name.clone(),
                message: msg.clone(),
                severity,
                confidence: Confidence::High,
                cwes: cwes.clone(),
                language: row.language.to_string(),
                location: Location::from_span(row.path, row.span),
                snippet: None,
                trace,
            });
        }
    }

    Ok((metas, findings))
}

fn map_severity(sev: Option<IrSeverity>) -> Severity {
    match sev {
        Some(IrSeverity::Info) => Severity::Info,
        Some(IrSeverity::Low) => Severity::Low,
        Some(IrSeverity::Medium) | None => Severity::Medium,
        Some(IrSeverity::High) => Severity::High,
        Some(IrSeverity::Critical) => Severity::Critical,
    }
}

fn extract_cwes_from_text(text: &str) -> Vec<String> {
    let mut out = Vec::new();
    let bytes = text.as_bytes();
    let mut i = 0;
    while i + 4 < bytes.len() {
        if bytes[i..i + 4].eq_ignore_ascii_case(b"cwe-") {
            let start = i + 4;
            let mut end = start;
            while end < bytes.len() && bytes[end].is_ascii_digit() {
                end += 1;
            }
            if end > start {
                let cwe = format!("CWE-{}", &text[start..end]);
                if !out.contains(&cwe) {
                    out.push(cwe);
                }
                i = end;
                continue;
            }
        }
        i += 1;
    }
    out
}
