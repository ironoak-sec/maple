//! **Maple** — Zero-dependency polyglot SAST engine powered by Ironoak.
//!
//! Maple combines Ironoak's hand-written assembly CST engine (23 built-in languages)
//! with `ironoak-ir`'s Unified Semantic IR, per-function CFG/taint engine, and `.ioq`
//! rule DSL to deliver fast, high-precision security scanning with native SARIF 2.1.0 output.

pub mod engine;
pub mod rules;
pub mod sarif;

use std::fmt;

pub use engine::{ScanConfig, ScanReport, ScanStats, Scanner};
pub use rules::{RulePack, builtin_rules};

/// Maple package version string.
pub const VERSION: &str = env!("CARGO_PKG_VERSION");

/// Normalized finding severity aligned with SARIF 2.1.0 levels.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Severity {
    Info,
    Low,
    Medium,
    High,
    Critical,
}

impl Severity {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Info => "info",
            Self::Low => "low",
            Self::Medium => "medium",
            Self::High => "high",
            Self::Critical => "critical",
        }
    }

    pub const fn sarif_level(self) -> &'static str {
        match self {
            Self::Info => "note",
            Self::Low | Self::Medium => "warning",
            Self::High | Self::Critical => "error",
        }
    }

    pub const fn sarif_security_score(self) -> &'static str {
        match self {
            Self::Info => "1.0",
            Self::Low => "3.5",
            Self::Medium => "6.0",
            Self::High => "8.0",
            Self::Critical => "9.5",
        }
    }

    pub fn parse(s: &str) -> Option<Self> {
        match s.trim().to_ascii_lowercase().as_str() {
            "info" | "note" => Some(Self::Info),
            "low" => Some(Self::Low),
            "medium" | "med" | "warn" | "warning" => Some(Self::Medium),
            "high" | "error" => Some(Self::High),
            "critical" | "crit" => Some(Self::Critical),
            _ => None,
        }
    }
}

impl fmt::Display for Severity {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Detection confidence level for precision filtering.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Confidence {
    Low,
    Medium,
    High,
}

impl Confidence {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Low => "low",
            Self::Medium => "medium",
            Self::High => "high",
        }
    }
}

/// Static metadata for a Maple detection rule.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RuleMeta {
    pub id: String,
    pub name: String,
    pub short_description: String,
    pub help: String,
    pub severity: Severity,
    pub confidence: Confidence,
    pub cwes: Vec<String>,
    pub languages: Vec<String>,
    pub pack: RulePack,
}

/// Exact 1-based source location for a finding or taint step.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Location {
    pub path: String,
    pub start_line: u32,
    pub start_col: u32,
    pub end_line: u32,
    pub end_col: u32,
}

impl Location {
    pub fn from_line(path: impl Into<String>, line: u32) -> Self {
        let line = line.max(1);
        Self {
            path: path.into(),
            start_line: line,
            start_col: 1,
            end_line: line,
            end_col: 1,
        }
    }

    pub fn from_span(path: impl Into<String>, span: ironoak_ir::Span) -> Self {
        Self {
            path: path.into(),
            start_line: span.start_line.max(1),
            start_col: span.start_col.max(1),
            end_line: span.end_line.max(span.start_line.max(1)),
            end_col: span.end_col.max(1),
        }
    }
}

/// One intermediate hop in a dataflow / taint trace.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TaintStepRecord {
    pub location: Location,
    pub message: String,
}

/// A single security finding produced by Maple.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Finding {
    pub rule_id: String,
    pub rule_name: String,
    pub message: String,
    pub severity: Severity,
    pub confidence: Confidence,
    pub cwes: Vec<String>,
    pub language: String,
    pub location: Location,
    pub snippet: Option<String>,
    pub trace: Vec<TaintStepRecord>,
}
