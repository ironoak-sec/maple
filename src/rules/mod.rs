//! Modular Maple rule registry and rule pack definitions.

pub mod aws_cdk;
pub mod dockerfile;
pub mod ioq;
pub mod sast;

use ironoak::Tree;
use ironoak_ir::FileIr;

use crate::{Finding, RuleMeta};

/// Logical grouping of Maple security rules.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RulePack {
    AppSast,
    AwsCdk,
    Dockerfile,
    CustomIoq,
}

impl RulePack {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::AppSast => "sast",
            Self::AwsCdk => "aws-cdk",
            Self::Dockerfile => "dockerfile",
            Self::CustomIoq => "ioq",
        }
    }

    pub fn parse(s: &str) -> Option<Self> {
        match s.trim().to_ascii_lowercase().as_str() {
            "sast" | "app" | "app-sast" => Some(Self::AppSast),
            "aws-cdk" | "cdk" | "aws_cdk" => Some(Self::AwsCdk),
            "dockerfile" | "docker" | "container" => Some(Self::Dockerfile),
            "ioq" | "custom" => Some(Self::CustomIoq),
            _ => None,
        }
    }
}

/// Per-file analysis bundle combining raw source, Ironoak CST, and lowered Semantic IR.
pub struct FileContext<'a> {
    pub rel_path: &'a str,
    pub language: &'static str,
    pub source: &'a str,
    pub tree: &'a Tree<'a>,
    pub ir: &'a FileIr,
}

impl<'a> FileContext<'a> {
    /// Extracts a trimmed single-line snippet for a 1-based line number.
    pub fn line_snippet(&self, line: u32) -> Option<String> {
        let idx = line.saturating_sub(1) as usize;
        self.source
            .lines()
            .nth(idx)
            .map(|l| l.trim().chars().take(160).collect())
    }
}

/// Returns metadata for all built-in Maple rules.
pub fn builtin_rules() -> Vec<RuleMeta> {
    let mut rules = Vec::new();
    rules.extend(sast::rules());
    rules.extend(aws_cdk::rules());
    rules.extend(dockerfile::rules());
    rules
}

/// Runs all enabled built-in rule packs against a single parsed & lowered file.
pub fn analyze_file(ctx: &FileContext<'_>, enabled_packs: &[RulePack]) -> Vec<Finding> {
    let mut findings = Vec::new();

    if enabled_packs.contains(&RulePack::Dockerfile) && ctx.language == "dockerfile" {
        findings.extend(dockerfile::analyze(ctx));
    }

    if enabled_packs.contains(&RulePack::AwsCdk)
        && matches!(ctx.language, "typescript" | "javascript" | "python")
    {
        findings.extend(aws_cdk::analyze(ctx));
    }

    if enabled_packs.contains(&RulePack::AppSast) {
        findings.extend(sast::analyze(ctx));
    }

    findings
}
