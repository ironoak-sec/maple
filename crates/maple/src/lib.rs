//! Maple — zero-dependency, assembly-powered polyglot SAST engine built on Ironoak.
//!
//! Orchestrates:
//! - Parallel polyglot CST parsing via `ironoak::parse_polyglot_map`
//! - Hand-written AArch64 NEON / x86_64 SSE2 assembly line indexing, SIMD byte
//!   prefiltering, 128-bit dual-lane CFG fixed-point solving, and transitive Kleene
//!   bit-matrix inter-procedural summary composition via `maple-runtime`
//! - Direct polyglot Ironoak CST -> Maple Micro-IR lowering and cross-file call-graph
//!   linking via `maple-lower`
//! - Secondary Ironoak assembly SQL/HTML/Bash sink AST verification and unified
//!   imperative + declarative IaC property-graph evaluation via `maple-verify`
//! - Optional declarative `.ioq` user rule evaluation via `ironoak-ir`

#![forbid(unsafe_code)]

pub mod engine;
pub mod ioq;
pub mod nn_discover;
pub mod nn_triage;
pub mod sarif;

pub use nn_discover::{DEFAULT_DISCOVER_THRESHOLD, NnDiscoverConfig, NnDiscoverStats};
pub use nn_triage::{NnTriageConfig, NnTriageStats};

use std::collections::BTreeMap;
use std::fmt;
use std::path::{Path, PathBuf};
use std::str::FromStr;

/// Current Maple engine version.
pub const VERSION: &str = env!("CARGO_PKG_VERSION");

/// Default directory names skipped during recursive filesystem traversal.
pub const DEFAULT_SKIP_DIRS: &[&str] = &[
    ".git",
    "target",
    "node_modules",
    "dataset",
    "artifacts",
    ".venv",
    "venv",
    "__pycache__",
    "dist",
    "build",
    ".next",
    ".terraform",
    "vendor",
];

/// Security finding severity ordered from lowest (`Info`) to highest (`Critical`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Severity {
    Info,
    Low,
    Medium,
    High,
    Critical,
}

impl Severity {
    /// Uppercase canonical label used in text and JSON output.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Critical => "CRITICAL",
            Self::High => "HIGH",
            Self::Medium => "MEDIUM",
            Self::Low => "LOW",
            Self::Info => "INFO",
        }
    }

    /// Lowercase label.
    pub const fn as_lower(self) -> &'static str {
        match self {
            Self::Critical => "critical",
            Self::High => "high",
            Self::Medium => "medium",
            Self::Low => "low",
            Self::Info => "info",
        }
    }

    /// SARIF 2.1.0 `level` string (`error`, `warning`, or `note`).
    pub const fn sarif_level(self) -> &'static str {
        match self {
            Self::Critical | Self::High => "error",
            Self::Medium => "warning",
            Self::Low | Self::Info => "note",
        }
    }

    /// GitHub Code Scanning `security-severity` CVSS-style score string.
    pub const fn security_severity_score(self) -> &'static str {
        match self {
            Self::Critical => "9.5",
            Self::High => "8.0",
            Self::Medium => "5.5",
            Self::Low => "3.0",
            Self::Info => "1.0",
        }
    }

    /// Converts from `maple_posture::Severity`.
    pub const fn from_iac(sev: maple_posture::Severity) -> Self {
        match sev {
            maple_posture::Severity::Critical => Self::Critical,
            maple_posture::Severity::High => Self::High,
            maple_posture::Severity::Medium => Self::Medium,
            maple_posture::Severity::Low => Self::Low,
            maple_posture::Severity::Info => Self::Info,
        }
    }

    /// Converts from `ironoak_ir::Severity`.
    pub const fn from_dsl(sev: ironoak_ir::Severity) -> Self {
        match sev {
            ironoak_ir::Severity::Critical => Self::Critical,
            ironoak_ir::Severity::High => Self::High,
            ironoak_ir::Severity::Medium => Self::Medium,
            ironoak_ir::Severity::Low => Self::Low,
            ironoak_ir::Severity::Info => Self::Info,
        }
    }

    /// Converts from a catalog severity string (case-insensitive).
    pub fn from_sast_str(s: &str) -> Self {
        match s.trim().to_ascii_lowercase().as_str() {
            "critical" => Self::Critical,
            "high" | "error" => Self::High,
            "medium" | "warning" | "warn" => Self::Medium,
            "low" => Self::Low,
            _ => Self::Info,
        }
    }
}

impl fmt::Display for Severity {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

impl FromStr for Severity {
    type Err = String;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        match s.trim().to_ascii_lowercase().as_str() {
            "critical" => Ok(Self::Critical),
            "high" => Ok(Self::High),
            "medium" | "med" | "warn" | "warning" => Ok(Self::Medium),
            "low" => Ok(Self::Low),
            "info" | "note" => Ok(Self::Info),
            other => Err(format!(
                "invalid severity '{other}'; expected one of: info, low, medium, high, critical"
            )),
        }
    }
}

/// Confidence level assigned to a finding.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Confidence {
    Low,
    Medium,
    High,
}

impl Confidence {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::High => "high",
            Self::Medium => "medium",
            Self::Low => "low",
        }
    }
}

impl fmt::Display for Confidence {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Logical rule pack categories selectable via `--pack`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum RulePack {
    Sast,
    AwsCdk,
    Dockerfile,
    Iac,
    Ioq,
}

impl RulePack {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Sast => "sast",
            Self::AwsCdk => "aws-cdk",
            Self::Dockerfile => "dockerfile",
            Self::Iac => "iac",
            Self::Ioq => "ioq",
        }
    }
}

impl fmt::Display for RulePack {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

impl FromStr for RulePack {
    type Err = String;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        match s.trim().to_ascii_lowercase().as_str() {
            "sast" => Ok(Self::Sast),
            "aws-cdk" | "cdk" => Ok(Self::AwsCdk),
            "dockerfile" | "docker" => Ok(Self::Dockerfile),
            "iac" | "terraform" | "k8s" | "kubernetes" | "cloudformation" => Ok(Self::Iac),
            "ioq" => Ok(Self::Ioq),
            other => Err(format!(
                "invalid pack '{other}'; expected one of: sast, aws-cdk, dockerfile, iac"
            )),
        }
    }
}

/// Metadata describing one built-in Maple security rule.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RuleMeta {
    pub id: &'static str,
    pub name: &'static str,
    pub cwe: &'static str,
    pub severity: Severity,
    pub pack: RulePack,
    pub description: &'static str,
    pub remediation: &'static str,
}

/// Exact 1-based source location resolved via Maple's assembly line indexer.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Location {
    pub path: String,
    pub start_line: u32,
    pub start_col: u32,
    pub end_line: u32,
    pub end_col: u32,
    pub start_byte: u32,
    pub end_byte: u32,
}

/// Single step in an intra- or inter-procedural taint trace (rendered into SARIF `codeFlows`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TaintStepRecord {
    pub location: Location,
    pub message: String,
    pub snippet: Option<String>,
}

/// Concrete security finding emitted by Maple.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Finding {
    pub rule_id: String,
    pub rule_name: String,
    pub cwe: String,
    pub severity: Severity,
    pub confidence: Confidence,
    pub pack: RulePack,
    pub language: &'static str,
    pub location: Location,
    pub message: String,
    pub remediation: String,
    pub snippet: String,
    pub trace: Vec<TaintStepRecord>,
}

/// Configuration controlling a Maple scan run.
#[derive(Clone, Debug)]
pub struct ScanConfig {
    /// Optional allowlist of Ironoak language names (e.g. `["python", "typescript"]`).
    pub languages: Option<Vec<String>>,
    /// Rule packs to run. When empty, all built-in packs (`sast`, `aws-cdk`, `dockerfile`, `iac`) run.
    pub packs: Vec<RulePack>,
    /// Optional paths to custom `.ioq` rule files evaluated via `ironoak-ir`.
    pub ioq_rules: Vec<PathBuf>,
    /// Optional inline `.ioq` rule sources (useful for programmatic API & tests).
    pub ioq_inline: Vec<String>,
    /// Minimum finding severity to retain in the final report.
    pub min_severity: Severity,
    /// Maximum file size in bytes (files larger than this are skipped).
    pub max_file_bytes: usize,
    /// Directory basenames to skip when walking directories.
    pub skip_dirs: Vec<String>,
    /// Maximum worker threads (`0` = automatic hardware concurrency).
    pub max_workers: usize,
    /// Optional pure-assembly `MAPLENN1`/`MAPLENN2` neural triage for unproven findings.
    pub nn_triage: Option<NnTriageConfig>,
    /// Optional pure-assembly 12-class neural AST discovery for Stage-1 blind spots.
    pub nn_discover: Option<NnDiscoverConfig>,
}

impl Default for ScanConfig {
    fn default() -> Self {
        Self {
            languages: None,
            packs: Vec::new(),
            ioq_rules: Vec::new(),
            ioq_inline: Vec::new(),
            min_severity: Severity::Info,
            max_file_bytes: 8 * 1024 * 1024,
            skip_dirs: DEFAULT_SKIP_DIRS.iter().map(|s| (*s).to_string()).collect(),
            max_workers: 0,
            nn_triage: None,
            nn_discover: None,
        }
    }
}

impl ScanConfig {
    /// Returns `true` if `pack` is enabled by this configuration.
    pub fn pack_enabled(&self, pack: RulePack) -> bool {
        if pack == RulePack::Ioq {
            return !self.ioq_rules.is_empty() || !self.ioq_inline.is_empty();
        }
        self.packs.is_empty() || self.packs.contains(&pack)
    }

    /// Returns `true` if any IaC-family pack (`aws-cdk`, `dockerfile`, or `iac`) is enabled.
    pub fn any_iac_pack_enabled(&self) -> bool {
        self.pack_enabled(RulePack::AwsCdk)
            || self.pack_enabled(RulePack::Dockerfile)
            || self.pack_enabled(RulePack::Iac)
    }
}

/// Execution telemetry collected during a scan.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ScanStats {
    pub files_scanned: usize,
    pub files_parsed: usize,
    pub parse_errors: usize,
    pub functions_analyzed: usize,
    pub cross_file_edges: usize,
    pub secondary_suppressed: usize,
    pub secondary_verified: usize,
    pub bytes_scanned: usize,
    pub elapsed_ms: u64,
    pub language_counts: BTreeMap<String, usize>,
    pub nn_triage_stats: Option<NnTriageStats>,
    pub nn_discover_stats: Option<NnDiscoverStats>,
}

/// Complete deterministic report returned by [`Scanner`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ScanReport {
    pub target: String,
    pub findings: Vec<Finding>,
    pub stats: ScanStats,
}

impl ScanReport {
    /// Returns `true` if any finding has severity `>= threshold`.
    pub fn exceeds_threshold(&self, threshold: Severity) -> bool {
        self.findings.iter().any(|f| f.severity >= threshold)
    }
}

/// Top-level Maple polyglot SAST scanner.
#[derive(Clone, Debug)]
pub struct Scanner {
    config: ScanConfig,
}

impl Scanner {
    /// Constructs a new [`Scanner`] with the given [`ScanConfig`].
    pub fn new(config: ScanConfig) -> Self {
        Self { config }
    }

    /// Returns a reference to the active [`ScanConfig`].
    pub fn config(&self) -> &ScanConfig {
        &self.config
    }

    /// Scans a file or directory tree on disk and returns a deterministic [`ScanReport`].
    pub fn scan_path(&self, target: impl AsRef<Path>) -> Result<ScanReport, String> {
        engine::scan_path(target.as_ref(), &self.config)
    }

    /// Scans an in-memory set of `(path, language_name, source)` triples and returns a [`ScanReport`].
    pub fn scan_in_memory(
        &self,
        files: &[(String, &'static str, String)],
    ) -> Result<ScanReport, String> {
        engine::scan_in_memory("<memory>", files, &self.config)
    }
}

/// Returns the complete catalog of built-in Maple SAST, AWS CDK v2, Dockerfile, and IaC rules.
pub fn builtin_rules() -> Vec<RuleMeta> {
    let mut rules = Vec::new();

    for r in maple_lower::all_sast_rules() {
        rules.push(RuleMeta {
            id: r.id,
            name: r.name,
            cwe: r.cwe,
            severity: Severity::from_sast_str(r.severity),
            pack: RulePack::Sast,
            description: r.description,
            remediation: sast_remediation(r.rule_id),
        });
    }

    for r in maple_posture::all_iac_rules() {
        let pack = if r.id.starts_with("MAPLE-CDK-") {
            RulePack::AwsCdk
        } else if r.id.starts_with("MAPLE-DOCKER-") {
            RulePack::Dockerfile
        } else {
            RulePack::Iac
        };
        rules.push(RuleMeta {
            id: r.id,
            name: r.title,
            cwe: r.cwe,
            severity: Severity::from_iac(r.severity),
            pack,
            description: r.description,
            remediation: r.remediation,
        });
    }

    for r in maple_posture::all_polyglot_static_rules() {
        rules.push(RuleMeta {
            id: r.id,
            name: r.title,
            cwe: r.cwe,
            severity: Severity::from_iac(r.severity),
            pack: RulePack::Sast,
            description: r.description,
            remediation: r.remediation,
        });
    }

    rules
}

/// Remediation guidance for built-in SAST rules (`rule_id = 1..=38`).
pub const fn sast_remediation(rule_id: u32) -> &'static str {
    match rule_id {
        1 => "Use parameterized queries or prepared statements instead of string concatenation.",
        2 => {
            "Avoid shell invocation; pass commands and arguments as an explicit argument array and validate inputs."
        }
        3 => {
            "Apply context-appropriate output encoding (HTML, JavaScript, URL, or CSS) before rendering untrusted data."
        }
        4 => {
            "Canonicalize paths, verify they remain within an allowed base directory, and reject path traversal sequences."
        }
        5 => {
            "Validate outbound URLs against an explicit host/scheme allowlist and block private/metadata IP ranges."
        }
        6 => {
            "Avoid deserializing untrusted data with native object serializers; use safe data formats such as JSON."
        }
        7 => "Disable external entity (XXE) and DTD resolution in the XML parser configuration.",
        8 => {
            "Escape untrusted input for LDAP filters and distinguished names using a standard LDAP encoding routine."
        }
        9 => {
            "Use parameterized XPath queries or strictly validate input against an allowlist before evaluation."
        }
        10 => "Eliminate dynamic code or expression evaluation on untrusted input.",
        11 => {
            "Validate redirect targets against an allowlist of trusted relative paths or approved hosts."
        }
        12 => {
            "Strip CR/LF characters or validate header values before writing them to HTTP responses."
        }
        13 => {
            "Sanitize newline and control characters or use structured logging for untrusted values."
        }
        14 => {
            "Pass untrusted input as template data context rather than concatenating it into template source."
        }
        15 => {
            "Validate and sanitize untrusted input before storing it in a trusted session or security context."
        }
        16 => {
            "Replace broken ciphers and ECB mode with authenticated encryption such as AES-256-GCM or ChaCha20-Poly1305."
        }
        17 => {
            "Replace MD5/SHA-1 with SHA-256/SHA-3 (or Argon2id/scrypt/bcrypt for password hashing)."
        }
        18 => {
            "Use a cryptographically secure random number generator (CSPRNG) for security-sensitive tokens or keys."
        }
        19 => "Enable full TLS certificate chain and hostname verification.",
        20 => {
            "Set both Secure and HttpOnly (and appropriate SameSite) attributes on sensitive cookies."
        }
        21 => {
            "Remove hardcoded credentials from source code and load secrets from a dedicated secrets manager."
        }
        22 => {
            "Check nullable or optional values for None/null before dereferencing or calling methods on them."
        }
        23 => {
            "Do not dereference or access memory after it has been freed; nullify freed pointers and enforce clear ownership lifetimes."
        }
        24 => {
            "Ensure each heap allocation is freed at most once and nullify pointers immediately after deallocation."
        }
        25 => {
            "Use a constant format string literal (e.g. `printf(\"%s\", input)`) instead of passing untrusted data as the format argument."
        }
        26 => {
            "Validate destination buffer sizes and use bounds-checked copy/write routines (such as `snprintf` or bounded slice copies)."
        }
        27 => {
            "Validate array indices and slice lengths against the allocated buffer bounds before reading memory."
        }
        28 => {
            "Validate that divisors are non-zero before executing integer division or modulo operations."
        }
        29 => {
            "Release allocated heap memory along every control-flow and error-handling path, or use RAII/smart pointers to manage ownership automatically."
        }
        30 => {
            "Pass only the original base pointer returned by the allocator to `free`/`delete`, never an offset or incremented pointer."
        }
        31 => {
            "Use checked or saturating arithmetic and validate numeric ranges before computing buffer sizes, offsets, or loop bounds."
        }
        32 => {
            "Ensure every loop condition can terminate along all reachable paths by updating loop state or enforcing an explicit iteration bound."
        }
        33 => {
            "Add a validated base case and enforce an explicit recursion depth limit, or convert the algorithm to an iterative implementation."
        }
        34 => {
            "Check the exact documented error return value of the called API (e.g. negative status, NULL, or errno) rather than using an incorrect comparison."
        }
        35 => {
            "Encrypt sensitive data at rest with authenticated encryption or hash credentials with a memory-hard KDF before writing to storage."
        }
        36 => {
            "Transmit sensitive data exclusively over encrypted channels (TLS 1.2+/HTTPS) instead of plaintext protocols such as HTTP, FTP, or Telnet."
        }
        37 => {
            "Avoid nested or overlapping quantifiers in regular expressions applied to untrusted input, or use a linear-time regex engine with input length limits."
        }
        38 => {
            "Initialize all local variables and buffers before reading them across every control-flow path."
        }
        41 => {
            "Release every acquired file descriptor, stream, or OS handle on all exit paths using its matching close routine."
        }
        _ => {
            "Validate and sanitize untrusted input before passing it to security-sensitive operations."
        }
    }
}
