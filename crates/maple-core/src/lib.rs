//! Core domain model for Maple v3's **Constructive Witness `(E, pi, x)`** architecture.
//!
//! Maple v3 obeys one hard law across Primitives 1, 2, and 3:
//!
//! > Never report a bug unless a machine-checkable witness `(E, pi, x)` — a real
//! > entry point `E`, a feasible path `pi`, and a concrete input `x` — triggers
//! > an explicit violation in the target language's formal oracle `O_lang`.
//!
//! Unverified, over-approximating static findings are **unrepresentable** at the
//! type level: [`Finding`] requires a [`VerifiedWitness`], which can only be
//! minted by an audited oracle verdict via [`OracleMint`].

#![forbid(unsafe_code)]

pub mod axioms;

use std::fmt;

/// The three constructive security primitives solved by Maple v3.
///
/// Primitive 4 (static config posture / absence) is intentionally decoupled
/// because configuration rules are not existential execution witnesses.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Primitive {
    /// Dataflow + Grammar: untrusted input mutates a sink grammar or escapes a boundary.
    P1DataflowGrammar,
    /// Typestate (Temporal): concrete trace violates object/resource lifecycle state.
    P2Typestate,
    /// Value / Interval: concrete execution violates language-spec arithmetic or bounds.
    P3ValueBounds,
}

impl Primitive {
    pub const fn code(self) -> &'static str {
        match self {
            Self::P1DataflowGrammar => "P1",
            Self::P2Typestate => "P2",
            Self::P3ValueBounds => "P3",
        }
    }
}

/// Exact runtime semantics of a target language enforced by `O_lang`.
///
/// Prevents C-style memory/overflow assumptions from firing false positives
/// on memory-safe or arbitrary-precision languages (e.g., Python bigints and
/// Python negative indexing).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LangSpec {
    pub name: &'static str,
    /// Manual heap management (`malloc`/`free`) where UAF and double-free exist.
    pub has_manual_memory: bool,
    /// Raw unchecked pointers where NULL dereference causes memory corruption/SIGSEGV.
    pub null_deref_is_corruption: bool,
    /// Fixed-width signed integers whose overflow is UB or wraps silently.
    pub has_signed_int_overflow: bool,
    /// Negative indices (`seq[-1]`) resolve from the end of a sequence (`len + idx`).
    pub allows_negative_indexing: bool,
    /// Integer division by zero traps (`SIGFPE` / `ZeroDivisionError` / `ArithmeticException`).
    pub has_div_by_zero_trap: bool,
}

impl LangSpec {
    /// Returns the exact language-specification semantics for an Ironoak language key.
    pub fn for_language(lang: &str) -> Self {
        match lang {
            "c" | "cpp" => Self {
                name: if lang == "cpp" { "cpp" } else { "c" },
                has_manual_memory: true,
                null_deref_is_corruption: true,
                has_signed_int_overflow: true,
                allows_negative_indexing: false,
                has_div_by_zero_trap: true,
            },
            "python" => Self {
                name: "python",
                has_manual_memory: false,
                null_deref_is_corruption: false,
                has_signed_int_overflow: false,
                allows_negative_indexing: true,
                has_div_by_zero_trap: true,
            },
            "ruby" => Self {
                name: "ruby",
                has_manual_memory: false,
                null_deref_is_corruption: false,
                has_signed_int_overflow: false,
                allows_negative_indexing: true,
                has_div_by_zero_trap: true,
            },
            "javascript" | "typescript" => Self {
                name: if lang == "typescript" {
                    "typescript"
                } else {
                    "javascript"
                },
                has_manual_memory: false,
                null_deref_is_corruption: false,
                has_signed_int_overflow: false,
                allows_negative_indexing: false,
                has_div_by_zero_trap: false,
            },
            "java" | "kotlin" | "csharp" => Self {
                name: match lang {
                    "kotlin" => "kotlin",
                    "csharp" => "csharp",
                    _ => "java",
                },
                has_manual_memory: false,
                null_deref_is_corruption: false,
                has_signed_int_overflow: true,
                allows_negative_indexing: false,
                has_div_by_zero_trap: true,
            },
            "go" | "rust" | "swift" => Self {
                name: match lang {
                    "rust" => "rust",
                    "swift" => "swift",
                    _ => "go",
                },
                has_manual_memory: false,
                null_deref_is_corruption: false,
                has_signed_int_overflow: true,
                allows_negative_indexing: false,
                has_div_by_zero_trap: true,
            },
            _ => Self {
                name: "other",
                has_manual_memory: false,
                null_deref_is_corruption: false,
                has_signed_int_overflow: false,
                allows_negative_indexing: false,
                has_div_by_zero_trap: false,
            },
        }
    }
}

/// Trust boundary kind for an entry point `E`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum EntryKind {
    /// Verified HTTP route / web view receiving an external request.
    HttpHandler,
    /// C/C++ `main(argc, argv)` or exported non-static function boundary.
    CEntryPoint,
    /// Network socket / RPC handler.
    NetworkHandler,
    /// Local CLI command entrypoint (disabled by default for web-threat scans).
    CliEntry,
}

impl EntryKind {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::HttpHandler => "http-handler",
            Self::CEntryPoint => "c-entry",
            Self::NetworkHandler => "network-handler",
            Self::CliEntry => "cli-entry",
        }
    }
}

/// Verified external entry point `E` in a constructive witness `(E, pi, x)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EntryPoint {
    pub file: String,
    pub function: String,
    pub kind: EntryKind,
    pub source_expr: String,
    pub line: u32,
}

/// One step along the feasible path `pi` from entry `E` to sink `s`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PathStep {
    pub file: String,
    pub line: u32,
    pub description: String,
    pub snippet: String,
}

/// Concrete witness input `x` that triggers the oracle violation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum WitnessInput {
    /// P1 differential witness: `benign` vs `attack` proves grammar/boundary mutation.
    Differential {
        source: String,
        benign: String,
        attack: String,
    },
    /// P2/P3 concrete scalar/buffer value triggering a fault.
    ConcreteValue { param: String, value: String },
    /// P2 failure-injection event (e.g. `malloc() -> NULL`).
    FailureInjection {
        call: String,
        injected_return: String,
    },
}

impl fmt::Display for WitnessInput {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Differential {
                source,
                benign,
                attack,
            } => write!(f, "{source}: benign=`{benign}` vs attack=`{attack}`"),
            Self::ConcreteValue { param, value } => write!(f, "{param}={value}"),
            Self::FailureInjection {
                call,
                injected_return,
            } => write!(f, "{call} -> {injected_return}"),
        }
    }
}

/// Concrete runtime value supplied to the Proof Kernel at an entry point `E`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ConcreteVal {
    Int(i128),
    Bool(bool),
    Str(String),
    Null,
    /// Structured external input object (e.g. HTTP request, JSON map) whose
    /// field/key lookups return `inner`.
    Record(Box<ConcreteVal>),
}

/// Concrete proof script proposed by an untrusted prover and independently
/// replayed on the real program HIR by `maple-oracle` (Hard Gate 1).
///
/// The prover CANNOT supply pre-digested traces, templates, or arithmetic claims;
/// it may only specify an entry point `E`, concrete input values `x`, and a
/// target line where the real HIR execution must trigger `claimed_violation`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProofObject {
    pub file_id: usize,
    pub entry: EntryPoint,
    /// Enclosing top-level function or method name (empty for top-level script `top_stmts`).
    pub fn_name: String,
    pub class_name: Option<String>,
    /// Optional nested local function name defined inside `fn_name` (e.g. decorated nested handler).
    pub local_fn: Option<String>,
    /// Concrete entry argument bindings `(param_name, value)` (benign run for P1; primary run for P2/P3).
    pub inputs: Vec<(String, ConcreteVal)>,
    /// Second concrete entry argument bindings (`x_attack`) for P1 differential proofs.
    pub attack_inputs: Option<Vec<(String, ConcreteVal)>>,
    /// Concrete value returned by mid-body external boundary reads (I/O, env, superglobals, external getters) on the primary/benign run.
    pub boundary_val: Option<ConcreteVal>,
    /// Concrete value returned by mid-body external boundary reads on the P1 differential attack run.
    pub attack_boundary_val: Option<ConcreteVal>,
    /// Optional 0-based allocator call index injected as `NULL` for P2 failure-injection proofs.
    pub fail_alloc_at: Option<usize>,
    /// Concrete C preprocessor branch selections `(block_id, arm_id)`.
    pub pp_env: Vec<(u32, u32)>,
    /// 1-based target line where the violation must occur during real HIR replay.
    pub target_line: u32,
    /// Violation class claimed at `target_line`.
    pub claimed_violation: ViolationKind,
}

/// Canonical violation classes proven by `maple-oracle`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ViolationKind {
    // Primitive 1 — Dataflow + Grammar
    SqlInjection,
    CommandInjection,
    CrossSiteScripting,
    CodeInjection,
    PathTraversal,
    OpenRedirect,
    // Primitive 2 — Typestate (Temporal)
    UseAfterFree,
    DoubleFree,
    NullDeref,
    UninitRead,
    // Primitive 3 — Value / Interval
    BufferOverflow,
    OutOfBoundsRead,
    SignedIntOverflow,
    DivisionByZero,
}

impl ViolationKind {
    pub const fn primitive(self) -> Primitive {
        match self {
            Self::SqlInjection
            | Self::CommandInjection
            | Self::CrossSiteScripting
            | Self::CodeInjection
            | Self::PathTraversal
            | Self::OpenRedirect => Primitive::P1DataflowGrammar,
            Self::UseAfterFree | Self::DoubleFree | Self::NullDeref | Self::UninitRead => {
                Primitive::P2Typestate
            }
            Self::BufferOverflow
            | Self::OutOfBoundsRead
            | Self::SignedIntOverflow
            | Self::DivisionByZero => Primitive::P3ValueBounds,
        }
    }

    pub const fn rule_id(self) -> &'static str {
        match self {
            Self::SqlInjection => "maple/sqli",
            Self::CommandInjection => "maple/cmdi",
            Self::CrossSiteScripting => "maple/xss",
            Self::CodeInjection => "maple/code-injection",
            Self::PathTraversal => "maple/path-traversal",
            Self::OpenRedirect => "maple/open-redirect",
            Self::UseAfterFree => "maple/use-after-free",
            Self::DoubleFree => "maple/double-free",
            Self::NullDeref => "maple/null-deref",
            Self::UninitRead => "maple/uninitialized-read",
            Self::BufferOverflow => "maple/buffer-overflow",
            Self::OutOfBoundsRead => "maple/oob-read",
            Self::SignedIntOverflow => "maple/int-overflow",
            Self::DivisionByZero => "maple/div-by-zero",
        }
    }

    pub const fn cwe(self) -> &'static str {
        match self {
            Self::SqlInjection => "CWE-89",
            Self::CommandInjection => "CWE-78",
            Self::CrossSiteScripting => "CWE-79",
            Self::CodeInjection => "CWE-94",
            Self::PathTraversal => "CWE-22",
            Self::OpenRedirect => "CWE-601",
            Self::UseAfterFree => "CWE-416",
            Self::DoubleFree => "CWE-415",
            Self::NullDeref => "CWE-476",
            Self::UninitRead => "CWE-457",
            Self::BufferOverflow => "CWE-787",
            Self::OutOfBoundsRead => "CWE-125",
            Self::SignedIntOverflow => "CWE-190",
            Self::DivisionByZero => "CWE-369",
        }
    }

    pub const fn severity(self) -> Severity {
        match self {
            Self::SqlInjection
            | Self::CommandInjection
            | Self::CodeInjection
            | Self::BufferOverflow
            | Self::UseAfterFree
            | Self::DoubleFree => Severity::Critical,
            Self::CrossSiteScripting
            | Self::PathTraversal
            | Self::OpenRedirect
            | Self::NullDeref
            | Self::OutOfBoundsRead
            | Self::SignedIntOverflow
            | Self::UninitRead => Severity::High,
            Self::DivisionByZero => Severity::Medium,
        }
    }
}

/// Finding severity ordered from lowest to highest.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Severity {
    Medium,
    High,
    Critical,
}

impl Severity {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Critical => "CRITICAL",
            Self::High => "HIGH",
            Self::Medium => "MEDIUM",
        }
    }

    pub const fn sarif_level(self) -> &'static str {
        match self {
            Self::Critical | Self::High => "error",
            Self::Medium => "warning",
        }
    }
}

/// Machine-checked proof artifact produced by `O_lang` in `maple-oracle`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OracleProof {
    pub oracle_name: &'static str,
    pub violation: ViolationKind,
    pub language: &'static str,
    pub summary: String,
    pub benign_eval: Option<String>,
    pub attack_eval: Option<String>,
}

/// Capability token held exclusively by `maple-oracle` to mint [`VerifiedWitness`].
///
/// External crates cannot forge a [`VerifiedWitness`] without running an oracle.
pub struct OracleMint {
    _private: (),
}

impl OracleMint {
    /// Intended solely for `maple-oracle` after a formal oracle check passes.
    pub const fn new_for_oracle() -> Self {
        Self { _private: () }
    }

    /// Mints a verified constructive witness `(E, pi, x)` bound to its `OracleProof`.
    pub fn mint(
        self,
        entry: EntryPoint,
        path: Vec<PathStep>,
        input: WitnessInput,
        proof: OracleProof,
    ) -> VerifiedWitness {
        VerifiedWitness {
            entry,
            path,
            input,
            proof,
        }
    }
}

/// A machine-checked constructive witness `(E, pi, x)` verified by `O_lang`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedWitness {
    entry: EntryPoint,
    path: Vec<PathStep>,
    input: WitnessInput,
    proof: OracleProof,
}

impl VerifiedWitness {
    pub fn entry(&self) -> &EntryPoint {
        &self.entry
    }

    pub fn path(&self) -> &[PathStep] {
        &self.path
    }

    pub fn input(&self) -> &WitnessInput {
        &self.input
    }

    pub fn proof(&self) -> &OracleProof {
        &self.proof
    }
}

/// A Maple v3 security finding — unrepresentable without a [`VerifiedWitness`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Finding {
    pub file: String,
    pub line: u32,
    pub snippet: String,
    pub witness: VerifiedWitness,
}

impl Finding {
    pub fn violation(&self) -> ViolationKind {
        self.witness.proof().violation
    }

    pub fn primitive(&self) -> Primitive {
        self.violation().primitive()
    }

    pub fn rule_id(&self) -> &'static str {
        self.violation().rule_id()
    }

    pub fn cwe(&self) -> &'static str {
        self.violation().cwe()
    }

    pub fn severity(&self) -> Severity {
        self.violation().severity()
    }
}

/// Complete report returned by a Maple v3 constructive scan.
#[derive(Clone, Debug, Default)]
pub struct ScanReport {
    pub files_scanned: usize,
    pub entries_discovered: usize,
    pub candidates_checked: usize,
    pub candidates_refuted: usize,
    pub elapsed_ms: u64,
    pub findings: Vec<Finding>,
}

/// Formats a [`ScanReport`] as deterministic human-readable text.
pub fn format_text(report: &ScanReport) -> String {
    let mut out = String::new();
    for f in &report.findings {
        let p = f.witness.proof();
        let e = f.witness.entry();
        out.push_str(&format!(
            "[{}] {} ({} / {}) @ {}:{}\n  Entry E : {} ({} at {}:{})\n  Input x : {}\n  Oracle  : [{}] {}\n  Code    : {}\n",
            f.severity().as_str(),
            f.rule_id(),
            f.cwe(),
            f.primitive().code(),
            f.file,
            f.line,
            e.function,
            e.kind.as_str(),
            e.file,
            e.line,
            f.witness.input(),
            p.oracle_name,
            p.summary,
            f.snippet.trim(),
        ));
    }
    out.push_str(&format!(
        "\nMaple v3 Constructive Witness summary: {} proven finding(s) | {} file(s) | {} entry point(s) | {} candidate(s) checked ({} refuted) | {} ms\n",
        report.findings.len(),
        report.files_scanned,
        report.entries_discovered,
        report.candidates_checked,
        report.candidates_refuted,
        report.elapsed_ms,
    ));
    out
}

/// Formats a [`ScanReport`] as compact JSON.
pub fn format_json(report: &ScanReport) -> String {
    let mut out = String::from("{\n  \"stats\": {\n");
    out.push_str(&format!(
        "    \"files_scanned\": {},\n    \"entries_discovered\": {},\n    \"candidates_checked\": {},\n    \"candidates_refuted\": {},\n    \"proven_findings\": {},\n    \"elapsed_ms\": {}\n  }},\n  \"findings\": [",
        report.files_scanned,
        report.entries_discovered,
        report.candidates_checked,
        report.candidates_refuted,
        report.findings.len(),
        report.elapsed_ms,
    ));
    for (idx, f) in report.findings.iter().enumerate() {
        if idx > 0 {
            out.push(',');
        }
        let p = f.witness.proof();
        let e = f.witness.entry();
        out.push_str("\n    {\n");
        out.push_str(&format!(
            "      \"rule_id\": {},\n      \"cwe\": {},\n      \"primitive\": {},\n      \"severity\": {},\n      \"file\": {},\n      \"line\": {},\n      \"entry\": {},\n      \"entry_kind\": {},\n      \"witness_input\": {},\n      \"oracle\": {},\n      \"proof\": {},\n      \"snippet\": {}\n    }}",
            json_str(f.rule_id()),
            json_str(f.cwe()),
            json_str(f.primitive().code()),
            json_str(f.severity().as_str()),
            json_str(&f.file),
            f.line,
            json_str(&e.function),
            json_str(e.kind.as_str()),
            json_str(&f.witness.input().to_string()),
            json_str(p.oracle_name),
            json_str(&p.summary),
            json_str(f.snippet.trim()),
        ));
    }
    if !report.findings.is_empty() {
        out.push('\n');
    }
    out.push_str("  ]\n}\n");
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
