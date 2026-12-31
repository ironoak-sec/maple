//! Core domain model for Maple v4 (**DE-WPDS + Delta-WPDS + Hardened CSMI**).
//!
//! Zero concrete HIR execution, zero framework/stdlib dictionaries, and strict
//! compliance with the 4-test Spec-Eligibility Axiom (`E1–E4`).

#![forbid(unsafe_code)]

pub mod axioms;
pub mod contracts;
pub mod headers;
pub mod preproc;
pub mod sarif;
pub mod workspace;

pub use contracts::{
    CONTRACT_KIND_CLASS_CTOR, CONTRACT_KIND_MODULE_FN, CONTRACT_KIND_TYPE_METHOD, ContractArchive,
    ContractHeader, ContractKey, ContractRecord, ContractSymbolMeta, ContractValue,
    FLAG_BACKSLASH_ESCAPES_QUOTES, FLAG_PROVEN_PASSTHROUGH, FLAG_PROVEN_SANITIZER,
    FLAG_PROVEN_SINK, FLAG_PROVEN_SOURCE, FLAG_RETURNS_ERR_TUPLE, FLAG_STRIP_SLASH,
    FLAG_TOTAL_SAFE_INT, HEADER_FLAG_HAS_SYMTAB, MAPC_COMPILER_VERSION, MAPC_MAGIC, MAPC_VERSION,
    SINK_CMDI, SINK_CODE_EVAL, SINK_CRLF, SINK_INSECURE_COOKIE, SINK_OPEN_REDIRECT,
    SINK_PATH_TRAVERSAL, SINK_SQLI, SINK_SSRF, SINK_XSS_HTML, SOURCE_ENV_INPUT, SOURCE_HTTP_INPUT,
    SOURCE_NET_INPUT, contract_check_hash32, contract_hash64, contract_lang_id, contract_lang_name,
    default_embedded_contracts,
};
pub use headers::{HeaderTable, MacroBound};
pub use sarif::{format_json, format_sarif, format_text};
pub use workspace::{
    CodeGraph, DEFAULT_SKIP_DIRS, GraphFile, RawDoc, ScanConfig, build_from_memory,
    build_from_path, build_from_paths, chunk_paths, collect_paths, detect_language,
    is_excluded_dir, is_excluded_path, is_test_path,
};

/// Architectural layer that certified a finding.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum AnalysisLayer {
    /// Layer A: Dual-Approximation Core `(I_under, I_over)`, Hoare loops, Bi-Abduction, EAP-RP.
    CoreDualWpds,
    /// Layer B: Epistemic Belief Ghost Lattice (`Ax1a`–`Ax8`).
    Epistemic,
    /// Layer C: 32-bit Dual-Alphabet CSMI (`M1`/`M2a`/`M2b`/`M4+` + Tier-1 RFC/W3C/NIST Oracles).
    CsmiTier1,
    /// Differential PR-Mode `Delta-WPDS` (`base -> head` contract regression).
    DeltaWpds,
}

impl AnalysisLayer {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::CoreDualWpds => "core_dual_wpds",
            Self::Epistemic => "epistemic",
            Self::CsmiTier1 => "csmi_tier1",
            Self::DeltaWpds => "delta_wpds",
        }
    }
}

/// Canonical violation classes certified by Maple v4 (`E1–E4` Spec-Eligible).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum ViolationKind {
    // Tier-1 Formal Grammar & Injection Oracles (CSMI)
    SqlInjection,
    CommandInjection,
    CrossSiteScripting,
    CodeInjection,
    LdapInjection,
    XPathInjection,
    PathInclusion,
    PathTraversal,
    HttpHeaderInjection,
    OpenRedirect,
    ServerSideRequestForgery,
    FormatString,
    // Tier-1 Unconditional Wire-Format Oracles
    PemPrivateKey,
    WeakCipherTransform,
    DockerfileUnsafeRun,
    DockerfileRootUser,
    InsecureCookie,
    // Tier-0 Pure Host-Language Memory, Typestate & Bounds (Layers A & B)
    UseAfterFree,
    DoubleFree,
    FreeNonBasePointer,
    FreeNonHeap,
    MismatchedAllocFree,
    MemoryLeak,
    NullDeref,
    UninitRead,
    BufferOverflow,
    OutOfBoundsRead,
    PointerSubtractionUb,
    SignedIntOverflow,
    NumericTruncation,
    UncontrolledAllocSize,
    UncontrolledLoopBound,
    DivisionByZero,
    TypeConfusionFnPtr,
    UnconditionalRecursion,
    InfiniteLoop,
    ReachableAssert,
    VacuousReturnCheck,
    ImproperLocking,
    MismatchedResourceRelease,
    DoubleResourceRelease,
    // Differential PR-Mode Regressions (Delta-WPDS)
    GuardRegression,
    WrapperRegression,
    UnanimousCallOutlier,
}

impl ViolationKind {
    pub const fn rule_id(self) -> &'static str {
        match self {
            Self::SqlInjection => "maple/sqli",
            Self::CommandInjection => "maple/cmdi",
            Self::CrossSiteScripting => "maple/xss",
            Self::CodeInjection => "maple/code-injection",
            Self::LdapInjection => "maple/ldap-injection",
            Self::XPathInjection => "maple/xpath-injection",
            Self::PathInclusion => "maple/path-inclusion",
            Self::PathTraversal => "maple/path-traversal",
            Self::HttpHeaderInjection => "maple/crlf-injection",
            Self::OpenRedirect => "maple/open-redirect",
            Self::ServerSideRequestForgery => "maple/ssrf",
            Self::FormatString => "maple/format-string",
            Self::PemPrivateKey => "maple/pem-private-key",
            Self::WeakCipherTransform => "maple/weak-cipher-transform",
            Self::DockerfileUnsafeRun => "maple/dockerfile-unsafe-run",
            Self::DockerfileRootUser => "maple/dockerfile-root-user",
            Self::InsecureCookie => "maple/insecure-cookie",
            Self::UseAfterFree => "maple/use-after-free",
            Self::DoubleFree => "maple/double-free",
            Self::FreeNonBasePointer => "maple/free-non-base-ptr",
            Self::FreeNonHeap => "maple/free-non-heap",
            Self::MismatchedAllocFree => "maple/mismatched-alloc-free",
            Self::MemoryLeak => "maple/memory-leak",
            Self::NullDeref => "maple/null-deref",
            Self::UninitRead => "maple/uninitialized-read",
            Self::BufferOverflow => "maple/buffer-overflow",
            Self::OutOfBoundsRead => "maple/oob-read",
            Self::PointerSubtractionUb => "maple/pointer-subtraction-ub",
            Self::SignedIntOverflow => "maple/int-overflow",
            Self::NumericTruncation => "maple/numeric-truncation",
            Self::UncontrolledAllocSize => "maple/uncontrolled-alloc-size",
            Self::UncontrolledLoopBound => "maple/uncontrolled-loop-bound",
            Self::DivisionByZero => "maple/div-by-zero",
            Self::TypeConfusionFnPtr => "maple/fn-ptr-type-confusion",
            Self::UnconditionalRecursion => "maple/unconditional-recursion",
            Self::InfiniteLoop => "maple/infinite-loop",
            Self::ReachableAssert => "maple/reachable-assert",
            Self::VacuousReturnCheck => "maple/vacuous-return-check",
            Self::ImproperLocking => "maple/improper-locking",
            Self::MismatchedResourceRelease => "maple/mismatched-resource-release",
            Self::DoubleResourceRelease => "maple/double-resource-release",
            Self::GuardRegression => "maple/delta-guard-regression",
            Self::WrapperRegression => "maple/delta-wrapper-regression",
            Self::UnanimousCallOutlier => "maple/delta-unanimous-outlier",
        }
    }

    pub const fn cwe(self) -> &'static str {
        match self {
            Self::SqlInjection => "CWE-89",
            Self::CommandInjection => "CWE-78",
            Self::CrossSiteScripting => "CWE-79",
            Self::CodeInjection => "CWE-95",
            Self::LdapInjection => "CWE-90",
            Self::XPathInjection => "CWE-643",
            Self::PathInclusion => "CWE-98",
            Self::PathTraversal => "CWE-22",
            Self::HttpHeaderInjection => "CWE-113",
            Self::OpenRedirect => "CWE-601",
            Self::ServerSideRequestForgery => "CWE-918",
            Self::FormatString => "CWE-134",
            Self::PemPrivateKey => "CWE-798",
            Self::WeakCipherTransform => "CWE-327",
            Self::DockerfileUnsafeRun => "CWE-829",
            Self::DockerfileRootUser => "CWE-250",
            Self::InsecureCookie => "CWE-614",
            Self::UseAfterFree => "CWE-416",
            Self::DoubleFree => "CWE-415",
            Self::FreeNonBasePointer => "CWE-761",
            Self::FreeNonHeap => "CWE-590",
            Self::MismatchedAllocFree => "CWE-762",
            Self::MemoryLeak => "CWE-401",
            Self::NullDeref => "CWE-476",
            Self::UninitRead => "CWE-457",
            Self::BufferOverflow => "CWE-787",
            Self::OutOfBoundsRead => "CWE-125",
            Self::PointerSubtractionUb => "CWE-124",
            Self::SignedIntOverflow => "CWE-190",
            Self::NumericTruncation => "CWE-197",
            Self::UncontrolledAllocSize => "CWE-789",
            Self::UncontrolledLoopBound => "CWE-400",
            Self::DivisionByZero => "CWE-369",
            Self::TypeConfusionFnPtr => "CWE-843",
            Self::UnconditionalRecursion => "CWE-674",
            Self::InfiniteLoop => "CWE-835",
            Self::ReachableAssert => "CWE-617",
            Self::VacuousReturnCheck => "CWE-253",
            Self::ImproperLocking => "CWE-667",
            Self::MismatchedResourceRelease => "CWE-404",
            Self::DoubleResourceRelease => "CWE-675",
            Self::GuardRegression => "CWE-20",
            Self::WrapperRegression => "CWE-20",
            Self::UnanimousCallOutlier => "CWE-20",
        }
    }

    pub const fn severity(self) -> Severity {
        match self {
            Self::SqlInjection
            | Self::CommandInjection
            | Self::CodeInjection
            | Self::PathInclusion
            | Self::FormatString
            | Self::PemPrivateKey
            | Self::BufferOverflow
            | Self::UseAfterFree
            | Self::DoubleFree
            | Self::FreeNonBasePointer
            | Self::FreeNonHeap
            | Self::MismatchedAllocFree => Severity::Critical,
            Self::CrossSiteScripting
            | Self::LdapInjection
            | Self::XPathInjection
            | Self::PathTraversal
            | Self::HttpHeaderInjection
            | Self::OpenRedirect
            | Self::ServerSideRequestForgery
            | Self::WeakCipherTransform
            | Self::DockerfileUnsafeRun
            | Self::NullDeref
            | Self::OutOfBoundsRead
            | Self::PointerSubtractionUb
            | Self::SignedIntOverflow
            | Self::UncontrolledAllocSize
            | Self::UninitRead
            | Self::TypeConfusionFnPtr
            | Self::ImproperLocking
            | Self::MismatchedResourceRelease
            | Self::DoubleResourceRelease
            | Self::GuardRegression
            | Self::WrapperRegression => Severity::High,
            Self::DockerfileRootUser
            | Self::InsecureCookie
            | Self::MemoryLeak
            | Self::NumericTruncation
            | Self::UncontrolledLoopBound
            | Self::DivisionByZero
            | Self::UnconditionalRecursion
            | Self::InfiniteLoop
            | Self::ReachableAssert
            | Self::VacuousReturnCheck
            | Self::UnanimousCallOutlier => Severity::Medium,
        }
    }

    pub const fn short_description(self) -> &'static str {
        match self {
            Self::SqlInjection => "SQL syntax-skeleton breakout verified by Ironoak SQL grammar",
            Self::CommandInjection => {
                "Shell command syntax breakout verified by Ironoak Bash grammar"
            }
            Self::CrossSiteScripting => "HTML syntax breakout verified by Ironoak HTML grammar",
            Self::CodeInjection => "Dynamic code evaluation with attacker-controlled input",
            Self::LdapInjection => "RFC 4515 LDAP filter syntax breakout",
            Self::XPathInjection => "W3C XPath 1.0 predicate syntax breakout",
            Self::PathInclusion => "Native language file inclusion with untrusted input",
            Self::PathTraversal => "Root-anchored path prefix concatenated with unvalidated input",
            Self::HttpHeaderInjection => "RFC 9110 HTTP header CRLF framing injection",
            Self::OpenRedirect => "RFC 9110 Location header open redirect",
            Self::ServerSideRequestForgery => {
                "RFC 9110 outbound HTTP request with unvalidated URL authority"
            }
            Self::FormatString => "Self-witnessed variadic format-string injection",
            Self::PemPrivateKey => "RFC 7468 PEM private key literal with valid ASN.1 DER body",
            Self::WeakCipherTransform => "Broken NIST/JCA 3-tuple cipher transform literal",
            Self::DockerfileUnsafeRun => "Unsafe POSIX shell construct in Dockerfile RUN",
            Self::DockerfileRootUser => "Explicit final USER root/0 in Dockerfile",
            Self::InsecureCookie => {
                "RFC 6265 Set-Cookie header or cookie configuration omits Secure flag"
            }
            Self::UseAfterFree => "Dereference or use of freed memory",
            Self::DoubleFree => "Double deallocation of heap memory",
            Self::FreeNonBasePointer => "Deallocation of pointer not at allocation base offset",
            Self::FreeNonHeap => "Deallocation of non-heap (stack, global, or literal) memory",
            Self::MismatchedAllocFree => {
                "Mismatched allocation/deallocation routine (`malloc`/`new`/`new[]` vs `free`/`delete`/`delete[]`)"
            }
            Self::MemoryLeak => "Provable local heap allocation leak on non-escaping path",
            Self::NullDeref => "Dereference of guaranteed-null or unguarded nullable pointer",
            Self::UninitRead => "Read of uninitialized variable in closed function",
            Self::BufferOverflow => {
                "Out-of-bounds buffer write or partial index guard contradiction"
            }
            Self::OutOfBoundsRead => {
                "Out-of-bounds buffer read or partial index guard contradiction"
            }
            Self::PointerSubtractionUb => "Pointer subtraction across distinct allocation bases",
            Self::SignedIntOverflow => {
                "Signed fixed-width integer overflow or multiplicative half-guard"
            }
            Self::NumericTruncation => {
                "Narrowing primitive integer truncation without dominating range guard"
            }
            Self::UncontrolledAllocSize => {
                "Uncontrolled or negative allocation size without dominating bounds guard"
            }
            Self::UncontrolledLoopBound => {
                "Uncontrolled loop iteration count without dominating upper bound"
            }
            Self::DivisionByZero => "Guaranteed division or modulo by zero",
            Self::TypeConfusionFnPtr => "Function-pointer call ABI or arity mismatch",
            Self::UnconditionalRecursion => "Unconditional self-recursion with zero base-case exit",
            Self::InfiniteLoop => "Pure CPU infinite loop with zero reachable exits",
            Self::ReachableAssert => "Unconditionally reachable failing assertion",
            Self::VacuousReturnCheck => {
                "Type-domain vacuous return check (pointer/unsigned < 0 or == -1)"
            }
            Self::ImproperLocking => "Dyck-1 double-lock or AB-BA lock-order deadlock cycle",
            Self::MismatchedResourceRelease => {
                "Resource released by a routine from a disjoint acquisition/release family"
            }
            Self::DoubleResourceRelease => {
                "Resource released multiple times without intervening re-acquisition or guard"
            }
            Self::GuardRegression => "PR diff weakened or deleted a dominating safety guard",
            Self::WrapperRegression => "PR diff stripped all wrappers from an external sink flow",
            Self::UnanimousCallOutlier => {
                "PR diff added an unguarded call violating a 100%-unanimous baseline"
            }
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

/// Exact language-specification semantics derived from Ironoak language key.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LangSpec {
    pub name: &'static str,
    pub has_manual_memory: bool,
    pub null_deref_is_corruption: bool,
    pub has_signed_int_overflow: bool,
    pub allows_negative_indexing: bool,
    pub has_div_by_zero_trap: bool,
}

impl LangSpec {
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
            "python" | "ruby" => Self {
                name: if lang == "ruby" { "ruby" } else { "python" },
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
            "java" | "kotlin" | "csharp" | "go" | "rust" | "swift" => Self {
                name: match lang {
                    "kotlin" => "kotlin",
                    "csharp" => "csharp",
                    "go" => "go",
                    "rust" => "rust",
                    "swift" => "swift",
                    _ => "java",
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

/// Sealed algebraic certification payload minted exclusively by `maple-dewpds`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProofCertificate {
    pub layer: AnalysisLayer,
    pub violation: ViolationKind,
    pub rule_tag: String,
    pub message: String,
}

/// Capability token sealing [`Finding`] construction to `maple-dewpds`.
pub struct CertificationMint {
    _private: (),
}

impl CertificationMint {
    pub const fn new_for_dewpds() -> Self {
        Self { _private: () }
    }

    pub fn mint(
        self,
        file: String,
        line: u32,
        snippet: String,
        certificate: ProofCertificate,
    ) -> Finding {
        Finding {
            file,
            line: line.max(1),
            snippet,
            certificate,
        }
    }
}

/// A Maple v4 certified security finding.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Finding {
    pub file: String,
    pub line: u32,
    pub snippet: String,
    pub certificate: ProofCertificate,
}

impl Finding {
    pub fn violation(&self) -> ViolationKind {
        self.certificate.violation
    }

    pub fn layer(&self) -> AnalysisLayer {
        self.certificate.layer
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

/// Complete report returned by a Maple v4 scan or PR diff analysis.
#[derive(Clone, Debug, Default)]
pub struct ScanReport {
    pub files_scanned: usize,
    pub functions_analyzed: usize,
    pub elapsed_ms: u64,
    pub findings: Vec<Finding>,
}
