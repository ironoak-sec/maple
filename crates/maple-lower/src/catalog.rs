//! Declarative security posture catalog & minimal OS/language process-boundary
//! ABI primitives for Maple V2.
//!
//! - **Primitive 4 (Posture):** built-in rule metadata (`SAST_RULES`), weak
//!   crypto/PRNG/TLS direct checks (`DIRECT_RULES`), hardcoded secret detection,
//!   template auto-escape posture (`TEMPLATE_RULES`), and config-absence
//!   typestate rules (`TYPESTATE_RULES`: XXE hardening, unsafe deserializers,
//!   insecure cookies).
//! - **Primitives 1–3 (Dataflow / Typestate / SMT):** zero framework catalogs!
//!   Only two tiny, auditable OS/language process-boundary ABI kernels live
//!   here (`lookup_process_source_expr`/`lookup_os_io_source` and
//!   `lookup_os_exec_sink`). All SQL, HTML/XSS, XPath, LDAP, URL/SSRF, and
//!   FilePath sinks across arbitrary frameworks are inferred purely from
//!   embedded grammar templates and verified by Maple's differential parsers.

use maple_abi::{
    ALL_INJECTION_HAZ, HAZ_CMDI, HAZ_CODEI, HAZ_COOKIE_INSEC, HAZ_CRYPTO_WEAK, HAZ_DESER,
    HAZ_HEADER, HAZ_LDAPI, HAZ_LOGI, HAZ_MEM_OOB, HAZ_PATH, HAZ_REDIRECT, HAZ_SECRET_LEAK,
    HAZ_SQLI, HAZ_SSRF, HAZ_SSTI, HAZ_TLS_BYPASS, HAZ_TRUSTBOUND, HAZ_XPATHI, HAZ_XSS, HAZ_XXE,
    TS_ALLOCATED, TS_COOKIE_NO_SECURE, TS_DESER_SAFE, TS_DESER_UNSAFE, TS_FREED, TS_MAYBE_NULL,
    TS_PTR_OFFSET, TS_XML_UNSAFE,
};

pub use crate::boundary::{
    ENTRYPOINT_DECORATORS, ENTRYPOINT_PARAM_HINTS, OsExecSink, REQUEST_PARAM_TYPES,
    is_entrypoint_fn, is_infra_param, is_non_exec_for_zero_catalog, is_pure_predicate_or_numeric,
    is_request_param, is_reversible_decoder, is_shell_binary, is_string_view_passthrough,
    is_typed_scalar_safe, lookup_os_exec_sink, lookup_os_io_source, lookup_process_source_expr,
};

/// Template interpolation syntax for HTML/XML template rendering posture checks.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TemplateSyntax {
    /// Auto-escaped `{{ ... }}` templates (Jinja2, minijinja, Twig, Blade, Django,
    /// Handlebars, Go `html/template`).
    BraceDouble,
    /// ERB `<%= ... %>` templates (`require_explicit_escape` distinguishes raw `ERB.new`
    /// from auto-escaped ActionView / Rails templates).
    Erb { require_explicit_escape: bool },
    /// XSLT stylesheets (`<xsl:value-of .../>` and `{...}` attribute value templates).
    Xslt,
}

/// Compiler-internal typestate bit for XML factories/parsers proven hardened against XXE
/// (lives in `ts_must_safe`, AND-joined across CFG branches).
pub const TS_XML_HARDENED: u64 = 1u64 << 50;

// -----------------------------------------------------------------------------
// Rule Registry (Exact 40 Built-in Maple SAST Rules, rule_id = 1..=40)
// -----------------------------------------------------------------------------

/// Metadata for a built-in Maple SAST rule.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RuleInfo {
    pub rule_id: u32,
    pub id: &'static str,
    pub name: &'static str,
    pub cwe: &'static str,
    pub severity: &'static str,
    pub hazard_mask: u64,
    pub secondary_lang: Option<&'static str>,
    pub description: &'static str,
}

const fn rule_info(
    rule_id: u32,
    id: &'static str,
    name: &'static str,
    cwe: &'static str,
    severity: &'static str,
    hazard_mask: u64,
    description: &'static str,
) -> RuleInfo {
    RuleInfo {
        rule_id,
        id,
        name,
        cwe,
        severity,
        hazard_mask,
        secondary_lang: None,
        description,
    }
}

impl RuleInfo {
    const fn with_lang(mut self, lang: &'static str) -> Self {
        self.secondary_lang = Some(lang);
        self
    }
}

/// Complete built-in Maple SAST rule catalog (`rule_id = 1..=40`).
pub const SAST_RULES: &[RuleInfo] = &[
    rule_info(
        1,
        "maple/sqli",
        "SQL Injection",
        "CWE-89",
        "critical",
        HAZ_SQLI,
        "Untrusted input flows into a dynamically constructed SQL query without parameterization.",
    )
    .with_lang("sql"),
    rule_info(
        2,
        "maple/cmdi",
        "OS Command Injection",
        "CWE-78",
        "critical",
        HAZ_CMDI,
        "Untrusted input flows into an operating system command or shell execution sink.",
    )
    .with_lang("bash"),
    rule_info(
        3,
        "maple/xss",
        "Cross-Site Scripting (XSS)",
        "CWE-79",
        "high",
        HAZ_XSS,
        "Untrusted input is rendered into HTML or HTTP response output without contextual encoding.",
    )
    .with_lang("html"),
    rule_info(
        4,
        "maple/path-traversal",
        "Path Traversal",
        "CWE-22",
        "high",
        HAZ_PATH,
        "Untrusted input controls a filesystem path without canonicalization or allowlist validation.",
    ),
    rule_info(
        5,
        "maple/ssrf",
        "Server-Side Request Forgery (SSRF)",
        "CWE-918",
        "high",
        HAZ_SSRF,
        "Untrusted input controls the destination URL of an outbound network request.",
    ),
    rule_info(
        6,
        "maple/unsafe-deserialization",
        "Unsafe Deserialization",
        "CWE-502",
        "critical",
        HAZ_DESER,
        "Untrusted data is passed to an unsafe object deserialization routine.",
    ),
    rule_info(
        7,
        "maple/xxe",
        "XML External Entity (XXE) Injection",
        "CWE-611",
        "high",
        HAZ_XXE,
        "Untrusted XML is parsed without disabling external entity or DTD resolution.",
    ),
    rule_info(
        8,
        "maple/ldapi",
        "LDAP Injection",
        "CWE-90",
        "high",
        HAZ_LDAPI,
        "Untrusted input is interpolated into an LDAP filter or distinguished name without escaping.",
    ),
    rule_info(
        9,
        "maple/xpathi",
        "XPath Injection",
        "CWE-643",
        "high",
        HAZ_XPATHI,
        "Untrusted input is concatenated into an XPath expression without escaping or variables.",
    ),
    rule_info(
        10,
        "maple/code-injection",
        "Code Injection / Dynamic Evaluation",
        "CWE-94",
        "critical",
        HAZ_CODEI,
        "Untrusted input reaches a dynamic code or expression evaluation sink.",
    ),
    rule_info(
        11,
        "maple/open-redirect",
        "Open Redirect",
        "CWE-601",
        "medium",
        HAZ_REDIRECT,
        "Untrusted input controls an HTTP redirect destination without host validation.",
    ),
    rule_info(
        12,
        "maple/header-injection",
        "HTTP Header / CRLF Injection",
        "CWE-113",
        "medium",
        HAZ_HEADER,
        "Untrusted input flows into an HTTP response header without CR/LF sanitization.",
    ),
    rule_info(
        13,
        "maple/log-injection",
        "Log Injection",
        "CWE-117",
        "low",
        HAZ_LOGI,
        "Untrusted input flows directly into log output without newline neutralization.",
    ),
    rule_info(
        14,
        "maple/ssti",
        "Server-Side Template Injection (SSTI)",
        "CWE-1336",
        "critical",
        HAZ_SSTI,
        "Untrusted input is compiled or rendered directly as a server-side template.",
    ),
    rule_info(
        15,
        "maple/trust-boundary",
        "Trust Boundary Violation",
        "CWE-501",
        "medium",
        HAZ_TRUSTBOUND,
        "Untrusted user input is stored directly in a trusted session or security context.",
    ),
    rule_info(
        16,
        "maple/weak-cipher",
        "Weak Cipher or ECB Mode",
        "CWE-327",
        "high",
        HAZ_CRYPTO_WEAK,
        "Broken symmetric encryption algorithm (DES/3DES/RC2/RC4/Blowfish) or ECB block mode.",
    ),
    rule_info(
        17,
        "maple/weak-hash",
        "Weak Cryptographic Hash",
        "CWE-328",
        "medium",
        HAZ_CRYPTO_WEAK,
        "Cryptographically broken hash function (MD2/MD4/MD5/SHA-1).",
    ),
    rule_info(
        18,
        "maple/weak-prng",
        "Weak Pseudo-Random Number Generator",
        "CWE-338",
        "medium",
        HAZ_CRYPTO_WEAK,
        "Non-cryptographic PRNG used where unpredictable randomness is required.",
    ),
    rule_info(
        19,
        "maple/tls-bypass",
        "TLS Certificate Verification Disabled",
        "CWE-295",
        "high",
        HAZ_TLS_BYPASS,
        "TLS certificate or hostname verification is explicitly disabled.",
    ),
    rule_info(
        20,
        "maple/insecure-cookie",
        "Insecure Cookie Configuration",
        "CWE-614",
        "medium",
        HAZ_COOKIE_INSEC,
        "HTTP cookie created with Secure or HttpOnly flag explicitly disabled.",
    ),
    rule_info(
        21,
        "maple/hardcoded-secret",
        "Hardcoded Secret or Credential",
        "CWE-798",
        "high",
        HAZ_SECRET_LEAK,
        "Sensitive credential, API key, or private key material is embedded directly in source code.",
    ),
    rule_info(
        22,
        "maple/null-deref",
        "Null / None Dereference",
        "CWE-476",
        "medium",
        TS_MAYBE_NULL,
        "A value that may be null or None (such as a single-argument dictionary lookup) is dereferenced without a null check.",
    ),
    rule_info(
        23,
        "maple/use-after-free",
        "Use-After-Free",
        "CWE-416",
        "critical",
        TS_FREED,
        "Memory or a resource is dereferenced or accessed after being freed.",
    ),
    rule_info(
        24,
        "maple/double-free",
        "Double Free",
        "CWE-415",
        "critical",
        TS_FREED,
        "Previously freed memory is passed to a deallocation routine more than once.",
    ),
    rule_info(
        25,
        "maple/format-string",
        "Externally-Controlled Format String",
        "CWE-134",
        "high",
        ALL_INJECTION_HAZ,
        "Untrusted input is passed as the format string argument to a printf-family formatting function.",
    ),
    rule_info(
        26,
        "maple/buffer-overflow",
        "Out-of-Bounds Write / Buffer Overflow",
        "CWE-787",
        "critical",
        ALL_INJECTION_HAZ,
        "Data is written beyond the bounds of an allocated buffer without proper length validation.",
    ),
    rule_info(
        27,
        "maple/oob-read",
        "Out-of-Bounds Read",
        "CWE-125",
        "high",
        ALL_INJECTION_HAZ,
        "Memory is read past the bounds of an allocated buffer or array.",
    ),
    rule_info(
        28,
        "maple/div-by-zero",
        "Divide By Zero",
        "CWE-369",
        "medium",
        0,
        "A division or modulo operation executes with a zero or unchecked untrusted divisor.",
    ),
    rule_info(
        29,
        "maple/memory-leak",
        "Memory Leak",
        "CWE-401",
        "medium",
        TS_ALLOCATED,
        "Dynamically allocated memory is not released before all references go out of scope.",
    ),
    rule_info(
        30,
        "maple/invalid-free-offset",
        "Free of Pointer Not at Start of Buffer",
        "CWE-761",
        "high",
        TS_PTR_OFFSET,
        "A pointer that has been offset from its allocation base is passed to a deallocation routine.",
    ),
    rule_info(
        31,
        "maple/int-overflow",
        "Integer Overflow or Wraparound",
        "CWE-190",
        "high",
        HAZ_MEM_OOB,
        "Arithmetic on untrusted or unchecked integer operands can overflow or wrap around before allocation or indexing.",
    ),
    rule_info(
        32,
        "maple/infinite-loop",
        "Loop with Unreachable Exit Condition",
        "CWE-835",
        "medium",
        0,
        "A loop executes with an exit condition that can never become false or has no terminating break path.",
    ),
    rule_info(
        33,
        "maple/uncontrolled-recursion",
        "Uncontrolled Recursion",
        "CWE-674",
        "medium",
        0,
        "A recursive function lacks a bounded base case or depth limit on untrusted input.",
    ),
    rule_info(
        34,
        "maple/wrong-return-check",
        "Incorrect Check of Function Return Value",
        "CWE-253",
        "medium",
        0,
        "The return value of a security-sensitive or fallible function is checked against the wrong error sentinel.",
    ),
    rule_info(
        35,
        "maple/cleartext-storage",
        "Cleartext Storage of Sensitive Information",
        "CWE-312",
        "high",
        HAZ_SECRET_LEAK,
        "Sensitive credentials or private data are stored without encryption or adequate filesystem protection.",
    ),
    rule_info(
        36,
        "maple/cleartext-transport",
        "Cleartext Transmission of Sensitive Information",
        "CWE-319",
        "high",
        HAZ_TLS_BYPASS,
        "Sensitive credentials or authorization tokens are transmitted over an unencrypted plaintext channel.",
    ),
    rule_info(
        37,
        "maple/redos",
        "Inefficient Regular Expression Complexity (ReDoS)",
        "CWE-1333",
        "medium",
        0,
        "A regular expression with catastrophic backtracking is evaluated on untrusted input.",
    ),
    rule_info(
        38,
        "maple/uninitialized-var",
        "Use of Uninitialized Variable",
        "CWE-457",
        "medium",
        0,
        "A local variable is read before being definitively initialized on all control-flow paths.",
    ),
    rule_info(
        39,
        "maple/resource-exhaustion",
        "Uncontrolled Resource Consumption",
        "CWE-400",
        "medium",
        0,
        "Untrusted external input controls loop iteration count or resource consumption without an upper-bound check.",
    ),
    rule_info(
        40,
        "maple/uncontrolled-allocation",
        "Memory Allocation with Excessive Size Value",
        "CWE-789",
        "high",
        0,
        "Untrusted external input controls heap, array, or collection allocation capacity without an upper-bound check.",
    ),
    rule_info(
        41,
        "maple/resource-leak",
        "Improper Resource Shutdown or Release",
        "CWE-775",
        "medium",
        0,
        "An acquired OS file descriptor, stream, or handle is leaked on exit or released with a mismatched shutdown API.",
    ),
];

/// Returns all built-in Maple SAST rules.
pub fn all_sast_rules() -> &'static [RuleInfo] {
    SAST_RULES
}

/// Looks up a built-in rule by its numeric `rule_id`.
pub fn rule_by_id(rule_id: u32) -> Option<&'static RuleInfo> {
    SAST_RULES.iter().find(|r| r.rule_id == rule_id)
}

// -----------------------------------------------------------------------------
// Primitive #4: Config-Absence Typestate Rules (XXE, Deserializer, Cookie)
// -----------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TypestateAction {
    SetRet(u64),
    SetRecv(u64),
    ClearRecv(u64),
    CheckRecv {
        rule_id: u32,
        mask: u64,
    },
    ToggleRecvOnBoolArg {
        arg_idx: usize,
        on_true_clear: u64,
        on_true_set: u64,
        on_false_clear: u64,
        on_false_set: u64,
    },
    XmlFeatureToggle,
    DeserPermissionCheck,
}

#[derive(Clone, Copy, Debug)]
pub struct TypestateRule {
    pub langs: &'static str,
    pub methods: &'static str,
    pub callees: &'static str,
    pub action: TypestateAction,
}

pub const TYPESTATE_RULES: &[TypestateRule] = &[
    TypestateRule {
        langs: "java kotlin csharp",
        methods: "newdocumentbuilder newsaxparser newtransformer newxmlreader",
        callees: "documentbuilderfactory.newinstance saxparserfactory.newinstance \
            xmlinputfactory.newinstance transformerfactory.newinstance schemafactory.newinstance \
            xmlreaderfactory.createxmlreader xmlparserfactory.newinstance",
        action: TypestateAction::SetRet(TS_XML_UNSAFE),
    },
    TypestateRule {
        langs: "python",
        methods: "make_parser",
        callees: "xml.sax.make_parser",
        action: TypestateAction::SetRet(TS_XML_HARDENED),
    },
    TypestateRule {
        langs: "java kotlin python",
        methods: "setfeature setproperty setattribute setexpandentityreferences",
        callees: "",
        action: TypestateAction::XmlFeatureToggle,
    },
    TypestateRule {
        langs: "java kotlin python",
        methods: "parse transform createxmlstreamreader createxmleventreader",
        callees: "",
        action: TypestateAction::CheckRecv {
            rule_id: 7,
            mask: TS_XML_UNSAFE,
        },
    },
    TypestateRule {
        langs: "java kotlin",
        methods: "setupdefaultsecurity",
        callees: "",
        action: TypestateAction::SetRecv(TS_DESER_SAFE),
    },
    TypestateRule {
        langs: "java kotlin",
        methods: "addpermission allowtypesbywildcard allowtypesbyregexp",
        callees: "",
        action: TypestateAction::DeserPermissionCheck,
    },
    TypestateRule {
        langs: "java kotlin",
        methods: "enabledefaulttyping activatedefaulttyping",
        callees: "",
        action: TypestateAction::SetRecv(TS_DESER_UNSAFE),
    },
    TypestateRule {
        langs: "java kotlin",
        methods: "deactivatedefaulttyping",
        callees: "",
        action: TypestateAction::ClearRecv(TS_DESER_UNSAFE),
    },
    TypestateRule {
        langs: "java kotlin",
        methods: "readvalue treetovalue",
        callees: "",
        action: TypestateAction::CheckRecv {
            rule_id: 6,
            mask: TS_DESER_UNSAFE,
        },
    },
    TypestateRule {
        langs: "java kotlin csharp",
        methods: "cookie httpcookie",
        callees: "",
        action: TypestateAction::SetRet(TS_COOKIE_NO_SECURE),
    },
    TypestateRule {
        langs: "java kotlin",
        methods: "setsecure",
        callees: "",
        action: TypestateAction::ToggleRecvOnBoolArg {
            arg_idx: 0,
            on_true_clear: TS_COOKIE_NO_SECURE,
            on_true_set: 0,
            on_false_clear: 0,
            on_false_set: TS_COOKIE_NO_SECURE,
        },
    },
    TypestateRule {
        langs: "java kotlin",
        methods: "addcookie",
        callees: "",
        action: TypestateAction::CheckRecv {
            rule_id: 20,
            mask: TS_COOKIE_NO_SECURE,
        },
    },
];

pub fn lookup_typestate(
    lang: &str,
    full_callee: &str,
    method_leaf: &str,
) -> Option<&'static TypestateRule> {
    let full_low = full_callee.to_ascii_lowercase();
    let leaf_low = method_leaf.to_ascii_lowercase();
    for rule in TYPESTATE_RULES {
        if !lang_matches(rule.langs, lang) {
            continue;
        }
        if callee_suffix_matches(rule.callees, &full_low)
            || token_list_contains(rule.methods, &leaf_low)
        {
            return Some(rule);
        }
    }
    None
}

// -----------------------------------------------------------------------------
// Primitive #4: Template Auto-Escape Posture Rules
// -----------------------------------------------------------------------------

#[derive(Clone, Copy, Debug)]
pub struct TemplateRule {
    pub langs: &'static str,
    pub methods: &'static str,
    pub callees: &'static str,
    pub template_arg: usize,
    pub syntax: TemplateSyntax,
}

pub const TEMPLATE_RULES: &[TemplateRule] = &[
    TemplateRule {
        langs: "python php php_only javascript typescript go rust",
        methods: "render_template_string from_string createtemplate renderstring",
        callees: "blade::render twig.createtemplate handlebars.compile nunjucks.renderstring",
        template_arg: 0,
        syntax: TemplateSyntax::BraceDouble,
    },
    TemplateRule {
        langs: "ruby",
        methods: "",
        callees: "erb.new",
        template_arg: 0,
        syntax: TemplateSyntax::Erb {
            require_explicit_escape: true,
        },
    },
    TemplateRule {
        langs: "ruby",
        methods: "render",
        callees: "",
        template_arg: 0,
        syntax: TemplateSyntax::Erb {
            require_explicit_escape: false,
        },
    },
    TemplateRule {
        langs: "python php php_only java csharp",
        methods: "importstylesheet xslt",
        callees: "lxml.etree.xslt xsltprocessor.importstylesheet",
        template_arg: 0,
        syntax: TemplateSyntax::Xslt,
    },
];

pub fn lookup_template_rule(
    lang: &str,
    full_callee: &str,
    method_leaf: &str,
) -> Option<&'static TemplateRule> {
    let full_low = full_callee.to_ascii_lowercase();
    let leaf_low = method_leaf.to_ascii_lowercase();
    for rule in TEMPLATE_RULES {
        if !lang_matches(rule.langs, lang) {
            continue;
        }
        if callee_suffix_matches(rule.callees, &full_low)
            || token_list_contains(rule.methods, &leaf_low)
        {
            return Some(rule);
        }
    }
    None
}

// -----------------------------------------------------------------------------
// Primitive #4: Direct Posture / Absence Rules (Crypto, PRNG, TLS, Secrets)
// -----------------------------------------------------------------------------

#[derive(Clone, Copy, Debug)]
pub struct DirectCallRule {
    pub langs: &'static str,
    pub methods: &'static str,
    pub callees: &'static str,
    pub arg_tokens: &'static str,
    pub rule_id: u32,
    pub message: &'static str,
}

pub const DIRECT_RULES: &[DirectCallRule] = &[
    DirectCallRule {
        langs: "",
        methods: "createcipheriv createcipher openssl_encrypt",
        callees: "cipher.getinstance des.newcipher rc4.newcipher blowfish.newcipher",
        arg_tokens: "des 3des desede rc2 rc4 arc4 blowfish ecb",
        rule_id: 16,
        message: "Weak symmetric cipher or ECB block mode detected.",
    },
    DirectCallRule {
        langs: "go",
        methods: "",
        callees: "des.newcipher des.newtripledescipher rc4.newcipher",
        arg_tokens: "",
        rule_id: 16,
        message: "Weak symmetric cipher (DES/3DES/RC4) detected.",
    },
    DirectCallRule {
        langs: "",
        methods: "md5 sha1",
        callees: "hashlib.md5 hashlib.sha1 md5.new sha1.new md5.create sha1.create \
            digest::md5.hexdigest digest::sha1.hexdigest",
        arg_tokens: "",
        rule_id: 17,
        message: "Cryptographically broken hash algorithm (MD5/SHA-1) detected.",
    },
    DirectCallRule {
        langs: "",
        methods: "createhash getinstance",
        callees: "messagedigest.getinstance crypto.createhash hashlib.new",
        arg_tokens: "md2 md4 md5 sha1 sha-1",
        rule_id: 17,
        message: "Cryptographically broken hash algorithm (MD2/MD4/MD5/SHA-1) detected.",
    },
    DirectCallRule {
        langs: "",
        methods: "mt_rand",
        callees: "math.random random.random random.randint random.randrange \
            java.util.random rand.intn rand.int",
        arg_tokens: "",
        rule_id: 18,
        message: "Non-cryptographic PRNG used; use a CSPRNG for security-sensitive randomness.",
    },
    DirectCallRule {
        langs: "c cpp php php_only",
        methods: "rand",
        callees: "",
        arg_tokens: "",
        rule_id: 18,
        message: "Non-cryptographic rand() PRNG detected.",
    },
    DirectCallRule {
        langs: "rust",
        methods: "danger_accept_invalid_certs danger_accept_invalid_hostnames",
        callees: "",
        arg_tokens: "true",
        rule_id: 19,
        message: "TLS certificate or hostname verification explicitly disabled.",
    },
];

pub const SECRET_VAR_STEMS: &str = "password passwd secret api_key apikey access_key accesskey \
    private_key privatekey auth_token authtoken jwt_secret client_secret db_password \
    encryption_key signing_key";

const PLACEHOLDER_TOKENS: &str = "changeme example placeholder your_ replace_me todo dummy fake \
    sample test localhost xxx *** ... null none empty";

pub fn is_hardcoded_secret_assignment(var_name: &str, literal: &str) -> bool {
    let vlow = var_name.to_ascii_lowercase();
    if !SECRET_VAR_STEMS
        .split_ascii_whitespace()
        .any(|s| vlow.contains(s))
    {
        return false;
    }
    let trimmed = literal.trim();
    if trimmed.len() < 6
        || trimmed.starts_with("${")
        || trimmed.starts_with('<')
        || trimmed.starts_with("env:")
        || trimmed.starts_with('$')
    {
        return false;
    }
    let llow = trimmed.to_ascii_lowercase();
    if PLACEHOLDER_TOKENS
        .split_ascii_whitespace()
        .any(|p| llow.contains(p))
    {
        return false;
    }
    let first = trimmed.as_bytes()[0];
    !trimmed.bytes().all(|b| b == first)
}

pub fn lookup_direct_call(
    lang: &str,
    full_callee: &str,
    method_leaf: &str,
    const_arg_strs: &[Option<String>],
) -> Option<&'static DirectCallRule> {
    let full_low = full_callee.to_ascii_lowercase();
    let leaf_low = method_leaf.to_ascii_lowercase();
    for rule in DIRECT_RULES {
        if !lang_matches(rule.langs, lang) {
            continue;
        }
        if !callee_suffix_matches(rule.callees, &full_low)
            && !token_list_contains(rule.methods, &leaf_low)
        {
            continue;
        }
        if rule.arg_tokens.is_empty() {
            return Some(rule);
        }
        let token_hit = const_arg_strs.iter().flatten().any(|s| {
            let up = s.to_ascii_lowercase();
            rule.arg_tokens.split_ascii_whitespace().any(|tok| {
                up == tok
                    || up.starts_with(&format!("{tok}/"))
                    || up.contains(&format!("/{tok}"))
                    || up.contains(&format!("-{tok}"))
                    || up.starts_with(&format!("{tok}-"))
            })
        });
        if token_hit {
            return Some(rule);
        }
    }
    None
}

pub fn is_tls_disable_kv(key: &str, bool_val: Option<bool>, int_val: Option<i64>) -> bool {
    match key.to_ascii_lowercase().as_str() {
        "verify"
        | "rejectunauthorized"
        | "ssl_verify"
        | "verify_ssl"
        | "curlopt_ssl_verifypeer"
        | "curlopt_ssl_verifyhost" => bool_val == Some(false) || int_val == Some(0),
        "insecureskipverify" | "danger_accept_invalid_certs" | "allowinvalidcertificates" => {
            bool_val == Some(true) || int_val == Some(1)
        }
        _ => false,
    }
}

// -----------------------------------------------------------------------------
// Zero-Alloc Whitespace-Delimited Table Matchers
// -----------------------------------------------------------------------------

#[inline]
pub(crate) fn token_list_contains(list: &str, needle: &str) -> bool {
    !list.is_empty() && list.split_ascii_whitespace().any(|tok| tok == needle)
}

#[inline]
fn lang_matches(langs: &str, lang: &str) -> bool {
    langs.is_empty() || token_list_contains(langs, lang)
}

#[inline]
pub(crate) fn callee_suffix_matches(callees: &str, full_low: &str) -> bool {
    if callees.is_empty() {
        return false;
    }
    let norm_full = if full_low.contains("::") {
        std::borrow::Cow::Owned(full_low.replace("::", "."))
    } else {
        std::borrow::Cow::Borrowed(full_low)
    };
    let f = norm_full.as_ref();
    callees.split_ascii_whitespace().any(|c| {
        let norm_c = if c.contains("::") {
            std::borrow::Cow::Owned(c.replace("::", "."))
        } else {
            std::borrow::Cow::Borrowed(c)
        };
        let cn = norm_c.as_ref();
        f == cn
            || (f.ends_with(cn)
                && f.as_bytes()
                    .get(f.len().saturating_sub(cn.len() + 1))
                    .is_some_and(|&b| b == b'.' || b == b':'))
    })
}
