//! Declarative polyglot security catalog for Maple V2.
//!
//! All external API boundary contracts (entrypoints, taint sources, sinks,
//! stdlib/RFC sanitizers, typestate transitions, template engines, and direct
//! posture checks) live here as compact, auditable static data tables.

use maple_abi::{
    ALL_INJECTION_HAZ, BIT_CLI_ARG, BIT_ENV_VAR, BIT_FILE_INPUT, BIT_HTTP_BODY, BIT_HTTP_COOKIE,
    BIT_HTTP_HEADER, BIT_HTTP_PARAM, BIT_IPC_NET, HAZ_CMDI, HAZ_CODEI, HAZ_COOKIE_INSEC,
    HAZ_CRYPTO_WEAK, HAZ_DESER, HAZ_HEADER, HAZ_LDAPI, HAZ_LOGI, HAZ_MEM_OOB, HAZ_PATH,
    HAZ_REDIRECT, HAZ_SECRET_LEAK, HAZ_SQLI, HAZ_SSRF, HAZ_SSTI, HAZ_TLS_BYPASS, HAZ_TRUSTBOUND,
    HAZ_XPATHI, HAZ_XSS, HAZ_XXE, MapleCharSet128, TS_ALLOCATED, TS_COOKIE_NO_SECURE,
    TS_DESER_SAFE, TS_DESER_UNSAFE, TS_FREED, TS_MAYBE_NULL, TS_PTR_OFFSET, TS_XML_UNSAFE,
};

/// Template interpolation syntax for HTML/XML template rendering sinks.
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
// Rule Registry (Exact 38 Built-in Maple SAST Rules, rule_id = 1..=38)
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

/// Complete built-in Maple SAST rule catalog (`rule_id = 1..=38`).
pub const SAST_RULES: &[RuleInfo] = &[
    RuleInfo {
        rule_id: 1,
        id: "maple/sqli",
        name: "SQL Injection",
        cwe: "CWE-89",
        severity: "critical",
        hazard_mask: HAZ_SQLI,
        secondary_lang: Some("sql"),
        description: "Untrusted input flows into a dynamically constructed SQL query without parameterization.",
    },
    RuleInfo {
        rule_id: 2,
        id: "maple/cmdi",
        name: "OS Command Injection",
        cwe: "CWE-78",
        severity: "critical",
        hazard_mask: HAZ_CMDI,
        secondary_lang: Some("bash"),
        description: "Untrusted input flows into an operating system command or shell execution sink.",
    },
    RuleInfo {
        rule_id: 3,
        id: "maple/xss",
        name: "Cross-Site Scripting (XSS)",
        cwe: "CWE-79",
        severity: "high",
        hazard_mask: HAZ_XSS,
        secondary_lang: Some("html"),
        description: "Untrusted input is rendered into HTML or HTTP response output without contextual encoding.",
    },
    RuleInfo {
        rule_id: 4,
        id: "maple/path-traversal",
        name: "Path Traversal",
        cwe: "CWE-22",
        severity: "high",
        hazard_mask: HAZ_PATH,
        secondary_lang: None,
        description: "Untrusted input controls a filesystem path without canonicalization or allowlist validation.",
    },
    RuleInfo {
        rule_id: 5,
        id: "maple/ssrf",
        name: "Server-Side Request Forgery (SSRF)",
        cwe: "CWE-918",
        severity: "high",
        hazard_mask: HAZ_SSRF,
        secondary_lang: None,
        description: "Untrusted input controls the destination URL of an outbound network request.",
    },
    RuleInfo {
        rule_id: 6,
        id: "maple/unsafe-deserialization",
        name: "Unsafe Deserialization",
        cwe: "CWE-502",
        severity: "critical",
        hazard_mask: HAZ_DESER,
        secondary_lang: None,
        description: "Untrusted data is passed to an unsafe object deserialization routine.",
    },
    RuleInfo {
        rule_id: 7,
        id: "maple/xxe",
        name: "XML External Entity (XXE) Injection",
        cwe: "CWE-611",
        severity: "high",
        hazard_mask: HAZ_XXE,
        secondary_lang: None,
        description: "Untrusted XML is parsed without disabling external entity or DTD resolution.",
    },
    RuleInfo {
        rule_id: 8,
        id: "maple/ldapi",
        name: "LDAP Injection",
        cwe: "CWE-90",
        severity: "high",
        hazard_mask: HAZ_LDAPI,
        secondary_lang: None,
        description: "Untrusted input is interpolated into an LDAP filter or distinguished name without escaping.",
    },
    RuleInfo {
        rule_id: 9,
        id: "maple/xpathi",
        name: "XPath Injection",
        cwe: "CWE-643",
        severity: "high",
        hazard_mask: HAZ_XPATHI,
        secondary_lang: None,
        description: "Untrusted input is concatenated into an XPath expression without escaping or variables.",
    },
    RuleInfo {
        rule_id: 10,
        id: "maple/code-injection",
        name: "Code Injection / Dynamic Evaluation",
        cwe: "CWE-94",
        severity: "critical",
        hazard_mask: HAZ_CODEI,
        secondary_lang: None,
        description: "Untrusted input reaches a dynamic code or expression evaluation sink.",
    },
    RuleInfo {
        rule_id: 11,
        id: "maple/open-redirect",
        name: "Open Redirect",
        cwe: "CWE-601",
        severity: "medium",
        hazard_mask: HAZ_REDIRECT,
        secondary_lang: None,
        description: "Untrusted input controls an HTTP redirect destination without host validation.",
    },
    RuleInfo {
        rule_id: 12,
        id: "maple/header-injection",
        name: "HTTP Header / CRLF Injection",
        cwe: "CWE-113",
        severity: "medium",
        hazard_mask: HAZ_HEADER,
        secondary_lang: None,
        description: "Untrusted input flows into an HTTP response header without CR/LF sanitization.",
    },
    RuleInfo {
        rule_id: 13,
        id: "maple/log-injection",
        name: "Log Injection",
        cwe: "CWE-117",
        severity: "low",
        hazard_mask: HAZ_LOGI,
        secondary_lang: None,
        description: "Untrusted input flows directly into log output without newline neutralization.",
    },
    RuleInfo {
        rule_id: 14,
        id: "maple/ssti",
        name: "Server-Side Template Injection (SSTI)",
        cwe: "CWE-1336",
        severity: "critical",
        hazard_mask: HAZ_SSTI,
        secondary_lang: None,
        description: "Untrusted input is compiled or rendered directly as a server-side template.",
    },
    RuleInfo {
        rule_id: 15,
        id: "maple/trust-boundary",
        name: "Trust Boundary Violation",
        cwe: "CWE-501",
        severity: "medium",
        hazard_mask: HAZ_TRUSTBOUND,
        secondary_lang: None,
        description: "Untrusted user input is stored directly in a trusted session or security context.",
    },
    RuleInfo {
        rule_id: 16,
        id: "maple/weak-cipher",
        name: "Weak Cipher or ECB Mode",
        cwe: "CWE-327",
        severity: "high",
        hazard_mask: HAZ_CRYPTO_WEAK,
        secondary_lang: None,
        description: "Broken symmetric encryption algorithm (DES/3DES/RC2/RC4/Blowfish) or ECB block mode.",
    },
    RuleInfo {
        rule_id: 17,
        id: "maple/weak-hash",
        name: "Weak Cryptographic Hash",
        cwe: "CWE-328",
        severity: "medium",
        hazard_mask: HAZ_CRYPTO_WEAK,
        secondary_lang: None,
        description: "Cryptographically broken hash function (MD2/MD4/MD5/SHA-1).",
    },
    RuleInfo {
        rule_id: 18,
        id: "maple/weak-prng",
        name: "Weak Pseudo-Random Number Generator",
        cwe: "CWE-338",
        severity: "medium",
        hazard_mask: HAZ_CRYPTO_WEAK,
        secondary_lang: None,
        description: "Non-cryptographic PRNG used where unpredictable randomness is required.",
    },
    RuleInfo {
        rule_id: 19,
        id: "maple/tls-bypass",
        name: "TLS Certificate Verification Disabled",
        cwe: "CWE-295",
        severity: "high",
        hazard_mask: HAZ_TLS_BYPASS,
        secondary_lang: None,
        description: "TLS certificate or hostname verification is explicitly disabled.",
    },
    RuleInfo {
        rule_id: 20,
        id: "maple/insecure-cookie",
        name: "Insecure Cookie Configuration",
        cwe: "CWE-614",
        severity: "medium",
        hazard_mask: HAZ_COOKIE_INSEC,
        secondary_lang: None,
        description: "HTTP cookie created with Secure or HttpOnly flag explicitly disabled.",
    },
    RuleInfo {
        rule_id: 21,
        id: "maple/hardcoded-secret",
        name: "Hardcoded Secret or Credential",
        cwe: "CWE-798",
        severity: "high",
        hazard_mask: HAZ_SECRET_LEAK,
        secondary_lang: None,
        description: "Sensitive credential, API key, or private key material is embedded directly in source code.",
    },
    RuleInfo {
        rule_id: 22,
        id: "maple/null-deref",
        name: "Null / None Dereference",
        cwe: "CWE-476",
        severity: "medium",
        hazard_mask: TS_MAYBE_NULL,
        secondary_lang: None,
        description: "A value that may be null or None (such as a single-argument dictionary lookup) is dereferenced without a null check.",
    },
    RuleInfo {
        rule_id: 23,
        id: "maple/use-after-free",
        name: "Use-After-Free",
        cwe: "CWE-416",
        severity: "critical",
        hazard_mask: TS_FREED,
        secondary_lang: None,
        description: "Memory or a resource is dereferenced or accessed after being freed.",
    },
    RuleInfo {
        rule_id: 24,
        id: "maple/double-free",
        name: "Double Free",
        cwe: "CWE-415",
        severity: "critical",
        hazard_mask: TS_FREED,
        secondary_lang: None,
        description: "Previously freed memory is passed to a deallocation routine more than once.",
    },
    RuleInfo {
        rule_id: 25,
        id: "maple/format-string",
        name: "Externally-Controlled Format String",
        cwe: "CWE-134",
        severity: "high",
        hazard_mask: ALL_INJECTION_HAZ,
        secondary_lang: None,
        description: "Untrusted input is passed as the format string argument to a printf-family formatting function.",
    },
    RuleInfo {
        rule_id: 26,
        id: "maple/buffer-overflow",
        name: "Out-of-Bounds Write / Buffer Overflow",
        cwe: "CWE-787",
        severity: "critical",
        hazard_mask: ALL_INJECTION_HAZ,
        secondary_lang: None,
        description: "Data is written beyond the bounds of an allocated buffer without proper length validation.",
    },
    RuleInfo {
        rule_id: 27,
        id: "maple/oob-read",
        name: "Out-of-Bounds Read",
        cwe: "CWE-125",
        severity: "high",
        hazard_mask: ALL_INJECTION_HAZ,
        secondary_lang: None,
        description: "Memory is read past the bounds of an allocated buffer or array.",
    },
    RuleInfo {
        rule_id: 28,
        id: "maple/div-by-zero",
        name: "Divide By Zero",
        cwe: "CWE-369",
        severity: "medium",
        hazard_mask: 0,
        secondary_lang: None,
        description: "A division or modulo operation executes with a zero or unchecked untrusted divisor.",
    },
    RuleInfo {
        rule_id: 29,
        id: "maple/memory-leak",
        name: "Memory Leak",
        cwe: "CWE-401",
        severity: "medium",
        hazard_mask: TS_ALLOCATED,
        secondary_lang: None,
        description: "Dynamically allocated memory is not released before all references go out of scope.",
    },
    RuleInfo {
        rule_id: 30,
        id: "maple/invalid-free-offset",
        name: "Free of Pointer Not at Start of Buffer",
        cwe: "CWE-761",
        severity: "high",
        hazard_mask: TS_PTR_OFFSET,
        secondary_lang: None,
        description: "A pointer that has been offset from its allocation base is passed to a deallocation routine.",
    },
    RuleInfo {
        rule_id: 31,
        id: "maple/int-overflow",
        name: "Integer Overflow or Wraparound",
        cwe: "CWE-190",
        severity: "high",
        hazard_mask: HAZ_MEM_OOB,
        secondary_lang: None,
        description: "Arithmetic on untrusted or unchecked integer operands can overflow or wrap around before allocation or indexing.",
    },
    RuleInfo {
        rule_id: 32,
        id: "maple/infinite-loop",
        name: "Loop with Unreachable Exit Condition",
        cwe: "CWE-835",
        severity: "medium",
        hazard_mask: 0,
        secondary_lang: None,
        description: "A loop executes with an exit condition that can never become false or has no terminating break path.",
    },
    RuleInfo {
        rule_id: 33,
        id: "maple/uncontrolled-recursion",
        name: "Uncontrolled Recursion",
        cwe: "CWE-674",
        severity: "medium",
        hazard_mask: 0,
        secondary_lang: None,
        description: "A recursive function lacks a bounded base case or depth limit on untrusted input.",
    },
    RuleInfo {
        rule_id: 34,
        id: "maple/wrong-return-check",
        name: "Incorrect Check of Function Return Value",
        cwe: "CWE-253",
        severity: "medium",
        hazard_mask: 0,
        secondary_lang: None,
        description: "The return value of a security-sensitive or fallible function is checked against the wrong error sentinel.",
    },
    RuleInfo {
        rule_id: 35,
        id: "maple/cleartext-storage",
        name: "Cleartext Storage of Sensitive Information",
        cwe: "CWE-312",
        severity: "high",
        hazard_mask: HAZ_SECRET_LEAK,
        secondary_lang: None,
        description: "Sensitive credentials or private data are stored without encryption or adequate filesystem protection.",
    },
    RuleInfo {
        rule_id: 36,
        id: "maple/cleartext-transport",
        name: "Cleartext Transmission of Sensitive Information",
        cwe: "CWE-319",
        severity: "high",
        hazard_mask: HAZ_TLS_BYPASS,
        secondary_lang: None,
        description: "Sensitive credentials or authorization tokens are transmitted over an unencrypted plaintext channel.",
    },
    RuleInfo {
        rule_id: 37,
        id: "maple/redos",
        name: "Inefficient Regular Expression Complexity (ReDoS)",
        cwe: "CWE-1333",
        severity: "medium",
        hazard_mask: 0,
        secondary_lang: None,
        description: "A regular expression with catastrophic backtracking is evaluated on untrusted input.",
    },
    RuleInfo {
        rule_id: 38,
        id: "maple/uninitialized-var",
        name: "Use of Uninitialized Variable",
        cwe: "CWE-457",
        severity: "medium",
        hazard_mask: 0,
        secondary_lang: None,
        description: "A local variable is read before being definitively initialized on all control-flow paths.",
    },
    RuleInfo {
        rule_id: 39,
        id: "maple/resource-exhaustion",
        name: "Uncontrolled Resource Consumption",
        cwe: "CWE-400",
        severity: "medium",
        hazard_mask: 0,
        secondary_lang: None,
        description: "Untrusted external input controls loop iteration count or resource consumption without an upper-bound check.",
    },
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
// Entrypoint & Scalar Type Tables
// -----------------------------------------------------------------------------

pub const ENTRYPOINT_DECORATORS: &str = "route get post put delete patch head options \
    requestmapping getmapping postmapping putmapping deletemapping patchmapping \
    httpget httppost httpput httpdelete httppatch api_view endpoint webservlet webfilter \
    path controller restcontroller apicontroller handler websocket graphql query_field mutation_field";

pub const REQUEST_PARAM_TYPES: &str = "httpservletrequest servletrequest httprequest httprequestbase \
    httpcontext http.request *http.request serverrequest webrequest incomingmessage request \
    iformcollection iformfile multipartfile routingcontext applicationcall routingcall \
    gin.context echo.context fiber.ctx";

pub const ENTRYPOINT_PARAM_HINTS: &str = "requestparam pathvariable requestbody requestheader \
    cookievalue queryparam pathparam headerparam formparam matrixparam beanparam \
    fromquery frombody fromroute fromheader fromform query path body header cookie form";

const RUST_REQUEST_EXTRACTORS: &str = "query path form json httprequest";

const INFRA_PARAM_NAMES: &str = "self this cls res resp response w out writer ctx context \
    logger log conn db tx pool client bus store repo service helper config cfg opts options _";

const INFRA_PARAM_TYPES: &str = "connection sqlconnection idbconnection dbconnection datasource \
    entitymanager jdbctemplate statement preparedstatement callablestatement \
    httpresponse httpservletresponse servletresponse responsewriter writer printwriter \
    outputstream logger ilogger context httpcontext cancellationtoken bus client httpclient \
    sql.db sql.tx db tx pool";

const STRICT_SCALAR_TYPES: &str = "int integer int8 int16 int32 int64 uint uint8 uint16 uint32 \
    uint64 uintptr i8 i16 i32 i64 i128 isize u8 u16 u32 u64 u128 usize f32 f64 float float32 \
    float64 double decimal short long byte sbyte bool boolean size_t ssize_t ptrdiff_t off_t \
    int32_t int64_t uint32_t uint64_t unsigned signed number";

/// Returns `true` when `ty` is a compile/runtime-enforced numeric or boolean scalar in `lang`.
/// Erased type annotations in Python/TypeScript are NEVER treated as runtime-safe.
pub fn is_typed_scalar_safe(lang: &str, ty: &str) -> bool {
    if matches!(
        lang,
        "python" | "typescript" | "javascript" | "ruby" | "bash"
    ) {
        return false;
    }
    let clean = ty
        .trim()
        .trim_start_matches("const ")
        .trim_start_matches("mut ")
        .trim_start_matches('&')
        .trim_end_matches('?')
        .trim()
        .to_ascii_lowercase();
    if clean.contains('*') || clean.contains('[') || clean.contains("char") || clean.contains("str")
    {
        return false;
    }
    token_list_contains(STRICT_SCALAR_TYPES, &clean)
}

fn normalize_annotation_leaf(ann: &str) -> String {
    let s = ann
        .trim()
        .trim_start_matches('@')
        .trim_start_matches("#[")
        .trim_start_matches('[')
        .trim_end_matches(']');
    let head = s.split('(').next().unwrap_or(s).trim();
    head.rsplit(['.', ':', ' '])
        .next()
        .unwrap_or(head)
        .to_ascii_lowercase()
}

pub fn is_entrypoint_fn(
    lang: &str,
    name: &str,
    annotations: &[String],
    params: &[(String, Option<String>, Vec<String>)],
) -> bool {
    if annotations
        .iter()
        .any(|a| token_list_contains(ENTRYPOINT_DECORATORS, &normalize_annotation_leaf(a)))
    {
        return true;
    }
    if matches!(
        name,
        "doGet" | "doPost" | "doPut" | "doDelete" | "doPatch" | "service" | "ServeHTTP"
    ) {
        return true;
    }
    if lang == "go"
        && params.len() == 2
        && params[1]
            .1
            .as_deref()
            .is_some_and(|t| t.to_ascii_lowercase().contains("http.request"))
    {
        return true;
    }
    params
        .iter()
        .any(|(_, ty, anns)| is_request_param(lang, ty.as_deref(), anns))
}

pub fn is_request_param(lang: &str, ty: Option<&str>, annotations: &[String]) -> bool {
    if annotations
        .iter()
        .any(|a| token_list_contains(ENTRYPOINT_PARAM_HINTS, &normalize_annotation_leaf(a)))
    {
        return true;
    }
    if let Some(t) = ty {
        let low = t.trim().to_ascii_lowercase();
        let has_generics = low.contains('<');
        let leaf = low
            .split('<')
            .next()
            .unwrap_or(&low)
            .trim_start_matches('*')
            .trim_start_matches('&')
            .trim();
        let tail = leaf.rsplit(['.', ':', '/']).next().unwrap_or(leaf);
        if token_list_contains(REQUEST_PARAM_TYPES, leaf)
            || token_list_contains(REQUEST_PARAM_TYPES, tail)
        {
            return true;
        }
        if lang == "rust" && has_generics && token_list_contains(RUST_REQUEST_EXTRACTORS, tail) {
            return true;
        }
    }
    false
}

/// Returns `true` if a parameter is an infrastructure/context/connection/response handle
/// rather than attacker-controlled data (used when seeding standalone uncalled entrypoints).
pub fn is_infra_param(param_name: &str, param_ty: Option<&str>) -> bool {
    let nlow = param_name.trim().to_ascii_lowercase();
    if token_list_contains(INFRA_PARAM_NAMES, &nlow) {
        return true;
    }
    if let Some(t) = param_ty {
        let low = t.trim().to_ascii_lowercase();
        let leaf = low
            .split('<')
            .next()
            .unwrap_or(&low)
            .trim_start_matches('*')
            .trim_start_matches('&')
            .trim_start_matches("mut ")
            .trim();
        let tail = leaf.rsplit(['.', ':', '/']).next().unwrap_or(leaf);
        if token_list_contains(INFRA_PARAM_TYPES, leaf)
            || token_list_contains(INFRA_PARAM_TYPES, tail)
        {
            return true;
        }
    }
    false
}

// -----------------------------------------------------------------------------
// Taint Sources (Declarative Data Tables)
// -----------------------------------------------------------------------------

#[derive(Clone, Copy, Debug)]
pub struct SourceRule {
    pub langs: &'static str,
    pub names: &'static str,
    pub taint_mask: u64,
}

pub const SOURCE_EXPRS: &[SourceRule] = &[
    SourceRule {
        langs: "php php_only",
        names: "$_get $_post $_request",
        taint_mask: BIT_HTTP_PARAM | ALL_INJECTION_HAZ,
    },
    SourceRule {
        langs: "php php_only",
        names: "$_cookie",
        taint_mask: BIT_HTTP_COOKIE | ALL_INJECTION_HAZ,
    },
    SourceRule {
        langs: "php php_only",
        names: "$_files",
        taint_mask: BIT_HTTP_BODY | ALL_INJECTION_HAZ,
    },
    SourceRule {
        langs: "php php_only",
        names: "$_server",
        taint_mask: BIT_HTTP_HEADER | ALL_INJECTION_HAZ,
    },
    SourceRule {
        langs: "php php_only",
        names: "$_env",
        taint_mask: BIT_ENV_VAR | ALL_INJECTION_HAZ,
    },
    SourceRule {
        langs: "",
        names: "req.query req.params req.url req.originalurl req.path request.args request.form \
            request.values request.query_params request.path_params request.query request.params \
            request.get request.post request.query_parameters request.request_parameters \
            request.querystring request.query_string request.rawurl request.path request.url \
            httpcontext.request r.form r.postform r.url.rawquery r.url.path ctx.query ctx.params \
            call.request.queryparameters call.parameters params",
        taint_mask: BIT_HTTP_PARAM | ALL_INJECTION_HAZ,
    },
    SourceRule {
        langs: "",
        names: "req.body request.body request.json request.data request.files r.body \
            ctx.request.body",
        taint_mask: BIT_HTTP_BODY | ALL_INJECTION_HAZ,
    },
    SourceRule {
        langs: "",
        names: "req.headers request.headers request.meta request.env request.environ \
            r.header ctx.headers",
        taint_mask: BIT_HTTP_HEADER | ALL_INJECTION_HAZ,
    },
    SourceRule {
        langs: "",
        names: "req.cookies request.cookies cookies",
        taint_mask: BIT_HTTP_COOKIE | ALL_INJECTION_HAZ,
    },
    SourceRule {
        langs: "",
        names: "sys.argv process.argv os.args argv std::env::args",
        taint_mask: BIT_CLI_ARG | ALL_INJECTION_HAZ,
    },
    SourceRule {
        langs: "",
        names: "os.environ process.env env",
        taint_mask: BIT_ENV_VAR | ALL_INJECTION_HAZ,
    },
    SourceRule {
        langs: "c cpp",
        names: "cin std::cin",
        taint_mask: BIT_CLI_ARG | ALL_INJECTION_HAZ,
    },
    SourceRule {
        langs: "bash",
        names: "$1 $2 $3 $4 $5 $6 $7 $8 $9 $@ $* 1 2 3 4 5 6 7 8 9 @ *",
        taint_mask: BIT_CLI_ARG | ALL_INJECTION_HAZ,
    },
];

pub const SOURCE_CALLS: &[SourceRule] = &[
    SourceRule {
        langs: "",
        names: "getparameter getparametervalues getparametermap getparameternames \
            getquerystring getpathinfo getrequesturi getrequesturl formvalue postformvalue \
            url.query queryparam pathparam postform get_json get_data query param \
            request.args.get request.form.get request.values.get request.json.get \
            url.searchparams.get searchparams.get filter_input call.receive call.receivetext",
        taint_mask: BIT_HTTP_PARAM | ALL_INJECTION_HAZ,
    },
    SourceRule {
        langs: "",
        names: "getheader getheaders getheadernames header.get req.get req.header \
            request.headers.get",
        taint_mask: BIT_HTTP_HEADER | ALL_INJECTION_HAZ,
    },
    SourceRule {
        langs: "",
        names: "getcookies getcookie cookie request.cookies.get",
        taint_mask: BIT_HTTP_COOKIE | ALL_INJECTION_HAZ,
    },
    SourceRule {
        langs: "",
        names: "getinputstream getreader getpart getparts",
        taint_mask: BIT_HTTP_BODY | ALL_INJECTION_HAZ,
    },
    SourceRule {
        langs: "",
        names: "getenv wgetenv _wgetenv os.getenv os.environ.get std::env::var env::var env::var_os env::args \
            std::env::args system.getenv environment.getenvironmentvariable",
        taint_mask: BIT_ENV_VAR | ALL_INJECTION_HAZ,
    },
    SourceRule {
        langs: "",
        names: "input raw_input readline read_line sys.stdin.read sys.stdin.readline \
            console.readline streamreader.readline bufferedreader.readline \
            scanner.next scanner.nextline scanf fscanf gets fgets fgetws getline fread \
            stream_get_contents",
        taint_mask: BIT_FILE_INPUT | ALL_INJECTION_HAZ,
    },
    SourceRule {
        langs: "bash c cpp",
        names: "read",
        taint_mask: BIT_CLI_ARG | ALL_INJECTION_HAZ,
    },
    SourceRule {
        langs: "",
        names: "recv recvfrom recvmsg",
        taint_mask: BIT_IPC_NET | ALL_INJECTION_HAZ,
    },
];

pub fn lookup_source_expr(lang: &str, expr_path: &str) -> Option<u64> {
    let low = expr_path.to_ascii_lowercase();
    for r in SOURCE_EXPRS {
        if !lang_matches(r.langs, lang) {
            continue;
        }
        if token_list_contains(r.names, &low) {
            return Some(r.taint_mask);
        }
        for pat in r.names.split_ascii_whitespace() {
            if pat.contains('.') && low.ends_with(&format!(".{pat}")) {
                return Some(r.taint_mask);
            }
        }
    }
    None
}

pub fn lookup_source_call(lang: &str, full_callee: &str, method_leaf: &str) -> Option<u64> {
    let full_low = full_callee.to_ascii_lowercase();
    let leaf_low = method_leaf.to_ascii_lowercase();
    if leaf_low == "query" {
        let is_http = full_low.contains("url.")
            || full_low.contains("req.")
            || full_low.contains("request.")
            || full_low.contains("ctx.")
            || full_low == "c.query";
        if !is_http {
            return None;
        }
    }
    if leaf_low == "param" {
        let is_http = full_low.contains("req.")
            || full_low.contains("request.")
            || full_low.contains("ctx.")
            || full_low == "c.param";
        if !is_http {
            return None;
        }
    }
    for r in SOURCE_CALLS {
        if !lang_matches(r.langs, lang) {
            continue;
        }
        if token_list_contains(r.names, &full_low)
            || token_list_contains(r.names, &leaf_low)
            || callee_suffix_matches(r.names, &full_low)
        {
            return Some(r.taint_mask);
        }
    }
    None
}

// -----------------------------------------------------------------------------
// Taint Sinks (Declarative Data Table — All 15 Primitive #1 Families)
// -----------------------------------------------------------------------------

#[derive(Clone, Copy, Debug)]
pub struct SinkRule {
    pub langs: &'static str,
    pub methods: &'static str,
    pub callees: &'static str,
    pub recv_hints: &'static str,
    pub rule_id: u32,
    pub hazard_mask: u64,
    pub secondary_lang: Option<&'static str>,
    pub primary_arg: Option<usize>,
    pub array_execve_safe: bool,
    pub param_sql_arg: Option<usize>,
    /// When `true`, also check `recv_var` (for 0-arg object-payload sinks like `url.openConnection()`).
    pub check_recv: bool,
}

#[allow(clippy::too_many_arguments)]
const fn sink_rule(
    langs: &'static str,
    methods: &'static str,
    callees: &'static str,
    recv_hints: &'static str,
    rule_id: u32,
    hazard_mask: u64,
    secondary_lang: Option<&'static str>,
    primary_arg: Option<usize>,
) -> SinkRule {
    SinkRule {
        langs,
        methods,
        callees,
        recv_hints,
        rule_id,
        hazard_mask,
        secondary_lang,
        primary_arg,
        array_execve_safe: false,
        param_sql_arg: None,
        check_recv: false,
    }
}

pub const SINK_RULES: &[SinkRule] = &[
    // 1. SQL Injection (CWE-89)
    SinkRule {
        param_sql_arg: Some(1),
        ..sink_rule(
            "",
            "executequery executeupdate executebatch preparestatement preparecall \
             createnativequery createquery createsqlquery rawquery executesql fromsqlraw \
             executesqlraw find_by_sql exec_query select_all select_values executemany \
             executescript queryrow querycontext queryrowcontext execcontext \
             queryforobject queryforlist queryformap queryforrowset batchupdate \
             executereader executenonquery executescalar",
            "",
            "",
            1,
            HAZ_SQLI,
            Some("sql"),
            Some(0),
        )
    },
    // C# ADO.NET `new SqlCommand(sql, conn)` — arg 1 is `conn`, NOT bind params!
    sink_rule(
        "csharp",
        "sqlcommand oledbcommand odbccommand mysqlcommand npgsqlcommand sqlitecommand",
        "",
        "",
        1,
        HAZ_SQLI,
        Some("sql"),
        Some(0),
    ),
    // Procedural SQL functions where arg 0 is `$conn` and arg 1 is `$sql`
    sink_rule(
        "",
        "mysqli_query mysqli_multi_query pg_query sqlite_query mssql_query oci_parse \
         sqlite3_exec mysql_query pqexec",
        "",
        "",
        1,
        HAZ_SQLI,
        Some("sql"),
        None,
    ),
    SinkRule {
        param_sql_arg: Some(1),
        ..sink_rule(
            "",
            "execute query exec",
            "pdo::query pdo::exec",
            "db conn cursor cur stmt statement connection database datasource jdbctemplate \
             entitymanager sql pool client session pdo mysqli sqlite tx repo knex sequelize \
             prisma orm",
            1,
            HAZ_SQLI,
            Some("sql"),
            Some(0),
        )
    },
    SinkRule {
        param_sql_arg: Some(1),
        ..sink_rule(
            "java kotlin",
            "update",
            "",
            "jdbctemplate",
            1,
            HAZ_SQLI,
            Some("sql"),
            Some(0),
        )
    },
    // 2. OS Command Injection (CWE-78)
    sink_rule(
        "",
        "shell_exec passthru pcntl_exec popen getoutput getstatusoutput execsync",
        "os.system os.popen child_process.exec child_process.execsync kernel.system",
        "",
        2,
        HAZ_CMDI,
        Some("bash"),
        Some(0),
    ),
    sink_rule(
        "c cpp php php_only ruby",
        "system wsystem _wsystem popen _popen wpopen _wpopen exec",
        "",
        "",
        2,
        HAZ_CMDI,
        Some("bash"),
        Some(0),
    ),
    SinkRule {
        array_execve_safe: true,
        ..sink_rule(
            "c cpp",
            "execl execlp execle execv execvp execve _execl _execlp _execv _execvp",
            "",
            "",
            2,
            HAZ_CMDI,
            Some("bash"),
            Some(0),
        )
    },
    SinkRule {
        array_execve_safe: true,
        ..sink_rule(
            "",
            "execfile execfilesync spawn spawnsync processbuilder processstartinfo proc_open",
            "subprocess.run subprocess.popen subprocess.call subprocess.check_call \
             subprocess.check_output child_process.execfile child_process.spawn \
             child_process.spawnsync processbuilder \
             process.start processstartinfo exec.command exec.commandcontext command::new \
             open3.capture2 open3.capture3 open3.popen3",
            "",
            2,
            HAZ_CMDI,
            Some("bash"),
            Some(0),
        )
    },
    SinkRule {
        array_execve_safe: true,
        ..sink_rule(
            "java kotlin",
            "exec",
            "runtime.getruntime.exec runtime.exec",
            "runtime",
            2,
            HAZ_CMDI,
            Some("bash"),
            None,
        )
    },
    SinkRule {
        array_execve_safe: true,
        ..sink_rule(
            "java kotlin",
            "command",
            "",
            "processbuilder pb",
            2,
            HAZ_CMDI,
            Some("bash"),
            Some(0),
        )
    },
    sink_rule(
        "bash",
        "eval sh bash zsh dash",
        "",
        "",
        2,
        HAZ_CMDI,
        Some("bash"),
        None,
    ),
    // 3. Cross-Site Scripting (CWE-79)
    sink_rule(
        "",
        "writeln insertadjacenthtml htmlresponse make_response mark_safe html_safe \
         respondtext respondhtml",
        "document.write document.writeln res.send res.write res.end response.write \
         response.writeasync out.println out.print out.write w.write fmt.fprintf io.writestring \
         getwriter.write getwriter.println getwriter.print getwriter.format getwriter.printf \
         getwriter.append getoutputstream.println getoutputstream.print getoutputstream.write \
         call.respondtext call.respondhtml",
        "",
        3,
        HAZ_XSS,
        Some("html"),
        None,
    ),
    sink_rule(
        "php php_only",
        "echo print printf",
        "",
        "",
        3,
        HAZ_XSS,
        Some("html"),
        None,
    ),
    sink_rule(
        "java csharp kotlin",
        "print println write format printf append",
        "",
        "printwriter getwriter servletoutputstream getoutputstream responsewriter \
         httpresponse httpservletresponse response resp out",
        3,
        HAZ_XSS,
        Some("html"),
        None,
    ),
    // 4. Path Traversal (CWE-22)
    sink_rule(
        "",
        "send_file send_from_directory sendfile readfile readfilesync writefile writefilesync \
         createreadstream createwritestream file_get_contents file_put_contents fopen wfopen \
         _wfopen freopen ifstream ofstream fstream unlink \
         unlinksync file_exists move_uploaded_file readalltext readallbytes readalllines \
         writealltext writeallbytes readstring newinputstream newoutputstream newbufferedreader \
         newbufferedwriter fileinputstream fileoutputstream filereader filewriter \
         randomaccessfile servefile read_to_string remove_file send_data streamreader \
         streamwriter filestream fileinfo",
        "os.open os.openfile os.readfile os.writefile os.create os.remove os.removeall os.stat \
         os.path.exists ioutil.readfile fs.stat fs.statsync fs.access fs.existssync res.download \
         std::fs::read std::fs::read_to_string std::fs::write std::fs::file::open \
         std::fs::file::create std::fs::remove_file fs::read fs::read_to_string fs::write \
         file::open file::create file.openread file.openwrite file.create file.read \
         files.readallbytes files.readalllines files.readstring \
         files.write files.writestring files.newinputstream files.newoutputstream \
         files.newbufferedreader files.newbufferedwriter files.delete files.deleteifexists \
         files.copy files.move files.exists directory.getfiles shutil.copy shutil.move io.read",
        "",
        4,
        HAZ_PATH,
        None,
        Some(0),
    ),
    SinkRule {
        check_recv: true,
        ..sink_rule(
            "java kotlin python rust csharp",
            "readtext readbytes writetext writebytes read_text read_bytes write_text write_bytes \
             createnewfile exists is_file isfile is_dir isdir isdirectory delete open",
            "file.open file.delete file.exists",
            "file path",
            4,
            HAZ_PATH,
            None,
            None,
        )
    },
    sink_rule(
        "python c cpp php php_only",
        "open include include_once require require_once readfile",
        "",
        "",
        4,
        HAZ_PATH,
        None,
        Some(0),
    ),
    // 5. Server-Side Request Forgery (CWE-918)
    SinkRule {
        check_recv: true,
        ..sink_rule(
            "",
            "openconnection openstream",
            "",
            "",
            5,
            HAZ_SSRF,
            None,
            Some(0),
        )
    },
    sink_rule(
        "",
        "urlopen fetch getasync sendasync postasync getstringasync getstreamasync \
         downloadstring downloaddata getforobject getforentity curl_init curl_exec datatask",
        "requests.get requests.post requests.put requests.delete requests.patch requests.head \
         requests.request urllib.request.urlopen httpx.get httpx.post axios.get axios.post \
         axios.put axios.delete axios.request http.get https.get http.post http.head \
         http.request https.request http.newrequest http.newrequestwithcontext \
         httprequest.newbuilder httpwebrequest.create webrequest.create net::http.get \
         net::http.get_response reqwest::get net.dial",
        "",
        5,
        HAZ_SSRF,
        None,
        Some(0),
    ),
    // 6. Unsafe Deserialization (CWE-502)
    sink_rule(
        "",
        "unserialize readobject readunshared fromxml unsafe_load",
        "pickle.loads pickle.load cpickle.loads marshal.loads marshal.load shelve.open \
         yaml.load yaml.unsafe_load binaryformatter.deserialize \
         netdatacontractserializer.readobject javascriptserializer.deserialize",
        "",
        6,
        HAZ_DESER,
        None,
        Some(0),
    ),
    // 7. XML External Entity (CWE-611)
    sink_rule(
        "",
        "simplexml_load_string simplexml_load_file loadxml parsexml parsestring",
        "lxml.etree.parse lxml.etree.fromstring xml.etree.elementtree.parse \
         xml.etree.elementtree.fromstring xml.sax.parse xml.sax.parsestring \
         minidom.parse minidom.parsestring pulldom.parse pulldom.parsestring \
         nokogiri::xml rexml::document.new \
         xmlreader.create xmldocument.load xmldocument.loadxml",
        "",
        7,
        HAZ_XXE,
        None,
        Some(0),
    ),
    // 8. LDAP Injection (CWE-90)
    sink_rule(
        "",
        "ldap_search ldap_list ldap_read search_s search_ext search_ext_s directorysearcher",
        "dircontext.search ldapconnection.search",
        "",
        8,
        HAZ_LDAPI,
        None,
        None,
    ),
    sink_rule(
        "",
        "search",
        "",
        "ldap dircontext directory ctx context",
        8,
        HAZ_LDAPI,
        None,
        None,
    ),
    // 9. XPath Injection (CWE-643)
    sink_rule(
        "",
        "selectnodes selectsinglenode evalxpath xpath",
        "xpath.evaluate xpath.compile domxpath.query domxpath.evaluate \
         xpathnavigator.select xpathnavigator.evaluate",
        "",
        9,
        HAZ_XPATHI,
        None,
        Some(0),
    ),
    sink_rule(
        "java csharp kotlin php php_only python javascript typescript ruby",
        "compile evaluate select query",
        "",
        "xpath domxpath navigator",
        9,
        HAZ_XPATHI,
        None,
        Some(0),
    ),
    // 10. Code / Eval Injection (CWE-94)
    sink_rule(
        "",
        "eval runincontext runinnewcontext runinthiscontext create_function instance_eval \
         class_eval module_eval parseexpression compileassemblyfromsource dlopen",
        "scriptengine.eval vm.runincontext vm.runinnewcontext csharpcodeprovider",
        "",
        10,
        HAZ_CODEI,
        None,
        Some(0),
    ),
    sink_rule(
        "python",
        "exec compile",
        "",
        "",
        10,
        HAZ_CODEI,
        None,
        Some(0),
    ),
    // 11. Open Redirect (CWE-601)
    sink_rule(
        "",
        "sendredirect redirect_to respondredirect",
        "res.redirect response.redirect http.redirect location.assign location.replace \
         call.respondredirect",
        "",
        11,
        HAZ_REDIRECT,
        None,
        None,
    ),
    sink_rule(
        "python php php_only ruby",
        "redirect",
        "",
        "",
        11,
        HAZ_REDIRECT,
        None,
        Some(0),
    ),
    // 12. HTTP Header / CRLF Injection (CWE-113)
    sink_rule(
        "",
        "setheader addheader addintheader setdateheader appendheader",
        "res.set res.header res.setheader res.append w.header.set w.header.add \
         response.headers.add response.appendheader response.addheader",
        "",
        12,
        HAZ_HEADER,
        None,
        None,
    ),
    sink_rule(
        "php php_only",
        "header",
        "",
        "",
        12,
        HAZ_HEADER,
        None,
        Some(0),
    ),
    // 13. Log Injection (CWE-117)
    sink_rule(
        "",
        "syslog error_log",
        "logger.info logger.warn logger.warning logger.error logger.debug logger.trace \
         logger.fatal logging.info logging.warning logging.error logging.debug log.info \
         log.warn log.error log.debug log.printf log.println log.print",
        "",
        13,
        HAZ_LOGI,
        None,
        None,
    ),
    // 14. Server-Side Template Injection (CWE-1336)
    sink_rule(
        "",
        "render_template_string from_string createtemplate renderstring",
        "blade::render erb.new handlebars.compile ejs.render pug.render mustache.render \
         nunjucks.renderstring velocity.evaluate",
        "",
        14,
        HAZ_SSTI,
        None,
        Some(0),
    ),
    // 15. Trust Boundary Violation (CWE-501)
    sink_rule(
        "",
        "setattribute putvalue",
        "session.set session.put",
        "session httpsession servletcontext getsession",
        15,
        HAZ_TRUSTBOUND,
        None,
        None,
    ),
];

// -----------------------------------------------------------------------------
// Property & Index Assignment Sinks (Declarative Data Tables)
// -----------------------------------------------------------------------------

#[derive(Clone, Copy, Debug)]
pub struct FieldSinkRule {
    pub langs: &'static str,
    pub fields: &'static str,
    pub base_hints: &'static str,
    pub rule_id: u32,
    pub hazard_mask: u64,
    pub secondary_lang: Option<&'static str>,
}

pub const FIELD_SINK_RULES: &[FieldSinkRule] = &[
    FieldSinkRule {
        langs: "",
        fields: "innerhtml outerhtml dangerouslysetinnerhtml",
        base_hints: "",
        rule_id: 3,
        hazard_mask: HAZ_XSS,
        secondary_lang: Some("html"),
    },
    FieldSinkRule {
        langs: "csharp",
        fields: "commandtext",
        base_hints: "",
        rule_id: 1,
        hazard_mask: HAZ_SQLI,
        secondary_lang: Some("sql"),
    },
    FieldSinkRule {
        langs: "csharp",
        fields: "filter",
        base_hints: "searcher ldap directory",
        rule_id: 8,
        hazard_mask: HAZ_LDAPI,
        secondary_lang: None,
    },
    FieldSinkRule {
        langs: "csharp",
        fields: "filename",
        base_hints: "startinfo psi process",
        rule_id: 2,
        hazard_mask: HAZ_CMDI,
        secondary_lang: Some("bash"),
    },
    FieldSinkRule {
        langs: "javascript typescript",
        fields: "href",
        base_hints: "location",
        rule_id: 11,
        hazard_mask: HAZ_REDIRECT,
        secondary_lang: None,
    },
];

pub fn lookup_field_sink(
    lang: &str,
    field: &str,
    base_expr_lower: Option<&str>,
    base_type_lower: Option<&str>,
) -> Option<&'static FieldSinkRule> {
    let flow = field.to_ascii_lowercase();
    for rule in FIELD_SINK_RULES {
        if !lang_matches(rule.langs, lang) || !token_list_contains(rule.fields, &flow) {
            continue;
        }
        if !rule.base_hints.is_empty() {
            let ok = rule.base_hints.split_ascii_whitespace().any(|h| {
                base_expr_lower.is_some_and(|b| b.contains(h))
                    || base_type_lower.is_some_and(|t| t.contains(h))
            });
            if !ok {
                continue;
            }
        }
        return Some(rule);
    }
    None
}

#[derive(Clone, Copy, Debug)]
pub struct IndexSinkRule {
    pub langs: &'static str,
    pub base_hints: &'static str,
    pub rule_id: u32,
    pub hazard_mask: u64,
}

pub const INDEX_SINK_RULES: &[IndexSinkRule] = &[
    IndexSinkRule {
        langs: "csharp",
        base_hints: "response.headers headers",
        rule_id: 12,
        hazard_mask: HAZ_HEADER,
    },
    IndexSinkRule {
        langs: "python csharp php php_only javascript typescript",
        base_hints: "session $_session httpsession",
        rule_id: 15,
        hazard_mask: HAZ_TRUSTBOUND,
    },
];

pub fn lookup_index_sink(
    lang: &str,
    base_expr_lower: Option<&str>,
    base_type_lower: Option<&str>,
) -> Option<&'static IndexSinkRule> {
    for rule in INDEX_SINK_RULES {
        if !lang_matches(rule.langs, lang) {
            continue;
        }
        let ok = rule.base_hints.split_ascii_whitespace().any(|h| {
            base_expr_lower.is_some_and(|b| b == h || b.ends_with(&format!(".{h}")))
                || base_type_lower.is_some_and(|t| t.contains(h))
        });
        if ok {
            return Some(rule);
        }
    }
    None
}

pub fn lookup_sink(
    lang: &str,
    full_callee: &str,
    method_leaf: &str,
    recv_expr_lower: Option<&str>,
    recv_type_lower: Option<&str>,
) -> Option<&'static SinkRule> {
    let full_low = full_callee.to_ascii_lowercase();
    let leaf_low = method_leaf.to_ascii_lowercase();
    for rule in SINK_RULES {
        if !lang_matches(rule.langs, lang) {
            continue;
        }
        let callee_hit = callee_suffix_matches(rule.callees, &full_low);
        let method_hit = token_list_contains(rule.methods, &leaf_low);
        if !callee_hit && !method_hit {
            continue;
        }
        if !rule.recv_hints.is_empty() && !callee_hit {
            let recv_ok = rule.recv_hints.split_ascii_whitespace().any(|h| {
                recv_expr_lower.is_some_and(|r| recv_hint_matches(r, h))
                    || recv_type_lower.is_some_and(|t| recv_hint_matches(t, h))
            });
            if !recv_ok {
                continue;
            }
        }
        return Some(rule);
    }
    None
}

// -----------------------------------------------------------------------------
// Stdlib / RFC Sanitizers (Declarative Data Table)
// -----------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CharsetEffect {
    None,
    Fixed(MapleCharSet128),
    PhpHtmlEscape,
    AfterSqlEscape,
}

#[derive(Clone, Copy, Debug)]
pub struct SanitizerRule {
    pub langs: &'static str,
    pub methods: &'static str,
    pub callees: &'static str,
    pub clear_mask: u64,
    pub charset_effect: CharsetEffect,
}

const NUMERIC_CHARSET: MapleCharSet128 = MapleCharSet128::digits().with_byte(b'-').with_byte(b'.');
const BASENAME_CHARSET: MapleCharSet128 =
    MapleCharSet128::ALL.difference(MapleCharSet128::from_bytes(b"/\\\0"));
const URL_CLEAR_MASK: u64 =
    HAZ_XSS | HAZ_HEADER | HAZ_LOGI | HAZ_REDIRECT | HAZ_SQLI | HAZ_CMDI | HAZ_PATH;
const BASE64_CLEAR_MASK: u64 =
    HAZ_SQLI | HAZ_XSS | HAZ_CMDI | HAZ_HEADER | HAZ_LOGI | HAZ_LDAPI | HAZ_XPATHI;

pub const SANITIZER_RULES: &[SanitizerRule] = &[
    SanitizerRule {
        langs: "",
        methods: "int float parseint parsefloat parselong parsedouble atoi atol strtol strtod \
            strtoul intval floatval to_i to_f toint tolong todouble",
        callees: "strconv.atoi strconv.parseint strconv.parseuint strconv.parsefloat \
            integer.parseint long.parselong double.parsedouble int32.parse int64.parse int.parse",
        clear_mask: ALL_INJECTION_HAZ,
        charset_effect: CharsetEffect::Fixed(NUMERIC_CHARSET),
    },
    SanitizerRule {
        langs: "php php_only",
        methods: "htmlspecialchars htmlentities",
        callees: "",
        clear_mask: HAZ_XSS,
        charset_effect: CharsetEffect::PhpHtmlEscape,
    },
    SanitizerRule {
        langs: "",
        methods: "escapehtml escapehtml4 escape_html htmlescape htmlescapestring \
            encodeforhtml encodeforhtmlattribute",
        callees: "html.escape html.escapestring template.htmlescapestring cgi.escapehtml \
            erb::util.h erb::util.html_escape markupsafe.escape htmlencoder.encode",
        clear_mask: HAZ_XSS,
        charset_effect: CharsetEffect::Fixed(MapleCharSet128::after_html_escape()),
    },
    // SQL quote escapers -> AfterSqlEscape ONLY, NEVER clears HAZ_SQLI!
    SanitizerRule {
        langs: "",
        methods: "addslashes mysqli_real_escape_string mysql_real_escape_string \
            real_escape_string pg_escape_string escapestring",
        callees: "sqlite3::escapestring",
        clear_mask: 0,
        charset_effect: CharsetEffect::AfterSqlEscape,
    },
    SanitizerRule {
        langs: "",
        methods: "escapeshellarg escapeshellcmd shellescape",
        callees: "shlex.quote pipes.quote shellwords.escape shellwords.shellescape",
        clear_mask: HAZ_CMDI,
        charset_effect: CharsetEffect::None,
    },
    SanitizerRule {
        langs: "",
        methods: "basename getfilename",
        callees: "os.path.basename path.basename filepath.base file.basename path.getfilename",
        clear_mask: HAZ_PATH,
        charset_effect: CharsetEffect::Fixed(BASENAME_CHARSET),
    },
    SanitizerRule {
        langs: "",
        methods: "urlencode rawurlencode encodeuricomponent queryescape pathescape \
            encode_www_form_component",
        callees: "urllib.parse.quote urllib.parse.quote_plus url.queryescape url.pathescape \
            urlencoder.encode uri.encode_www_form_component cgi.escape",
        clear_mask: URL_CLEAR_MASK,
        charset_effect: CharsetEffect::Fixed(MapleCharSet128::urlencoded_alphabet()),
    },
    SanitizerRule {
        langs: "",
        methods: "escape_filter_chars escape_dn_chars ldap_escape encodeforldap encodefordn",
        callees: "",
        clear_mask: HAZ_LDAPI,
        charset_effect: CharsetEffect::None,
    },
    SanitizerRule {
        langs: "",
        methods: "encodeforxpath",
        callees: "",
        clear_mask: HAZ_XPATHI,
        charset_effect: CharsetEffect::None,
    },
    SanitizerRule {
        langs: "",
        methods: "b64encode base64_encode encodebase64 encodeforbase64 btoa encode64 \
            strict_encode64 urlsafe_encode64",
        callees: "",
        clear_mask: BASE64_CLEAR_MASK,
        charset_effect: CharsetEffect::Fixed(MapleCharSet128::base64_alphabet()),
    },
];

pub fn lookup_sanitizer(
    lang: &str,
    full_callee: &str,
    method_leaf: &str,
) -> Option<&'static SanitizerRule> {
    let full_low = full_callee.to_ascii_lowercase();
    let leaf_low = method_leaf.to_ascii_lowercase();
    if leaf_low == "escapestring" && full_low.contains("html") {
        return SANITIZER_RULES
            .iter()
            .find(|r| token_list_contains(r.callees, "html.escapestring"));
    }
    for rule in SANITIZER_RULES {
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
// Typestate Rules (XML XXE, Deserializer, Cookie, C/C++ Memory Lifecycle)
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
    FreeArg {
        arg_idx: usize,
        double_free_rule: u32,
        offset_free_rule: u32,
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
    TypestateRule {
        langs: "c cpp",
        methods: "malloc calloc realloc strdup strndup",
        callees: "",
        action: TypestateAction::SetRet(TS_ALLOCATED),
    },
    TypestateRule {
        langs: "c cpp",
        methods: "free delete",
        callees: "",
        action: TypestateAction::FreeArg {
            arg_idx: 0,
            double_free_rule: 24,
            offset_free_rule: 30,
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
// Template Render Rules (Delegated to `maple_verify::verify_template_xss`)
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
// Direct Posture / Absence Rules (Primitive #4 — Declarative Data Tables)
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
// Reversible Decoders & Pure External Call Tables (Theorems 1, 2, 5)
// -----------------------------------------------------------------------------

const DECODER_METHODS: &str = "unquote unquote_plus urldecode rawurldecode decodeuricomponent \
    decodeuri html_entity_decode htmlspecialchars_decode b64decode base64_decode atob hex2bin \
    queryunescape pathunescape frombase64string decode_www_form_component";

const DECODER_CALLEES: &str = "urllib.parse.unquote urllib.parse.unquote_plus urldecoder.decode \
    html.unescape base64.b64decode base64.decode base64.getdecoder.decode \
    convert.frombase64string url.queryunescape url.pathunescape uri.decode_www_form_component \
    cgi.unescapehtml";

pub fn is_reversible_decoder(full_callee: &str, method_leaf: &str) -> bool {
    let full_low = full_callee.to_ascii_lowercase();
    let leaf_low = method_leaf.to_ascii_lowercase();
    token_list_contains(DECODER_METHODS, &leaf_low)
        || callee_suffix_matches(DECODER_CALLEES, &full_low)
}

const PURE_PREDICATE_OR_NUMERIC_METHODS: &str = "is_empty isempty startswith starts_with \
    endswith ends_with contains includes equals equalsignorecase matches test is_match \
    is_some is_none is_ok is_err has haskey containskey containsvalue isset empty \
    is_null isnull is_numeric isnumeric isdigit isalpha isalnum isdecimal iswhitespace \
    isblank isdefined exists is_file isfile is_dir isdir isdirectory canread canwrite \
    instanceof isinstance issubclass callable hasattr defined respond_to \
    len length size count indexof lastindexof index_of find rfind strpos stripos strrpos \
    cmp compare compareto compare_to strcmp strncmp strcasecmp hashcode hash_code hash \
    ord charcodeat codepointat byte_length bytesize capacity cap";

pub fn is_pure_predicate_or_numeric(leaf_low: &str) -> bool {
    leaf_low.ends_with('?') || token_list_contains(PURE_PREDICATE_OR_NUMERIC_METHODS, leaf_low)
}

const STRING_VIEW_PASSTHROUGH_METHODS: &str = "trim strip lstrip rstrip trimstart trimend \
    trim_start trim_end lower upper tolowercase touppercase to_lowercase to_uppercase \
    as_str as_ptr as_bytes c_str to_string tostring to_owned clone into string getvalue \
    unwrap expect unwrap_or unwrap_or_default unwrap_or_else ok as_ref deref borrow str";

pub fn is_string_view_passthrough(leaf_low: &str) -> bool {
    token_list_contains(STRING_VIEW_PASSTHROUGH_METHODS, leaf_low)
}

const PREPARED_PARAM_SETTER_METHODS: &str = "setstring setint setlong setdouble setfloat \
    setboolean setobject setbytes setdate settimestamp setbigdecimal setshort setbyte setnull \
    bindparam bindvalue bind_param bind_value bind addwithvalue addparameter";

pub fn is_prepared_param_setter(leaf_low: &str) -> bool {
    token_list_contains(PREPARED_PARAM_SETTER_METHODS, leaf_low)
}

const NON_EXEC_ZERO_CATALOG_METHODS: &str = "trim strip lstrip rstrip lower upper \
    tolowercase touppercase to_lowercase to_uppercase as_str as_ptr as_bytes c_str \
    to_string tostring to_owned clone into string getvalue append push push_str write_str \
    writestring format sprintf snprintf vsprintf vsnprintf println print eprintln eprint \
    printf fprintf log debug info warn warning error trace fatal write_to_buffer \
    escape unescape encode decode split join replace replaceall sub gsub substr substring \
    slice len length size count contains includes startswith starts_with endswith ends_with \
    indexof find match matches test equals compare hash puts p writeline";

const NON_EXEC_ZERO_CATALOG_CALLEES: &str = "console.log console.info console.warn console.error \
    console.debug fmt.println fmt.printf fmt.print system.out.println system.out.print \
    console.writeline console.write log.println log.printf log.print";

pub fn is_non_exec_for_zero_catalog(full_low: &str, leaf_low: &str) -> bool {
    token_list_contains(NON_EXEC_ZERO_CATALOG_METHODS, leaf_low)
        || callee_suffix_matches(NON_EXEC_ZERO_CATALOG_CALLEES, full_low)
        || is_pure_predicate_or_numeric(leaf_low)
}

const SHELL_BINARIES: &str = "sh bash zsh dash ash ksh csh tcsh fish cmd cmd.exe \
    powershell pwsh python python3 perl ruby node php";

pub fn is_shell_binary(bin: &str) -> bool {
    let leaf = bin
        .rsplit(['/', '\\'])
        .next()
        .unwrap_or(bin)
        .to_ascii_lowercase();
    token_list_contains(SHELL_BINARIES, &leaf)
}

// -----------------------------------------------------------------------------
// Zero-Alloc Whitespace-Delimited Table Matchers
// -----------------------------------------------------------------------------

#[inline]
fn token_list_contains(list: &str, needle: &str) -> bool {
    !list.is_empty() && list.split_ascii_whitespace().any(|tok| tok == needle)
}

#[inline]
fn lang_matches(langs: &str, lang: &str) -> bool {
    langs.is_empty() || token_list_contains(langs, lang)
}

#[inline]
fn recv_hint_matches(text_lower: &str, hint: &str) -> bool {
    text_lower
        .split(|c: char| !c.is_ascii_alphanumeric())
        .any(|seg| seg == hint || (hint.len() >= 4 && seg.ends_with(hint)))
}

#[inline]
fn callee_suffix_matches(callees: &str, full_low: &str) -> bool {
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
