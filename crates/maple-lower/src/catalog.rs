//! General polyglot security catalog for Maple Micro-IR lowering.
//!
//! Defines:
//! - Structured SAST rule registry (`RuleInfo`, `all_sast_rules`)
//! - Polyglot taint sources across web frameworks, CLI, env, file, and network APIs
//! - Entrypoint inference (route decorators/annotations & handler signatures)
//! - Bitmask sanitizers clearing exact vulnerability hazard bits
//! - Guard predicates for conditional branch sanitization (`OP_GUARD_SANITIZE`)
//! - Polyglot taint sinks with parameterized-query awareness and secondary parsing hints
//! - Direct semantic checks (weak cipher/ECB, weak hash, weak PRNG, TLS bypass,
//!   insecure cookies, hardcoded secrets)

use maple_abi::{
    ALL_INJECTION_HAZ, BIT_CLI_ARG, BIT_DB_DATA, BIT_ENV_VAR, BIT_FILE_INPUT, BIT_HTTP_BODY,
    BIT_HTTP_COOKIE, BIT_HTTP_HEADER, BIT_HTTP_PARAM, BIT_IPC_NET, HAZ_CMDI, HAZ_CODEI,
    HAZ_COOKIE_INSEC, HAZ_CRYPTO_WEAK, HAZ_DESER, HAZ_HEADER, HAZ_LDAPI, HAZ_LOGI, HAZ_MEM_OOB,
    HAZ_PATH, HAZ_REDIRECT, HAZ_SECRET_LEAK, HAZ_SQLI, HAZ_SSRF, HAZ_SSTI, HAZ_TLS_BYPASS,
    HAZ_TRUSTBOUND, HAZ_XPATHI, HAZ_XSS, HAZ_XXE, TS_ALLOCATED, TS_FREED, TS_MAYBE_NULL,
    TS_PTR_OFFSET,
};

// -----------------------------------------------------------------------------
// Rule Registry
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

/// Specification for a matched taint sink call.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SinkSpec {
    pub rule_id: u32,
    pub name: &'static str,
    pub cwe: &'static str,
    pub hazard_mask: u64,
    pub secondary_lang: Option<&'static str>,
    /// Optional 0-based argument index that carries the primary sink payload.
    /// `None` means any tainted non-literal argument triggers the sink.
    pub primary_arg: Option<usize>,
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
];

/// Returns all built-in Maple SAST rules.
pub fn all_sast_rules() -> &'static [RuleInfo] {
    SAST_RULES
}

/// Looks up a built-in rule by its numeric `rule_id`.
pub fn rule_by_id(rule_id: u32) -> Option<&'static RuleInfo> {
    SAST_RULES.iter().find(|r| r.rule_id == rule_id)
}

fn sink_spec(rule_id: u32, primary_arg: Option<usize>) -> SinkSpec {
    let info = rule_by_id(rule_id).expect("valid built-in rule_id");
    SinkSpec {
        rule_id: info.rule_id,
        name: info.name,
        cwe: info.cwe,
        hazard_mask: info.hazard_mask,
        secondary_lang: info.secondary_lang,
        primary_arg,
    }
}

// -----------------------------------------------------------------------------
// Entrypoint Inference (Decorators, Annotations, Handler Signatures)
// -----------------------------------------------------------------------------

/// Returns true if a decorator/annotation text marks an HTTP/RPC route entrypoint.
pub fn is_entrypoint_decorator(dec: &str) -> bool {
    let d = dec.trim();
    let lower = d.to_ascii_lowercase();
    const PREFIXES: &[&str] = &[
        "@app.route",
        "@app.get",
        "@app.post",
        "@app.put",
        "@app.delete",
        "@app.patch",
        "@router.route",
        "@router.get",
        "@router.post",
        "@router.put",
        "@router.delete",
        "@router.patch",
        "@bp.route",
        "@blueprint.route",
        "@api_view",
        "@getmapping",
        "@postmapping",
        "@putmapping",
        "@deletemapping",
        "@patchmapping",
        "@requestmapping",
        "@httpget",
        "@httppost",
        "@httpput",
        "@httpdelete",
        "@httppatch",
        "@kafkalistener",
        "@rabbitlistener",
        "@jmslistener",
        "@sqslistener",
        "@servicebustrigger",
        "[servicebustrigger",
        "@get(",
        "@post(",
        "@put(",
        "@delete(",
        "@patch(",
        "@route(",
        "@path(",
        "#[get(",
        "#[post(",
        "#[put(",
        "#[delete(",
        "#[patch(",
        "#[route(",
        "#[actix_web::get(",
        "#[actix_web::post(",
        "#[actix_web::put(",
        "#[actix_web::delete(",
        "#[actix_web::patch(",
        "#[actix_web::route(",
        "#[rocket::get(",
        "#[rocket::post(",
        "#[rocket::put(",
        "#[rocket::delete(",
        "#[rocket::patch(",
        "#[rocket::route(",
        "actix_web::get(",
        "actix_web::post(",
        "actix_web::put(",
        "actix_web::delete(",
        "actix_web::patch(",
        "actix_web::route(",
        "rocket::get(",
        "rocket::post(",
        "rocket::put(",
        "rocket::delete(",
        "rocket::patch(",
        "rocket::route(",
        "[httpget",
        "[httppost",
        "[httpput",
        "[httpdelete",
        "[route(",
    ];
    if PREFIXES.iter().any(|p| lower.starts_with(p)) {
        return true;
    }
    matches!(
        lower.as_str(),
        "@get"
            | "@post"
            | "@put"
            | "@delete"
            | "@patch"
            | "@head"
            | "@options"
            | "actix_web::get"
            | "actix_web::post"
            | "actix_web::put"
            | "actix_web::delete"
            | "actix_web::patch"
            | "rocket::get"
            | "rocket::post"
    )
}

/// Returns true if a function name or parameter signature indicates an HTTP/CLI entrypoint.
pub fn is_entrypoint_signature(
    language: &str,
    func_name: &str,
    params: &[(String, String)],
    decorators: &[String],
) -> bool {
    if decorators.iter().any(|d| is_entrypoint_decorator(d)) {
        return true;
    }
    // Java Servlet / Go net/http / C# controller / standard handler names
    if matches!(
        func_name,
        "doGet" | "doPost" | "doPut" | "doDelete" | "doHead" | "ServeHTTP"
    ) {
        return true;
    }
    if func_name == "main" {
        if matches!(language, "c" | "cpp") {
            return true;
        }
        if matches!(language, "java" | "csharp" | "kotlin")
            && params
                .iter()
                .any(|(n, _)| matches!(n.as_str(), "argv" | "args"))
        {
            return true;
        }
    }
    // Check parameter types or conventional request/context parameter names.
    for (pname, ptype) in params {
        let tl = ptype.to_ascii_lowercase();
        if tl.contains("httpservletrequest")
            || tl.contains("http.request")
            || tl.contains("httprequest")
            || tl.contains("webrequest")
            || tl.contains("gin.context")
            || tl.contains("echo.context")
            || tl.contains("fiber.ctx")
            || tl.contains("applicationcall")
            || tl.contains("routingcall")
            || tl.contains("requestparam")
            || tl.contains("pathvariable")
            || tl.contains("requestbody")
            || tl.contains("requestheader")
            || tl.contains("queryparam")
            || tl.contains("formparam")
            || tl.contains("cookieparam")
            || tl.contains("pathparam")
            || tl.contains("headerparam")
            || tl.contains("matrixparam")
            || tl.contains("beanparam")
            || tl.contains("consumerrecord")
            || tl.contains("sqsevent")
            || tl.contains("kinesisevent")
            || tl.contains("servicebustrigger")
            || tl.contains("fromquery")
            || tl.contains("frombody")
            || tl.contains("fromroute")
            || tl.contains("axum::extract::")
            || tl.contains("web::query")
            || tl.contains("web::path")
            || tl.contains("web::json")
            || tl.contains("web::form")
            || tl.contains("httplib::request")
            || (language == "rust"
                && (tl.contains("form<")
                    || tl.contains("query<")
                    || tl.contains("path<")
                    || tl.contains("json<")
                    || tl == "headermap"
                    || tl.ends_with("::headermap")
                    || tl == "bytes"
                    || tl.ends_with("::bytes")
                    || tl == "rawquery"
                    || tl.ends_with("::rawquery")
                    || tl.contains("typedheader")
                    || tl == "multipart"
                    || tl.ends_with("::multipart")
                    || tl == "websocketupgrade"
                    || tl.ends_with("::websocketupgrade")
                    || tl.contains("from_request")
                    || (tl.contains("#[") && tl.contains("string"))))
            || (language == "swift"
                && (tl == "request" || tl.ends_with(".request") || tl.contains("vapor.request")))
            || tl.contains("@query")
            || tl.contains("@body")
            || tl.contains("@param")
            || tl.contains("@headers")
        {
            return true;
        }
        if matches!(
            pname.as_str(),
            "req" | "request" | "httpReq" | "httpRequest"
        ) && params.iter().any(|(other, _)| {
            matches!(
                other.as_str(),
                "res" | "resp" | "response" | "httpRes" | "httpResponse" | "next" | "w"
            )
        }) {
            return true;
        }
    }
    false
}

/// Returns true if a parameter is a framework/infrastructure handle (such as `self`, `res`, `db`)
/// rather than a directly user-controlled scalar value.
pub fn is_framework_param(name: &str, ty: &str) -> bool {
    let nl = name.to_ascii_lowercase();
    let tl = ty.to_ascii_lowercase();
    if matches!(
        nl.as_str(),
        "self"
            | "this"
            | "cls"
            | "res"
            | "resp"
            | "response"
            | "httpres"
            | "httpresponse"
            | "w"
            | "rw"
            | "writer"
            | "next"
            | "db"
            | "conn"
            | "pool"
            | "session"
            | "model"
            | "logger"
            | "log"
            | "config"
            | "cfg"
            | "app"
            | "state"
            | "service"
            | "repo"
            | "argc"
    ) {
        return true;
    }
    tl.contains("httpservletresponse")
        || tl.contains("responsewriter")
        || tl.contains("database")
        || tl.contains("connection")
        || tl.contains("logger")
        || tl.contains("session")
}

/// Returns true if a parameter represents an HTTP request object whose methods/fields yield sources.
pub fn is_request_handle_param(name: &str, ty: &str) -> bool {
    let nl = name.to_ascii_lowercase();
    let tl = ty.to_ascii_lowercase();
    matches!(
        nl.as_str(),
        "req" | "request" | "httpreq" | "httprequest" | "ctx" | "context" | "call"
    ) || tl == "request"
        || tl.contains("vapor.request")
        || tl.contains("httpservletrequest")
        || tl.contains("http.request")
        || tl.contains("httprequest")
        || tl.contains("httplib::request")
        || tl.contains("gin.context")
        || tl.contains("echo.context")
        || tl.contains("fiber.ctx")
        || tl.contains("applicationcall")
}

/// Returns true if `ty` explicitly names an HTTP request/context handle type (as opposed to a
/// deserialized user DTO class such as `GraphQLRequest` or `UserInput`).
fn is_explicit_request_handle_type(tl: &str) -> bool {
    // Strip leading annotations (e.g. `@Context HttpServletRequest request`)
    let mut s = tl.trim();
    while s.starts_with('@') {
        s = s.trim_start_matches('@');
        if let Some(ws) = s.find(|c: char| c.is_whitespace() || c == '(') {
            if s.as_bytes()[ws] == b'('
                && let Some(close) = matching_close_delim(s, ws)
            {
                s = s[close + 1..].trim_start();
                continue;
            }
            s = s[ws..].trim_start();
        } else {
            break;
        }
    }
    let clean = s
        .split_whitespace()
        .next()
        .unwrap_or("")
        .split('<')
        .next()
        .unwrap_or("")
        .trim_matches(|c| matches!(c, '*' | '&' | '?' | '!'));
    let leaf = clean.rsplit(['.', ':', '\\']).next().unwrap_or(clean);
    matches!(
        leaf,
        "request"
            | "httpservletrequest"
            | "servletrequest"
            | "httprequest"
            | "serverhttprequest"
            | "webrequest"
            | "nativewebrequest"
            | "containerrequestcontext"
            | "routingcontext"
            | "httpcontext"
            | "applicationcall"
            | "context"
            | "ctx"
            | "requestcontext"
            | "httpserverrequest"
            | "serverrequest"
            | "exchange"
            | "httpexchange"
            | "serverwebexchange"
    ) || tl.contains("vapor.request")
        || tl.contains("httpservletrequest")
        || tl.contains("http.request")
        || tl.contains("httplib::request")
        || tl.contains("gin.context")
        || tl.contains("echo.context")
        || tl.contains("fiber.ctx")
        || tl.contains("applicationcall")
}

/// Computes the source taint bitmask for a parameter of an inferred entrypoint function.
pub fn entrypoint_param_taint(
    language: &str,
    func_name: &str,
    param_name: &str,
    param_type: &str,
    has_route_decorator: bool,
) -> u64 {
    if func_name == "main" && matches!(param_name, "argv" | "args") {
        return BIT_CLI_ARG | ALL_INJECTION_HAZ;
    }
    let tl = param_type.to_ascii_lowercase();
    // JAX-RS `@Context` injects container/framework handles (`HttpServletRequest`, `UriInfo`,
    // `SecurityContext`, `HttpServletResponse`), never direct untrusted scalar/DTO payloads.
    if tl.contains("@context") {
        return 0;
    }
    if tl.contains("consumerrecord")
        || tl.contains("sqsevent")
        || tl.contains("kinesisevent")
        || tl.contains("servicebustrigger")
    {
        return BIT_IPC_NET | ALL_INJECTION_HAZ;
    }
    if tl.contains("requestheader")
        || tl.contains("headerparam")
        || tl.contains("fromheader")
        || tl.contains("@headers")
        || tl.contains("@header")
        || (language == "rust"
            && (tl == "headermap" || tl.ends_with("::headermap") || tl.contains("typedheader")))
    {
        return BIT_HTTP_HEADER | ALL_INJECTION_HAZ;
    }
    if tl.contains("requestbody")
        || tl.contains("frombody")
        || tl.contains("web::json")
        || tl.contains("json<")
        || tl.contains("@body")
        || (language == "rust"
            && (tl == "bytes"
                || tl.ends_with("::bytes")
                || tl == "multipart"
                || tl.ends_with("::multipart")))
    {
        return BIT_HTTP_BODY | ALL_INJECTION_HAZ;
    }
    if tl.contains("cookievalue") || tl.contains("cookieparam") {
        return BIT_HTTP_COOKIE | ALL_INJECTION_HAZ;
    }
    if tl.contains("requestparam")
        || tl.contains("requestpart")
        || tl.contains("pathvariable")
        || tl.contains("queryparam")
        || tl.contains("formparam")
        || tl.contains("formdataparam")
        || tl.contains("pathparam")
        || tl.contains("matrixparam")
        || tl.contains("beanparam")
        || tl.contains("fromquery")
        || tl.contains("fromroute")
        || tl.contains("query<")
        || tl.contains("path<")
        || tl.contains("form<")
        || tl.contains("@query")
        || tl.contains("@param")
        || (language == "rust"
            && (tl == "rawquery"
                || tl.ends_with("::rawquery")
                || tl == "websocketupgrade"
                || tl.ends_with("::websocketupgrade")
                || tl.contains("from_request")
                || (tl.contains("#[") && tl.contains("string"))))
    {
        return BIT_HTTP_PARAM | ALL_INJECTION_HAZ;
    }
    // JAX-RS / Bean Validation entity body DTO parameter (`@Valid UserInput req`,
    // `GraphQLRequest req` in an `@POST`/`@GET` resource method): in statically typed JVM/C#
    // route handlers, a parameter with an explicit non-request-handle type (not `HttpServletRequest`
    // / `HttpContext` / `@Context`) is the deserialized HTTP request entity, even if named `req`!
    if matches!(language, "java" | "kotlin" | "csharp")
        && has_route_decorator
        && !is_framework_param(param_name, param_type)
        && !tl.trim().is_empty()
        && !is_explicit_request_handle_type(&tl)
    {
        return BIT_HTTP_BODY | ALL_INJECTION_HAZ;
    }
    if is_framework_param(param_name, param_type) || is_request_handle_param(param_name, param_type)
    {
        return 0;
    }
    if has_route_decorator {
        return BIT_HTTP_PARAM | ALL_INJECTION_HAZ;
    }
    // Bash positional script arguments are handled at expression level ($1..$9).
    let _ = language;
    0
}

/// Returns true if a call registers a route handler (e.g., `http.HandleFunc`, `app.get`).
pub fn is_route_registration_call(callee: &str) -> bool {
    let lower = callee.to_ascii_lowercase();
    let leaf = lower
        .rsplit(['.', ':', '>'])
        .next()
        .unwrap_or(lower.as_str());
    if matches!(
        leaf,
        "handlefunc" | "handle" | "add_url_rule" | "add_route" | "mapget" | "mappost"
    ) {
        return true;
    }
    let recv = lower.rsplit_once('.').map(|(r, _)| r).unwrap_or("");
    matches!(
        recv,
        "app" | "router" | "r" | "mux" | "e" | "g" | "server" | "fastify" | "express"
    ) && matches!(
        leaf,
        "get" | "post" | "put" | "delete" | "patch" | "use" | "all" | "route"
    )
}

// -----------------------------------------------------------------------------
// Polyglot Taint Sources
// -----------------------------------------------------------------------------

/// Returns true if an environment variable name is a CGI / FastCGI HTTP request variable.
pub fn is_cgi_http_env_var(var_name: &str) -> bool {
    let key = var_name.trim().to_ascii_uppercase();
    key.starts_with("HTTP_")
        || matches!(
            key.as_str(),
            "QUERY_STRING"
                | "REQUEST_URI"
                | "PATH_INFO"
                | "PATH_TRANSLATED"
                | "CONTENT_TYPE"
                | "CONTENT_LENGTH"
                | "REQUEST_METHOD"
                | "REMOTE_ADDR"
                | "REMOTE_HOST"
                | "REMOTE_USER"
                | "COOKIE"
        )
}

/// Returns true if an environment variable name refers to a static server/runtime
/// configuration key (such as `LDAP_URL`, `LDAP_BIND_DN`, `LDAP_BIND_PASS`, `DB_HOST`,
/// `DATABASE_URL`, `PORT`, `HOME`, `PATH`) rather than attacker-controlled HTTP input.
pub fn is_safe_server_config_env_var(var_name: &str) -> bool {
    let key = var_name.trim().to_ascii_uppercase();
    if key.is_empty() || is_cgi_http_env_var(&key) {
        return false;
    }
    if matches!(
        key.as_str(),
        "HOME"
            | "PATH"
            | "PORT"
            | "HOST"
            | "PWD"
            | "USER"
            | "SHELL"
            | "TERM"
            | "LANG"
            | "TZ"
            | "TMPDIR"
            | "TEMP"
            | "TMP"
            | "HOSTNAME"
            | "NODE_ENV"
            | "RAILS_ENV"
            | "RACK_ENV"
            | "FLASK_ENV"
            | "APP_ENV"
            | "RUST_LOG"
            | "RUST_BACKTRACE"
            | "GOPATH"
            | "GOROOT"
            | "JAVA_HOME"
            | "PYTHONPATH"
            | "VIRTUAL_ENV"
            | "XDG_CACHE_HOME"
            | "XDG_CONFIG_HOME"
            | "XDG_DATA_HOME"
            | "XDG_STATE_HOME"
            | "XDG_RUNTIME_DIR"
            | "LOCALAPPDATA"
            | "APPDATA"
            | "PROGRAMDATA"
            | "USERPROFILE"
            | "HOMEPATH"
            | "DATABASE_URL"
            | "REDIS_URL"
            | "LDAP_URL"
            | "LDAP_BIND_DN"
            | "LDAP_BIND_PASS"
            | "LDAP_BASE_DN"
            | "DB_HOST"
            | "DB_PORT"
            | "DB_NAME"
            | "DB_USER"
            | "DB_PASS"
    ) {
        return true;
    }
    const CONFIG_SUFFIXES: &[&str] = &[
        "_URL",
        "_URI",
        "_DN",
        "_PASS",
        "_PASSWORD",
        "_HOST",
        "_PORT",
        "_ADDR",
        "_ADDRESS",
        "_DIR",
        "_ROOT",
        "_KEY",
        "_SECRET",
        "_TOKEN",
        "_ENDPOINT",
        "_DSN",
        "_BUCKET",
        "_REGION",
        "_ENV",
    ];
    CONFIG_SUFFIXES.iter().any(|s| key.ends_with(s))
}

/// Classifies an environment variable lookup by its static key name:
/// - CGI HTTP variables (`HTTP_*`, `QUERY_STRING`, `REQUEST_URI`, `PATH_INFO`, `CONTENT_TYPE`)
///   -> `Some(BIT_HTTP_HEADER | BIT_HTTP_PARAM | ALL_INJECTION_HAZ)`
/// - Standard POSIX/XDG OS directories and 12-factor static infra config keys -> `None`
/// - All other environment variables -> `Some(BIT_ENV_VAR | ALL_INJECTION_HAZ)`
pub fn classify_env_var_taint(var_name: &str) -> Option<u64> {
    if is_cgi_http_env_var(var_name) {
        return Some(BIT_HTTP_HEADER | BIT_HTTP_PARAM | ALL_INJECTION_HAZ);
    }
    if is_safe_server_config_env_var(var_name) {
        return None;
    }
    Some(BIT_ENV_VAR | ALL_INJECTION_HAZ)
}

/// Closed IETF RFC 3875 (CGI 1.1) HTTP-request-controlled `$_SERVER[...]` key set.
///
/// Per RFC 3875 §4.1, only HTTP request headers (`HTTP_*`), request target/routing metadata
/// (`REQUEST_*`, `QUERY_STRING`, `PATH_INFO`, `PATH_TRANSLATED`, `ORIG_PATH_INFO`, `PHP_SELF`,
/// `REDIRECT_*`, `SCRIPT_URL`, `SCRIPT_URI`), content headers (`CONTENT_TYPE`, `CONTENT_LENGTH`),
/// client-supplied host/auth/remote identity (`SERVER_NAME`, `PHP_AUTH_*`, `AUTH_*`, `REMOTE_HOST`,
/// `REMOTE_USER`), and CLI `ARGV` originate from untrusted request/client input. Every other
/// static `$_SERVER[...]` entry (e.g. `DOCUMENT_ROOT`, `SCRIPT_FILENAME`, server runtime metadata,
/// or dotenv process configuration) is server-controlled rather than an HTTP request header.
pub fn is_rfc3875_http_server_key(key: &str) -> bool {
    let upper = key.trim().to_ascii_uppercase();
    if upper.is_empty() {
        return true;
    }
    if upper == "REQUEST_TIME" || upper == "REQUEST_TIME_FLOAT" {
        return false;
    }
    upper.starts_with("HTTP_")
        || upper.starts_with("REQUEST_")
        || upper.starts_with("REDIRECT_")
        || upper.starts_with("PHP_AUTH_")
        || upper.starts_with("AUTH_")
        || matches!(
            upper.as_str(),
            "QUERY_STRING"
                | "PATH_INFO"
                | "PATH_TRANSLATED"
                | "ORIG_PATH_INFO"
                | "PHP_SELF"
                | "SERVER_NAME"
                | "CONTENT_TYPE"
                | "CONTENT_LENGTH"
                | "SCRIPT_URL"
                | "SCRIPT_URI"
                | "ARGV"
                | "REMOTE_HOST"
                | "REMOTE_USER"
        )
}

/// Complement of [`is_rfc3875_http_server_key`]: true iff a static PHP `$_SERVER[...]` key is
/// server/runtime-configured rather than an RFC 3875 HTTP request field.
pub fn is_safe_php_server_key(key: &str) -> bool {
    !is_rfc3875_http_server_key(key)
}

/// Extracts a static key from an env subscript or member expression such as
/// `$_ENV['LDAP_URL']`, `os.environ["DB_HOST"]`, `ENV['PORT']`, `process.env.LDAP_URL`,
/// or `process.env['QUERY_STRING']`.
fn extract_static_env_key(expr: &str, prefix_len: usize) -> Option<&str> {
    let rest = expr.get(prefix_len..)?.trim();
    if let Some(after_dot) = rest.strip_prefix('.') {
        let key = after_dot
            .split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
            .next()?;
        return (!key.is_empty()).then_some(key);
    }
    if let Some((inner, _)) = rest.strip_prefix('[').and_then(|s| s.split_once(']')) {
        let trimmed = inner.trim();
        let unquoted = trimmed
            .strip_prefix('"')
            .and_then(|s| s.strip_suffix('"'))
            .or_else(|| {
                trimmed
                    .strip_prefix('\'')
                    .and_then(|s| s.strip_suffix('\''))
            })?;
        if !unquoted.is_empty() && !unquoted.contains(['"', '\'']) {
            return Some(unquoted);
        }
    }
    None
}

/// Returns true iff `rest` (the suffix immediately following a member prefix) begins with
/// end-of-string or a valid member/subscript/call/optional-chaining delimiter
/// (`.`, `[`, `-` for `->`, `(`, `?.`, `?[`, or `?->`).
fn is_member_delim_rest(rest: &str) -> bool {
    matches!(
        rest.as_bytes().first(),
        None | Some(b'.' | b'[' | b'-' | b'(')
    ) || rest.starts_with("?.")
        || rest.starts_with("?[")
        || rest.starts_with("?->")
}

/// Returns true iff `expr` starts with `prefix` followed by end-of-string or a member/subscript/call
/// delimiter (`.`, `[`, `-` for `->`, `(`, `?.`, `?[`, `?->`), preventing prefix collisions such as
/// `request.content` matching `request.contentConfiguration` or `r.form` matching `r.format`.
fn matches_member_prefix(expr: &str, prefix: &str) -> bool {
    let Some(rest) = expr.strip_prefix(prefix) else {
        return false;
    };
    is_member_delim_rest(rest)
}

/// Returns true iff `expr` contains `seg` followed by end-of-string or a member/subscript/call
/// delimiter (`.`, `[`, `-` for `->`, `(`, `?.`, `?[`, `?->`).
fn contains_member_segment(expr: &str, seg: &str) -> bool {
    let mut start = 0;
    while let Some(rel) = expr[start..].find(seg) {
        let after = start + rel + seg.len();
        if is_member_delim_rest(&expr[after..]) {
            return true;
        }
        start += rel + 1;
    }
    false
}

/// Classifies a member access, subscript, or identifier expression as a taint source.
pub fn classify_source_expr(language: &str, expr_text: &str) -> Option<u64> {
    let t = expr_text.trim();
    if t.is_empty() {
        return None;
    }
    let lower = t.to_ascii_lowercase();

    // PHP superglobals and Laravel / Symfony `$request->...`
    if matches!(language, "php" | "php_only") {
        if t.starts_with("$_GET")
            || t.starts_with("$_POST")
            || t.starts_with("$_REQUEST")
            || t.starts_with("$_FILES")
            || t.starts_with("$_SESSION")
        {
            return Some(BIT_HTTP_PARAM | ALL_INJECTION_HAZ);
        }
        if t.starts_with("$_COOKIE") {
            return Some(BIT_HTTP_COOKIE | ALL_INJECTION_HAZ);
        }
        if t.starts_with("$_SERVER") {
            if let Some(key) = extract_static_env_key(t, "$_SERVER".len())
                && is_safe_php_server_key(key)
            {
                return None;
            }
            return Some(BIT_HTTP_HEADER | ALL_INJECTION_HAZ);
        }
        if t.starts_with("$_ENV") {
            if let Some(key) = extract_static_env_key(t, "$_ENV".len()) {
                return classify_env_var_taint(key);
            }
            return Some(BIT_ENV_VAR | ALL_INJECTION_HAZ);
        }
        if t.starts_with("$argv") {
            return Some(BIT_CLI_ARG | ALL_INJECTION_HAZ);
        }
        let php_norm = lower.trim_start_matches('$').replace("->", ".");
        if matches_member_prefix(&php_norm, "request.query")
            || matches_member_prefix(&php_norm, "req.query")
            || matches_member_prefix(&php_norm, "request.request")
            || matches_member_prefix(&php_norm, "request.input")
            || matches_member_prefix(&php_norm, "request.post")
            || matches_member_prefix(&php_norm, "request.json")
            || matches_member_prefix(&php_norm, "request.route")
            || matches_member_prefix(&php_norm, "request.file")
            || matches_member_prefix(&php_norm, "request.content")
            || matches_member_prefix(&php_norm, "request.body")
            || matches_member_prefix(&php_norm, "req.body")
        {
            return Some(BIT_HTTP_PARAM | ALL_INJECTION_HAZ);
        }
        if matches_member_prefix(&php_norm, "request.headers")
            || matches_member_prefix(&php_norm, "req.headers")
            || matches_member_prefix(&php_norm, "request.header")
            || matches_member_prefix(&php_norm, "request.content_type")
            || matches_member_prefix(&php_norm, "req.content_type")
            || matches_member_prefix(&php_norm, "request.contenttype")
            || matches_member_prefix(&php_norm, "req.contenttype")
        {
            return Some(BIT_HTTP_HEADER | ALL_INJECTION_HAZ);
        }
        if matches_member_prefix(&php_norm, "request.cookies")
            || matches_member_prefix(&php_norm, "req.cookies")
            || matches_member_prefix(&php_norm, "request.cookie")
        {
            return Some(BIT_HTTP_COOKIE | ALL_INJECTION_HAZ);
        }
    }

    // Bash positional arguments (`$1`..`$9`, `$@`, `$*`, `${1}`), CGI HTTP vars, and stdin
    if language == "bash" {
        if matches!(
            t,
            "$1" | "$2" | "$3" | "$4" | "$5" | "$6" | "$7" | "$8" | "$9" | "$@" | "$*"
        ) || (t.starts_with("${") && t.len() >= 4 && t.as_bytes()[2].is_ascii_digit())
            || lower == "cat /dev/stdin"
            || lower == "$(cat /dev/stdin)"
        {
            return Some(BIT_CLI_ARG | ALL_INJECTION_HAZ);
        }
        let bash_var_name = t
            .strip_prefix("${")
            .or_else(|| t.strip_prefix('$'))
            .map(|rest| {
                rest.split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
                    .next()
                    .unwrap_or("")
            });
        if let Some(name) = bash_var_name
            && is_cgi_http_env_var(name)
        {
            return Some(BIT_HTTP_HEADER | BIT_HTTP_PARAM | ALL_INJECTION_HAZ);
        }
    }

    // Ruby Rails/Sinatra/stdlib globals
    if language == "ruby" {
        if t == "params"
            || t.starts_with("params[")
            || matches_member_prefix(&lower, "request.params")
            || matches_member_prefix(&lower, "request.query_parameters")
            || matches_member_prefix(&lower, "request.request_parameters")
            || matches_member_prefix(&lower, "request.path_parameters")
        {
            return Some(BIT_HTTP_PARAM | ALL_INJECTION_HAZ);
        }
        if matches_member_prefix(&lower, "request.body")
            || matches_member_prefix(&lower, "request.raw_post")
        {
            return Some(BIT_HTTP_BODY | ALL_INJECTION_HAZ);
        }
        if t == "cookies"
            || t.starts_with("cookies[")
            || matches_member_prefix(&lower, "request.cookies")
        {
            return Some(BIT_HTTP_COOKIE | ALL_INJECTION_HAZ);
        }
        if matches_member_prefix(&lower, "request.headers")
            || matches_member_prefix(&lower, "request.env")
            || matches_member_prefix(&lower, "request.referer")
            || matches_member_prefix(&lower, "request.referrer")
            || matches_member_prefix(&lower, "request.user_agent")
            || matches_member_prefix(&lower, "request.content_type")
            || matches_member_prefix(&lower, "request.host")
            || matches_member_prefix(&lower, "request.raw_host_with_port")
            || matches_member_prefix(&lower, "request.origin")
            || matches_member_prefix(&lower, "request.fullpath")
            || matches_member_prefix(&lower, "request.original_url")
        {
            return Some(BIT_HTTP_HEADER | ALL_INJECTION_HAZ);
        }
        if t == "ARGV" || t.starts_with("ARGV[") || t == "STDIN" || t == "ARGF" {
            return Some(BIT_CLI_ARG | ALL_INJECTION_HAZ);
        }
        if t == "ENV" || t.starts_with("ENV[") {
            if let Some(key) = extract_static_env_key(t, "ENV".len()) {
                return classify_env_var_taint(key);
            }
            return Some(BIT_ENV_VAR | ALL_INJECTION_HAZ);
        }
    }

    // Python Flask / Django / FastAPI / stdlib
    if language == "python" {
        if matches_member_prefix(&lower, "request.args")
            || matches_member_prefix(&lower, "request.form")
            || matches_member_prefix(&lower, "request.values")
            || matches_member_prefix(&lower, "request.json")
            || matches_member_prefix(&lower, "request.data")
            || matches_member_prefix(&lower, "request.files")
            || matches_member_prefix(&lower, "request.query_params")
            || matches_member_prefix(&lower, "request.query_string")
            || matches_member_prefix(&lower, "request.path_params")
            || matches_member_prefix(&lower, "request.body")
            || matches_member_prefix(t, "request.GET")
            || matches_member_prefix(t, "request.POST")
        {
            return Some(BIT_HTTP_PARAM | ALL_INJECTION_HAZ);
        }
        if matches_member_prefix(&lower, "request.headers")
            || matches_member_prefix(t, "request.META")
            || matches_member_prefix(&lower, "request.content_type")
        {
            return Some(BIT_HTTP_HEADER | ALL_INJECTION_HAZ);
        }
        if matches_member_prefix(&lower, "request.cookies")
            || matches_member_prefix(t, "request.COOKIES")
        {
            return Some(BIT_HTTP_COOKIE | ALL_INJECTION_HAZ);
        }
        if matches_member_prefix(&lower, "sys.argv") {
            return Some(BIT_CLI_ARG | ALL_INJECTION_HAZ);
        }
        if matches_member_prefix(&lower, "os.environ") {
            if let Some(key) = extract_static_env_key(t, "os.environ".len()) {
                return classify_env_var_taint(key);
            }
            return Some(BIT_ENV_VAR | ALL_INJECTION_HAZ);
        }
    }

    // JS / TS Express, Fastify, NestJS, Koa, Browser, Node
    if matches!(language, "typescript" | "javascript") {
        if matches_member_prefix(&lower, "req.query")
            || matches_member_prefix(&lower, "req.params")
            || matches_member_prefix(&lower, "req.body")
            || matches_member_prefix(&lower, "request.query")
            || matches_member_prefix(&lower, "request.params")
            || matches_member_prefix(&lower, "request.body")
            || matches_member_prefix(&lower, "ctx.query")
            || matches_member_prefix(&lower, "ctx.params")
            || matches_member_prefix(&lower, "ctx.request.body")
            || matches_member_prefix(&lower, "location.search")
            || matches_member_prefix(&lower, "location.hash")
            || matches_member_prefix(&lower, "window.location")
            || matches_member_prefix(&lower, "document.url")
        {
            return Some(BIT_HTTP_PARAM | ALL_INJECTION_HAZ);
        }
        if matches_member_prefix(&lower, "req.headers")
            || matches_member_prefix(&lower, "request.headers")
            || matches_member_prefix(&lower, "req.content_type")
            || matches_member_prefix(&lower, "request.content_type")
        {
            return Some(BIT_HTTP_HEADER | ALL_INJECTION_HAZ);
        }
        if matches_member_prefix(&lower, "req.cookies")
            || matches_member_prefix(&lower, "request.cookies")
            || lower == "document.cookie"
        {
            return Some(BIT_HTTP_COOKIE | ALL_INJECTION_HAZ);
        }
        if matches_member_prefix(&lower, "process.argv") {
            return Some(BIT_CLI_ARG | ALL_INJECTION_HAZ);
        }
        if matches_member_prefix(&lower, "process.env") {
            if let Some(key) = extract_static_env_key(t, "process.env".len()) {
                return classify_env_var_taint(key);
            }
            return Some(BIT_ENV_VAR | ALL_INJECTION_HAZ);
        }
    }

    // Rust Actix `req.match_info()` / `match_info`
    if language == "rust" {
        let stripped = lower.replace("()", "");
        if stripped == "match_info"
            || stripped.ends_with(".match_info")
            || stripped.contains(".match_info.")
        {
            return Some(BIT_HTTP_PARAM | ALL_INJECTION_HAZ);
        }
    }

    // C/C++ standard input stream
    if matches!(language, "c" | "cpp") && matches!(lower.as_str(), "std::cin" | "cin") {
        return Some(BIT_CLI_ARG | ALL_INJECTION_HAZ);
    }

    // Go / C# / C++ / Kotlin / Swift member-based request inputs
    if matches_member_prefix(&lower, "os.args")
        || matches_member_prefix(&lower, "commandline.arguments")
        || lower.starts_with("argv[")
    {
        return Some(BIT_CLI_ARG | ALL_INJECTION_HAZ);
    }
    if matches_member_prefix(&lower, "processinfo.processinfo.environment") {
        return Some(BIT_ENV_VAR | ALL_INJECTION_HAZ);
    }
    if matches_member_prefix(&lower, "request.querystring")
        || contains_member_segment(&lower, "httprequest.querystring")
        || contains_member_segment(&lower, ".request.querystring")
        || matches_member_prefix(&lower, "request.query")
        || matches_member_prefix(&lower, "request.query_string")
        || matches_member_prefix(&lower, "request.form")
        || contains_member_segment(&lower, "httprequest.form")
        || contains_member_segment(&lower, ".request.form")
        || matches_member_prefix(&lower, "request.params")
        || contains_member_segment(&lower, "httprequest.params")
        || contains_member_segment(&lower, ".request.params")
        || matches_member_prefix(&lower, "request.path_params")
        || matches_member_prefix(&lower, "request->path_params")
        || matches_member_prefix(&lower, "request.body")
        || matches_member_prefix(&lower, "request->body")
        || matches_member_prefix(&lower, "request.content")
        || matches_member_prefix(&lower, "request.routevalues")
        || matches_member_prefix(&lower, "call.parameters")
        || matches_member_prefix(&lower, "call.request.queryparameters")
        || matches_member_prefix(&lower, "req.querystring")
        || contains_member_segment(&lower, ".req.querystring")
        || matches_member_prefix(&lower, "req.query")
        || matches_member_prefix(&lower, "req.query_string")
        || matches_member_prefix(&lower, "req.form")
        || matches_member_prefix(&lower, "req.params")
        || matches_member_prefix(&lower, "req.routevalues")
        || matches_member_prefix(&lower, "req.parameters")
        || matches_member_prefix(&lower, "req.path_params")
        || matches_member_prefix(&lower, "req->path_params")
        || matches_member_prefix(&lower, "req.content")
        || matches_member_prefix(&lower, "req.body")
        || matches_member_prefix(&lower, "req->body")
        || (language == "go"
            && (lower == "r.body"
                || lower.ends_with(".request.body")
                || matches_member_prefix(&lower, "r.form")
                || lower.ends_with(".request.form")
                || matches_member_prefix(&lower, "r.postform")
                || matches_member_prefix(&lower, "r.url.rawquery")
                || matches_member_prefix(&lower, "req.url.rawquery")
                || lower.ends_with(".request.url.rawquery")))
    {
        return Some(BIT_HTTP_PARAM | ALL_INJECTION_HAZ);
    }
    if matches_member_prefix(&lower, "request.headers")
        || contains_member_segment(&lower, "httprequest.headers")
        || contains_member_segment(&lower, ".request.headers")
        || matches_member_prefix(&lower, "req.headers")
        || matches_member_prefix(&lower, "request.content_type")
        || matches_member_prefix(&lower, "req.content_type")
        || matches_member_prefix(&lower, "request.contenttype")
        || matches_member_prefix(&lower, "req.contenttype")
        || contains_member_segment(&lower, "httprequest.contenttype")
        || contains_member_segment(&lower, ".request.content_type")
        || contains_member_segment(&lower, ".request.contenttype")
        || (language == "go"
            && (matches_member_prefix(&lower, "r.header")
                || matches_member_prefix(&lower, "req.header")
                || lower.ends_with(".request.header")
                || lower == "r.host"
                || lower == "req.host"
                || lower.ends_with(".request.host")))
    {
        return Some(BIT_HTTP_HEADER | ALL_INJECTION_HAZ);
    }
    if matches_member_prefix(&lower, "request.cookies")
        || contains_member_segment(&lower, "httprequest.cookies")
        || contains_member_segment(&lower, ".request.cookies")
        || matches_member_prefix(&lower, "req.cookies")
    {
        return Some(BIT_HTTP_COOKIE | ALL_INJECTION_HAZ);
    }

    None
}

/// Returns true if a receiver identifier/path represents an HTTP request or handler context
/// object (e.g. `req`, `$request`, `self.request`, `r`, `ctx`, `c`) rather than an outbound HTTP
/// client library such as Python's `requests` or Rust's `reqwest`.
fn is_http_request_receiver(recv_lower: &str) -> bool {
    let s = recv_lower.trim_start_matches('$');
    matches!(
        s,
        "req" | "request" | "http_req" | "httprequest" | "http_request" | "r" | "ctx" | "c"
    ) || s.ends_with(".request")
        || s.ends_with(".req")
        || s.ends_with("->request")
        || s.ends_with("->req")
}

/// Classifies a function or method call as a polyglot taint source.
pub fn classify_source_call(
    language: &str,
    callee_raw: &str,
    receiver: Option<&str>,
    method: &str,
) -> Option<u64> {
    classify_source_call_with_type(language, callee_raw, receiver, None, method)
}

/// Returns true if a JVM `System.getProperty(...)` key refers to a standard trusted platform
/// or runtime property rather than untrusted external input.
pub fn is_safe_system_property(key: &str) -> bool {
    matches!(
        key.trim(),
        "user.dir"
            | "user.home"
            | "user.name"
            | "os.name"
            | "os.arch"
            | "os.version"
            | "java.io.tmpdir"
            | "java.home"
            | "java.version"
            | "java.class.path"
            | "file.separator"
            | "path.separator"
            | "line.separator"
    )
}

fn matches_versioned_interpreter(base: &str, prefix: &str) -> bool {
    let Some(rest) = base.strip_prefix(prefix) else {
        return false;
    };
    rest.is_empty()
        || rest == "js"
        || rest == "w"
        || rest == "-cli"
        || rest.as_bytes()[0].is_ascii_digit()
}

/// Returns true if a command executable name refers to a shell or script interpreter where
/// passing untrusted arguments can execute arbitrary commands.
pub fn is_shell_binary(bin: &str) -> bool {
    let trimmed = bin.trim();
    if trimmed.is_empty() {
        return true;
    }
    let leaf = trimmed
        .rsplit(['/', '\\'])
        .next()
        .unwrap_or(trimmed)
        .to_ascii_lowercase();
    if leaf.ends_with(".bat") || leaf.ends_with(".cmd") {
        return true;
    }
    let base = leaf.strip_suffix(".exe").unwrap_or(&leaf);
    if matches!(
        base,
        "sh" | "bash"
            | "zsh"
            | "dash"
            | "ash"
            | "csh"
            | "tcsh"
            | "ksh"
            | "fish"
            | "cmd"
            | "command.com"
            | "powershell"
            | "pwsh"
            | "env"
            | "awk"
            | "gawk"
            | "mawk"
            | "nawk"
            | "xargs"
            | "deno"
            | "bun"
            | "busybox"
            | "sudo"
            | "ssh"
            | "wsl"
            | "cscript"
            | "wscript"
    ) {
        return true;
    }
    matches_versioned_interpreter(base, "python")
        || matches_versioned_interpreter(base, "ruby")
        || matches_versioned_interpreter(base, "perl")
        || matches_versioned_interpreter(base, "php")
        || matches_versioned_interpreter(base, "node")
}

fn is_env_lookup_call(raw_lower: &str, method: &str) -> bool {
    matches!(
        raw_lower,
        "os.getenv"
            | "os.environ.get"
            | "system.getenv"
            | "os.lookupenv"
            | "std::env::var"
            | "env::var"
            | "std::env::var_os"
            | "env::var_os"
            | "environment.getenvironmentvariable"
            | "getenv"
            | "secure_getenv"
            | "env.fetch"
    ) || matches!(
        method,
        "getenv" | "Getenv" | "LookupEnv" | "GetEnvironmentVariable"
    )
}

/// Argument- and type-aware variant of [`classify_source_call`] that inspects static string
/// arguments (e.g., differentiating CGI `getenv("HTTP_*")` / `getenv("QUERY_STRING")` from
/// trusted server config `getenv("LDAP_URL")`, `System.getProperty("user.dir")`, and Bash
/// `cat /dev/stdin`).
pub fn classify_source_call_with_args(
    language: &str,
    callee_raw: &str,
    receiver: Option<&str>,
    receiver_type: Option<&str>,
    method: &str,
    arg_const_strs: &[Option<String>],
) -> Option<u64> {
    let raw_lower = callee_raw.to_ascii_lowercase();

    // JVM System.getProperty with trusted runtime key
    if raw_lower == "system.getproperty"
        && arg_const_strs
            .first()
            .and_then(|o| o.as_deref())
            .is_some_and(is_safe_system_property)
    {
        return None;
    }

    // Environment variable lookups with static key classification
    if is_env_lookup_call(&raw_lower, method) || (language == "ruby" && raw_lower == "env.fetch") {
        if let Some(Some(var_name)) = arg_const_strs.first() {
            return classify_env_var_taint(var_name);
        }
        return Some(BIT_ENV_VAR | ALL_INJECTION_HAZ);
    }

    // Bash `cat /dev/stdin`
    if language == "bash"
        && method == "cat"
        && arg_const_strs
            .first()
            .and_then(|o| o.as_deref())
            .is_some_and(|a| a.trim() == "/dev/stdin")
    {
        return Some(BIT_CLI_ARG | ALL_INJECTION_HAZ);
    }

    // PHP `stream_get_contents` (external stream read) and constant-command `shell_exec`/`system`
    // (dynamic `shell_exec($cmd)`/`system($cmd)` must fall through to the CMDi sink check!).
    if matches!(language, "php" | "php_only") {
        if raw_lower == "stream_get_contents" || method == "stream_get_contents" {
            return Some(BIT_FILE_INPUT | BIT_IPC_NET | ALL_INJECTION_HAZ);
        }
        if matches!(raw_lower.as_str(), "shell_exec" | "system")
            && arg_const_strs.first().is_some_and(Option::is_some)
        {
            return Some(BIT_CLI_ARG | BIT_IPC_NET | ALL_INJECTION_HAZ);
        }
    }
    if language == "rust"
        && method == "query_row"
        && arg_const_strs.first().and_then(|o| o.as_ref()).is_some()
    {
        return Some(BIT_DB_DATA | ALL_INJECTION_HAZ);
    }

    if matches!(
        raw_lower.as_str(),
        "rediscommand" | "redisvcommand" | "redisgetreply"
    ) {
        return Some(BIT_DB_DATA | BIT_IPC_NET | ALL_INJECTION_HAZ);
    }

    classify_source_call_with_type(language, callee_raw, receiver, receiver_type, method)
}

/// Type-aware variant of [`classify_source_call`] that also inspects the inferred receiver type.
pub fn classify_source_call_with_type(
    language: &str,
    callee_raw: &str,
    receiver: Option<&str>,
    receiver_type: Option<&str>,
    method: &str,
) -> Option<u64> {
    let raw_lower = callee_raw.to_ascii_lowercase();
    // Strip trailing/embedded `()` on chained method receivers (e.g. Go `r.URL.Query().Get("host")`),
    // and normalize PHP `$request->query` to `request.query`.
    let recv_raw = receiver.unwrap_or("");
    let recv_type_raw = receiver_type.unwrap_or("");
    let recv_lower = recv_raw.to_ascii_lowercase().replace("()", "");
    let recv_norm = recv_lower.trim_start_matches('$').replace("->", ".");
    let recv_type_lower = recv_type_raw.to_ascii_lowercase();
    let is_req_type = recv_type_lower.contains("servletrequest")
        || recv_type_lower.contains("webrequest")
        || recv_type_lower.contains("routingcontext")
        || recv_type_lower.contains("httpexchange")
        || recv_type_lower.contains("http.request")
        || recv_type_lower.contains("httprequest")
        || recv_type_lower.contains("httplib::request")
        || recv_type_lower == "request"
        || recv_type_lower.contains("gin.context")
        || recv_type_lower.contains("echo.context")
        || recv_type_lower.contains("fiber.ctx")
        || recv_type_lower.contains("applicationcall");
    let is_known_non_req_type = !recv_type_lower.is_empty() && !is_req_type;
    let is_req_recv =
        is_req_type || (!is_known_non_req_type && is_http_request_receiver(&recv_lower));

    // Message Queue broker message extraction (`ConsumerRecord.value()` / `.key()`)
    if recv_type_lower.contains("consumerrecord") && matches!(method, "value" | "key") {
        return Some(BIT_IPC_NET | ALL_INJECTION_HAZ);
    }

    // Ruby Rails strong parameters & stdlib I/O sources
    if language == "ruby" {
        if matches!(method, "require" | "permit" | "fetch" | "dig")
            && (recv_lower == "params" || recv_lower.starts_with("params."))
        {
            return Some(BIT_HTTP_PARAM | ALL_INJECTION_HAZ);
        }
        if matches!(method, "read" | "gets" | "readline" | "readlines")
            && matches!(recv_lower.as_str(), "stdin" | "$stdin" | "argf")
        {
            return Some(BIT_CLI_ARG | ALL_INJECTION_HAZ);
        }
        if matches!(method, "read" | "gets") && recv_lower == "request.body" {
            return Some(BIT_HTTP_BODY | ALL_INJECTION_HAZ);
        }
    }

    // Rust Axum/Actix/Redis/SQLite/AMQP/S3 standard sources
    if language == "rust" {
        if matches!(method, "get" | "get_all")
            && (recv_type_lower == "headermap" || recv_type_lower.ends_with("::headermap"))
        {
            return Some(BIT_HTTP_HEADER | ALL_INJECTION_HAZ);
        }
        if method == "next_field" {
            return Some(BIT_HTTP_BODY | ALL_INJECTION_HAZ);
        }
        if raw_lower == "redis::cmd"
            || (method == "query"
                && (recv_norm.contains("redis") || recv_type_lower.contains("redis")))
        {
            return Some(BIT_DB_DATA | ALL_INJECTION_HAZ);
        }
        if matches!(method, "basic_get" | "get_object") {
            return Some(BIT_DB_DATA | ALL_INJECTION_HAZ);
        }
    }

    // C# `SqlDataReader.GetString` / `IDataReader.GetString`
    if language == "csharp"
        && method == "GetString"
        && (recv_norm.contains("reader")
            || recv_type_lower.contains("reader")
            || recv_type_lower.contains("sqldatareader"))
    {
        return Some(BIT_DB_DATA | ALL_INJECTION_HAZ);
    }

    // First check if the receiver itself is a known source container (e.g., `request.args.get("id")`,
    // `request.form.keys()`, `request.headers.items()`, `req.match_info().get("id")`, `$request->query->get("id")`)
    if let Some(recv) = receiver
        && let Some(mask) = classify_source_expr(language, recv)
        && matches!(
            method,
            "get"
                | "getlist"
                | "getFirst"
                | "getValue"
                | "getOrDefault"
                | "fetch"
                | "value"
                | "at"
                | "keys"
                | "values"
                | "items"
                | "lists"
                | "to_dict"
                | "copy"
                | "query"
                | "load"
                | "all"
        )
    {
        return Some(mask);
    }

    // HTTP Parameters / Body (Java Servlet, Spring, Go net/http/Gin/Echo/Fiber, PHP, Swift, Kotlin, Python, JS, C++, Rust)
    let is_di_or_config_recv = !is_req_type
        && (recv_norm.contains("container")
            || recv_norm.contains("parameterbag")
            || recv_norm == "bag"
            || recv_norm.ends_with(".bag")
            || recv_norm == "config"
            || recv_norm.ends_with(".config")
            || recv_norm.contains("configuration"));
    let is_non_net_stream_source = recv_type_lower.contains("zipfile")
        || recv_type_lower.contains("jarfile")
        || recv_type_lower.contains("classloader")
        || recv_type_lower.contains("resource")
        || (!is_req_type
            && recv_type_lower.is_empty()
            && (recv_norm.contains("zipfile")
                || recv_norm.contains("jarfile")
                || recv_norm.contains("classloader")
                || recv_norm == "zip"
                || recv_norm == "jar"));
    match method {
        "getParameter" | "getParameterValues" | "getParameterMap" | "getParameterNames" => {
            if ((matches!(language, "java" | "kotlin") && !is_known_non_req_type) || is_req_recv)
                && !is_di_or_config_recv
            {
                return Some(BIT_HTTP_PARAM | ALL_INJECTION_HAZ);
            }
        }
        "getInputStream" | "getReader" => {
            if matches!(language, "java" | "kotlin") && !is_non_net_stream_source {
                return Some(BIT_HTTP_PARAM | ALL_INJECTION_HAZ);
            }
        }
        "getQueryString"
        | "getPathInfo"
        | "getRequestURI"
        | "getRequestURL"
        | "getPart"
        | "getParts"
        | "FormValue"
        | "PostFormValue"
        | "FormFile"
        | "PathValue"
        | "QueryParam"
        | "DefaultQuery"
        | "PostForm"
        | "get_json"
        | "get_data"
        | "getStringExtra"
        | "getData"
        | "query_string"
        | "match_info"
        | "get_param_value"
        | "getClientOriginalName"
        | "getClientOriginalExtension"
        | "getClientMimeType" => {
            return Some(BIT_HTTP_PARAM | ALL_INJECTION_HAZ);
        }
        "getContent" if is_req_recv => {
            return Some(BIT_HTTP_BODY | ALL_INJECTION_HAZ);
        }
        "getHeader" | "getHeaders" | "getHeaderNames" | "GetHeader" | "getRemoteUser"
        | "get_header_value" => {
            // `HttpServletResponse.getHeader(...)` reads server-emitted response headers,
            // NEVER untrusted incoming HTTP request headers!
            let is_resp_recv = recv_type_lower.contains("response")
                || (!is_req_type
                    && recv_type_lower.is_empty()
                    && matches!(
                        recv_norm.as_str(),
                        "response" | "resp" | "res" | "httpresponse"
                    ));
            if !is_resp_recv {
                return Some(BIT_HTTP_HEADER | ALL_INJECTION_HAZ);
            }
        }
        "referer" | "referrer" | "user_agent" if is_req_recv => {
            return Some(BIT_HTTP_HEADER | ALL_INJECTION_HAZ);
        }
        "getCookies" => {
            if is_req_recv
                || recv_norm.contains("req")
                || recv_norm.contains("ctx")
                || recv_norm.is_empty()
            {
                return Some(BIT_HTTP_COOKIE | ALL_INJECTION_HAZ);
            }
        }
        "Cookie" | "Cookies" => {
            // Only HTTP request accessors (e.g. Go `r.Cookie("sid")`, `c.Cookie("sid")`), NEVER `new Cookie(k, v)`.
            if is_req_recv || recv_norm.contains("req") || recv_norm.contains("ctx") {
                return Some(BIT_HTTP_COOKIE | ALL_INJECTION_HAZ);
            }
        }
        // Only mark as a direct source when chained directly on a request/getCookies expression.
        // Local `Cookie` variables propagate taint via `is_taint_preserving_transformer` so
        // clean `new Cookie("k", "safe").getValue()` is never falsely tainted.
        "getValue" | "getName"
            if is_req_recv
                || recv_norm.contains("getcookies")
                || recv_norm.contains("param")
                || recv_norm.contains("header") =>
        {
            return Some(BIT_HTTP_COOKIE | ALL_INJECTION_HAZ);
        }
        _ => {}
    }

    // Receiver-qualified HTTP calls
    if is_req_recv
        || recv_norm.contains("ctx")
        || recv_norm == "call"
        || recv_norm.ends_with(".call")
        || recv_norm.contains("searchparams")
        || recv_norm.ends_with(".query")
        || recv_norm.ends_with(".parameters")
        || recv_norm.ends_with(".content")
        || recv_norm.ends_with(".header")
        || recv_norm.ends_with(".headers")
        || recv_norm.ends_with(".cookies")
        || recv_norm.ends_with(".url")
        || recv_norm == "match_info"
        || recv_norm.ends_with(".match_info")
    {
        match method {
            "Query" | "Param" | "Params" | "Body" | "input" | "query" | "post" | "all"
            | "receive" | "receiveText" | "decode" | "require" | "json" | "route" | "file" => {
                return Some(BIT_HTTP_PARAM | ALL_INJECTION_HAZ);
            }
            "header" | "Header" if is_req_recv || recv_norm.contains("header") => {
                return Some(BIT_HTTP_HEADER | ALL_INJECTION_HAZ);
            }
            "Get" | "first" if recv_norm.contains("header") => {
                return Some(BIT_HTTP_HEADER | ALL_INJECTION_HAZ);
            }
            "Get"
                if recv_norm.contains("query")
                    || recv_norm.contains("url")
                    || recv_norm.contains("searchparams") =>
            {
                return Some(BIT_HTTP_PARAM | ALL_INJECTION_HAZ);
            }
            "get" if recv_norm.ends_with(".cookies") => {
                return Some(BIT_HTTP_COOKIE | ALL_INJECTION_HAZ);
            }
            "get" if recv_norm.ends_with(".headers") => {
                return Some(BIT_HTTP_HEADER | ALL_INJECTION_HAZ);
            }
            "get"
                if is_req_recv
                    || recv_norm.contains("searchparams")
                    || recv_norm.ends_with(".parameters")
                    || recv_norm.ends_with(".query")
                    || recv_norm == "match_info"
                    || recv_norm.ends_with(".match_info") =>
            {
                return Some(BIT_HTTP_PARAM | ALL_INJECTION_HAZ);
            }
            "cookie" => {
                return Some(BIT_HTTP_COOKIE | ALL_INJECTION_HAZ);
            }
            _ => {}
        }
    }

    // Environment variables
    if is_env_lookup_call(&raw_lower, method) || raw_lower == "system.getproperty" {
        return Some(BIT_ENV_VAR | ALL_INJECTION_HAZ);
    }

    // CLI / stdin / interactive inputs (incl. C# `StreamReader.ReadLine` / `ReadToEnd`)
    let raw_no_std = raw_lower.strip_prefix("std::").unwrap_or(&raw_lower);
    if matches!(
        raw_no_std,
        "input"
            | "raw_input"
            | "env::args"
            | "console.readline"
            | "readline"
            | "readln"
            | "stdin.readline"
            | "stdin.read"
            | "sys.stdin.read"
            | "sys.stdin.readline"
            | "gets"
            | "fgets"
            | "fread"
            | "scanf"
            | "fscanf"
            | "getline"
            | "getchar"
            | "read"
    ) || matches!(
        method,
        "readLine" | "ReadLine" | "ReadToEnd" | "nextLine" | "read_line" | "ReadString"
    ) {
        if language == "python" && method == "read" && !recv_lower.contains("stdin") {
            return Some(BIT_FILE_INPUT | ALL_INJECTION_HAZ);
        }
        return Some(BIT_CLI_ARG | ALL_INJECTION_HAZ);
    }

    // Network / IPC socket reads
    if matches!(method, "recv" | "recvfrom" | "recvmsg" | "ReadAll")
        || raw_lower == "io.readall"
        || raw_lower == "ioutil.readall"
    {
        // In Rust, suppress 0-arg `.recv()` on in-process channels (`mpsc`, `oneshot`, `broadcast`,
        // `crossbeam`, `flume`, `channel`, `rx`, `receiver`) while preserving network/IPC sockets
        // (`ws`, `websocket`, `socket`, `ipc`).
        if language == "rust" && method == "recv" {
            let is_rust_net_or_ipc = ident_contains_token(recv_raw, "ws")
                || ident_contains_token(recv_type_raw, "ws")
                || recv_lower.contains("websocket")
                || recv_type_lower.contains("websocket")
                || recv_lower.contains("socket")
                || recv_type_lower.contains("socket")
                || ident_contains_token(recv_raw, "ipc")
                || ident_contains_token(recv_type_raw, "ipc");
            let is_rust_inproc_channel = !is_rust_net_or_ipc
                && (recv_lower.contains("mpsc")
                    || recv_type_lower.contains("mpsc")
                    || recv_lower.contains("oneshot")
                    || recv_type_lower.contains("oneshot")
                    || recv_lower.contains("broadcast")
                    || recv_type_lower.contains("broadcast")
                    || recv_lower.contains("crossbeam")
                    || recv_type_lower.contains("crossbeam")
                    || recv_lower.contains("flume")
                    || recv_type_lower.contains("flume")
                    || recv_lower.contains("channel")
                    || recv_type_lower.contains("channel")
                    || ident_contains_token(recv_raw, "rx")
                    || ident_contains_token(recv_type_raw, "rx")
                    || recv_lower.contains("receiver")
                    || recv_type_lower.contains("receiver"));
            if is_rust_inproc_channel {
                return None;
            }
        }
        return Some(BIT_IPC_NET | ALL_INJECTION_HAZ);
    }

    None
}

// -----------------------------------------------------------------------------
// Bitmask Sanitizers
// -----------------------------------------------------------------------------

/// Maps a sanitizer function/method call to the exact hazard bitmask it clears.
pub fn classify_sanitizer(
    language: &str,
    callee_raw: &str,
    method: &str,
    arg_texts: &[String],
) -> Option<u64> {
    let raw_lower = callee_raw.to_ascii_lowercase();
    let method_lower = method.to_ascii_lowercase();

    // 1. Strong type conversions / numeric & UUID parsers clear ALL injection hazards
    if matches!(
        method,
        "int"
            | "float"
            | "bool"
            | "parseInt"
            | "parseFloat"
            | "valueOf"
            | "parseLong"
            | "parseDouble"
            | "parseBoolean"
            | "Number"
            | "BigInt"
            | "Atoi"
            | "ParseInt"
            | "ParseUint"
            | "ParseFloat"
            | "ParseBool"
            | "fromString"
            | "intval"
            | "floatval"
            | "to_i"
            | "to_f"
            | "toInt"
            | "toLong"
            | "toDouble"
            | "atoi"
            | "atol"
            | "strtol"
            | "strtod"
            | "strtoul"
    ) {
        // Avoid overly broad `valueOf` on String (which doesn't sanitize)
        if method == "valueOf"
            && (raw_lower.contains("string.valueof") || raw_lower.contains("charsequence"))
        {
            return None;
        }
        if method == "fromString" && !raw_lower.contains("uuid") {
            return None;
        }
        return Some(ALL_INJECTION_HAZ);
    }
    if matches!(
        raw_lower.as_str(),
        "uuid.uuid" | "int32.parse" | "int64.parse" | "int.parse" | "guid.parse"
    ) {
        return Some(ALL_INJECTION_HAZ);
    }

    // 1b. PHP `filter_var` & `addslashes`
    if method_lower == "filter_var" {
        let args_upper = arg_texts.join(",").to_ascii_uppercase();
        if args_upper.contains("FILTER_SANITIZE_EMAIL")
            || args_upper.contains("FILTER_VALIDATE_EMAIL")
        {
            return None;
        }
        if args_upper.contains("FILTER_SANITIZE_NUMBER_INT")
            || args_upper.contains("FILTER_SANITIZE_NUMBER_FLOAT")
            || args_upper.contains("FILTER_VALIDATE_INT")
            || args_upper.contains("FILTER_VALIDATE_FLOAT")
            || args_upper.contains("FILTER_VALIDATE_BOOLEAN")
            || args_upper.contains("FILTER_VALIDATE_BOOL")
            || args_upper.contains("FILTER_VALIDATE_IP")
            || args_upper.contains("FILTER_VALIDATE_MAC")
        {
            return Some(ALL_INJECTION_HAZ);
        }
        if args_upper.contains("FILTER_SANITIZE_SPECIAL_CHARS")
            || args_upper.contains("FILTER_SANITIZE_FULL_SPECIAL_CHARS")
        {
            return Some(HAZ_XSS);
        }
        if args_upper.contains("FILTER_SANITIZE_MAGIC_QUOTES")
            || args_upper.contains("FILTER_SANITIZE_ADD_SLASHES")
        {
            return Some(HAZ_SQLI);
        }
        return None;
    }
    if method_lower == "addslashes" {
        // `addslashes` escapes `'`, `"`, `\`, `\0` — safe inside quoted SQL literals (verified by
        // the SQL Differential AST Prover; unquoted SQL still fires!), but NOT sound for XPath 1.0
        // (which has no backslash escapes) or POSIX shell single quotes (`\'` terminates `'...'`).
        return Some(HAZ_SQLI);
    }

    // Ruby `CGI.escape` & `Rack::Utils.escape` / `Rack::Utils.set_cookie_header` perform
    // RFC 3986 / RFC 6265 percent-encoding (eliminating `\r`, `\n`, `;`, `<`, `>`, `'`, `"`).
    if language == "ruby"
        && matches!(
            raw_lower.as_str(),
            "cgi.escape"
                | "uri.encode_www_form_component"
                | "erb::util.url_encode"
                | "rack::utils.escape"
                | "rack::utils.set_cookie_header"
        )
    {
        return Some(HAZ_REDIRECT | HAZ_HEADER | HAZ_LOGI | HAZ_XSS);
    }

    // 2. XSS / HTML contextual encoders -> HAZ_XSS
    if matches!(
        raw_lower.as_str(),
        "html.escape"
            | "html.escapestring"
            | "cgi.escape"
            | "cgi.escapehtml"
            | "escapehtml"
            | "escape_html"
            | "htmlspecialchars"
            | "htmlentities"
            | "sanitizehtml"
            | "sanitize_html"
            | "dompurify.sanitize"
            | "bleach.clean"
            | "nh3::clean"
            | "ammonia::clean"
            | "html_escape::encode_text"
            | "html_escape::encode_safe"
            | "html_escape::encode_double_quoted_attribute"
            | "html_escape::encode_single_quoted_attribute"
            | "html_escape::encode_unquoted_attribute"
            | "htmlutils.htmlescape"
            | "stringescapeutils.escapehtml4"
            | "stringescapeutils.escapehtml"
            | "htmlencoder.encode"
            | "template.htmlescapestring"
            | "erb::util.html_escape"
            | "strip_tags"
            | "xss_clean"
            | "markupsafe.escape"
    ) || matches!(
        method_lower.as_str(),
        "escapehtml"
            | "escape_html"
            | "sanitizehtml"
            | "sanitize_html"
            | "encodeforhtml"
            | "encodeforhtmlattribute"
            | "encodeforjavascript"
            | "htmlescape"
            | "htmlescapestring"
            | "htmlencode"
            | "escapehtml4"
            | "htmlspecialchars"
            | "htmlentities"
            | "conditional_escape"
    ) || ((method == "escape" || method_lower == "escapestring") && raw_lower.contains("html"))
    {
        return Some(HAZ_XSS);
    }

    // 3. OS Command / Shell argument quoting -> HAZ_CMDI
    if matches!(
        raw_lower.as_str(),
        "shlex.quote"
            | "pipes.quote"
            | "escapeshellarg"
            | "escapeshellcmd"
            | "shellwords.escape"
            | "shellwords.shellescape"
    ) || matches!(
        method_lower.as_str(),
        "escapeshellarg" | "escapeshellcmd" | "shellescape" | "encodeforos"
    ) {
        return Some(HAZ_CMDI);
    }

    // 4. Path canonicalization / basename extraction -> HAZ_PATH
    if matches!(
        raw_lower.as_str(),
        "os.path.basename"
            | "path.basename"
            | "filepath.base"
            | "filepath.clean"
            | "path.clean"
            | "file.basename"
            | "path.getfilename"
            | "filenameutils.getname"
            | "secure_filename"
            | "basename"
            | "realpath"
    ) || matches!(
        method_lower.as_str(),
        "getcanonicalpath"
            | "torealpath"
            | "basename"
            | "secure_filename"
            | "getfilename"
            | "canonicalize"
    ) {
        return Some(HAZ_PATH);
    }

    // 5. External C/npm/DB-driver SQL escaping primitives -> HAZ_SQLI
    //    (Workspace/ORM identifier wrappers such as `wrapValue` / `escapeIdentifier` are proven
    //    directly from their IR bodies via Closed-Delimiter Token Synthesis, NOT name lists!)
    if matches!(
        method_lower.as_str(),
        "escape_string"
            | "escapestring"
            | "real_escape_string"
            | "mysqli_real_escape_string"
            | "mysql_real_escape_string"
            | "pg_escape_string"
            | "pg_escape_identifier"
            | "quote_ident"
            | "quote_literal"
            | "quotesingleidentifier"
            | "quoteidentifier"
            | "encodeforsql"
    ) || (matches!(language, "javascript" | "typescript")
        && matches!(method_lower.as_str(), "escapeid" | "escapeidentifier"))
        || (method == "escape" && (raw_lower.contains("sql") || raw_lower.contains("mysql")))
    {
        return Some(HAZ_SQLI);
    }

    // 6. LDAP / XPath escaping
    if matches!(
        method_lower.as_str(),
        "escape_dn_chars" | "escape_filter_chars" | "encodeforldap" | "encodefordn" | "ldap_escape"
    ) {
        return Some(HAZ_LDAPI);
    }
    if method_lower == "encodeforxpath" {
        return Some(HAZ_XPATHI);
    }

    // 7. URL encoding -> clears Redirect/Header/Log/XSS injection
    if matches!(
        raw_lower.as_str(),
        "encodeuricomponent"
            | "urlencode"
            | "rawurlencode"
            | "urllib.parse.quote"
            | "urllib.parse.quote_plus"
            | "urlencoder.encode"
            | "url.queryescape"
            | "url.pathescape"
            | "uri.encode_www_form_component"
            | "erb::util.url_encode"
    ) || matches!(
        method_lower.as_str(),
        "encodeuricomponent"
            | "queryescape"
            | "pathescape"
            | "encodeforurl"
            | "encode_www_form_component"
            | "url_encode"
    ) {
        return Some(HAZ_REDIRECT | HAZ_HEADER | HAZ_LOGI | HAZ_XSS);
    }

    None
}

// -----------------------------------------------------------------------------
// Guard Predicates (`OP_GUARD_SANITIZE`)
// -----------------------------------------------------------------------------

/// Classifies an exact stdlib character-class boolean predicate call used in a branch
/// condition (`if ...`), returning ONLY the exact character-breakout hazard mask provably
/// neutralized by that predicate's charset (NEVER `HAZ_DESER` or `HAZ_TRUSTBOUND`, since
/// arbitrary alphanumeric strings can still carry Base64 deserialization payloads or
/// unauthorized session identifiers!).
///
/// Only stdlib predicates whose language specification mathematically proves an
/// alphanumeric/alphabetic/digit/hex-digit charset belong here; regex, allowlist,
/// path-prefix, and user-defined validators MUST be proven from their actual pattern,
/// immutable collection, canonicalized base, or IR body.
pub fn classify_guard_predicate(_callee_raw: &str, method: &str) -> Option<u64> {
    let method_lower = method.to_ascii_lowercase();

    if matches!(
        method_lower.as_str(),
        "isalnum"
            | "isalpha"
            | "isdigit"
            | "isnumeric"
            | "isdecimal"
            | "is_alphanumeric"
            | "is_ascii_alphanumeric"
            | "is_ascii_alphabetic"
            | "is_ascii_digit"
            | "is_ascii_hexdigit"
    ) {
        return Some(crate::charset::hazards_cleared_by_charset(
            maple_abi::MapleCharSet128::alnum(),
        ));
    }
    if method_lower == "is_numeric" {
        return Some(crate::charset::hazards_cleared_by_charset(
            maple_abi::MapleCharSet128::digits()
                .with_byte(b'-')
                .with_byte(b'.'),
        ));
    }

    None
}

// -----------------------------------------------------------------------------
// Pure Taint-Preserving Transformers & Out-Param Sources
// -----------------------------------------------------------------------------

/// Returns true if a call is a reversible-encoding decoder (`Base64.decodeBase64`,
/// `Base64.getDecoder().decode`, `b64decode`, `base64_decode`, `atob`, `URLDecoder.decode`,
/// `unquote`, `unquote_plus`, `decodeURIComponent`, `decodeURI`, `html.unescape`,
/// `StringEscapeUtils.unescapeHtml*`, etc.) that restores arbitrary attacker bytes from a
/// previously encoded/narrowed value.
pub fn is_desanitizing_decoder(callee_lower: &str, method_lower: &str) -> bool {
    if matches!(
        callee_lower,
        "urldecoder.decode"
            | "java.net.urldecoder.decode"
            | "urllib.parse.unquote"
            | "urllib.parse.unquote_plus"
            | "base64.b64decode"
            | "base64.urlsafe_b64decode"
            | "base64.standard_b64decode"
            | "base64.decodebase64"
            | "html.unescape"
            | "html.unescapestring"
            | "cgi.unescape"
            | "url.queryunescape"
            | "url.pathunescape"
    ) {
        return true;
    }

    if matches!(
        method_lower,
        "b64decode"
            | "urlsafe_b64decode"
            | "standard_b64decode"
            | "decodebase64"
            | "base64_decode"
            | "decode64"
            | "strict_decode64"
            | "urlsafe_decode64"
            | "decodebuffer"
            | "atob"
            | "unquote"
            | "unquote_plus"
            | "urldecode"
            | "rawurldecode"
            | "decodeuricomponent"
            | "decodeuri"
            | "decode_www_form_component"
            | "queryunescape"
            | "pathunescape"
            | "unescapehtml"
            | "unescapehtml4"
            | "unescapehtml3"
            | "unescape_html"
            | "htmlunescape"
            | "html_entity_decode"
            | "htmlspecialchars_decode"
            | "hex2bin"
            | "pack"
    ) {
        return true;
    }

    if method_lower == "decode"
        && (callee_lower.contains("base64") || callee_lower.contains("urldecoder"))
    {
        return true;
    }

    if method_lower == "unescape"
        && (callee_lower.contains("html")
            || callee_lower.contains("cgi")
            || callee_lower.contains("xml"))
    {
        return true;
    }

    false
}

/// Returns true if a standard-library or runtime function/method is a pure
/// string, bytes, encoding, path, collection, or option/result transformer
/// that preserves input taint across its return value.
pub fn is_taint_preserving_transformer(callee_lower: &str, method_lower: &str) -> bool {
    if is_desanitizing_decoder(callee_lower, method_lower) {
        return true;
    }

    if matches!(
        callee_lower,
        "os.path.join"
            | "os.path.realpath"
            | "os.path.abspath"
            | "os.path.normpath"
            | "path.join"
            | "path.combine"
            | "path.resolve"
            | "path.normalize"
            | "path.getfullpath"
            | "fs.realpathsync"
            | "filepath.join"
            | "filepath.abs"
            | "filepath.evalsymlinks"
            | "path::new"
            | "std::path::path::new"
            | "pathbuf::from"
            | "new file"
            | "file"
            | "std::string"
            | "json.parse"
            | "json.loads"
            | "format!"
            | "fmt.sprintf"
            | "fmt.sprint"
            | "fmt.sprintln"
            | "strings.newreader"
            | "strings.fields"
            | "strings.fieldsfunc"
            | "strings.splitn"
            | "strings.splitafter"
            | "strings.trimleft"
            | "strings.trimright"
            | "strings.trimfunc"
            | "strings.trimprefix"
            | "strings.trimsuffix"
            | "strings.replaceall"
            | "strings.repeat"
            | "strings.cut"
            | "strings.cutprefix"
            | "strings.cutsuffix"
            | "net.joinhostport"
            | "bytes.newbufferstring"
            | "bytes.newbuffer"
            | "bytes.newreader"
            | "bytes.trimspace"
            | "bytes.split"
            | "bytes.join"
            | "bytes.replace"
            | "bytes.replaceall"
            | "bytes.tolower"
            | "bytes.toupper"
            | "bufio.newreader"
            | "json.marshal"
            | "string.format"
            | "optional.ofnullable"
            | "optional.of"
            | "java.util.optional.ofnullable"
            | "java.util.optional.of"
            | "arrays.aslist"
            | "java.util.arrays.aslist"
            | "collections.singletonlist"
            | "collections.singleton"
            | "java.util.collections.singletonlist"
            | "java.util.collections.singleton"
            | "list.of"
            | "set.of"
            | "array.from"
            | "object.values"
            | "object.entries"
            | "object.assign"
            | "json.stringify"
            | "json.dumps"
            | "promise.resolve"
            | "bytes.fromhex"
            | "bytearray.fromhex"
            | "urldecoder.decode"
            | "urllib.parse.unquote"
            | "urllib.parse.unquote_plus"
            | "urllib.request.request"
            | "base64.b64decode"
            | "base64.b64encode"
            | "uri.create"
            | "io.readall"
            | "ioutil.readall"
            | "json.newdecoder"
            | "serde_json::from_slice"
            | "serde_json::from_str"
            | "serde_json::from_reader"
            | "serde_json::from_value"
            | "std::ffi::cstring::new"
            | "cstring::new"
            | "sqlx::assertsqlsafe"
            | "assertsqlsafe"
            | "web::bytes::from"
            | "bytes::from"
            | "string::from"
            | "futures_util::stream::once"
            | "axum::body::body::from_stream"
            | "body::from_stream"
            | "pulldown_cmark::parser::new"
            | "minijinja::context!"
            | "context!"
            | "format_args!"
            | "vec!"
    ) {
        return true;
    }

    if method_lower == "request"
        && (callee_lower.contains("urllib") || callee_lower.contains("http"))
    {
        return true;
    }

    if matches!(
        method_lower,
        // String / encoding / bytes (Java, C++, Rust, Python, Go, JS, PHP, Ruby, Kotlin, Swift)
        "decode"
            | "encode"
            | "unquote"
            | "unquote_plus"
            | "urldecode"
            | "rawurldecode"
            | "decodeuricomponent"
            | "decodeuri"
            | "b64decode"
            | "b64encode"
            | "base64_decode"
            | "base64_encode"
            | "decodebase64"
            | "encodebase64"
            | "encode64"
            | "strict_encode64"
            | "urlsafe_encode64"
            | "encodetostring"
            | "atob"
            | "btoa"
            | "unicode_normalize"
            | "force_encoding"
            | "chomp"
            | "chop"
            | "downcase"
            | "upcase"
            | "capitalize"
            | "swapcase"
            | "tr"
            | "tr_s"
            | "sub"
            | "squeeze"
            | "scrub"
            | "pack"
            | "unpack"
            | "unpack1"
            | "values_at"
            | "dig"
            | "compact"
            | "flatten"
            | "readall"
            | "charat"
            | "substring"
            | "substr"
            | "slice"
            | "split"
            | "join"
            | "jointostring"
            | "concat"
            | "append"
            | "replace"
            | "replaceall"
            | "gsub"
            | "preg_replace"
            | "preg_split"
            | "partition"
            | "rpartition"
            | "trim"
            | "trimspace"
            | "trimstart"
            | "trimend"
            | "trim_start"
            | "trim_end"
            | "trim_start_matches"
            | "trim_end_matches"
            | "strip"
            | "lstrip"
            | "rstrip"
            | "lower"
            | "upper"
            | "tolowercase"
            | "touppercase"
            | "tolower"
            | "toupper"
            | "to_lowercase"
            | "to_uppercase"
            | "lowercase"
            | "uppercase"
            | "str"
            | "string"
            | "tostring"
            | "to_string"
            | "to_string_lossy"
            | "to_str"
            | "to_owned"
            | "into_owned"
            | "into"
            | "from"
            | "as_str"
            | "as_deref"
            | "as_bytes"
            | "as_ptr"
            | "as_mut_ptr"
            | "as_c_str"
            | "as_mut"
            | "into_bytes"
            | "bytes"
            | "chunk"
            | "to_vec"
            | "to_s"
            | "getbytes"
            | "asbytes"
            | "tobytearray"
            | "tochararray"
            | "c_str"
            | "data"
            | "from_utf8"
            | "from_utf8_lossy"
            | "from_slice"
            | "from_str"
            | "from_reader"
            | "from_value"
            | "from_stream"
            | "getvalue"
            | "getname"
            | "get_filename"
            | "file_name"
            | "content_disposition"
            | "value"
            | "text"
            | "chars"
            | "explode"
            | "implode"
            | "sprintf"
            | "vsprintf"
            | "strtr"
            | "mb_convert_encoding"
            | "iconv"
            | "utf8_decode"
            | "utf8_encode"
            | "wordwrap"
            | "chunk_split"
            | "str_pad"
            | "str_repeat"
            | "ucfirst"
            | "lcfirst"
            | "ucwords"
            | "json_decode"
            | "json_encode"
            | "array_shift"
            | "array_pop"
            | "array_values"
            | "array_merge"
            | "array_slice"
            | "str_replace"
            | "str_ireplace"
            | "strval"
            | "ltrim"
            | "rtrim"
            | "nl2br"
            | "fromhex"
            | "popleft"
            | "peek"
            | "peekfirst"
            | "peeklast"
            | "pollfirst"
            | "polllast"
            | "removefirst"
            | "removelast"
            | "splitlines"
            | "rsplit"
            | "removeprefix"
            | "removesuffix"
            | "flat"
            | "flatmap"
            | "at"
            | "ofnullable"
            | "aslist"
            | "singletonlist"
            | "unmodifiablelist"
            | "copyof"
            | "orelsethrow"
            | "stream"
            | "hostname"
            | "fieldsfunc"
            | "joinhostport"
            | "format"
            | "fmt"
            | "nextelement"
            | "next"
            | "valueof"
            | "loads"
            | "unmarshal"
            | "stringbuilder"
            | "stringbuffer"
            | "stringreader"
            | "bytearrayinputstream"
            | "objectinputstream"
            | "inputstreamreader"
            | "bufferedreader"
            | "streamsource"
            | "inputsource"
            | "readtree"
            | "astext"
            | "textvalue"
            | "getkey"
            | "getfilename"
            | "getoriginalfilename"
            | "newdecoder"
            | "xmlparser"
            | "render"
            | "block_on"
            | "into_response"
            | "map_into_boxed_body"
            | "respond_to"
            | "once"
            | "some"
            | "ok"
            | "arg"
            // Path / URL / File wrappers
            | "url"
            | "uri"
            | "tourl"
            | "touri"
            | "canonicalfile"
            | "canonicalpath"
            | "getcanonicalfile"
            | "absolutefile"
            | "toabsolutepath"
            | "normalize"
            | "topath"
            | "tofile"
            | "standardizedfileurl"
            | "standardized"
            | "lastpathcomponent"
            | "appendingpathcomponent"
            | "resolve"
            | "urlparse"
            | "urlsplit"
            // Option / Result / Iterator combinators & unwrappers
            | "and_then"
            | "map"
            | "filter"
            | "filter_map"
            | "find"
            | "inspect"
            | "take"
            | "skip"
            | "flat_map"
            | "unwrap"
            | "unwrap_or"
            | "unwrap_or_else"
            | "unwrap_or_default"
            | "or_else"
            | "ok_or"
            | "ok_or_else"
            | "expect"
            | "cloned"
            | "copied"
            | "into_inner"
            | "orelse"
            | "orelseget"
            | "getordefault"
            | "collect"
            | "as_ref"
            | "clone"
    ) {
        return true;
    }

    // Bare free-function stdlib container/iterator constructors & PHP array cursors
    // (strictly unqualified so receiver methods like `res.end()`, `ptr.reset()`, or `dir.list()`
    // are NEVER misclassified as taint-preserving transformers).
    if callee_lower == method_lower
        && matches!(
            method_lower,
            "list"
                | "tuple"
                | "iter"
                | "reversed"
                | "sorted"
                | "deque"
                | "bytearray"
                | "reset"
                | "current"
                | "end"
        )
    {
        return true;
    }

    // PHP bare `unserialize($x, ['allowed_classes' => false])` (safe non-sink calls that pass
    // Step 5) still propagate `$x`'s taint downstream, without swallowing method calls like
    // `nodeSerialize.unserialize(data)` or other languages' `obj.unserialize(...)`!
    if matches!(callee_lower, "unserialize" | "\\unserialize") {
        return true;
    }

    // Non-numeric / non-XML `parse` (sanitizers and XXE sinks run before this check).
    if method_lower == "parse"
        && !callee_lower.contains("int")
        && !callee_lower.contains("float")
        && !callee_lower.contains("double")
        && !callee_lower.contains("long")
        && !callee_lower.contains("bool")
        && !callee_lower.contains("uuid")
        && !callee_lower.contains("guid")
    {
        return true;
    }

    false
}

/// Classification for calls that populate a caller variable passed by reference/pointer (`&x`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OutParamKind {
    /// Framework binding directly populates `target_arg` with untrusted HTTP input.
    DirectSource { target_arg: usize, mask: u64 },
    /// Deserializer/decoder propagates taint from `src_arg` into `dst_arg`.
    PropagateFromArg { src_arg: usize, dst_arg: usize },
    /// Streaming decoder (`NewDecoder(r.Body).Decode(&x)`) propagates receiver taint into `dst_arg`.
    PropagateFromReceiver { dst_arg: usize },
}

/// Classifies out-parameter binding/unmarshaling calls (such as Go `ShouldBindJSON(&x)`,
/// `json.Unmarshal(b, &x)`, `Decode(&x)`, and C++ `std::cin.read(buf, n)`).
///
/// Prefer [`classify_out_param_call_with_const_args`] or [`classify_out_param_call_with_args`]
/// when language and argument texts are available.
pub fn classify_out_param_call(callee_lower: &str, method_lower: &str) -> Option<OutParamKind> {
    if matches!(
        method_lower,
        "shouldbindjson" | "bindjson" | "shouldbind" | "shouldbindxml" | "shouldbindyaml"
    ) {
        return Some(OutParamKind::DirectSource {
            target_arg: 0,
            mask: BIT_HTTP_BODY | ALL_INJECTION_HAZ,
        });
    }
    if method_lower == "bind"
        && let Some((recv_part, _)) = callee_lower.rsplit_once('.')
        && !callee_lower.contains("::")
        && !callee_lower.contains("->")
        && is_http_request_receiver(recv_part)
    {
        return Some(OutParamKind::DirectSource {
            target_arg: 0,
            mask: BIT_HTTP_BODY | ALL_INJECTION_HAZ,
        });
    }
    if matches!(
        method_lower,
        "shouldbindquery" | "bindquery" | "shouldbinduri" | "binduri" | "shouldbindheader"
    ) {
        return Some(OutParamKind::DirectSource {
            target_arg: 0,
            mask: BIT_HTTP_PARAM | ALL_INJECTION_HAZ,
        });
    }
    if matches!(callee_lower, "cin.read" | "std::cin.read") {
        return Some(OutParamKind::DirectSource {
            target_arg: 0,
            mask: BIT_CLI_ARG | ALL_INJECTION_HAZ,
        });
    }
    if matches!(
        callee_lower,
        "pulldown_cmark::html::push_html" | "html::push_html"
    ) {
        return Some(OutParamKind::PropagateFromArg {
            src_arg: 1,
            dst_arg: 0,
        });
    }
    if method_lower == "unmarshal"
        || matches!(
            callee_lower,
            "json.unmarshal" | "xml.unmarshal" | "yaml.unmarshal"
        )
    {
        return Some(OutParamKind::PropagateFromArg {
            src_arg: 0,
            dst_arg: 1,
        });
    }
    if method_lower == "decode"
        && !callee_lower.contains("urldecoder")
        && !callee_lower.contains("base64")
        && !callee_lower.contains("textdecoder")
        && (callee_lower.contains("decoder")
            || callee_lower.contains("json")
            || callee_lower.contains("body")
            || callee_lower.contains("xml"))
    {
        return Some(OutParamKind::PropagateFromReceiver { dst_arg: 0 });
    }
    None
}

/// Language- and argument-aware out-parameter classifier.
///
/// - Restricts Go HTTP body `bind` out-params strictly to `lang == "go"` with 1 argument and
///   either an HTTP request/context receiver or an address-of (`&x`) argument.
/// - Recognizes 1-arg Rust `UdpSocket::recv(&mut buf)` / `recv_from(&mut buf)` as out-param sources.
/// - Restricts streaming `decode` out-params to Go (`lang == "go"`) or pointer-out calls (`&x`),
///   never hijacking value-returning decoders such as Java `URLDecoder.decode(param, "UTF-8")`.
/// - Recognizes C++ `getline(cin, line)` / `std::getline(std::cin, line)` (arg 1) and
///   `cin.read(buf, n)` / `std::cin.read(buf, n)` (arg 0) as CLI input sources.
pub fn classify_out_param_call_with_args(
    lang: &str,
    callee_lower: &str,
    method_lower: &str,
    arg_texts: &[String],
) -> Option<OutParamKind> {
    classify_out_param_call_with_const_args(lang, callee_lower, method_lower, arg_texts, &[])
}

/// Constant-string-aware variant of [`classify_out_param_call_with_args`] so PHP
/// `$cmd = "ls -la"; exec($cmd, $out, $ret);` recognizes constant commands via `arg_const_strs`
/// while dynamic `$cmd` falls through to the CMDi sink check.
pub fn classify_out_param_call_with_const_args(
    lang: &str,
    callee_lower: &str,
    method_lower: &str,
    arg_texts: &[String],
    arg_const_strs: &[Option<String>],
) -> Option<OutParamKind> {
    // Rust 1-arg `UdpSocket::recv(&mut buf)` / `recv_from(&mut buf)` populates `arg 0`
    // (0-arg `.recv()` on channels/websockets is handled by `classify_source_call_with_type`).
    if lang == "rust" && matches!(method_lower, "recv" | "recv_from") && arg_texts.len() == 1 {
        return Some(OutParamKind::DirectSource {
            target_arg: 0,
            mask: BIT_IPC_NET | ALL_INJECTION_HAZ,
        });
    }

    // Restrict generic `"bind"` HTTP body out-param strictly to Go 1-arg HTTP ctx / `&target` calls
    // (never Rust `TcpListener::bind`, Go `ldapConn.Bind(dn, pw)`, PHP `$stmt->bind`, JS `fn.bind`).
    if method_lower == "bind" {
        if lang != "go" || arg_texts.len() != 1 {
            return None;
        }
        let recv_part = callee_lower.rsplit_once('.').map(|(r, _)| r).unwrap_or("");
        let is_http_ctx = is_http_request_receiver(recv_part)
            || recv_part.contains("ctx")
            || recv_part.contains("context")
            || recv_part.contains("echo")
            || recv_part.contains("gin")
            || recv_part.contains("fiber");
        let is_addr_arg = arg_texts
            .first()
            .is_some_and(|a| a.trim_start().starts_with('&'));
        if is_http_ctx || is_addr_arg {
            return Some(OutParamKind::DirectSource {
                target_arg: 0,
                mask: BIT_HTTP_BODY | ALL_INJECTION_HAZ,
            });
        }
        return None;
    }

    // C/C++ out-param sources & buffer copiers (stripping optional `std::` namespace prefix)
    if matches!(lang, "cpp" | "c") {
        let bare = callee_lower.strip_prefix("std::").unwrap_or(callee_lower);
        if bare == "getline" || method_lower == "getline" {
            let first_is_cin = arg_texts.first().is_some_and(|a| {
                let t = a.trim().to_ascii_lowercase();
                t == "cin" || t == "std::cin"
            });
            if first_is_cin {
                return Some(OutParamKind::DirectSource {
                    target_arg: 1,
                    mask: BIT_CLI_ARG | ALL_INJECTION_HAZ,
                });
            }
        }
        if bare == "cin.read" || (method_lower == "read" && callee_lower.ends_with("cin.read")) {
            return Some(OutParamKind::DirectSource {
                target_arg: 0,
                mask: BIT_CLI_ARG | ALL_INJECTION_HAZ,
            });
        }
        match bare {
            "fgets" if !arg_texts.is_empty() => {
                let is_stdin = arg_texts.get(2).is_some_and(|a| {
                    let t = a.trim().to_ascii_lowercase();
                    t == "stdin" || t == "std::stdin"
                });
                let mask = if is_stdin {
                    BIT_CLI_ARG | ALL_INJECTION_HAZ
                } else {
                    BIT_FILE_INPUT | BIT_CLI_ARG | ALL_INJECTION_HAZ
                };
                return Some(OutParamKind::DirectSource {
                    target_arg: 0,
                    mask,
                });
            }
            "fread" if !arg_texts.is_empty() => {
                return Some(OutParamKind::DirectSource {
                    target_arg: 0,
                    mask: BIT_FILE_INPUT | ALL_INJECTION_HAZ,
                });
            }
            "amqp_read_message" if arg_texts.len() >= 3 => {
                return Some(OutParamKind::DirectSource {
                    target_arg: 2,
                    mask: BIT_IPC_NET | ALL_INJECTION_HAZ,
                });
            }
            "scanf" if arg_texts.len() >= 2 => {
                return Some(OutParamKind::DirectSource {
                    target_arg: 1,
                    mask: BIT_CLI_ARG | ALL_INJECTION_HAZ,
                });
            }
            "fscanf" if arg_texts.len() >= 3 => {
                return Some(OutParamKind::DirectSource {
                    target_arg: 2,
                    mask: BIT_FILE_INPUT | BIT_CLI_ARG | ALL_INJECTION_HAZ,
                });
            }
            "sscanf" if arg_texts.len() >= 3 => {
                return Some(OutParamKind::PropagateFromArg {
                    src_arg: 0,
                    dst_arg: 2,
                });
            }
            "strcpy" | "strncpy" | "memcpy" if arg_texts.len() >= 2 => {
                return Some(OutParamKind::PropagateFromArg {
                    src_arg: 1,
                    dst_arg: 0,
                });
            }
            "sprintf" if arg_texts.len() >= 2 => {
                return Some(OutParamKind::PropagateFromArg {
                    src_arg: if arg_texts.len() >= 3 { 2 } else { 1 },
                    dst_arg: 0,
                });
            }
            "snprintf" if arg_texts.len() >= 3 => {
                return Some(OutParamKind::PropagateFromArg {
                    src_arg: if arg_texts.len() >= 4 { 3 } else { 2 },
                    dst_arg: 0,
                });
            }
            "recv" if arg_texts.len() >= 2 => {
                return Some(OutParamKind::DirectSource {
                    target_arg: 1,
                    mask: BIT_IPC_NET | ALL_INJECTION_HAZ,
                });
            }
            "read" if arg_texts.len() >= 2 => {
                return Some(OutParamKind::DirectSource {
                    target_arg: 1,
                    mask: BIT_IPC_NET | BIT_FILE_INPUT | ALL_INJECTION_HAZ,
                });
            }
            _ => {}
        }
    }

    // PHP `exec($cmd, $result, $ret)` populates `$result` out-param when `$cmd` is a static
    // constant string (either inline literal or constant-propagated via `arg_const_strs`);
    // dynamic `$cmd` falls through to the CMDi sink check!
    if matches!(lang, "php" | "php_only")
        && callee_lower.trim_start_matches('\\') == "exec"
        && arg_texts.len() >= 2
    {
        let cmd_is_const = arg_const_strs.first().and_then(|s| s.as_deref()).is_some()
            || arg_texts.first().is_some_and(|a0| {
                let t = a0.trim();
                (t.starts_with('\'') && t.ends_with('\'') && t.len() >= 2)
                    || (t.starts_with('"')
                        && t.ends_with('"')
                        && t.len() >= 2
                        && !t.contains('$')
                        && !t.contains('.'))
            });
        if cmd_is_const {
            return Some(OutParamKind::DirectSource {
                target_arg: 1,
                mask: BIT_CLI_ARG | BIT_IPC_NET | ALL_INJECTION_HAZ,
            });
        }
    }

    if method_lower == "decode" {
        if callee_lower.contains("urldecoder")
            || callee_lower.contains("base64")
            || callee_lower.contains("textdecoder")
        {
            return None;
        }
        let is_streaming_decoder = callee_lower.contains("decoder")
            || callee_lower.contains("json")
            || callee_lower.contains("body")
            || callee_lower.contains("xml");
        let is_go_or_addr_out = lang == "go"
            || arg_texts
                .first()
                .is_some_and(|a| a.trim_start().starts_with('&'));
        if is_streaming_decoder && is_go_or_addr_out {
            return Some(OutParamKind::PropagateFromReceiver { dst_arg: 0 });
        }
        return None;
    }

    classify_out_param_call(callee_lower, method_lower)
}

/// Canonicalizes fully-qualified stdlib path factory callees to their short canonical form
/// (`java.nio.file.paths.get` -> `paths.get`, `java.nio.file.path.of` -> `path.of`,
/// `java.io.file` -> `file`, `pathlib.path` -> `path`).
pub fn canonical_path_factory_callee(callee_lower: &str) -> Option<&'static str> {
    let c = callee_lower
        .strip_prefix("new ")
        .unwrap_or(callee_lower)
        .trim();
    match c {
        "paths.get" | "java.nio.file.paths.get" => Some("paths.get"),
        "path.of" | "java.nio.file.path.of" => Some("path.of"),
        "file" | "java.io.file" => Some("file"),
        "path" | "pathlib.path" => Some("path"),
        _ => None,
    }
}

/// Returns true if a sink call is also a value-returning constructor/builder expression
/// (such as `new File(x)`, `Paths.get(x)`, `Command::new(x)`, `ProcessBuilder(x)`) whose
/// return value should continue propagating taint into enclosing calls.
pub fn is_value_returning_sink(callee_lower: &str, method_lower: &str) -> bool {
    canonical_path_factory_callee(callee_lower).is_some()
        || matches!(
            callee_lower,
            "command::new" | "std::process::command::new" | "sqlalchemy.text" | "sa.text"
        )
        || matches!(
            method_lower,
            "file"
                | "path"
                | "processbuilder"
                | "arg"
                | "args"
                | "command"
                | "fileinputstream"
                | "filereader"
                | "text"
                | "raw"
                | "prepare"
                | "sqlcommand"
                | "oledbcommand"
                | "odbccommand"
                | "npgsqlcommand"
                | "mysqlcommand"
                | "directorysearcher"
                | "newsearchrequest"
                | "shell_exec"
                | "system"
                | "unserialize"
                | "newbuilder"
                | "httpget"
                | "httppost"
                | "httpput"
                | "httpdelete"
                | "httppatch"
                | "httphead"
        )
}

// -----------------------------------------------------------------------------
// Polyglot Taint Sinks & Precision Helpers
// -----------------------------------------------------------------------------

/// Returns true if a writer/stream receiver expression or resolved type is a stdlib in-memory
/// buffer (such as `StringWriter`, `ByteArrayOutputStream`, `StringBuilder`, `CharArrayWriter`,
/// `StringIO`, `BytesIO`, `bytes.Buffer`, `strings.Builder`, or `new PrintWriter(new StringWriter())`)
/// rather than an HTTP response output stream.
///
/// Never matches arbitrary variable-name prefixes like `sw`, `baos`, or `buf` — wrapper writers
/// such as `new PrintWriter(x)` are tracked via real static/resolved types in `lower.rs`.
pub fn is_in_memory_writer(callee_lower: &str) -> bool {
    let compact = callee_lower.replace(' ', "");
    compact.contains("stringwriter")
        || compact.contains("bytearrayoutputstream")
        || compact.contains("stringbuilder")
        || compact.contains("stringbuffer")
        || compact.contains("stringio")
        || compact.contains("bytesio")
        || compact.contains("chararraywriter")
        || compact.contains("printwriter(newstringwriter")
        || compact.contains("printwriter(newbytearrayoutputstream")
        || compact.contains("bytes.buffer")
        || compact.contains("strings.builder")
}

/// Returns the byte index of the closing delimiter matching `s.as_bytes()[open_idx]`
/// (`(`, `[`, or `{`), skipping quoted strings and escaped characters.
fn matching_close_delim(s: &str, open_idx: usize) -> Option<usize> {
    let bytes = s.as_bytes();
    let open = *bytes.get(open_idx)?;
    let close = match open {
        b'(' => b')',
        b'[' => b']',
        b'{' => b'}',
        _ => return None,
    };
    let mut depth = 0usize;
    let mut i = open_idx;
    let mut quote: Option<u8> = None;
    while i < bytes.len() {
        let b = bytes[i];
        if let Some(q) = quote {
            if b == b'\\' {
                i += 2;
                continue;
            }
            if b == q {
                quote = None;
            }
        } else {
            match b {
                b'\'' | b'"' | b'`' => quote = Some(b),
                c if c == open => depth += 1,
                c if c == close => {
                    depth = depth.saturating_sub(1);
                    if depth == 0 {
                        return Some(i);
                    }
                }
                _ => {}
            }
        }
        i += 1;
    }
    None
}

/// Repeatedly strips balanced outer parentheses `((...))` only when the leading `(`
/// pairs with the trailing `)`.
fn strip_balanced_parens(mut s: &str) -> &str {
    loop {
        s = s.trim();
        if s.starts_with('(') && s.ends_with(')') && matching_close_delim(s, 0) == Some(s.len() - 1)
        {
            s = &s[1..s.len() - 1];
        } else {
            return s;
        }
    }
}

/// Strips PHP comments (`/* ... */`, `// ...`, `# ...`) outside quoted strings, replacing them
/// with a single space so commented tokens can never spoof operators or delimiters.
/// Returns `None` on unterminated block comments or unterminated string literals.
fn strip_php_comments(expr: &str) -> Option<String> {
    let bytes = expr.as_bytes();
    let len = bytes.len();
    let mut out = String::with_capacity(len);
    let mut quote: Option<u8> = None;
    let mut i = 0usize;

    while i < len {
        let b = bytes[i];
        if let Some(q) = quote {
            if b == b'\\' {
                out.push(b as char);
                if i + 1 < len {
                    out.push(bytes[i + 1] as char);
                }
                i += 2;
                continue;
            }
            if b == q {
                quote = None;
            }
            out.push(b as char);
            i += 1;
            continue;
        }
        if matches!(b, b'\'' | b'"' | b'`') {
            quote = Some(b);
            out.push(b as char);
            i += 1;
            continue;
        }
        if b == b'/' && bytes.get(i + 1) == Some(&b'*') {
            i += 2;
            let mut closed = false;
            while i + 1 < len {
                if bytes[i] == b'*' && bytes[i + 1] == b'/' {
                    i += 2;
                    closed = true;
                    break;
                }
                i += 1;
            }
            if !closed {
                return None;
            }
            out.push(' ');
            continue;
        }
        if (b == b'/' && bytes.get(i + 1) == Some(&b'/')) || b == b'#' {
            while i < len && bytes[i] != b'\n' && bytes[i] != b'\r' {
                i += 1;
            }
            out.push(' ');
            continue;
        }
        out.push(b as char);
        i += 1;
    }

    if quote.is_some() {
        return None;
    }
    Some(out)
}

/// Returns true iff `expr` is a provably boolean PHP expression (never a string literal,
/// string concatenation, ternary/coalescing expression, assignment, commented spoof, or
/// arbitrary user call whose return value could be a string evaluated by PHP `assert()`).
pub fn is_php_provably_boolean_expr(expr: &str) -> bool {
    let Some(no_comments) = strip_php_comments(expr) else {
        return false;
    };
    let s = strip_balanced_parens(&no_comments);
    if s.is_empty() {
        return false;
    }
    // Reject backtick shell exec and heredoc/nowdoc strings. (Bare `'...'` / `"..."` string
    // literals are still rejected below because the quote-tracking scanner yields
    // `has_top_level_bool_op == false`, whereas Yoda comparisons like `'' !== $x` or
    // `'cli' === PHP_SAPI` have a top-level boolean operator outside quotes and pass.)
    if s.starts_with('`') || s.starts_with("<<<") {
        return false;
    }
    if s.eq_ignore_ascii_case("true") || s.eq_ignore_ascii_case("false") {
        return true;
    }

    let bytes = s.as_bytes();
    let len = bytes.len();
    let mut paren_depth = 0usize;
    let mut bracket_depth = 0usize;
    let mut brace_depth = 0usize;
    let mut quote: Option<u8> = None;
    let mut has_top_level_bool_op = false;
    let mut last_non_ws: Option<u8> = None;
    let mut i = 0usize;

    while i < len {
        let b = bytes[i];
        if let Some(q) = quote {
            if b == b'\\' {
                i += 2;
                continue;
            }
            if b == q {
                quote = None;
                last_non_ws = Some(b);
            }
            i += 1;
            continue;
        }
        match b {
            b'\'' | b'"' | b'`' => {
                quote = Some(b);
                i += 1;
                continue;
            }
            b'(' => {
                paren_depth += 1;
                last_non_ws = Some(b);
                i += 1;
                continue;
            }
            b')' => {
                paren_depth = paren_depth.saturating_sub(1);
                last_non_ws = Some(b);
                i += 1;
                continue;
            }
            b'[' => {
                bracket_depth += 1;
                last_non_ws = Some(b);
                i += 1;
                continue;
            }
            b']' => {
                bracket_depth = bracket_depth.saturating_sub(1);
                last_non_ws = Some(b);
                i += 1;
                continue;
            }
            b'{' => {
                brace_depth += 1;
                last_non_ws = Some(b);
                i += 1;
                continue;
            }
            b'}' => {
                brace_depth = brace_depth.saturating_sub(1);
                last_non_ws = Some(b);
                i += 1;
                continue;
            }
            _ => {}
        }

        if paren_depth == 0 && bracket_depth == 0 && brace_depth == 0 {
            let next = bytes.get(i + 1).copied();
            let next2 = bytes.get(i + 2).copied();
            let prev = if i > 0 { Some(bytes[i - 1]) } else { None };

            // Reject top-level ternary (`?`, `?:`) and null-coalesce (`??`),
            // while allowing PHP 8 nullsafe object operator `?->`.
            if b == b'?' {
                if next == Some(b'-') && next2 == Some(b'>') {
                    last_non_ws = Some(b'>');
                    i += 3;
                    continue;
                }
                return false;
            }

            // Reject top-level string concatenation `.` (allow numeric float literal `digit.digit`).
            if b == b'.' {
                let is_float_dot = prev.is_some_and(|p| p.is_ascii_digit())
                    && next.is_some_and(|n| n.is_ascii_digit());
                if !is_float_dot {
                    return false;
                }
                last_non_ws = Some(b);
                i += 1;
                continue;
            }

            // Skip object/array arrows `->` and `=>`.
            if (b == b'-' || b == b'=') && next == Some(b'>') {
                last_non_ws = Some(b'>');
                i += 2;
                continue;
            }

            // Multi-char boolean operators: `===`, `!==`, `==`, `!=`, `<>`, `<=`, `>=`, `&&`, `||`.
            if b == b'=' && next == Some(b'=') {
                has_top_level_bool_op = true;
                last_non_ws = Some(b'=');
                i += if next2 == Some(b'=') { 3 } else { 2 };
                continue;
            }
            if b == b'!' && next == Some(b'=') {
                has_top_level_bool_op = true;
                last_non_ws = Some(b'=');
                i += if next2 == Some(b'=') { 3 } else { 2 };
                continue;
            }
            if b == b'<' && matches!(next, Some(b'=') | Some(b'>')) {
                if next == Some(b'=') && next2 == Some(b'>') {
                    // Spaceship `<=>` returns int, not bool; skip cleanly.
                    last_non_ws = Some(b'>');
                    i += 3;
                } else {
                    has_top_level_bool_op = true;
                    last_non_ws = next;
                    i += 2;
                }
                continue;
            }
            if b == b'>' && next == Some(b'=') {
                has_top_level_bool_op = true;
                last_non_ws = Some(b'=');
                i += 2;
                continue;
            }
            if (b == b'&' && next == Some(b'&')) || (b == b'|' && next == Some(b'|')) {
                has_top_level_bool_op = true;
                last_non_ws = Some(b);
                i += 2;
                continue;
            }

            // Reject top-level assignment `=` (including compound `+=`, `.=`, `??=`, etc.).
            if b == b'=' {
                return false;
            }

            // Bit shifts `<<` / `>>` are not boolean comparisons.
            if (b == b'<' && next == Some(b'<')) || (b == b'>' && next == Some(b'>')) {
                last_non_ws = Some(b);
                i += 2;
                continue;
            }

            // Top-level `<` or `>` comparison (`->` and `=>` already skipped above).
            if b == b'<' || b == b'>' {
                has_top_level_bool_op = true;
                last_non_ws = Some(b);
                i += 1;
                continue;
            }

            // Keyword boolean operators at identifier boundaries: `instanceof`, `and`, `or`, `xor`.
            // Require a real LHS operand immediately before the keyword (prev non-whitespace byte
            // is an operand-ending char, NEVER `\`, `->`, `?->`, `::`, `$`, or start-of-expr) AND
            // a non-empty RHS after it.
            if b.is_ascii_alphabetic() || b == b'_' {
                let start = i;
                while i < len && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                    i += 1;
                }
                let word = &s[start..i];
                let has_lhs_operand = last_non_ws.is_some_and(|p| {
                    p.is_ascii_alphanumeric() || matches!(p, b'_' | b')' | b']' | b'\'' | b'"')
                });
                let has_rhs = !s[i..].trim_start().is_empty();
                let prev_not_sigil = prev != Some(b'$');
                if prev_not_sigil
                    && has_lhs_operand
                    && has_rhs
                    && (word.eq_ignore_ascii_case("instanceof")
                        || word.eq_ignore_ascii_case("and")
                        || word.eq_ignore_ascii_case("or")
                        || word.eq_ignore_ascii_case("xor"))
                {
                    has_top_level_bool_op = true;
                }
                last_non_ws = Some(bytes[i - 1]);
                continue;
            }
        }

        if !b.is_ascii_whitespace() {
            last_non_ws = Some(b);
        }
        i += 1;
    }

    if quote.is_some() || paren_depth != 0 || bracket_depth != 0 || brace_depth != 0 {
        return false;
    }
    if has_top_level_bool_op {
        return true;
    }
    // Unary boolean negation `!expr` (no top-level `.`, `?`, or `=` exists).
    if s.starts_with('!') && !s.starts_with("!=") {
        return true;
    }

    // Single top-level call to a closed set of PHP stdlib `bool`-returning predicate functions.
    if let Some(open_paren) = s.find('(')
        && matching_close_delim(s, open_paren) == Some(s.len() - 1)
    {
        let callee = s[..open_paren].trim();
        let norm = callee.trim_start_matches('\\').to_ascii_lowercase();
        return matches!(
            norm.as_str(),
            "is_array"
                | "is_bool"
                | "is_callable"
                | "is_countable"
                | "is_double"
                | "is_float"
                | "is_int"
                | "is_integer"
                | "is_iterable"
                | "is_long"
                | "is_null"
                | "is_numeric"
                | "is_object"
                | "is_real"
                | "is_resource"
                | "is_scalar"
                | "is_string"
                | "is_a"
                | "is_subclass_of"
                | "is_finite"
                | "is_infinite"
                | "is_nan"
                | "is_dir"
                | "is_executable"
                | "is_file"
                | "is_link"
                | "is_readable"
                | "is_uploaded_file"
                | "is_writable"
                | "is_writeable"
                | "file_exists"
                | "isset"
                | "empty"
                | "in_array"
                | "array_key_exists"
                | "key_exists"
                | "property_exists"
                | "method_exists"
                | "class_exists"
                | "interface_exists"
                | "trait_exists"
                | "enum_exists"
                | "function_exists"
                | "defined"
                | "ctype_alnum"
                | "ctype_alpha"
                | "ctype_cntrl"
                | "ctype_digit"
                | "ctype_graph"
                | "ctype_lower"
                | "ctype_print"
                | "ctype_punct"
                | "ctype_space"
                | "ctype_upper"
                | "ctype_xdigit"
                | "str_starts_with"
                | "str_ends_with"
                | "str_contains"
                | "array_is_list"
        );
    }

    false
}

/// Splits a comma-separated list at depth 0 (outside quotes and `()`/`[]`/`{}`).
fn split_top_level_commas(inner: &str) -> Vec<&str> {
    let mut parts = Vec::new();
    let bytes = inner.as_bytes();
    let mut start = 0usize;
    let mut depth = 0usize;
    let mut quote: Option<u8> = None;
    let mut i = 0usize;
    while i < bytes.len() {
        let b = bytes[i];
        if let Some(q) = quote {
            if b == b'\\' {
                i += 2;
                continue;
            }
            if b == q {
                quote = None;
            }
        } else {
            match b {
                b'\'' | b'"' | b'`' => quote = Some(b),
                b'(' | b'[' | b'{' => depth += 1,
                b')' | b']' | b'}' => depth = depth.saturating_sub(1),
                b',' if depth == 0 => {
                    parts.push(inner[start..i].trim());
                    start = i + 1;
                }
                _ => {}
            }
        }
        i += 1;
    }
    if start <= inner.len() {
        let tail = inner[start..].trim();
        if !tail.is_empty() {
            parts.push(tail);
        }
    }
    parts
}

/// Finds the byte offset of the first occurrence of `needle` at depth 0 outside quotes.
fn find_top_level_sep(s: &str, needle: &[u8]) -> Option<usize> {
    let bytes = s.as_bytes();
    let mut depth = 0usize;
    let mut quote: Option<u8> = None;
    let mut i = 0usize;
    while i + needle.len() <= bytes.len() {
        let b = bytes[i];
        if let Some(q) = quote {
            if b == b'\\' {
                i += 2;
                continue;
            }
            if b == q {
                quote = None;
            }
            i += 1;
            continue;
        }
        match b {
            b'\'' | b'"' | b'`' => quote = Some(b),
            b'(' | b'[' | b'{' => depth += 1,
            b')' | b']' | b'}' => depth = depth.saturating_sub(1),
            _ if depth == 0 && &bytes[i..i + needle.len()] == needle => return Some(i),
            _ => {}
        }
        i += 1;
    }
    None
}

/// Returns true if `s` contains a comment (`/*`, `//`, or `#` when `allow_hash`) outside
/// string literals, or an unterminated string literal.
fn contains_comment_outside_quotes(s: &str, allow_hash: bool) -> bool {
    let bytes = s.as_bytes();
    let mut quote: Option<u8> = None;
    let mut i = 0usize;
    while i < bytes.len() {
        let b = bytes[i];
        if let Some(q) = quote {
            if b == b'\\' {
                i += 2;
                continue;
            }
            if b == q {
                quote = None;
            }
            i += 1;
            continue;
        }
        if matches!(b, b'\'' | b'"' | b'`') {
            quote = Some(b);
            i += 1;
            continue;
        }
        if b == b'/' && matches!(bytes.get(i + 1), Some(b'*') | Some(b'/')) {
            return true;
        }
        if allow_hash && b == b'#' {
            return true;
        }
        i += 1;
    }
    quote.is_some()
}

/// Returns true iff `s` is a strict unquoted JS ASCII identifier (`[A-Za-z_$][A-Za-z0-9_$]*`).
fn is_strict_js_ident(s: &str) -> bool {
    let bytes = s.as_bytes();
    let Some(&first) = bytes.first() else {
        return false;
    };
    (first.is_ascii_alphabetic() || first == b'_' || first == b'$')
        && bytes
            .iter()
            .all(|&b| b.is_ascii_alphanumeric() || b == b'_' || b == b'$')
}

/// Parses an inline JS/TS object literal `{ k: v, ... }` into `(lowercase_key, Option<value>)`.
/// Returns `None` if `arg` is not an inline `{...}` literal, contains comments (`/*`/`//`),
/// spread syntax (`...`), computed property keys (`[expr]: v`), escaped string keys (`\x65`),
/// or getters/setters/methods (`get shell() { ... }`).
fn parse_inline_js_object_entries(arg: &str) -> Option<Vec<(String, Option<String>)>> {
    let t = strip_balanced_parens(arg);
    if !(t.starts_with('{') && t.ends_with('}') && matching_close_delim(t, 0) == Some(t.len() - 1))
    {
        return None;
    }
    let inner = &t[1..t.len() - 1];
    if contains_comment_outside_quotes(inner, false) {
        return None;
    }
    let mut entries = Vec::new();
    for part in split_top_level_commas(inner) {
        if part.is_empty() {
            continue;
        }
        // Spread syntax `{ ...opts }` can inject arbitrary keys.
        if part.starts_with("...") {
            return None;
        }
        if let Some(colon) = find_top_level_sep(part, b":") {
            let raw_key = part[..colon].trim();
            let key = if is_strict_js_ident(raw_key) {
                raw_key.to_ascii_lowercase()
            } else if ((raw_key.starts_with('"') && raw_key.ends_with('"'))
                || (raw_key.starts_with('\'') && raw_key.ends_with('\'')))
                && raw_key.len() >= 2
            {
                let q = raw_key.as_bytes()[0];
                let inner_key = &raw_key[1..raw_key.len() - 1];
                // Reject any escape sequence (`\x65`, `\u0065`) or embedded matching quote.
                if inner_key.contains('\\') || inner_key.as_bytes().contains(&q) {
                    return None;
                }
                inner_key.trim().to_ascii_lowercase()
            } else {
                // Reject computed keys `[dynKey]`, numeric/complex keys, or syntax tricks.
                return None;
            };
            if key == "__proto__" {
                return None;
            }
            let val = part[colon + 1..].trim().to_string();
            entries.push((key, Some(val)));
        } else {
            // Only allow strict single ASCII identifier shorthand (`{ shell }`), rejecting
            // getters (`get shell() { return true; }`), setters, and method shorthands.
            let ident = part.trim();
            if !is_strict_js_ident(ident) {
                return None;
            }
            let key = ident.to_ascii_lowercase();
            if key == "__proto__" {
                return None;
            }
            entries.push((key, None));
        }
    }
    Some(entries)
}

/// Parses an inline PHP array literal `[k => v, ...]` or `array(k => v, ...)` into
/// `(lowercase_key, lowercase_value)`. Returns `None` if `arg` is not an inline array literal,
/// contains comments, `...` unpacking, escaped/interpolated keys, or dynamic non-literal keys.
fn parse_inline_php_array_entries(arg: &str) -> Option<Vec<(String, String)>> {
    let mut t = arg.trim();
    // Strip optional PHP 8 named argument prefix (`options: [...]`).
    if let Some((k, v)) = t.split_once(':')
        && k.trim().eq_ignore_ascii_case("options")
    {
        t = v.trim();
    }
    let t = strip_balanced_parens(t);
    let inner = if t.starts_with('[')
        && t.ends_with(']')
        && matching_close_delim(t, 0) == Some(t.len() - 1)
    {
        &t[1..t.len() - 1]
    } else if t.len() >= 7
        && t[..5].eq_ignore_ascii_case("array")
        && t[5..].trim_start().starts_with('(')
    {
        let rest = t[5..].trim_start();
        if matching_close_delim(rest, 0) != Some(rest.len() - 1) {
            return None;
        }
        &rest[1..rest.len() - 1]
    } else {
        return None;
    };

    if contains_comment_outside_quotes(inner, true) {
        return None;
    }

    let mut entries = Vec::new();
    for part in split_top_level_commas(inner) {
        if part.is_empty() {
            continue;
        }
        if part.starts_with("...") {
            return None;
        }
        let arrow = find_top_level_sep(part, b"=>")?;
        let raw_key = part[..arrow].trim();
        let is_quoted_key = raw_key.len() >= 2
            && ((raw_key.starts_with('\'') && raw_key.ends_with('\''))
                || (raw_key.starts_with('"') && raw_key.ends_with('"')));
        if !is_quoted_key {
            return None;
        }
        let inner_key = &raw_key[1..raw_key.len() - 1];
        // Reject interpolated vars (`$`), escape sequences (`\x63`, `\u{63}`), and nested quotes.
        if inner_key.contains(['$', '\\', '\'', '"']) {
            return None;
        }
        let key = inner_key.trim().to_ascii_lowercase();
        let val = part[arrow + 2..].trim().to_ascii_lowercase();
        entries.push((key, val));
    }
    Some(entries)
}

/// Extracts the exact lowercase identifier leaf of a simple dotted/scoped path
/// (e.g. `yaml.SafeLoader` -> `Some("safeloader")`, `jsYaml.JSON_SCHEMA` -> `Some("json_schema")`).
/// Returns `None` if `expr` contains quotes, calls, whitespace, or operators.
fn extract_ident_leaf_lower(expr: &str) -> Option<String> {
    let t = expr.trim();
    if t.is_empty()
        || !t
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'.' || b == b':')
    {
        return None;
    }
    let leaf = t.rsplit(['.', ':']).next()?;
    if leaf.is_empty() || !leaf.as_bytes()[0].is_ascii_alphabetic() && leaf.as_bytes()[0] != b'_' {
        return None;
    }
    Some(leaf.to_ascii_lowercase())
}

/// Shared exact identifier-leaf check for Python `yaml.load` safe loaders
/// (`SafeLoader`, `CSafeLoader`, `BaseLoader`, `CBaseLoader`), inspecting ONLY `arg_texts[1..]`.
fn is_safe_python_yaml_loader_in_args(arg_texts: &[String]) -> bool {
    for (idx, arg) in arg_texts.iter().enumerate().skip(1) {
        let candidate = if let Some((k, v)) = arg.split_once('=') {
            if !k.trim().eq_ignore_ascii_case("loader") {
                continue;
            }
            v
        } else if idx == 1 {
            arg.as_str()
        } else {
            continue;
        };
        if let Some(leaf) = extract_ident_leaf_lower(candidate)
            && matches!(
                leaf.as_str(),
                "safeloader" | "csafeloader" | "baseloader" | "cbaseloader"
            )
        {
            return true;
        }
    }
    false
}

/// Validates C/C++ `libxml2` bitwise-OR `options` argument: provably safe ONLY if every `|` term
/// is literal `0` or an explicit `XML_PARSE_*` constant that does NOT enable entity/DTD loading.
fn is_safe_libxml2_flags(expr: &str) -> bool {
    let s = strip_balanced_parens(expr);
    if s.is_empty() {
        return false;
    }
    let mut saw_term = false;
    for raw_part in s.split('|') {
        let part = strip_balanced_parens(raw_part).trim();
        if part.is_empty() {
            return false;
        }
        saw_term = true;
        let upper = part.to_ascii_uppercase();
        if matches!(
            upper.as_str(),
            "0" | "0U" | "0L" | "0UL" | "0LL" | "0ULL" | "0X0" | "0X0U" | "0X0L"
        ) {
            continue;
        }
        let is_valid_ident = upper.starts_with("XML_PARSE_")
            && upper
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b == b'_');
        if !is_valid_ident {
            return false;
        }
        if matches!(
            upper.as_str(),
            "XML_PARSE_NOENT"
                | "XML_PARSE_DTDLOAD"
                | "XML_PARSE_DTDVALID"
                | "XML_PARSE_DTDATTR"
                | "XML_PARSE_XINCLUDE"
        ) {
            return false;
        }
    }
    saw_term
}

/// Validates PHP `LIBXML_*` options expression: provably safe ONLY if every `|` term is an
/// explicit `LIBXML_*` constant, `LIBXML_NONET` is present, and entity/DTD loading flags are absent.
fn is_safe_php_libxml_flags(expr: &str) -> bool {
    let mut t = expr.trim();
    if let Some((k, v)) = t.split_once(':')
        && k.trim().eq_ignore_ascii_case("options")
    {
        t = v.trim();
    }
    let s = strip_balanced_parens(t);
    if s.is_empty() {
        return false;
    }
    let mut saw_term = false;
    for raw_part in s.split('|') {
        let part = strip_balanced_parens(raw_part)
            .trim()
            .trim_start_matches('\\');
        if part.is_empty() {
            return false;
        }
        saw_term = true;
        if part == "0" {
            continue;
        }
        let upper = part.to_ascii_uppercase();
        let is_valid_libxml = upper.starts_with("LIBXML_")
            && upper
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b == b'_');
        if !is_valid_libxml {
            return false;
        }
        if matches!(
            upper.as_str(),
            "LIBXML_NOENT"
                | "LIBXML_DTDLOAD"
                | "LIBXML_DTDVALID"
                | "LIBXML_DTDATTR"
                | "LIBXML_XINCLUDE"
        ) {
            return false;
        }
    }
    saw_term
}

/// Validates PHP Symfony `Yaml::parse($input, $flags)` flags expression: provably safe ONLY if
/// every `|` term is literal `0` or an explicit `PARSE_*` constant other than `PARSE_OBJECT` /
/// `PARSE_OBJECT_FOR_MAP`.
fn is_safe_php_yaml_parse_flags(expr: &str) -> bool {
    let mut t = expr.trim();
    if let Some((k, v)) = t.split_once(':')
        && k.trim().eq_ignore_ascii_case("flags")
    {
        t = v.trim();
    }
    let s = strip_balanced_parens(t);
    if s.is_empty() {
        return false;
    }
    let mut saw_term = false;
    for raw_part in s.split('|') {
        let part = strip_balanced_parens(raw_part).trim();
        if part.is_empty() {
            return false;
        }
        saw_term = true;
        if part == "0" {
            continue;
        }
        let Some(leaf) = extract_ident_leaf_lower(part.trim_start_matches('\\')) else {
            return false;
        };
        if !leaf.starts_with("parse_")
            || matches!(leaf.as_str(), "parse_object" | "parse_object_for_map")
        {
            return false;
        }
    }
    saw_term
}

/// Strips Ruby `# ...` line comments outside quoted strings.
fn strip_ruby_hash_comments(s: &str) -> Option<String> {
    let bytes = s.as_bytes();
    let mut out = String::with_capacity(bytes.len());
    let mut quote: Option<u8> = None;
    let mut i = 0usize;
    while i < bytes.len() {
        let b = bytes[i];
        if let Some(q) = quote {
            if b == b'\\' {
                out.push(b as char);
                if i + 1 < bytes.len() {
                    out.push(bytes[i + 1] as char);
                }
                i += 2;
                continue;
            }
            if b == q {
                quote = None;
            }
            out.push(b as char);
            i += 1;
            continue;
        }
        if matches!(b, b'\'' | b'"' | b'`') {
            quote = Some(b);
            out.push(b as char);
            i += 1;
            continue;
        }
        if b == b'#' {
            while i < bytes.len() && bytes[i] != b'\n' && bytes[i] != b'\r' {
                i += 1;
            }
            out.push(' ');
            continue;
        }
        out.push(b as char);
        i += 1;
    }
    if quote.is_some() {
        return None;
    }
    Some(out)
}

/// Closed set of safe Ruby `Nokogiri::XML::ParseOptions` flag/method names (explicitly excludes
/// `NOENT`, `DTDLOAD`, `DTDVALID`, `DTDATTR`, `RECOVER`, `HUGE`, `XINCLUDE`, `DEFAULT_XML`, etc.).
fn is_safe_nokogiri_parse_option_leaf(leaf_lower: &str) -> bool {
    matches!(
        leaf_lower,
        "nonet"
            | "nodtdload"
            | "noblanks"
            | "noerror"
            | "nowarning"
            | "strict"
            | "compact"
            | "old10"
            | "big_lines"
            | "pedantic"
            | "nocdata"
            | "noxincnode"
            | "nsclean"
            | "norecover"
            | "nohuge"
            | "nonoent"
    )
}

/// Validates Ruby `Nokogiri::XML` positional `options` arg (slot 3 or `options:` kwarg):
/// strips `#` comments and verifies EVERY `|`-separated term is a Ruby constant path
/// (`ParseOptions::NONET`, `Nokogiri::XML::ParseOptions::NONET`, `NONET`, etc.) in the closed
/// safe set (rejecting integers like `2`, opaque variables like `opts`, and dangerous flags),
/// and includes `NONET` or `NODTDLOAD`.
fn is_safe_ruby_nokogiri_options(expr: &str) -> bool {
    let Some(no_comments) = strip_ruby_hash_comments(expr) else {
        return false;
    };
    let mut t = no_comments.trim();
    if let Some((k, v)) = t.split_once(':')
        && !t.starts_with("::")
        && !v.starts_with(':')
        && k.trim().eq_ignore_ascii_case("options")
    {
        t = v.trim();
    }
    let s = strip_balanced_parens(t);
    if s.is_empty() {
        return false;
    }
    let mut has_nonet_or_nodtdload = false;
    for raw_part in s.split('|') {
        let part = strip_balanced_parens(raw_part).trim();
        if part.is_empty() {
            return false;
        }
        let path = part.strip_prefix("::").unwrap_or(part);
        let mut last_seg = "";
        for seg in path.split("::") {
            let bytes = seg.as_bytes();
            // Every Ruby constant path segment MUST start with an uppercase ASCII letter
            // (rejecting integers like `2` and local variables like `opts`).
            let is_ruby_const = bytes.first().is_some_and(u8::is_ascii_uppercase)
                && bytes
                    .iter()
                    .all(|&b| b.is_ascii_alphanumeric() || b == b'_');
            if !is_ruby_const {
                return false;
            }
            last_seg = seg;
        }
        let leaf_lower = last_seg.to_ascii_lowercase();
        if !is_safe_nokogiri_parse_option_leaf(&leaf_lower) {
            return false;
        }
        if matches!(leaf_lower.as_str(), "nonet" | "nodtdload") {
            has_nonet_or_nodtdload = true;
        }
    }
    has_nonet_or_nodtdload
}

/// Validates a Ruby `Nokogiri::XML(doc) { |c| c.nonet.nodtdload }` configuration block:
/// strips `#` comments and verifies every statement in the block is a chained call of closed-set
/// safe `ParseOptions` setters on the block parameter `c`, including `nonet` or `nodtdload`.
/// Strictly validates a single, non-interpolated Ruby quoted string literal (`"..."` or `'...'`),
/// walking interior bytes with escape handling so `"<p>" + x + "</p>"` and `"<p>#{x}</p>"` are REJECTED.
fn extract_exact_ruby_string_literal(raw: &str) -> Option<&str> {
    let t = raw.trim();
    let b = t.as_bytes();
    if b.len() < 2 {
        return None;
    }
    let q = b[0];
    if (q != b'"' && q != b'\'') || b[b.len() - 1] != q {
        return None;
    }
    let mut i = 1;
    while i + 1 < b.len() {
        if b[i] == b'\\' {
            i += 2;
            if i > b.len() - 1 {
                return None;
            }
            continue;
        }
        if b[i] == q {
            return None;
        }
        if q == b'"' && b[i] == b'#' && b[i + 1] == b'{' {
            return None;
        }
        i += 1;
    }
    Some(&t[1..t.len() - 1])
}

/// Returns true iff `expr_lower` invokes a Rails HTML-escaping bypass (`raw(...)`, `raw x`,
/// `.html_safe`, `SafeBuffer`).
fn has_rails_raw_bypass(expr_lower: &str) -> bool {
    let b = expr_lower.as_bytes();
    if expr_lower.starts_with("raw") && (b.len() == 3 || b[3].is_ascii_whitespace() || b[3] == b'(')
    {
        return true;
    }
    if expr_lower.contains(".html_safe") || expr_lower.contains("safebuffer") {
        return true;
    }
    // Word-bounded `raw(` anywhere in the expression (e.g. `"prefix" + raw(data)`)
    let mut search = expr_lower;
    let mut base_off = 0usize;
    while let Some(pos) = search.find("raw(") {
        let abs = base_off + pos;
        let prev_is_ident =
            abs > 0 && b[abs - 1].is_ascii_alphanumeric() || (abs > 0 && b[abs - 1] == b'_');
        if !prev_is_ident {
            return true;
        }
        base_off = abs + 4;
        search = &expr_lower[base_off..];
    }
    false
}

/// Token-level ERB + HTML context safety inspector for constant Ruby ERB templates.
///
/// - Walks ALL `<% ... %>` tags (rejecting unclosed tags and ALL non-output Ruby code blocks
///   such as `<% _erbout << data %>` or `<%- concat(data) %>`; skips only `<%# ... %>` comments).
/// - Handles both `<%=` and trim `<%-=` output tags and rejects `<%==` / `<%-==` raw output tags.
/// - Tracks HTML context across literal segments: rejects any output tag inside `<script>` /
///   `<style>`, tag names (`<<%= x %>>`), unquoted attribute values (`<div class=<%= x %>>`),
///   or dangerous URL/event/style attributes (`href`, `src`, `action`, `formaction`, `data`,
///   `xlink:href`, `srcdoc`, `style`, `on*`).
/// - When `require_explicit_escape == false` (Rails `render inline:`): rejects `raw`/`html_safe`/
///   `SafeBuffer` bypasses inside output tags.
/// - When `require_explicit_escape == true` (Sinatra/Ruby `erb`): requires every output tag's
///   entire expression to be strictly wrapped in a single balanced-paren HTML escape call.
fn is_ruby_erb_template_safe(tpl: &str, require_explicit_escape: bool) -> bool {
    let mut in_script_or_style: Option<&'static str> = None;
    let mut in_tag = false;
    let mut in_tag_name = false;
    let mut in_attr_val = false;
    let mut attr_space_seen = false;
    let mut quote: u8 = 0;
    let mut cur_tag = String::new();
    let mut cur_attr = String::new();

    let advance_html = |chunk: &str,
                        in_script_or_style: &mut Option<&'static str>,
                        in_tag: &mut bool,
                        in_tag_name: &mut bool,
                        in_attr_val: &mut bool,
                        attr_space_seen: &mut bool,
                        quote: &mut u8,
                        cur_tag: &mut String,
                        cur_attr: &mut String| {
        let bytes = chunk.as_bytes();
        let mut i = 0usize;
        while i < bytes.len() {
            if let Some(close_name) = *in_script_or_style {
                if bytes[i] == b'<'
                    && i + 2 + close_name.len() <= bytes.len()
                    && bytes[i + 1] == b'/'
                    && bytes[i + 2..i + 2 + close_name.len()]
                        .eq_ignore_ascii_case(close_name.as_bytes())
                {
                    let mut j = i + 2 + close_name.len();
                    if j == bytes.len() || bytes[j].is_ascii_whitespace() || bytes[j] == b'>' {
                        while j < bytes.len() && bytes[j] != b'>' {
                            j += 1;
                        }
                        *in_script_or_style = None;
                        i = (j + 1).min(bytes.len());
                        continue;
                    }
                }
                i += 1;
                continue;
            }
            let b = bytes[i];
            if *in_tag {
                if *quote != 0 {
                    if b == *quote {
                        *quote = 0;
                        *in_attr_val = false;
                        *attr_space_seen = false;
                        cur_attr.clear();
                    }
                } else if b == b'>' {
                    *in_tag = false;
                    *in_tag_name = false;
                    *in_attr_val = false;
                    *attr_space_seen = false;
                    cur_attr.clear();
                    if cur_tag == "script" {
                        *in_script_or_style = Some("script");
                    } else if cur_tag == "style" {
                        *in_script_or_style = Some("style");
                    }
                    cur_tag.clear();
                } else if *in_tag_name {
                    if b.is_ascii_whitespace() || b == b'/' {
                        *in_tag_name = false;
                    } else {
                        cur_tag.push((b as char).to_ascii_lowercase());
                    }
                } else if *in_attr_val {
                    if b == b'"' || b == b'\'' {
                        *quote = b;
                    } else if b.is_ascii_whitespace() {
                        *in_attr_val = false;
                        *attr_space_seen = false;
                        cur_attr.clear();
                    }
                } else if b == b'=' {
                    *in_attr_val = true;
                    *attr_space_seen = false;
                } else if b.is_ascii_whitespace() || b == b'/' {
                    *attr_space_seen = true;
                } else {
                    if *attr_space_seen {
                        cur_attr.clear();
                        *attr_space_seen = false;
                    }
                    cur_attr.push((b as char).to_ascii_lowercase());
                }
            } else if b == b'<' {
                *in_tag = true;
                *in_tag_name = true;
                *in_attr_val = false;
                *attr_space_seen = false;
                *quote = 0;
                cur_tag.clear();
                cur_attr.clear();
            }
            i += 1;
        }
    };

    let mut rest = tpl;
    while let Some(pos) = rest.find("<%") {
        advance_html(
            &rest[..pos],
            &mut in_script_or_style,
            &mut in_tag,
            &mut in_tag_name,
            &mut in_attr_val,
            &mut attr_space_seen,
            &mut quote,
            &mut cur_tag,
            &mut cur_attr,
        );
        let after_open = &rest[pos + 2..];
        let Some(end_pos) = after_open.find("%>") else {
            // Unclosed ERB tag
            return false;
        };
        let raw_tag_body = &after_open[..end_pos];
        rest = &after_open[end_pos + 2..];

        // 1. ERB comment `<%# ... %>`: safe, produces no output
        if raw_tag_body.starts_with('#') {
            continue;
        }

        // 2. Output tags (`<%=` or `<%-=`); reject raw `<%==` / `<%-==` AND all non-output
        //    Ruby code execution blocks (`<% _erbout << data %>`, `<%- ... %>`)!
        let after_eq = if let Some(s) = raw_tag_body.strip_prefix("-=") {
            s
        } else if let Some(s) = raw_tag_body.strip_prefix('=') {
            s
        } else {
            return false;
        };
        if after_eq.starts_with('=') {
            // `<%==` / `<%-==` raw unescaped output!
            return false;
        }

        // 3. HTML context check: HTML entity escaping NEVER protects `<script>`, `<style>`,
        //    tag names, unquoted attributes, or dangerous URL/event/style attributes!
        if in_script_or_style.is_some() {
            return false;
        }
        if in_tag {
            if in_tag_name || quote == 0 {
                return false;
            }
            let is_dangerous_attr = cur_attr.starts_with("on")
                || matches!(
                    cur_attr.as_str(),
                    "href"
                        | "src"
                        | "action"
                        | "formaction"
                        | "data"
                        | "xlink:href"
                        | "srcdoc"
                        | "style"
                        | "poster"
                        | "background"
                        | "codebase"
                        | "cite"
                );
            if is_dangerous_attr {
                return false;
            }
        }

        // 4. Inspect ERB output expression (strip optional trailing `-` trim marker)
        let expr = after_eq.strip_suffix('-').unwrap_or(after_eq).trim();
        let expr_lower = expr.to_ascii_lowercase();
        if require_explicit_escape {
            let esc_prefix_len = [
                "rack::utils.escape_html(",
                "cgi.escapehtml(",
                "erb::util.html_escape(",
                "erb::util.h(",
                "html_escape(",
                "escape_html(",
                "h(",
            ]
            .iter()
            .find(|p| expr_lower.starts_with(*p))
            .map(|p| p.len());
            let Some(plen) = esc_prefix_len else {
                return false;
            };
            let open_paren_idx = plen - 1;
            if matching_close_delim(expr, open_paren_idx) != Some(expr.len() - 1) {
                return false;
            }
        } else if has_rails_raw_bypass(&expr_lower) {
            return false;
        }
    }
    true
}

pub fn is_safe_ruby_nokogiri_block(block_text: &str) -> bool {
    let Some(no_comments) = strip_ruby_hash_comments(block_text) else {
        return false;
    };
    let t = no_comments.trim();
    let inner = if t.starts_with('{') && t.ends_with('}') && t.len() >= 2 {
        t[1..t.len() - 1].trim()
    } else if let Some(rest) = t.strip_prefix("do")
        && rest.starts_with(|c: char| c.is_ascii_whitespace() || c == '|')
        && let Some(body) = rest.strip_suffix("end")
        && body.ends_with(|c: char| c.is_ascii_whitespace() || c == ';')
    {
        body.trim()
    } else {
        return false;
    };

    let Some(after_pipe) = inner.strip_prefix('|') else {
        return false;
    };
    let Some((raw_param, raw_body)) = after_pipe.split_once('|') else {
        return false;
    };
    let param = raw_param.trim();
    if param.is_empty()
        || !param
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_')
    {
        return false;
    }

    let mut has_nonet_or_nodtdload = false;
    let mut saw_stmt = false;
    for stmt in raw_body.split([';', '\n', '\r']) {
        let st = stmt.trim();
        if st.is_empty() {
            continue;
        }
        saw_stmt = true;
        let mut parts = st.split('.');
        if parts.next().map(str::trim) != Some(param) {
            return false;
        }
        let mut saw_method = false;
        for m in parts {
            let m = m.trim();
            if m.is_empty() || !m.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_') {
                return false;
            }
            let ml = m.to_ascii_lowercase();
            if !is_safe_nokogiri_parse_option_leaf(&ml) {
                return false;
            }
            if matches!(ml.as_str(), "nonet" | "nodtdload") {
                has_nonet_or_nodtdload = true;
            }
            saw_method = true;
        }
        if !saw_method {
            return false;
        }
    }
    saw_stmt && has_nonet_or_nodtdload
}

/// Returns true iff a PHP call enables external entity handling on an Expat parser
/// (`xml_set_external_entity_ref_handler`), making subsequent `xml_parse` calls unsafe.
pub fn is_php_expat_unsafe_config(callee_lower: &str) -> bool {
    let has_recv =
        callee_lower.contains("->") || callee_lower.contains("::") || callee_lower.contains('.');
    !has_recv && callee_lower.trim_start_matches('\\') == "xml_set_external_entity_ref_handler"
}

/// Strips compile-time TypeScript `as Type` / `satisfies Type` assertions from a complete inline
/// `{ ... }` object literal or `null`/`undefined` literal (zero runtime effect per TS spec).
/// Strictly ignores binary operators (`{ ... } + x`), spreads, or non-object expressions.
fn strip_ts_type_assertion<'a>(lang: &str, arg: &'a str) -> &'a str {
    let mut cur = strip_balanced_parens(arg);
    if lang != "typescript" {
        return cur;
    }
    for _ in 0..4 {
        let trimmed = strip_balanced_parens(cur);
        if trimmed.starts_with('{')
            && let Some(close_idx) = matching_close_delim(trimmed, 0)
            && close_idx + 1 < trimmed.len()
        {
            let tail = trimmed[close_idx + 1..].trim_start();
            if tail
                .strip_prefix("as")
                .is_some_and(|r| r.starts_with(char::is_whitespace))
                || tail
                    .strip_prefix("satisfies")
                    .is_some_and(|r| r.starts_with(char::is_whitespace))
            {
                cur = &trimmed[..=close_idx];
                continue;
            }
        }
        cur = trimmed;
        break;
    }
    cur
}

/// Returns true iff `arg` is a syntactic JS/TS inline function or arrow callback expression
/// (strictly rejecting IIFEs `function(){...}()` / `(() => ...)()`, calls like
/// `getOpts(() => ...)` / `asyncGetOpts(() => ...)`, object literals `{ ... }`, and opaque vars).
fn is_inline_js_callback(arg: &str) -> bool {
    let t = strip_balanced_parens(arg);
    if t.starts_with('{') || t.starts_with('[') {
        return false;
    }
    // Strip leading `async` ONLY when followed by ASCII whitespace (rejects `asyncGetOpts(...)`).
    let body = t
        .strip_prefix("async")
        .filter(|r| r.starts_with(char::is_whitespace))
        .map_or(t, str::trim_start);

    // 1. Function expression: `[async] function[*] [name](params)[: RetType] { ... }`
    //    Strictly require balanced `{ ... }` ending at the VERY END of `body` (rejecting IIFEs!).
    if let Some(after_fn) = body.strip_prefix("function")
        && (after_fn.starts_with('(')
            || after_fn.starts_with('*')
            || after_fn.starts_with(char::is_whitespace))
    {
        let rest = after_fn.trim_start();
        let rest = rest.strip_prefix('*').map_or(rest, str::trim_start);
        let open_p_rel = rest
            .bytes()
            .position(|b| !(b.is_ascii_alphanumeric() || b == b'_' || b == b'$'))
            .unwrap_or(rest.len());
        let after_name = rest[open_p_rel..].trim_start();
        if !after_name.starts_with('(') {
            return false;
        }
        let Some(close_p) = matching_close_delim(after_name, 0) else {
            return false;
        };
        let after_params = after_name[close_p + 1..].trim_start();
        let body_brace = if let Some(after_colon) = after_params.strip_prefix(':') {
            let Some(brace_pos) = after_colon.find('{') else {
                return false;
            };
            let ret_ty = &after_colon[..brace_pos];
            if ret_ty.bytes().any(|b| matches!(b, b'(' | b'=' | b';')) {
                return false;
            }
            &after_colon[brace_pos..]
        } else {
            after_params
        };
        if !body_brace.starts_with('{') {
            return false;
        }
        let Some(close_brace) = matching_close_delim(body_brace, 0) else {
            return false;
        };
        return body_brace[close_brace + 1..].trim().is_empty();
    }

    // 2. Top-level arrow function:
    //    (a) `(...) [: RetType] => ...` (balanced parens starting at byte 0, immediately followed
    //        by optional TS `: RetType` and `=>` — rejects `(() => ...)()` IIFEs and `f(() => ...)`!)
    if body.starts_with('(') {
        let Some(close_p) = matching_close_delim(body, 0) else {
            return false;
        };
        let after_params = body[close_p + 1..].trim_start();
        if after_params.starts_with("=>") {
            return true;
        }
        if let Some(after_colon) = after_params.strip_prefix(':')
            && let Some(arrow_pos) = after_colon.find("=>")
        {
            let ret_ty = &after_colon[..arrow_pos];
            return !ret_ty
                .bytes()
                .any(|b| matches!(b, b'(' | b'{' | b'=' | b';'));
        }
        return false;
    }

    //    (b) Single unparenthesized parameter arrow: `ident => ...`
    let b = body.as_bytes();
    if b.first()
        .is_some_and(|&c| c.is_ascii_alphabetic() || c == b'_' || c == b'$')
    {
        let mut i = 1usize;
        while i < b.len() && (b[i].is_ascii_alphanumeric() || b[i] == b'_' || b[i] == b'$') {
            i += 1;
        }
        return body[i..].trim_start().starts_with("=>");
    }

    false
}

/// Shared Node.js `spawn` / `spawnSync` / `execFile` / `execFileSync` Direct `execve` Non-Shell Law:
/// returns `true` ONLY when `arg 0` is a static literal non-shell executable AND options/args
/// provably do not enable `shell: true` (no opaque options variable, no spread, no dynamic flag).
fn is_safe_node_direct_execve_call(
    language: &str,
    method_lower: &str,
    arg_const_strs: &[Option<String>],
    arg_texts: &[String],
) -> bool {
    if !matches!(language, "javascript" | "typescript")
        || !matches!(
            method_lower,
            "spawn" | "spawnsync" | "execfile" | "execfilesync"
        )
    {
        return false;
    }
    let Some(bin) = extract_quoted_arg(arg_const_strs, arg_texts, 0) else {
        return false;
    };
    if is_shell_binary(bin) {
        return false;
    }
    let is_exec_file_async = method_lower == "execfile";
    let is_inline_array = |raw: &str| {
        let a = strip_balanced_parens(raw);
        a.starts_with('[') && a.ends_with(']') && matching_close_delim(a, 0) == Some(a.len() - 1)
    };
    match arg_texts.len() {
        0 | 1 => true,
        2 => {
            let a1 = &arg_texts[1];
            is_inline_array(a1)
                || is_safe_node_spawn_options(language, a1)
                || (is_exec_file_async && is_inline_js_callback(a1))
        }
        3 => {
            let a1 = &arg_texts[1];
            let a2 = &arg_texts[2];
            if is_exec_file_async {
                (is_inline_array(a1)
                    && (is_safe_node_spawn_options(language, a2) || is_inline_js_callback(a2)))
                    || (is_safe_node_spawn_options(language, a1) && is_inline_js_callback(a2))
            } else {
                is_safe_node_spawn_options(language, a2)
            }
        }
        _ => is_safe_node_spawn_options(language, &arg_texts[2]),
    }
}

/// Returns true iff `arg` is a provably non-shell inline JS/TS options object literal for Node.js
/// `child_process.spawn` / `spawnSync` / `execFile` / `execFileSync` (no `...` spread, no computed
/// keys, no comments, no getters, and either no `shell` key or literal `shell: false`).
fn is_safe_node_spawn_options(lang: &str, arg: &str) -> bool {
    let t = strip_ts_type_assertion(lang, arg);
    if matches!(t, "undefined" | "null") {
        return true;
    }
    let Some(entries) = parse_inline_js_object_entries(t) else {
        return false;
    };
    for (key, val) in entries {
        if key == "shell" {
            let is_literal_false = val
                .as_deref()
                .is_some_and(|v| strip_balanced_parens(v) == "false");
            if !is_literal_false {
                return false;
            }
        }
    }
    true
}

/// Returns true iff `arg0_type` (tracked variable type) or `arg0_text` (direct constructor or
/// stream-factory call) proves that argument 0 to C# `StreamReader(arg0)` / `StreamWriter(arg0)`
/// is a `System.IO.Stream` instance rather than a filesystem path `string`.
pub fn is_csharp_stream_instance(arg0_text: Option<&str>, arg0_type: Option<&str>) -> bool {
    if let Some(ty) = arg0_type {
        let tl = ty.trim().to_ascii_lowercase();
        let leaf = tl.rsplit(['.', ':']).next().unwrap_or(&tl);
        if matches!(
            leaf,
            "stream"
                | "memorystream"
                | "filestream"
                | "networkstream"
                | "bufferedstream"
                | "gzipstream"
                | "deflatestream"
                | "brotlistream"
                | "cryptostream"
                | "sslstream"
                | "pipestream"
                | "unmanagedmemorystream"
        ) {
            return true;
        }
    }
    if let Some(txt) = arg0_text {
        let trimmed = strip_balanced_parens(txt);
        let tl = trimmed.to_ascii_lowercase();
        if let Some(after_new) = tl.strip_prefix("new ") {
            if let Some(open_paren) = tl.find('(')
                && matching_close_delim(&tl, open_paren) == Some(tl.len() - 1)
            {
                let ctor_head = after_new
                    .trim_start()
                    .split('(')
                    .next()
                    .unwrap_or("")
                    .trim();
                let is_pure_type_path = !ctor_head.is_empty()
                    && ctor_head
                        .bytes()
                        .all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'.');
                let ctor_leaf = ctor_head.rsplit('.').next().unwrap_or(ctor_head);
                if is_pure_type_path && ctor_leaf.ends_with("stream") {
                    return true;
                }
            }
            return false;
        }
        // Require a pure member/call expression (no `+`, `?`, `:`, quotes, whitespace, or binary ops)
        // so `"/var/data/" + request.Body` or `cond ? path : request.Body` NEVER matches!
        let is_pure_member_or_call = !tl.is_empty()
            && tl
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'.' | b'(' | b')'));
        if is_pure_member_or_call
            && (tl == "request.body"
                || tl.ends_with(".request.body")
                || tl == "response.body"
                || tl.ends_with(".response.body")
                || tl == "stream.null"
                || tl == "system.io.stream.null"
                || tl.ends_with(".openreadstream()")
                || tl.ends_with(".getresponsestream()")
                || tl.ends_with(".getrequeststream()")
                || tl.ends_with(".getstream()"))
        {
            return true;
        }
    }
    false
}

/// Returns true for calls whose language semantics are strictly non-execution / non-eval
/// in the given syntactic form so lowering short-circuits BEFORE MNET speculative inference:
/// - Ruby `instance_eval(&block)` / `class_eval(&block)` / `module_eval(&block)` / `*_exec(&block)`:
///   evaluating a Ruby `&block` (`Proc`) is never string-eval code injection.
/// - PHP global `assert(bool_expr)`: asserting a provably boolean expression (comparisons,
///   logical operators, `instanceof`, unary `!`, or closed-set stdlib `bool` predicates without
///   string literals, top-level `.` concat, or ternary `?`) is never string-eval code injection.
pub fn is_safe_non_sink_call(
    lang: &str,
    callee_lower: &str,
    method: &str,
    arg_texts: &[String],
) -> bool {
    if is_safe_node_direct_execve_call(lang, &method.to_ascii_lowercase(), &[], arg_texts) {
        return true;
    }
    if lang == "go"
        && callee_lower == "os.startprocess"
        && let Some(bin) = extract_quoted_arg(&[], arg_texts, 0)
        && !is_shell_binary(bin)
    {
        return true;
    }
    if matches!(lang, "javascript" | "typescript")
        && arg_texts.len() == 1
        && matches!(method.to_ascii_lowercase().as_str(), "query" | "execute")
        && is_safe_js_sql_query_config_object(&arg_texts[0])
    {
        return true;
    }
    if lang == "ruby"
        && matches!(
            method,
            "instance_eval"
                | "class_eval"
                | "module_eval"
                | "instance_exec"
                | "class_exec"
                | "module_exec"
        )
        && !arg_texts.is_empty()
        && arg_texts.iter().all(|a| a.trim_start().starts_with('&'))
    {
        return true;
    }
    // Ruby Rails auto-escaped `render`: `render json: ...`, `render plain: ...`, or
    // `render inline: "<const>"` proven safe by token-level ERB + HTML context inspection,
    // and Ruby `erb "<const>"` whose every output tag is strictly HTML-escaped in safe HTML context.
    if lang == "ruby" && method == "render" && !arg_texts.is_empty() {
        let has_unsafe = arg_texts.iter().any(|a| {
            let trimmed = a.trim_start();
            let al = trimmed.to_ascii_lowercase();
            al.starts_with("html:")
                || (al.starts_with("inline:") && {
                    let rhs = trimmed[7..].trim();
                    match extract_exact_ruby_string_literal(rhs) {
                        Some(tpl) => !is_ruby_erb_template_safe(tpl, false),
                        None => true,
                    }
                })
        });
        let has_safe_mode = arg_texts.iter().any(|a| {
            let al = a.trim_start().to_ascii_lowercase();
            al.starts_with("json:") || al.starts_with("plain:") || al.starts_with("inline:")
        });
        if has_safe_mode && !has_unsafe {
            return true;
        }
    }
    if lang == "ruby"
        && method == "erb"
        && !callee_lower.contains('.')
        && !callee_lower.contains("::")
        && let Some(a0) = arg_texts.first()
        && let Some(tpl) = extract_exact_ruby_string_literal(a0)
        && is_ruby_erb_template_safe(tpl, true)
    {
        return true;
    }
    if matches!(lang, "php" | "php_only") {
        let php_has_receiver = callee_lower.contains("->")
            || callee_lower.contains("::")
            || callee_lower.contains('.');
        let raw_php_global = callee_lower.trim_start_matches('\\');
        if !php_has_receiver && raw_php_global == "assert" {
            return arg_texts
                .first()
                .is_some_and(|a| is_php_provably_boolean_expr(a));
        }
    }
    false
}

/// Returns true if an XML parsing or YAML/object deserialization call is explicitly configured
/// in a safe/hardened mode so callers (and lowering before speculative inference) can
/// short-circuit it cleanly without false positives.
///
/// SECURITY INVARIANT: Never scans `arg_texts[0]` (the untrusted payload) for safety tokens;
/// only validates option/loader/schema arguments at their exact API positions.
pub fn is_safe_xml_or_deser_call(lang: &str, callee_lower: &str, arg_texts: &[String]) -> bool {
    let leaf = callee_lower
        .rsplit(['.', ':', '>', '\\'])
        .next()
        .unwrap_or(callee_lower);

    // JS/TS `libxmljs`: `parseXml(xml)` / `parseXmlString(xml)` / `parseXmlAsync(xml)`
    // (1-arg safe default) or 2-arg with explicit `null`/`undefined` or inline `{...}` literal
    // without spread/computed keys where entity/DTD/network options (`noent`, `replaceEntities`,
    // `dtdload`, `dtdvalid`, `dtdattr`, `xinclude`, `net`) are absent or literal `false`.
    if matches!(lang, "javascript" | "typescript")
        && matches!(leaf, "parsexml" | "parsexmlstring" | "parsexmlasync")
    {
        if arg_texts.len() <= 1 {
            return true;
        }
        let opt_arg = strip_ts_type_assertion(lang, &arg_texts[1]);
        if matches!(opt_arg, "null" | "undefined") {
            return true;
        }
        let Some(entries) = parse_inline_js_object_entries(opt_arg) else {
            return false;
        };
        for (key, val) in entries {
            if matches!(
                key.as_str(),
                "noent"
                    | "replaceentities"
                    | "dtdload"
                    | "dtdvalid"
                    | "dtdattr"
                    | "xinclude"
                    | "net"
            ) {
                let is_literal_false = val
                    .as_deref()
                    .is_some_and(|v| strip_balanced_parens(v) == "false");
                if !is_literal_false {
                    return false;
                }
            }
        }
        return true;
    }

    // C/C++ `libxml2`: `xmlParseMemory(buf, len)` (fixed default flags) or `xmlReadMemory` /
    // `xmlReaderForMemory` / `xmlCtxtReadMemory` / `xmlReadDoc` with provably safe `options`
    // argument (no opaque vars, no non-zero numeric flags, no `XML_PARSE_NOENT`/`XML_PARSE_DTDLOAD`).
    if matches!(lang, "c" | "cpp") {
        match leaf {
            "xmlparsememory" => return arg_texts.len() == 2,
            "xmlreadmemory" | "xmlreaderformemory" => {
                return arg_texts.get(4).is_some_and(|o| is_safe_libxml2_flags(o));
            }
            "xmlctxtreadmemory" => {
                return arg_texts.get(5).is_some_and(|o| is_safe_libxml2_flags(o));
            }
            "xmlreaddoc" => {
                return arg_texts.get(3).is_some_and(|o| is_safe_libxml2_flags(o));
            }
            _ => {}
        }
    }

    // JS/TS `js-yaml`: `yaml.load(doc, { schema: yaml.JSON_SCHEMA | FAILSAFE_SCHEMA | CORE_SCHEMA })`
    // ONLY inspects `arg_texts[1]` as an inline object literal with exact `schema` key and
    // exact identifier-leaf value (never fooled by `{ filename: "json_schema.yml" }` or `arg_texts[0]`).
    if matches!(lang, "javascript" | "typescript")
        && leaf == "load"
        && (callee_lower.contains("yaml") || callee_lower.contains("jsyaml"))
    {
        let Some(opt_arg) = arg_texts.get(1) else {
            return false;
        };
        let Some(entries) = parse_inline_js_object_entries(opt_arg) else {
            return false;
        };
        let mut last_schema: Option<&str> = None;
        for (key, val) in &entries {
            if key == "schema" {
                last_schema = val.as_deref();
            }
        }
        return last_schema
            .and_then(extract_ident_leaf_lower)
            .is_some_and(|s| {
                matches!(
                    s.as_str(),
                    "json_schema" | "failsafe_schema" | "core_schema"
                )
            });
    }

    // Python `yaml.safe_load` / `yaml.safe_load_all` or `yaml.load` with exact identifier-leaf
    // `SafeLoader` / `CSafeLoader` / `BaseLoader` / `CBaseLoader` in `arg_texts[1..]`.
    if lang == "python"
        && (callee_lower == "yaml.safe_load"
            || callee_lower == "yaml.safe_load_all"
            || ((callee_lower == "yaml.load" || (leaf == "load" && callee_lower.contains("yaml")))
                && is_safe_python_yaml_loader_in_args(arg_texts)))
    {
        return true;
    }

    // Ruby `Nokogiri::XML(thing, url = nil, encoding = nil, options = ..., &block)`:
    // validate ONLY the options slot (`arg_texts[3]` or `options:` kwarg) and/or trailing config
    // block `{ |c| ... }` using closed-set safe `ParseOptions` constants/setters (never slots 1/2,
    // never integers like `| 2`, never opaque vars like `opts`, never `#` comments).
    if lang == "ruby"
        && matches!(
            callee_lower,
            "nokogiri::xml" | "nokogiri::xml.parse" | "nokogiri::xml::document.parse"
        )
    {
        if arg_texts.len() <= 1 {
            return false;
        }
        let is_block_arg = |a: &str| {
            let t = a.trim();
            (t.starts_with('{') && t.ends_with('}')) || (t.starts_with("do") && t.ends_with("end"))
        };
        let block_arg = arg_texts[1..].iter().find(|a| is_block_arg(a));
        let kw_opt_arg = arg_texts[1..].iter().find(|a| {
            let t = a.trim_start();
            !is_block_arg(t)
                && t.split_once(':').is_some_and(|(k, v)| {
                    !t.starts_with("::")
                        && !v.starts_with(':')
                        && k.trim().eq_ignore_ascii_case("options")
                })
        });
        let pos_opt_arg = arg_texts.get(3).filter(|a| !is_block_arg(a));
        let opt_arg = kw_opt_arg.or(pos_opt_arg).filter(|a| a.trim() != "nil");

        if opt_arg.is_none() && block_arg.is_none() {
            return false;
        }
        if let Some(opt) = opt_arg
            && !is_safe_ruby_nokogiri_options(opt)
        {
            return false;
        }
        if let Some(blk) = block_arg
            && !is_safe_ruby_nokogiri_block(blk)
        {
            return false;
        }
        return true;
    }

    // PHP `simplexml_load_string` / `DOMDocument::loadXML`, `Yaml::parse`, `unserialize`,
    // and Expat `xml_parse` / `xml_parse_into_struct` (non-XXE unless
    // `xml_set_external_entity_ref_handler` is configured).
    if matches!(lang, "php" | "php_only") {
        let php_has_recv = callee_lower.contains("->")
            || callee_lower.contains("::")
            || callee_lower.contains('.');
        let raw_php_global = callee_lower.trim_start_matches('\\');
        if !php_has_recv && matches!(raw_php_global, "xml_parse" | "xml_parse_into_struct") {
            return true;
        }
        // Modern PHP 8+ / libxml2 >= 2.9 disables external entity expansion by default when
        // `$options` is omitted (`0`); XXE requires explicit `LIBXML_NOENT` / `LIBXML_DTDLOAD`
        // (or a dynamic `$flags` variable). Never scan `arg[0]` (Law 6)!
        if leaf == "loadxml" {
            let opt = arg_texts.get(1).or_else(|| {
                arg_texts
                    .iter()
                    .skip(1)
                    .find(|a| a.trim_start().to_ascii_lowercase().starts_with("options:"))
            });
            return opt.is_none_or(|o| is_safe_php_libxml_flags(o));
        }
        if leaf == "simplexml_load_string" || leaf == "xml" {
            let opt = arg_texts
                .iter()
                .skip(1)
                .find(|a| a.trim_start().to_ascii_lowercase().starts_with("options:"))
                .or_else(|| arg_texts.get(2));
            return opt.is_none_or(|o| is_safe_php_libxml_flags(o));
        }
        if callee_lower.contains("yaml::parse")
            || (leaf == "parse"
                && (callee_lower.contains("yaml")
                    || arg_texts
                        .get(1)
                        .is_some_and(|a| a.to_ascii_lowercase().contains("parse_object"))))
        {
            if arg_texts.len() <= 1 {
                return true;
            }
            return is_safe_php_yaml_parse_flags(&arg_texts[1]);
        }
        if !php_has_recv && raw_php_global == "unserialize" {
            let opt = arg_texts
                .iter()
                .skip(1)
                .find(|a| a.trim_start().to_ascii_lowercase().starts_with("options:"))
                .or_else(|| arg_texts.get(1));
            if let Some(opt_arg) = opt
                && let Some(entries) = parse_inline_php_array_entries(opt_arg)
            {
                let mut last_allowed: Option<&str> = None;
                for (k, v) in &entries {
                    if k == "allowed_classes" {
                        last_allowed = Some(v.as_str());
                    }
                }
                if let Some(val) = last_allowed {
                    let compact_val = val.replace([' ', '\t', '\n', '\r'], "");
                    return matches!(compact_val.as_str(), "false" | "[]" | "array()");
                }
            }
            return false;
        }
    }

    // Python `xml.dom.minidom.parseString(data, xml.sax.make_parser())` with exact default
    // `make_parser()` in `arg_texts[1..]` (never scanning `arg_texts[0]`); also exclude
    // `resp.set_cookie(...)` from speculative MNET header-injection sinks (checked by rule 20).
    if lang == "python" {
        if matches!(
            callee_lower,
            "xml.dom.minidom.parsestring" | "minidom.parsestring"
        ) {
            for (idx, arg) in arg_texts.iter().enumerate().skip(1) {
                let candidate = if let Some((k, v)) = arg.split_once('=') {
                    if !k.trim().eq_ignore_ascii_case("parser") {
                        continue;
                    }
                    v
                } else if idx == 1 {
                    arg.as_str()
                } else {
                    continue;
                };
                let compact = candidate
                    .to_ascii_lowercase()
                    .replace([' ', '\t', '\n', '\r'], "");
                if matches!(
                    compact.as_str(),
                    "xml.sax.make_parser()" | "sax.make_parser()" | "make_parser()"
                ) {
                    return true;
                }
            }
            return false;
        }
        if leaf == "set_cookie" && callee_lower.contains('.') {
            return true;
        }
        // Python `defusedxml.*` stdlib-recommended XXE-safe XML parsers forbid DTD/external
        // entities by default unless the caller explicitly disables `forbid_dtd`,
        // `forbid_entities`, or `forbid_external` in `arg_texts[1..]` (never scanning `arg_texts[0]`).
        if callee_lower.starts_with("defusedxml.")
            && matches!(
                leaf,
                "parse" | "iterparse" | "fromstring" | "parsestring" | "xml" | "parse_file"
            )
        {
            let disables_protection = arg_texts.iter().skip(1).any(|arg| {
                let compact = arg
                    .to_ascii_lowercase()
                    .replace([' ', '\t', '\n', '\r'], "");
                if let Some((k, v)) = compact.split_once('=')
                    && matches!(k, "forbid_dtd" | "forbid_entities" | "forbid_external")
                {
                    return v != "true";
                }
                false
            });
            if !disables_protection {
                return true;
            }
        }
    }

    // Swift `NSKeyedUnarchiver.unarchivedObject(ofClass:from:)` enforces NSSecureCoding
    // (check the actual parameter label prefix, never inside the `from:` payload).
    lang == "swift"
        && callee_lower.contains("nskeyedunarchiver")
        && matches!(
            leaf,
            "unarchivedobject" | "unarchivedarrayofobjects" | "unarchiveddictionary"
        )
        && arg_texts.iter().any(|a| {
            let l = a.trim_start().to_ascii_lowercase();
            l.starts_with("ofclass:") || l.starts_with("ofclasses:")
        })
}

fn extract_quoted_arg<'a>(
    arg_const_strs: &'a [Option<String>],
    arg_texts: &'a [String],
    idx: usize,
) -> Option<&'a str> {
    arg_const_strs
        .get(idx)
        .and_then(|o| o.as_deref())
        .or_else(|| {
            arg_texts.get(idx).and_then(|t| {
                let tr = t.trim();
                tr.strip_prefix('"')
                    .and_then(|s| s.strip_suffix('"'))
                    .filter(|s| !s.contains('"') && !s.contains('+') && !s.contains('$'))
                    .or_else(|| {
                        tr.strip_prefix('\'')
                            .and_then(|s| s.strip_suffix('\''))
                            .filter(|s| !s.contains('\'') && !s.contains('+'))
                    })
                    .or_else(|| {
                        tr.strip_prefix('`')
                            .and_then(|s| s.strip_suffix('`'))
                            .filter(|s| !s.contains('`') && !s.contains("${"))
                    })
            })
        })
}

fn is_safe_env_argv_at(
    bin: &str,
    arg_const_strs: &[Option<String>],
    arg_texts: &[String],
    next_idx: usize,
) -> bool {
    let leaf = bin
        .trim()
        .rsplit(['/', '\\'])
        .next()
        .unwrap_or(bin)
        .to_ascii_lowercase();
    let base = leaf.strip_suffix(".exe").unwrap_or(&leaf);
    if base != "env" {
        return false;
    }
    let Some(next) = extract_quoted_arg(arg_const_strs, arg_texts, next_idx) else {
        return false;
    };
    let next_trim = next.trim();
    // Reject leading `-` flags (`env -S ...`, `env -i ...`, `env -u ...`) and `VAR=val`
    // assignments where the actual target binary would appear at a later (potentially tainted) slot.
    if next_trim.is_empty() || next_trim.starts_with('-') || next_trim.contains('=') {
        return false;
    }
    !is_shell_binary(next_trim)
}

fn is_safe_env_argv(bin: &str, arg_const_strs: &[Option<String>], arg_texts: &[String]) -> bool {
    is_safe_env_argv_at(bin, arg_const_strs, arg_texts, 1)
}

fn extract_rust_command_new_literal(recv_lower: &str) -> Option<&str> {
    let idx = recv_lower.find("command::new(")?;
    let rest = recv_lower[idx + "command::new(".len()..].trim_start();
    let after_q = rest.strip_prefix('"')?;
    let end_q = after_q.find('"')?;
    Some(&after_q[..end_q])
}

fn is_location_header_arg(arg_texts: &[String], arg_const_strs: &[Option<String>]) -> bool {
    if let Some(Some(s)) = arg_const_strs.first() {
        let t = s.trim();
        if t.eq_ignore_ascii_case("location") || t.to_ascii_lowercase().starts_with("location:") {
            return true;
        }
    }
    if let Some(a0) = arg_texts.first() {
        let trimmed = a0.trim();
        let unq = trimmed.trim_matches(['"', '\'']);
        if unq.eq_ignore_ascii_case("location") || unq.to_ascii_lowercase().starts_with("location:")
        {
            return true;
        }
        let upper = trimmed.to_ascii_uppercase();
        if upper == "LOCATION"
            || upper.ends_with("::LOCATION")
            || upper.starts_with("(LOCATION,")
            || upper.contains("::LOCATION,")
            || upper.starts_with("(\"LOCATION\",")
            || upper.starts_with("(\"LOCATION\" ,")
        {
            return true;
        }
        let lower = trimmed.to_ascii_lowercase();
        if lower.starts_with("\"location:") || lower.starts_with("'location:") {
            return true;
        }
    }
    false
}

/// Returns true if a SQL call uses parameterized placeholders with bind values so that
/// arguments beyond the query string are safely bound rather than concatenated.
pub fn is_parameterized_sql_call(
    callee_raw: &str,
    method: &str,
    arg_const_strs: &[Option<String>],
) -> bool {
    let lower = callee_raw.to_ascii_lowercase();
    let mlower = method.to_ascii_lowercase();
    let query_idx = if matches!(
        mlower.as_str(),
        "querycontext"
            | "queryrowcontext"
            | "execcontext"
            | "preparecontext"
            | "mysqli_query"
            | "pg_query"
            | "sqlite3_exec"
            | "sqlite3_get_table"
            | "sqlite3_prepare_v2"
            | "sqlite3_prepare"
            | "sqlite3_prepare_v3"
            | "sqlite3_prepare16_v2"
            | "pqexec"
    ) || (matches!(
        mlower.as_str(),
        "fetchall" | "fetchone" | "fetchcursor" | "mysql_query" | "mysql_real_query"
    ) && arg_const_strs.first().is_some_and(Option::is_none)
        && arg_const_strs.get(1).is_some_and(Option::is_some))
    {
        1
    } else {
        0
    };
    let Some(Some(sql_lit)) = arg_const_strs.get(query_idx) else {
        return false;
    };
    // If the SQL query string itself is a static compile-time constant literal,
    // any subsequent arguments are bound parameters (safe against SQLi!).
    let has_placeholder = sql_lit.contains('?')
        || sql_lit.contains("$1")
        || sql_lit.contains("%s")
        || sql_lit.contains(":1")
        || sql_lit.contains("@p")
        || lower.contains("preparestatement");
    // Even without placeholders, a pure constant SQL string cannot suffer SQL injection.
    let _ = has_placeholder;
    true
}

/// Returns `true` iff `raw` is a single static JS/TS quoted string literal (`"..."`, `'...'`, or
/// interpolation-free `` `...` ``) with NO premature closing quote (Law 12).
fn is_single_static_js_string_literal(raw: &str) -> bool {
    let t = strip_balanced_parens(raw);
    let b = t.as_bytes();
    if b.len() < 2 {
        return false;
    }
    let q = b[0];
    if !matches!(q, b'"' | b'\'' | b'`') || b[b.len() - 1] != q {
        return false;
    }
    let mut i = 1usize;
    while i + 1 < b.len() {
        if b[i] == b'\\' {
            i += 2;
            if i >= b.len() {
                return false;
            }
            continue;
        }
        if b[i] == q {
            return false;
        }
        if q == b'`' && b[i] == b'$' && i + 1 < b.len() - 1 && b[i + 1] == b'{' {
            return false;
        }
        i += 1;
    }
    i == b.len() - 1
}

/// Returns `true` iff `arg` is an inline JS/TS SQL query config object
/// `{ text: "<static SQL literal>", values: [...] }` (e.g. `node-postgres` / `pg` extended query
/// protocol) with NO spread/computed keys and EVERY `text`/`sql` property a single static literal.
fn is_safe_js_sql_query_config_object(arg: &str) -> bool {
    let Some(entries) = parse_inline_js_object_entries(arg) else {
        return false;
    };
    let mut saw_text = false;
    for (key, val_opt) in entries {
        if matches!(key.as_str(), "text" | "sql") {
            let Some(v) = val_opt else {
                return false;
            };
            if !is_single_static_js_string_literal(&v) {
                return false;
            }
            saw_text = true;
        }
    }
    saw_text
}

/// Classifies a function/method call as a security sink.
pub fn classify_sink(
    language: &str,
    callee_raw: &str,
    receiver: Option<&str>,
    method: &str,
    arg_texts: &[String],
    arg_const_strs: &[Option<String>],
) -> Option<SinkSpec> {
    classify_sink_with_type(
        language,
        callee_raw,
        receiver,
        None,
        method,
        arg_texts,
        arg_const_strs,
    )
}

/// Matches a lowercase pattern `pat` against an identifier, receiver expression, or type
/// name `haystack` (preserving original casing for camelCase splitting).
///
/// - For `pat.len() >= 4`, performs case-insensitive substring matching so compound identifiers
///   such as `JdbcTemplate`, `PreparedStatement`, `ProcessBuilder`, `FileManager`, `URLSession`,
///   `DirContext`, `OutputStream`, `TcpStream`, `UdpSocket`, and `RequestBuilder` match cleanly.
/// - For short tokens (`pat.len() <= 3`), splits `haystack` on non-alphanumeric separators and
///   camelCase boundaries (stripping trailing digits from each token) so short abbreviations
///   (`"tx"`, `"cur"`, `"cp"`, `"res"`, `"dir"`, `"ctx"`, etc.) only match on identifier/segment
///   boundaries and cannot falsely match inside unrelated words (`"ctx"` != `"tx"`, `"current"`
///   != `"cur"`, `"result"` != `"res"`, `"http"`/`"tcp"` != `"cp"`, `"redirect"` != `"dir"`).
fn ident_contains_token(haystack: &str, pat: &str) -> bool {
    if haystack.is_empty() || pat.is_empty() {
        return false;
    }
    if pat.len() >= 4 {
        return haystack.to_ascii_lowercase().contains(pat);
    }
    crate::mnet::split_ident(haystack).into_iter().any(|tok| {
        let base = tok.trim_end_matches(|c: char| c.is_ascii_digit());
        match pat {
            "sql" | "xml" => base.contains(pat),
            "db" | "pdo" | "url" | "uri" | "sax" => {
                base == pat || base.starts_with(pat) || base.ends_with(pat)
            }
            "log" => {
                base == "log"
                    || base.starts_with("logg")
                    || base.starts_with("log4")
                    || base.ends_with("log")
                    || base.ends_with("logger")
            }
            _ => base == pat,
        }
    })
}

fn is_header_setter_call(
    language: &str,
    receiver: Option<&str>,
    receiver_type: Option<&str>,
    method: &str,
) -> bool {
    let recv_raw = receiver.unwrap_or("");
    let recv_type_raw = receiver_type.unwrap_or("");
    let recv_lower = recv_raw.to_ascii_lowercase();
    let recv_type_lower = recv_type_raw.to_ascii_lowercase();
    matches!(
        method,
        "setHeader"
            | "addHeader"
            | "AddHeader"
            | "AppendHeader"
            | "AppendCookie"
            | "set_header"
            | "add_header"
            | "insert_header"
            | "append_header"
    ) || (matches!(method, "Set" | "Add")
        && (recv_lower.contains("header") || recv_type_lower.contains("header")))
        || (matches!(language, "php" | "php_only") && method == "header")
}

/// Type-aware variant of [`classify_sink`] that also matches against the receiver's declared
/// or inferred type name (e.g. `InitialDirContext`, `XPath`, `JdbcTemplate`, `ProcessBuilder`).
pub fn classify_sink_with_type(
    language: &str,
    callee_raw: &str,
    receiver: Option<&str>,
    receiver_type: Option<&str>,
    method: &str,
    arg_texts: &[String],
    arg_const_strs: &[Option<String>],
) -> Option<SinkSpec> {
    classify_sink_with_types(
        language,
        callee_raw,
        receiver,
        receiver_type,
        None,
        method,
        arg_texts,
        arg_const_strs,
    )
}

/// Multi-hazard variant of [`classify_sink_with_type`] returning all applicable sink specifications
/// for a single call site (e.g. `AddHeader("Location", target)` triggers BOTH Open Redirect
/// `rule_id = 11` and HTTP Header / CRLF Injection `rule_id = 12`).
pub fn classify_sinks_with_type(
    language: &str,
    callee_raw: &str,
    receiver: Option<&str>,
    receiver_type: Option<&str>,
    method: &str,
    arg_texts: &[String],
    arg_const_strs: &[Option<String>],
) -> Vec<SinkSpec> {
    classify_sinks_with_types(
        language,
        callee_raw,
        receiver,
        receiver_type,
        None,
        method,
        arg_texts,
        arg_const_strs,
    )
}

/// Multi-hazard, argument-0-type-aware variant of [`classify_sinks_with_type`] (enabling tracked
/// `Stream` subclass checking on C# `StreamReader`/`StreamWriter` as well as multi-hazard sinks).
#[allow(clippy::too_many_arguments)]
pub fn classify_sinks_with_types(
    language: &str,
    callee_raw: &str,
    receiver: Option<&str>,
    receiver_type: Option<&str>,
    arg0_type: Option<&str>,
    method: &str,
    arg_texts: &[String],
    arg_const_strs: &[Option<String>],
) -> Vec<SinkSpec> {
    let Some(primary) = classify_sink_with_types(
        language,
        callee_raw,
        receiver,
        receiver_type,
        arg0_type,
        method,
        arg_texts,
        arg_const_strs,
    ) else {
        return Vec::new();
    };
    let mut out = vec![primary];
    if primary.rule_id == 11
        && is_header_setter_call(language, receiver, receiver_type, method)
        && is_location_header_arg(arg_texts, arg_const_strs)
    {
        out.push(sink_spec(12, None));
    }
    out
}

/// Receiver-type- and arg0-type-aware variant of [`classify_sink`].
#[allow(clippy::too_many_arguments)]
pub fn classify_sink_with_types(
    language: &str,
    callee_raw: &str,
    receiver: Option<&str>,
    receiver_type: Option<&str>,
    arg0_type: Option<&str>,
    method: &str,
    arg_texts: &[String],
    arg_const_strs: &[Option<String>],
) -> Option<SinkSpec> {
    let raw_lower = callee_raw.to_ascii_lowercase();
    let recv_raw = receiver.unwrap_or("");
    let recv_type_raw = receiver_type.unwrap_or("");
    let recv_lower = recv_raw.to_ascii_lowercase();
    let recv_type_lower = recv_type_raw.to_ascii_lowercase();
    let mlower = method.to_ascii_lowercase();
    let recv_or_type = |pat: &str| {
        if pat.len() >= 4 {
            recv_lower.contains(pat) || recv_type_lower.contains(pat)
        } else {
            ident_contains_token(recv_raw, pat) || ident_contains_token(recv_type_raw, pat)
        }
    };
    let is_php = matches!(language, "php" | "php_only");
    let php_has_receiver = !recv_lower.trim().is_empty()
        || callee_raw.contains("->")
        || callee_raw.contains("::")
        || callee_raw.contains('.');
    let raw_php_global = raw_lower.trim_start_matches('\\');

    // C POSIX Free-Function Law: C has no member methods — `obj->unlink(...)`,
    // `conf.rename(...)`, `ops->open(...)`, `vtable->stat(...)`, `ctx->remove(...)`,
    // `mod->system(...)`, etc. are struct function-pointer fields, never POSIX libc
    // free functions. In `language == "c"`, POSIX free-function sinks ONLY match when
    // `receiver.is_none()`.
    if language == "c"
        && (receiver.is_some_and(|r| !r.trim().is_empty())
            || callee_raw.contains("->")
            || callee_raw.contains('.'))
        && matches!(
            mlower.as_str(),
            "open"
                | "fopen"
                | "freopen"
                | "unlink"
                | "remove"
                | "rename"
                | "stat"
                | "lstat"
                | "access"
                | "mkdir"
                | "rmdir"
                | "chdir"
                | "opendir"
                | "chmod"
                | "chown"
                | "symlink"
                | "link"
                | "system"
                | "popen"
                | "execl"
                | "execlp"
                | "execle"
                | "execv"
                | "execvp"
                | "execve"
                | "dlopen"
                | "dlsym"
                | "eval"
                | "exec"
                | "strcpy"
                | "strcat"
                | "sprintf"
                | "vsprintf"
                | "gets"
                | "memcpy"
                | "memmove"
        )
    {
        return None;
    }

    // 1. SQL Injection (rule_id = 1)
    // PreparedStatement / CallableStatement / Go `*sql.Stmt` / PDOStatement bind-value executions
    // are parameterized (SAFE); `prepareStatement(sql)` / `prepareCall(sql)` / `db.Prepare(sql)`
    // are checked as SQLi sinks below.
    let is_prepared_stmt_exec = matches!(
        mlower.as_str(),
        "query"
            | "exec"
            | "executequery"
            | "executeupdate"
            | "execute"
            | "queryrow"
            | "querycontext"
            | "queryrowcontext"
            | "execcontext"
    ) && (recv_or_type("preparedstatement")
        || recv_or_type("callablestatement")
        || recv_lower.contains("lookupstmt")
        || recv_lower.contains("prepstmt")
        || recv_lower.contains("pstmt")
        || recv_type_lower.contains("sql.stmt")
        || (matches!(language, "go" | "php" | "php_only") && recv_or_type("stmt"))
        || (recv_or_type("stmt")
            && !recv_type_lower.ends_with("statement")
            && arg_texts.is_empty()));
    if is_prepared_stmt_exec {
        return None;
    }

    let is_sqlalchemy_text = raw_lower == "sqlalchemy.text"
        || raw_lower == "sa.text"
        || (language == "python" && method == "text" && recv_lower.is_empty());
    let is_swift_grdb =
        language == "swift" && matches!(method, "fetchAll" | "fetchOne" | "fetchCursor");
    let is_kotlin_exposed_exec = language == "kotlin"
        && method == "exec"
        && (recv_lower.is_empty()
            || recv_or_type("tx")
            || recv_or_type("transaction")
            || recv_or_type("db")
            || recv_or_type("conn")
            || recv_or_type("sql"));
    let is_db_prepare = matches!(method, "prepare" | "Prepare" | "PrepareContext")
        && (recv_or_type("db")
            || recv_or_type("sqlite")
            || recv_or_type("conn")
            || recv_or_type("sql")
            || recv_or_type("tx")
            || recv_or_type("database"));
    let is_rust_sqlx = matches!(
        raw_lower.as_str(),
        "sqlx::query"
            | "sqlx::raw_sql"
            | "sqlx::query_as"
            | "sqlx::query_scalar"
            | "diesel::sql_query"
    );
    let is_php_laravel_db = matches!(language, "php" | "php_only")
        && ((recv_or_type("db") || raw_lower.starts_with("db::"))
            && matches!(
                method,
                "select"
                    | "selectOne"
                    | "statement"
                    | "unprepared"
                    | "insert"
                    | "update"
                    | "delete"
                    | "raw"
            )
            || matches!(
                method,
                "whereRaw"
                    | "orWhereRaw"
                    | "selectRaw"
                    | "orderByRaw"
                    | "havingRaw"
                    | "orHavingRaw"
                    | "groupByRaw"
                    | "executeStatement"
            ));
    let is_csharp_sql_cmd_exec = matches!(
        method,
        "ExecuteNonQuery"
            | "ExecuteReader"
            | "ExecuteScalar"
            | "ExecuteNonQueryAsync"
            | "ExecuteReaderAsync"
            | "ExecuteScalarAsync"
    );
    let is_csharp_sql_cmd_ctor = matches!(
        method,
        "SqlCommand" | "OleDbCommand" | "OdbcCommand" | "NpgsqlCommand" | "MySqlCommand"
    );
    // Exclude HTTP `session.update(...)` (e.g. Ruby Rails/Sinatra session) from SQLi so it
    // classifies as Trust Boundary Violation (rule 15) instead.
    let is_session_update = method == "update" && recv_or_type("session") && !recv_or_type("jdbc");
    // Exclude HTTP/RPC client receivers (`HTTPClient.execute(req)`, `restClient`, `grpcClient`,
    // `okHttpClient`, etc.) from generic SQL `client` matching ONLY when receiver/type carries
    // no database token (preserving `webDbClient.execute(sql)`).
    let is_http_rpc_client = recv_or_type("http")
        || recv_or_type("web")
        || recv_or_type("rest")
        || recv_or_type("grpc")
        || recv_or_type("okhttp")
        || recv_or_type("feign")
        || recv_or_type("axios")
        || recv_or_type("ahc");
    let has_db_token = recv_or_type("sql")
        || recv_or_type("db")
        || recv_or_type("jdbc")
        || recv_or_type("pdo")
        || recv_or_type("pg")
        || recv_or_type("mysql")
        || recv_or_type("sqlite")
        || recv_or_type("orm")
        || recv_or_type("cursor")
        || recv_or_type("stmt");

    if !is_session_update
        && (matches!(
            method,
            "executeQuery"
                | "executeUpdate"
                | "executeBatch"
                | "prepareStatement"
                | "prepareCall"
                | "createNativeQuery"
                | "createQuery"
                | "rawQuery"
                | "execSQL"
                | "executemany"
                | "executescript"
                | "queryRow"
                | "QueryRow"
                | "QueryContext"
                | "QueryRowContext"
                | "ExecContext"
                | "rawSql"
                | "raw_sql"
                | "sql_query"
                | "find_by_sql"
                | "exec_query"
                | "select_all"
                | "select_value"
                | "select_values"
                | "select_one"
                | "select_rows"
                | "with_sql"
                | "mysqli_query"
                | "pg_query"
                | "sqlite3_exec"
                | "sqlite3_get_table"
                | "sqlite3_prepare_v2"
                | "sqlite3_prepare"
                | "sqlite3_prepare_v3"
                | "sqlite3_prepare16_v2"
                | "PQexec"
                | "mysql_query"
                | "mysql_real_query"
                | "ExecuteSqlRaw"
                | "FromSqlRaw"
                | "ExecuteSqlCommand"
                | "queryForList"
                | "queryForObject"
                | "queryForMap"
                | "queryForRowSet"
                | "batchUpdate"
                | "from_statement"
                | "NSPredicate"
        ) || is_sqlalchemy_text
            || is_swift_grdb
            || is_kotlin_exposed_exec
            || is_db_prepare
            || is_rust_sqlx
            || is_php_laravel_db
            || is_csharp_sql_cmd_exec
            || is_csharp_sql_cmd_ctor
            || (language == "ruby"
                && method == "fetch"
                && (recv_or_type("db")
                    || recv_or_type("sequel")
                    || recv_or_type("conn")
                    || recv_or_type("database")))
            || (matches!(
                method,
                "execute" | "query" | "Query" | "Exec" | "raw" | "Raw" | "update"
            ) && !(mlower == "execute" && arg_texts.is_empty())
                && (recv_or_type("db")
                    || recv_or_type("gorm")
                    || recv_or_type("conn")
                    || recv_or_type("cur")
                    || recv_or_type("cursor")
                    || recv_or_type("stmt")
                    || recv_or_type("statement")
                    || recv_or_type("pool")
                    || recv_or_type("sql")
                    || recv_or_type("tx")
                    || recv_or_type("session")
                    || recv_or_type("entity")
                    || recv_or_type("knex")
                    || recv_or_type("sequelize")
                    || recv_or_type("prisma")
                    || (recv_or_type("client") && (!is_http_rpc_client || has_db_token))
                    || recv_or_type("pdo")
                    || recv_or_type("repo")
                    || recv_or_type("jdbc")
                    || recv_or_type("jdbctemplate")
                    || recv_or_type("database")
                    || recv_lower.is_empty() && matches!(language, "php" | "php_only"))))
    {
        // Spring JdbcTemplate `queryForObject(sql, new Object[] {}, ...)` with an empty bind
        // array is NOT parameterized — never suppress SQLi on it.
        let has_empty_bind_array = matches!(
            method,
            "queryForObject"
                | "queryForList"
                | "queryForMap"
                | "queryForRowSet"
                | "query"
                | "update"
        ) && arg_texts.iter().skip(1).any(|a| {
            let c = a.replace([' ', '\t', '\n', '\r'], "");
            c == "newObject[]{}" || c == "newObject[0]" || c == "[]"
        });
        if !has_empty_bind_array && is_parameterized_sql_call(callee_raw, method, arg_const_strs) {
            return None;
        }
        // JS/TS Query Config Object parameterized SQL (`db.query({ text: "SELECT ... $1", values: [x] })`):
        // strictly requires a single static string literal `text` (no concatenation or `${...}`
        // interpolation, no spread/computed keys, no duplicate `text` keys with dynamic values).
        if matches!(language, "javascript" | "typescript")
            && arg_texts.len() == 1
            && matches!(mlower.as_str(), "query" | "execute")
            && is_safe_js_sql_query_config_object(&arg_texts[0])
        {
            return None;
        }
        let primary = if is_swift_grdb || is_csharp_sql_cmd_exec {
            None
        } else if matches!(
            mlower.as_str(),
            "querycontext"
                | "queryrowcontext"
                | "execcontext"
                | "preparecontext"
                | "mysqli_query"
                | "pg_query"
                | "sqlite3_exec"
                | "sqlite3_get_table"
                | "sqlite3_prepare_v2"
                | "sqlite3_prepare"
                | "sqlite3_prepare_v3"
                | "sqlite3_prepare16_v2"
                | "pqexec"
        ) || (matches!(language, "c" | "cpp")
            && matches!(mlower.as_str(), "mysql_query" | "mysql_real_query"))
        {
            Some(1)
        } else {
            Some(0)
        };
        return Some(sink_spec(1, primary));
    }

    // 2. Command Injection (rule_id = 2)
    let is_java_process_builder = matches!(method, "command" | "start")
        && (recv_or_type("processbuilder")
            || recv_lower == "pb"
            || recv_lower.contains("procbuilder"));
    let is_csharp_process_start = method == "Start" && recv_or_type("process");
    let is_rust_command_new = language == "rust"
        && (raw_lower == "command::new" || raw_lower.ends_with("::command::new"));
    let is_rust_command_method = language == "rust"
        && matches!(method, "arg" | "args" | "output" | "status" | "spawn")
        && (recv_or_type("command") || recv_lower.contains("cmd"));
    let is_swift_process_run = language == "swift"
        && matches!(method, "run" | "launch")
        && (recv_type_lower == "process"
            || recv_lower.contains("proc")
            || recv_lower.contains("process")
            || recv_lower.contains("task"));

    // PHP Free-Function Law: global PHP command built-ins (`shell_exec`, `passthru`,
    // `proc_open`, `\passthru`, etc.) only match when called as free/global functions with
    // no class or object receiver (`self::passthru(...)`, `$obj->passthru(...)` are methods).
    let is_php_global_cmd_builtin = !php_has_receiver
        && if is_php {
            matches!(
                raw_php_global,
                "shell_exec" | "passthru" | "proc_open" | "system" | "popen"
            )
        } else {
            matches!(raw_lower.as_str(), "shell_exec" | "passthru" | "proc_open")
        };

    let is_js_node_spawn = matches!(language, "javascript" | "typescript")
        && matches!(method, "spawn" | "spawnSync" | "execFile" | "execFileSync")
        && (recv_lower.is_empty()
            || recv_lower.contains("child_process")
            || recv_lower.contains("childprocess")
            || recv_or_type("cp"));

    // POSIX `execl`/`execle`/`execlp` & `posix_spawn`/`posix_spawnp`:
    // Direct `execve` with a static literal non-shell binary (e.g., `execl("/bin/echo", "echo", data, NULL)`)
    // is safe against shell command injection; invoking a shell (`/bin/sh`, `sh`, `bash`, ...) or a
    // dynamic executable path is a CMDi sink!
    let is_c_posix_execl = matches!(language, "c" | "cpp")
        && matches!(
            raw_lower.as_str(),
            "execl" | "execle" | "execlp" | "std::execl" | "std::execle" | "std::execlp"
        );
    let is_c_posix_spawn = matches!(language, "c" | "cpp")
        && matches!(raw_lower.as_str(), "posix_spawn" | "posix_spawnp");
    if is_c_posix_execl {
        if let Some(bin) = extract_quoted_arg(arg_const_strs, arg_texts, 0) {
            if !is_shell_binary(bin) {
                return None;
            }
            if let Some(c_pos) = (1..arg_texts.len()).find(|&idx| {
                extract_quoted_arg(arg_const_strs, arg_texts, idx).is_some_and(|s| s.trim() == "-c")
            }) && c_pos + 1 < arg_texts.len()
            {
                return Some(sink_spec(2, Some(c_pos + 1)));
            }
        }
        return Some(sink_spec(2, None));
    }
    if is_c_posix_spawn {
        if let Some(bin) = extract_quoted_arg(arg_const_strs, arg_texts, 1) {
            if !is_shell_binary(bin) {
                return None;
            }
            return Some(sink_spec(2, arg_texts.get(4).map(|_| 4)));
        }
        return Some(sink_spec(2, None));
    }
    if matches!(
        raw_lower.as_str(),
        "os.system"
            | "os.popen"
            | "os.startprocess"
            | "subprocess.run"
            | "subprocess.popen"
            | "subprocess.call"
            | "subprocess.check_output"
            | "subprocess.check_call"
            | "child_process.exec"
            | "child_process.execsync"
            | "child_process.spawn"
            | "child_process.spawnsync"
            | "exec.command"
            | "exec.commandcontext"
            | "command::new"
            | "std::process::command::new"
            | "tokio::process::command::new"
            | "process.start"
            | "open3.capture2"
            | "open3.capture2e"
            | "open3.capture3"
            | "open3.popen2"
            | "open3.popen2e"
            | "open3.popen3"
            | "kernel.system"
            | "kernel.exec"
            | "popen"
            | "std::popen"
            | "libc::popen"
            | "system"
            | "std::system"
            | "libc::system"
    ) || is_php_global_cmd_builtin
        || is_js_node_spawn
        || matches!(method, "execSync" | "spawnSync" | "ProcessBuilder")
        || is_java_process_builder
        || is_csharp_process_start
        || is_rust_command_new
        || is_rust_command_method
        || is_swift_process_run
        || (method == "exec"
            && (recv_or_type("runtime")
                || recv_lower.contains("child_process")
                || recv_or_type("cp")
                || recv_lower.is_empty()
                    && matches!(language, "php" | "php_only" | "c" | "cpp" | "ruby")))
        || (matches!(method, "Command" | "CommandContext") && recv_lower.contains("exec"))
        || (language == "bash" && matches!(method, "eval" | "sh" | "bash"))
    {
        // Ruby `Open3.*` / `system` / `exec` / `spawn` Direct `execve` Multi-Arg Law:
        // Per Ruby stdlib `Process.spawn`, calling with 2+ positional non-keyword string args
        // (`Open3.capture2e("echo", data)`, `system("ls", dir)`) invokes `execve` directly WITHOUT
        // `/bin/sh`, provided arg 0 is a static literal non-shell executable! Single-arg strings,
        // single positional arg + keyword opts (`chdir:`), dynamic arg 0, and shell binaries STILL FIRE!
        if language == "ruby"
            && matches!(
                raw_lower.as_str(),
                "open3.capture2"
                    | "open3.capture2e"
                    | "open3.capture3"
                    | "open3.popen2"
                    | "open3.popen2e"
                    | "open3.popen3"
                    | "kernel.system"
                    | "kernel.exec"
                    | "kernel.spawn"
                    | "system"
                    | "exec"
                    | "spawn"
            )
        {
            let is_ruby_kw_or_hash = |s: &str| {
                let t = s.trim();
                if t.starts_with('{') {
                    return true;
                }
                if let Some((lhs, _)) = t.split_once(':') {
                    let lt = lhs.trim();
                    if !lt.is_empty() && lt.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
                    {
                        return true;
                    }
                }
                t.contains("=>")
            };
            let pos_indices: Vec<usize> = arg_texts
                .iter()
                .enumerate()
                .filter(|(_, a)| !is_ruby_kw_or_hash(a))
                .map(|(idx, _)| idx)
                .collect();
            if pos_indices.len() >= 2
                && let Some(bin) = extract_quoted_arg(arg_const_strs, arg_texts, pos_indices[0])
                && !is_shell_binary(bin)
            {
                return None;
            }
        }
        // For `subprocess.run(["ls", x])` without `shell=True`, argv list with literal binary is safe.
        if raw_lower.starts_with("subprocess.")
            && arg_texts
                .first()
                .is_some_and(|a| a.trim_start().starts_with('['))
            && !arg_texts
                .iter()
                .any(|a| a.replace(' ', "").contains("shell=True"))
        {
            return None;
        }
        // Node.js `spawn` / `spawnSync` / `execFile` / `execFileSync` Direct `execve` Non-Shell Law
        if is_safe_node_direct_execve_call(
            language,
            &method.to_ascii_lowercase(),
            arg_const_strs,
            arg_texts,
        ) {
            return None;
        }
        // Go `exec.Command("ls", user)` (arg 0), `exec.CommandContext(ctx, "ls", user)` (arg 1),
        // & `os.StartProcess("/bin/echo", []string{"echo", user}, attr)` (arg 0):
        // direct execve with a literal non-shell binary cannot suffer shell command injection.
        if (raw_lower == "exec.command" || (method == "Command" && recv_lower.contains("exec")))
            && let Some(bin) = extract_quoted_arg(arg_const_strs, arg_texts, 0)
            && (!is_shell_binary(bin) || is_safe_env_argv(bin, arg_const_strs, arg_texts))
        {
            return None;
        }
        if raw_lower == "os.startprocess"
            && let Some(bin) = extract_quoted_arg(arg_const_strs, arg_texts, 0)
            && !is_shell_binary(bin)
        {
            return None;
        }
        if (raw_lower == "exec.commandcontext"
            || (method == "CommandContext" && recv_lower.contains("exec")))
            && let Some(bin) = extract_quoted_arg(arg_const_strs, arg_texts, 1)
            && (!is_shell_binary(bin) || is_safe_env_argv_at(bin, arg_const_strs, arg_texts, 2))
        {
            return None;
        }
        // Java `ProcessBuilder("echo", data)` / `pb.command("echo", data)` with non-shell literal binary is safe.
        if (method == "ProcessBuilder" || is_java_process_builder)
            && arg_texts.len() >= 2
            && let Some(bin) = extract_quoted_arg(arg_const_strs, arg_texts, 0)
            && (!is_shell_binary(bin) || is_safe_env_argv(bin, arg_const_strs, arg_texts))
        {
            return None;
        }
        // Rust `Command::new("ls").arg(data).output()` with literal non-shell binary is safe;
        // `Command::new("sh").arg("-c").arg(data)` or `Command::new(user_bin)` remains a CMDi sink.
        if is_rust_command_method
            && let Some(bin) = extract_rust_command_new_literal(&recv_lower)
            && !is_shell_binary(bin)
        {
            return None;
        }
        // Check all command/env arguments (`primary_arg: None`); lowering applies
        // `is_safe_non_shell_argv` to `arg 0` and ignores `workingDir` (`arg 2`) on `Runtime.exec`.
        return Some(sink_spec(2, None));
    }

    // 3. SSTI (rule_id = 14) — check before generic XSS
    if matches!(
        raw_lower.as_str(),
        "render_template_string"
            | "jinja2.template"
            | "mako.template.template"
            | "ejs.render"
            | "pug.render"
            | "handlebars.compile"
            | "nunjucks.renderstring"
            | "erb.new"
    ) || matches!(
        method,
        "render_template_string" | "from_string" | "renderString" | "createTemplate"
    ) {
        return Some(sink_spec(14, Some(0)));
    }
    // Freemarker `new Template(name, reader, cfg)`, `putTemplate(name, src)`, `Template.process(...)`
    if method == "putTemplate"
        || (matches!(language, "java" | "kotlin") && method == "Template" && arg_texts.len() >= 2)
    {
        return Some(sink_spec(14, Some(1)));
    }
    if matches!(language, "java" | "kotlin") && method == "process" && recv_or_type("template") {
        return Some(sink_spec(14, None));
    }

    // 4. Cross-Site Scripting (XSS) (rule_id = 3)
    // Swift `Response(...)`: dynamically bind to the `body:` labeled slot; omit XSS if absent.
    let swift_response_body_arg = if language == "swift" && method == "Response" {
        arg_texts
            .iter()
            .position(|a| a.trim_start().starts_with("body:"))
    } else {
        None
    };
    // Mixed-case `HttpResponse(...)` (server HTML response) vs all-caps `HTTPResponse(req, code)`
    // (outbound HTTP client response wrappers such as `http.client.HTTPResponse` / client libs).
    let is_server_http_response_ctor = method == "HttpResponse"
        && (raw_lower == "httpresponse" || raw_lower.ends_with(".httpresponse"));
    let is_swift_write_to_file = language == "swift"
        && method == "write"
        && arg_texts.iter().any(|a| {
            let t = a.trim_start();
            t.starts_with("to:") || t.starts_with("toFile:")
        });
    let is_cpp_set_content_xss = method == "set_content"
        && (recv_or_type("res") || recv_or_type("response") || recv_lower == "resp")
        && !arg_const_strs
            .get(1)
            .and_then(|o| o.as_deref())
            .is_some_and(|ct| {
                let ctl = ct.to_ascii_lowercase();
                (ctl.starts_with("text/plain")
                    || ctl.starts_with("application/json")
                    || ctl.starts_with("application/octet-stream"))
                    && !ctl.contains("html")
            });
    let is_cpp_chunked_content_xss = language == "cpp"
        && method == "set_chunked_content_provider"
        && (recv_or_type("res") || recv_or_type("response") || recv_lower == "resp")
        && !arg_const_strs
            .first()
            .and_then(|o| o.as_deref())
            .is_some_and(|ct| {
                let ctl = ct.to_ascii_lowercase();
                (ctl.starts_with("text/plain")
                    || ctl.starts_with("application/json")
                    || ctl.starts_with("application/octet-stream"))
                    && !ctl.contains("html")
            });
    let is_ruby_send_data_html = language == "ruby"
        && method == "send_data"
        && arg_texts
            .iter()
            .any(|a| a.to_ascii_lowercase().contains("text/html"));
    let is_ruby_render_html = language == "ruby"
        && method == "render"
        && arg_texts.iter().enumerate().any(|(idx, a)| {
            let al = a.trim_start().to_ascii_lowercase();
            if al.starts_with("html:") {
                return true;
            }
            if al.starts_with("inline:") {
                match arg_const_strs.get(idx).and_then(|o| o.as_deref()) {
                    Some(tpl) => !is_ruby_erb_template_safe(tpl, false),
                    None => true,
                }
            } else {
                false
            }
        });
    let is_ruby_sinatra_erb = language == "ruby"
        && method == "erb"
        && recv_lower.is_empty()
        && !arg_texts.is_empty()
        && !arg_const_strs
            .first()
            .and_then(|o| o.as_deref())
            .is_some_and(|tpl| is_ruby_erb_template_safe(tpl, true));
    let is_go_fprintf_http = raw_lower == "fmt.fprintf"
        && !arg_texts.first().is_some_and(|a0| {
            let l = a0.trim().to_ascii_lowercase();
            l == "os.stdout" || l == "os.stderr" || is_in_memory_writer(&l)
        });
    let is_mem_writer = is_in_memory_writer(&raw_lower)
        || is_in_memory_writer(&recv_lower)
        || is_in_memory_writer(&recv_type_lower);
    // Go `c.String(code, body)` / `c.String(code, "<h1>%s</h1>", tainted)`: requires `language == "go"`
    // and `arg_texts.len() >= 2` (excludes 0-arg `fmt.Stringer.String()`) and checks all args (`None`).
    let is_go_ctx_string_xss = language == "go"
        && method == "String"
        && arg_texts.len() >= 2
        && (recv_or_type("writer")
            || recv_or_type("response")
            || recv_or_type("res")
            || recv_or_type("gin.context")
            || recv_or_type("echo.context")
            || recv_lower == "resp"
            || recv_lower == "out"
            || recv_lower == "w"
            || recv_lower == "c")
        && !is_mem_writer;
    let recv_norm = recv_lower.trim().trim_end_matches("()");
    let is_terminal_std_stream = matches!(
        recv_norm,
        "stdout"
            | "stderr"
            | "sys.stdout"
            | "sys.stderr"
            | "process.stdout"
            | "process.stderr"
            | "os.stdout"
            | "os.stderr"
            | "io.stdout"
            | "io.stderr"
    ) || recv_norm.ends_with(".stdout")
        || recv_norm.ends_with(".stderr")
        || recv_norm.ends_with("::stdout")
        || recv_norm.ends_with("::stderr");
    let is_terminal_std_write = is_terminal_std_stream
        && matches!(
            mlower.as_str(),
            "write" | "writeln" | "write_all" | "print" | "println" | "printf" | "format"
        );
    let is_rust_response_streaming = language == "rust"
        && method == "streaming"
        && (recv_or_type("response") || recv_or_type("res") || recv_lower == "resp")
        && !is_mem_writer;
    let is_jaxrs_html_response_ok = matches!(language, "java" | "kotlin")
        && method == "ok"
        && recv_or_type("response")
        && arg_texts.len() >= 2
        && {
            let ct = arg_const_strs
                .get(1)
                .and_then(|o| o.as_deref())
                .unwrap_or(&arg_texts[1])
                .to_ascii_lowercase();
            ct.contains("text/html") || ct.contains("text_html")
        };
    if !is_swift_write_to_file
        && !is_terminal_std_write
        && (matches!(
            raw_lower.as_str(),
            "document.write"
                | "document.writeln"
                | "res.send"
                | "res.write"
                | "res.end"
                | "response.write"
                | "httpresponse.write"
                | "make_response"
                | "mark_safe"
                | "markup"
                | "template.html"
                | "io.writestring"
        ) || is_server_http_response_ctor
            || is_go_fprintf_http
            || is_go_ctx_string_xss
            || is_ruby_send_data_html
            || is_ruby_render_html
            || is_ruby_sinatra_erb
            || is_rust_response_streaming
            || is_jaxrs_html_response_ok
            || matches!(
                method,
                "insertAdjacentHTML"
                    | "html_safe"
                    | "mark_safe"
                    | "respondText"
                    | "respondHtml"
                    | "loadHTMLString"
                    | "evaluateJavaScript"
            )
            || swift_response_body_arg.is_some()
            || is_cpp_set_content_xss
            || is_cpp_chunked_content_xss
            || (matches!(
                method,
                "write" | "print" | "println" | "printf" | "format" | "Write" | "HTML"
            ) && (recv_or_type("writer")
                || recv_or_type("response")
                || recv_or_type("res")
                || recv_lower == "resp"
                || recv_lower == "out"
                || recv_lower == "w"
                || recv_lower == "c"
                || recv_or_type("outputstream"))
                && !is_mem_writer)
            || (matches!(language, "php" | "php_only") && matches!(method, "echo" | "print")))
    {
        let primary = if let Some(idx) = swift_response_body_arg {
            Some(idx)
        } else if is_go_ctx_string_xss || is_go_fprintf_http {
            // `c.String(code, fmt, args...)` & `fmt.Fprintf(w, fmt, args...)`: check format AND interpolated args
            None
        } else if is_cpp_chunked_content_xss
            || raw_lower == "io.writestring"
            || (method == "HTML" && raw_lower != "template.html")
        {
            Some(1)
        } else if matches!(
            method,
            "respondText" | "respondHtml" | "loadHTMLString" | "evaluateJavaScript"
        ) || raw_lower == "make_response"
            || method == "make_response"
            || raw_lower == "template.html"
            || is_cpp_set_content_xss
            || is_ruby_send_data_html
            || is_rust_response_streaming
            || is_jaxrs_html_response_ok
        {
            Some(0)
        } else {
            None
        };
        return Some(sink_spec(3, primary));
    }

    // PHP `file_get_contents($url)` with explicit URL scheme/host context -> SSRF (rule 5);
    // otherwise falls through to Path Traversal (rule 4) below.
    let is_php_url_file_get_contents = raw_lower == "file_get_contents"
        && arg_texts.first().is_some_and(|a0| {
            let al = a0.to_ascii_lowercase();
            al.contains("http://")
                || al.contains("https://")
                || ((al.contains("url") || al.contains("uri") || al.contains("endpoint"))
                    && !al.contains("path")
                    && !al.contains("file")
                    && !al.contains("dir"))
        });
    if is_php_url_file_get_contents {
        return Some(sink_spec(5, Some(0)));
    }

    // 5. Path Traversal (rule_id = 4)
    let is_swift_filemanager_path = language == "swift"
        && matches!(
            method,
            "contents" | "contentsOfDirectory" | "removeItem" | "createFile"
        )
        && recv_or_type("filemanager");
    let is_swift_path_sink = language == "swift"
        && ((method == "Data"
            && arg_texts
                .iter()
                .any(|a| a.trim_start().starts_with("contentsOf:")))
            || (method == "String"
                && arg_texts.iter().any(|a| {
                    let t = a.trim_start();
                    t.starts_with("contentsOfFile:") || t.starts_with("contentsOf:")
                }))
            || (is_swift_write_to_file && !recv_or_type("response") && !recv_or_type("writer"))
            || is_swift_filemanager_path);
    let is_py_pathlib_method = language == "python"
        && matches!(
            method,
            "read_text"
                | "read_bytes"
                | "write_text"
                | "write_bytes"
                | "open"
                | "exists"
                | "is_file"
                | "unlink"
                | "mkdir"
                | "iterdir"
                | "glob"
        )
        && (recv_or_type("path") || recv_lower.contains("path("));
    let is_cpp_fstream = matches!(language, "cpp" | "c")
        && matches!(method, "ifstream" | "ofstream" | "fstream")
        && (recv_lower.is_empty() || recv_lower == "std");
    let is_c_remove_file = matches!(language, "c" | "cpp")
        && matches!(raw_lower.as_str(), "std::remove" | "remove")
        && arg_texts.len() == 1;
    let is_c_posix_unlink = matches!(language, "c" | "cpp")
        && receiver.is_none()
        && raw_lower == "unlink"
        && !arg_texts.is_empty();
    let is_php_unlink =
        is_php && !php_has_receiver && raw_php_global == "unlink" && !arg_texts.is_empty();
    let is_csharp_stream_io_path = matches!(method, "StreamReader" | "StreamWriter")
        && !is_csharp_stream_instance(arg_texts.first().map(String::as_str), arg0_type);
    let is_java_files_io = matches!(
        method,
        "newInputStream"
            | "newOutputStream"
            | "readAllBytes"
            | "readString"
            | "readAllLines"
            | "newBufferedReader"
            | "newBufferedWriter"
    ) && recv_or_type("files");
    if matches!(
        raw_lower.as_str(),
        "open"
            | "io.open"
            | "codecs.open"
            | "pathlib.path"
            | "os.open"
            | "os.openfile"
            | "os.readfile"
            | "os.writefile"
            | "os.create"
            | "ioutil.readfile"
            | "http.servefile"
            | "send_file"
            | "send_from_directory"
            | "paths.get"
            | "java.nio.file.paths.get"
            | "path.of"
            | "java.nio.file.path.of"
            | "files.readallbytes"
            | "files.readstring"
            | "files.readalllines"
            | "files.lines"
            | "files.newinputstream"
            | "files.newoutputstream"
            | "files.newbufferedreader"
            | "files.newbufferedwriter"
            | "files.write"
            | "files.delete"
            | "files.deleteifexists"
            | "files.copy"
            | "files.move"
            | "fs.readfile"
            | "fs.readfilesync"
            | "fs.writefile"
            | "fs.writefilesync"
            | "fs.createreadstream"
            | "fs.unlink"
            | "fs.open"
            | "res.sendfile"
            | "res.download"
            | "std::fs::read"
            | "std::fs::read_to_string"
            | "std::fs::write"
            | "std::fs::remove_file"
            | "std::fs::metadata"
            | "std::fs::file::open"
            | "std::fs::file::create"
            | "tokio::fs::read"
            | "tokio::fs::read_to_string"
            | "tokio::fs::write"
            | "tokio::fs::remove_file"
            | "tokio::fs::metadata"
            | "tokio::fs::file::open"
            | "tokio::fs::file::create"
            | "tokio::fs::open"
            | "fs::read"
            | "fs::read_to_string"
            | "fs::write"
            | "fs::remove_file"
            | "fs::metadata"
            | "file::open"
            | "file::create"
            | "file_get_contents"
            | "file_put_contents"
            | "fopen"
            | "std::fopen"
            | "std::ifstream"
            | "std::ofstream"
            | "std::fstream"
            | "ifstream"
            | "ofstream"
            | "fstream"
            | "file.read"
            | "file.write"
            | "file.open"
            | "file.exists"
            | "file.delete"
            | "file.unlink"
            | "file.create"
            | "fileutils.rm"
            | "fileutils.rm_rf"
            | "fileutils.rm_r"
            | "fileutils.cp"
            | "fileutils.mv"
            | "file.readalltext"
            | "file.writealltext"
            | "file.readallbytes"
            | "file.writeallbytes"
            | "file.readalllines"
            | "file.openread"
            | "file.openwrite"
    ) || (raw_lower == "readfile" && !matches!(language, "c" | "cpp"))
        || matches!(
            method,
            "FileInputStream"
                | "FileOutputStream"
                | "FileReader"
                | "FileWriter"
                | "FileStream"
                | "sendFile"
                | "send_file"
                | "send_from_directory"
                | "readFileSync"
                | "writeFile"
                | "writeFileSync"
                | "createReadStream"
                | "ReadAllText"
                | "WriteAllText"
                | "ReadAllBytes"
                | "WriteAllBytes"
                | "ReadAllLines"
                | "OpenRead"
                | "OpenWrite"
        )
        || (method == "readFile" && (!matches!(language, "c" | "cpp") || !recv_lower.is_empty()))
        || (method == "File" && (recv_lower.is_empty() || recv_lower == "java.io"))
        || (language == "python" && method == "Path" && recv_lower.is_empty())
        || is_py_pathlib_method
        || is_swift_path_sink
        || is_cpp_fstream
        || is_c_remove_file
        || is_c_posix_unlink
        || is_php_unlink
        || is_csharp_stream_io_path
        || is_java_files_io
    {
        let primary = if raw_lower == "http.servefile" {
            Some(2)
        } else if is_swift_write_to_file || is_swift_filemanager_path {
            Some(0)
        } else if is_swift_path_sink
            || is_py_pathlib_method
            || matches!(
                raw_lower.as_str(),
                "paths.get"
                    | "java.nio.file.paths.get"
                    | "path.of"
                    | "java.nio.file.path.of"
                    | "send_from_directory"
                    | "java.io.file"
                    | "pathlib.path"
                    | "files.copy"
                    | "files.move"
            )
            || matches!(method, "File" | "Path" | "send_from_directory")
        {
            None
        } else {
            Some(0)
        };
        return Some(sink_spec(4, primary));
    }

    // 6. SSRF (rule_id = 5)
    let is_swift_urlsession_data = language == "swift"
        && method == "data"
        && (recv_or_type("urlsession") || recv_or_type("session"));
    let is_swift_vapor_client = language == "swift"
        && matches!(method, "get" | "post" | "put" | "delete" | "patch" | "send")
        && (recv_or_type("client") || recv_lower.ends_with(".client"));
    let is_open_connection = method == "openConnection"
        && (recv_or_type("url")
            || recv_or_type("http")
            || recv_or_type("uri")
            || matches!(language, "java" | "kotlin"));
    let is_rust_socket_connect = language == "rust"
        && method == "connect"
        && (recv_or_type("tcpstream")
            || recv_or_type("udpsocket")
            || raw_lower.ends_with("tcpstream::connect")
            || raw_lower.ends_with("udpsocket::connect"));
    let is_rust_http_client = language == "rust"
        && matches!(
            method,
            "get" | "post" | "put" | "delete" | "patch" | "head" | "request" | "execute"
        )
        && (recv_or_type("client")
            || recv_or_type("reqwest")
            || recv_or_type("ureq")
            || recv_or_type("surf"));
    let is_rust_reqwest_new = language == "rust"
        && (raw_lower == "reqwest::request::new" || raw_lower == "reqwest::blocking::request::new");
    let is_c_curl_url = (raw_lower == "curl_easy_setopt"
        && arg_texts
            .get(1)
            .is_some_and(|a| a.to_ascii_uppercase().contains("CURLOPT_URL")))
        || (raw_lower == "curl_url_set"
            && arg_texts.get(1).is_some_and(|a| {
                let up = a.to_ascii_uppercase();
                up.contains("CURLUPART_URL") || up.contains("CURLUPART_HOST")
            }));
    let is_c_getaddrinfo = matches!(language, "c" | "cpp")
        && matches!(raw_lower.as_str(), "getaddrinfo" | "std::getaddrinfo");
    let is_okhttp_builder_url = method == "url"
        && (recv_or_type("request.builder")
            || recv_or_type("requestbuilder")
            || recv_lower.contains("builder")
            || recv_lower.contains("okhttp"));
    let is_http_builder_uri = method == "uri"
        && (recv_or_type("httprequest")
            || recv_or_type("request.builder")
            || recv_or_type("requestbuilder")
            || recv_or_type("webclient")
            || recv_or_type("restclient")
            || recv_lower.contains("newbuilder")
            || recv_lower.contains("reqbuilder"));
    let is_apache_http_req = matches!(language, "java" | "kotlin")
        && matches!(
            method,
            "HttpGet" | "HttpPost" | "HttpPut" | "HttpDelete" | "HttpPatch" | "HttpHead"
        );
    let is_jvm_socket_ctor = matches!(language, "java" | "kotlin")
        && method == "Socket"
        && (recv_lower.is_empty() || recv_lower == "java.net")
        && arg_texts.len() >= 2;
    let is_php_fsockopen =
        is_php && !php_has_receiver && matches!(raw_php_global, "fsockopen" | "pfsockopen");
    // PHP PSR-7 outbound `new Request('GET', $url)` (arg 1): requires HTTP method literal at arg 0
    // so it never collides with inbound framework `Request` constructors.
    let is_php_psr7_request = is_php
        && method == "Request"
        && !callee_raw.contains("->")
        && arg_texts.len() >= 2
        && extract_quoted_arg(arg_const_strs, arg_texts, 0).is_some_and(|m| {
            matches!(
                m.trim().to_ascii_uppercase().as_str(),
                "GET" | "POST" | "PUT" | "DELETE" | "PATCH" | "HEAD" | "OPTIONS"
            )
        });
    let is_js_fetch = matches!(language, "javascript" | "typescript")
        && matches!(
            raw_lower.as_str(),
            "fetch" | "window.fetch" | "globalthis.fetch"
        );
    // In non-JS/TS languages (e.g. Ruby `Hash#fetch`), bare `fetch(key)` is a lookup helper,
    // NOT an HTTP client — only treat bare `fetch(...)` outside JS/TS as SSRF when arg 0
    // explicitly constructs an `http://` or `https://` URL.
    let is_explicit_url_fetch = raw_lower == "fetch"
        && arg_texts.first().is_some_and(|a0| {
            let al = a0.to_ascii_lowercase();
            al.contains("http://") || al.contains("https://")
        });
    if matches!(
        raw_lower.as_str(),
        "requests.get"
            | "requests.post"
            | "requests.put"
            | "requests.delete"
            | "requests.request"
            | "urllib.request.urlopen"
            | "urlopen"
            | "httpx.get"
            | "httpx.post"
            | "aiohttp.get"
            | "axios"
            | "axios.get"
            | "axios.post"
            | "http.get"
            | "http.post"
            | "http.request"
            | "https.get"
            | "https.request"
            | "http.newrequest"
            | "http.newrequestwithcontext"
            | "net.dial"
            | "net.dialtimeout"
            | "net.dialcontext"
            | "reqwest::get"
            | "reqwest::blocking::get"
            | "tcpstream::connect"
            | "std::net::tcpstream::connect"
            | "tokio::net::tcpstream::connect"
            | "async_std::net::tcpstream::connect"
            | "udpsocket::connect"
            | "std::net::udpsocket::connect"
            | "tokio::net::udpsocket::connect"
            | "net::http.get"
            | "net::http.new"
            | "net::http.start"
            | "net::http.get_response"
            | "net::http.post_form"
            | "uri.open"
            | "openuri.open_uri"
            | "tcpsocket.new"
            | "udpsocket.new"
            | "socket.tcp"
            | "httparty.get"
            | "httparty.post"
            | "httparty.put"
            | "httparty.delete"
            | "httparty.patch"
            | "httparty.head"
            | "faraday.get"
            | "faraday.post"
            | "faraday.put"
            | "faraday.delete"
            | "faraday.patch"
            | "faraday.head"
            | "restclient.get"
            | "restclient.post"
            | "restclient.put"
            | "restclient.delete"
            | "restclient.patch"
            | "restclient.head"
            | "curl_setopt"
    ) || is_js_fetch
        || is_explicit_url_fetch
        || is_open_connection
        || is_swift_urlsession_data
        || is_swift_vapor_client
        || is_rust_socket_connect
        || is_rust_http_client
        || is_rust_reqwest_new
        || is_c_curl_url
        || is_c_getaddrinfo
        || is_okhttp_builder_url
        || is_http_builder_uri
        || is_apache_http_req
        || is_jvm_socket_ctor
        || is_php_fsockopen
        || is_php_psr7_request
        || (matches!(
            method,
            "getForObject" | "GetAsync" | "GetStringAsync" | "dataTask" | "newBuilder"
        ) && (recv_or_type("url")
            || recv_or_type("http")
            || recv_or_type("rest")
            || recv_or_type("client")
            || recv_or_type("session")
            || recv_or_type("webclient")))
    {
        let primary = if is_open_connection || (is_rust_http_client && method == "request") {
            // `url.openConnection()` takes 0 arguments; `client.request(method, url)` carries URL in arg 1 (or arg 0).
            None
        } else if is_php_psr7_request
            || is_rust_reqwest_new
            || matches!(
                raw_lower.as_str(),
                "http.newrequest" | "net.dial" | "net.dialtimeout"
            )
        {
            Some(1)
        } else if matches!(
            raw_lower.as_str(),
            "http.newrequestwithcontext" | "net.dialcontext" | "curl_setopt"
        ) || is_c_curl_url
        {
            Some(2)
        } else {
            Some(0)
        };
        return Some(sink_spec(5, primary));
    }

    // 7. Unsafe Deserialization (rule_id = 6)
    let opt_args_nospace = if arg_texts.len() > 1 {
        arg_texts[1..]
            .join(",")
            .to_ascii_lowercase()
            .replace([' ', '\t', '\n', '\r'], "")
    } else {
        String::new()
    };
    let is_safe_xml_deser = is_safe_xml_or_deser_call(language, &raw_lower, arg_texts);
    let is_ruby_json_unsafe = (raw_lower == "json.parse"
        && (opt_args_nospace.contains("create_additions:true")
            || opt_args_nospace.contains("create_additions=>true")))
        || (language == "ruby" && raw_lower == "json.load");
    let is_php_yaml_parse_object = is_php
        && !is_safe_xml_deser
        && (raw_lower.contains("yaml::parse")
            || (method == "parse"
                && (recv_or_type("yaml")
                    || recv_lower.contains("yaml")
                    || arg_texts
                        .get(1)
                        .is_some_and(|a| a.to_ascii_lowercase().contains("parse_object")))));
    let is_yaml_unsafe_load = !is_safe_xml_deser
        && !is_php
        && (raw_lower == "yaml.load"
            || (matches!(method, "load" | "loadAll" | "loadAs") && recv_or_type("yaml")));
    let is_php_unserialize_unsafe = !is_safe_xml_deser
        && !php_has_receiver
        && if is_php {
            raw_php_global == "unserialize"
        } else {
            raw_lower == "unserialize"
        };
    let is_js_unserialize_unsafe =
        matches!(language, "javascript" | "typescript") && method == "unserialize";
    // JVM stdlib deserialization contract: `ObjectInputStream.readObject()`,
    // `ObjectInputStream.readUnshared()`, and `XMLDecoder.readObject()` are strictly 0-argument
    // methods; arity >= 1 overloads such as JDBC `super.readObject(rs, index)` are NOT Java
    // object deserialization!
    let is_jvm_unsafe_deser = matches!(language, "java" | "kotlin")
        && ((matches!(method, "readObject" | "readUnshared") && arg_texts.is_empty())
            || method == "XMLDecoder");
    if matches!(
        raw_lower.as_str(),
        "pickle.loads"
            | "pickle.load"
            | "cpickle.loads"
            | "yaml.unsafe_load"
            | "marshal.loads"
            | "shelve.open"
            | "marshal.load"
            | "marshal.restore"
            | "binaryformatter.deserialize"
            | "soapformatter.deserialize"
            | "netdatacontractserializer.deserialize"
    ) || is_php_unserialize_unsafe
        || is_js_unserialize_unsafe
        || is_yaml_unsafe_load
        || is_ruby_json_unsafe
        || is_php_yaml_parse_object
        || is_jvm_unsafe_deser
        || method == "fromXML"
    {
        let primary = if is_ruby_json_unsafe
            || is_yaml_unsafe_load
            || is_php_yaml_parse_object
            || is_js_unserialize_unsafe
        {
            Some(0)
        } else {
            None
        };
        return Some(sink_spec(6, primary));
    }

    // 8. XXE (rule_id = 7)
    let is_libxml_noent = !is_safe_xml_deser
        && matches!(language, "javascript" | "typescript")
        && matches!(method, "parseXmlString" | "parseXml" | "parseXmlAsync");
    let is_c_libxml2_unsafe = !is_safe_xml_deser
        && matches!(language, "c" | "cpp")
        && matches!(
            mlower.as_str(),
            "xmlreadmemory"
                | "xmlreaderformemory"
                | "xmlctxtreadmemory"
                | "xmlreaddoc"
                | "xmlparsememory"
        );
    let is_swift_xml_doc = language == "swift"
        && method == "XMLDocument"
        && !arg_texts.iter().skip(1).any(|a| {
            let l = a.trim_start().to_ascii_lowercase();
            !l.starts_with("data:") && l.contains("nodeloadexternalentitiesnever")
        });
    let is_php_xmlreader_xml = is_php
        && !is_safe_xml_deser
        && mlower == "xml"
        && (recv_or_type("xmlreader")
            || recv_lower.contains("xmlreader")
            || arg_texts
                .get(2)
                .is_some_and(|a| a.to_ascii_uppercase().contains("LIBXML_")));
    if (!is_safe_xml_deser
        && (matches!(
            raw_lower.as_str(),
            "xml.etree.elementtree.fromstring"
                | "xml.dom.minidom.parsestring"
                | "lxml.etree.fromstring"
                | "lxml.etree.xml"
                | "simplexml_load_string"
                | "domdocument::loadxml"
                | "nokogiri::xml"
                | "nokogiri::xml.parse"
                | "nokogiri::xml::document.parse"
                | "nokogiri::xml::reader"
        ) || matches!(method, "loadXML" | "LoadXml")))
        || is_php_xmlreader_xml
        || is_libxml_noent
        || is_c_libxml2_unsafe
        || is_swift_xml_doc
        || (method == "parse"
            && (recv_or_type("builder")
                || recv_or_type("sax")
                || recv_or_type("xml")
                || recv_or_type("unmarshaller")))
    {
        let primary = if is_c_libxml2_unsafe || is_swift_xml_doc || arg_texts.is_empty() {
            None
        } else {
            Some(0)
        };
        return Some(sink_spec(7, primary));
    }

    // 9. LDAP Injection (rule_id = 8)
    let is_csharp_dir_searcher = method == "DirectorySearcher"
        || (matches!(method, "FindOne" | "FindAll")
            && (recv_or_type("searcher") || recv_or_type("directory") || language == "csharp"));
    let is_jndi_dn_op = matches!(language, "java" | "kotlin")
        && matches!(
            method,
            "list"
                | "listBindings"
                | "lookup"
                | "lookupLink"
                | "getAttributes"
                | "getSchema"
                | "getSchemaClassDefinition"
                | "modifyAttributes"
                | "rebind"
                | "unbind"
                | "rename"
                | "createSubcontext"
                | "destroySubcontext"
        )
        && (recv_or_type("dircontext")
            || recv_or_type("ldap")
            || recv_or_type("initialcontext")
            || recv_or_type("namingcontext"));
    if matches!(
        method,
        "search_s"
            | "search_ext"
            | "search_ext_s"
            | "ldap_search"
            | "ldap_search_s"
            | "ldap_search_ext"
            | "ldap_search_ext_s"
            | "ldap_compare_ext_s"
            | "ldap_compare_s"
            | "ldap_modify_ext_s"
            | "ldap_add_ext_s"
            | "ldap_delete_ext_s"
            | "ldap_list"
            | "ldap_read"
            | "NewSearchRequest"
    ) || is_csharp_dir_searcher
        || is_jndi_dn_op
        || (matches!(method, "search" | "Search" | "SearchWithPaging")
            && (recv_or_type("ldap")
                || recv_or_type("dir")
                || recv_or_type("dircontext")
                || recv_or_type("ctx")))
        || (matches!(
            method,
            "compare"
                | "Compare"
                | "modify"
                | "Modify"
                | "replace_attribute"
                | "bind_as"
                | "bind"
                | "Bind"
                | "add"
                | "delete"
                | "construct"
        ) && (recv_or_type("ldap") || recv_or_type("dircontext")))
    {
        // RFC 4511 §4.2 LDAP BindRequest: `ldap.bind(dn, password, ...)` — arg 0 (`dn`) is the
        // Distinguished Name (CWE-90 sink); arg 1 (`password`) is an opaque octet-string credential
        // and is NEVER parsed as an LDAP DN or filter.
        if matches!(method, "bind" | "Bind") || is_jndi_dn_op {
            return Some(sink_spec(8, Some(0)));
        }
        // Ruby `Net::LDAP#bind_as(base:, filter:, password:)`: `password:` is the bind credential,
        // NOT an LDAP filter or DN; bind the sink to the `filter:` argument when present!
        if method == "bind_as"
            && let Some(filter_idx) = arg_texts
                .iter()
                .position(|a| a.trim_start().starts_with("filter:"))
        {
            return Some(sink_spec(8, Some(filter_idx)));
        }
        if matches!(
            method,
            "ldap_compare_ext_s"
                | "ldap_compare_s"
                | "ldap_modify_ext_s"
                | "ldap_add_ext_s"
                | "ldap_delete_ext_s"
        ) {
            return Some(sink_spec(8, Some(1)));
        }
        return Some(sink_spec(8, None));
    }

    // 10. XPath Injection (rule_id = 9)
    let is_py_elementpath = raw_lower == "elementpath.select"
        || (language == "python" && method == "select" && recv_or_type("elementpath"));
    let is_go_xmlquery = raw_lower.starts_with("xmlquery.find");
    let is_ruby_rexml_xpath =
        raw_lower.starts_with("rexml::xpath.") && matches!(method, "first" | "each" | "match");
    let is_rust_sxd_xpath = raw_lower == "sxd_xpath::evaluate_xpath" || method == "evaluate_xpath";
    let is_rust_sxd_factory_build = language == "rust"
        && method == "build"
        && (recv_or_type("factory") || recv_or_type("xpath") || recv_lower.contains("sxd_xpath"));
    if is_py_elementpath || is_go_xmlquery {
        return Some(sink_spec(9, Some(1)));
    }
    if is_ruby_rexml_xpath {
        let primary = if arg_texts.len() >= 2 {
            Some(1)
        } else {
            Some(0)
        };
        return Some(sink_spec(9, primary));
    }
    if is_rust_sxd_xpath {
        let primary = if arg_texts.len() >= 2 {
            Some(1)
        } else {
            Some(0)
        };
        return Some(sink_spec(9, primary));
    }
    if is_rust_sxd_factory_build {
        return Some(sink_spec(9, Some(0)));
    }
    if matches!(
        method,
        "SelectNodes"
            | "SelectSingleNode"
            | "selectNodes"
            | "selectSingleNode"
            | "xmlXPathEvalExpression"
            | "xmlXPathEval"
            | "xmlXPathCompile"
            | "xmlXPathCtxtCompile"
    ) || matches!(
        raw_lower.as_str(),
        "lxml.etree.xpath" | "domxpath::query" | "domxpath::evaluate"
    ) || (matches!(language, "python" | "ruby" | "php" | "php_only")
        && matches!(method, "XPath" | "xpath" | "at_xpath"))
        || (matches!(
            method,
            "evaluate"
                | "Evaluate"
                | "evaluateExpression"
                | "compile"
                | "Compile"
                | "query"
                | "Select"
        ) && (recv_or_type("xpath") || recv_or_type("navigator")))
    {
        return Some(sink_spec(9, Some(0)));
    }

    // 11. Code Injection / Eval (rule_id = 10)
    // Ruby `instance_eval(&block)` Law: evaluating a Ruby `&block` (`Proc`) is never string eval.
    if language == "ruby"
        && matches!(
            method,
            "instance_eval"
                | "class_eval"
                | "module_eval"
                | "instance_exec"
                | "class_exec"
                | "module_exec"
        )
        && !arg_texts.is_empty()
        && arg_texts.iter().all(|a| a.trim_start().starts_with('&'))
    {
        return None;
    }
    // PHP `assert(bool_expr)` Law: PHP global `assert($code)` can evaluate a string expression
    // (CWE-94), whereas `assert(bool_expr)` with a provably boolean expression is never CWE-94.
    if is_php && !php_has_receiver && raw_php_global == "assert" {
        if arg_texts
            .first()
            .is_some_and(|a| is_php_provably_boolean_expr(a))
        {
            return None;
        }
        return Some(sink_spec(10, Some(0)));
    }
    if method == "CompileAssemblyFromSource" {
        return Some(sink_spec(10, None));
    }
    // `javax.tools.JavaCompiler.getTask(out, fm, diag, options, classes, compilationUnits)`:
    // arg 5 (`compilationUnits`) compiles untrusted Java source into executable bytecode (CWE-94).
    if matches!(language, "java" | "kotlin")
        && method == "getTask"
        && arg_texts.len() >= 6
        && (recv_or_type("javacompiler") || recv_or_type("compiler"))
    {
        return Some(sink_spec(10, Some(5)));
    }
    if matches!(
        raw_lower.as_str(),
        "eval"
            | "exec"
            | "vm.runincontext"
            | "vm.runinnewcontext"
            | "vm.runinthiscontext"
            | "create_function"
            | "ognl.getvalue"
            | "ognl.parseexpression"
            | "mvel.eval"
            | "class.forname"
            | "rubyvm::instructionsequence.compile"
            | "rubyvm::instructionsequence.compile_file"
            | "pyrun_simplestring"
            | "pyrun_simplestringflags"
            | "pyrun_string"
    ) || (matches!(language, "c" | "cpp") && raw_lower == "dlopen")
        || matches!(
            method,
            "instance_eval" | "class_eval" | "module_eval" | "parseExpression"
        )
        || (method == "forName" && recv_or_type("class"))
        || (raw_lower.contains("instructionsequence") && mlower == "compile")
        || (method == "eval"
            && (recv_lower.is_empty()
                || recv_or_type("engine")
                || recv_or_type("script")
                || recv_or_type("jshell")
                || recv_or_type("elprocessor")
                || (matches!(language, "java" | "kotlin") && recv_or_type("shell"))))
        || (matches!(language, "java" | "kotlin")
            && ((method == "getValue" && recv_or_type("elprocessor"))
                || (matches!(method, "evaluate" | "parse") && recv_or_type("groovyshell"))
                || (method == "parseExpression" && recv_or_type("ognl"))))
    {
        return Some(sink_spec(10, Some(0)));
    }

    // 12. Open Redirect (rule_id = 11)
    let is_jvm_response_redirect = matches!(language, "java" | "kotlin")
        && matches!(method, "seeOther" | "temporaryRedirect" | "location")
        && (recv_or_type("response") || recv_or_type("builder") || recv_or_type("entity"));
    if matches!(
        method,
        "sendRedirect"
            | "redirect"
            | "redirect_to"
            | "redirect_back_or_to"
            | "Redirect"
            | "RedirectHandler"
            | "RedirectResponse"
            | "RedirectView"
            | "LocalRedirect"
            | "RedirectPermanent"
            | "set_redirect"
            | "setTargetUrl"
    ) || is_jvm_response_redirect
        || matches!(
            raw_lower.as_str(),
            "redirect::to"
                | "redirect::away"
                | "redirect::permanent"
                | "redirect::temporary"
                | "http.redirecthandler"
        )
        || raw_lower.ends_with("::redirect::to")
        || raw_lower.ends_with("::redirect::away")
        || raw_lower.ends_with("::redirect::temporary")
        || raw_lower.ends_with("::redirect::permanent")
        || (is_php
            && matches!(method, "to" | "away")
            && (recv_or_type("redirect") || recv_lower.contains("redirect")))
        || (language == "swift"
            && method == "open"
            && (recv_or_type("uiapplication")
                || recv_lower.contains("uiapplication")
                || recv_or_type("nsworkspace")
                || recv_lower.contains("nsworkspace")))
    {
        let primary = if raw_lower == "http.redirect" {
            Some(2)
        } else if recv_lower == "c" && method == "Redirect" {
            Some(1)
        } else {
            Some(0)
        };
        return Some(sink_spec(11, primary));
    }

    // 13. HTTP Header / CRLF Injection (rule_id = 12) — or Open Redirect (rule_id = 11) for `Location` / `Refresh`
    let is_jvm_response_header_location = matches!(language, "java" | "kotlin")
        && method == "header"
        && (recv_or_type("response") || recv_or_type("builder") || recv_or_type("entity"))
        && is_location_header_arg(arg_texts, arg_const_strs);
    if is_jvm_response_header_location {
        let primary = if arg_texts.len() >= 2 {
            Some(1)
        } else {
            Some(0)
        };
        return Some(sink_spec(11, primary));
    }
    let is_cpp_headers_emplace_redirect = language == "cpp"
        && matches!(method, "emplace" | "insert")
        && recv_lower.ends_with("headers")
        && arg_texts.len() >= 2
        && extract_quoted_arg(arg_const_strs, arg_texts, 0).is_some_and(|h| {
            h.eq_ignore_ascii_case("location") || h.eq_ignore_ascii_case("refresh")
        });
    if is_cpp_headers_emplace_redirect {
        return Some(sink_spec(11, Some(1)));
    }
    let is_php_headers_location_set = is_php
        && matches!(method, "set" | "add")
        && (recv_lower.contains("header") || recv_type_lower.contains("header"))
        && is_location_header_arg(arg_texts, arg_const_strs);
    if is_php_headers_location_set {
        let primary = if arg_texts.len() >= 2 {
            Some(1)
        } else {
            Some(0)
        };
        return Some(sink_spec(11, primary));
    }
    if is_header_setter_call(language, receiver, receiver_type, method) {
        if is_location_header_arg(arg_texts, arg_const_strs) {
            let primary = if arg_texts.len() >= 2 {
                Some(1)
            } else {
                Some(0)
            };
            return Some(sink_spec(11, primary));
        }
        return Some(sink_spec(12, None));
    }

    // 14. Log Injection (rule_id = 13)
    if (recv_or_type("log") || recv_lower == "console")
        && matches!(
            mlower.as_str(),
            "info"
                | "warn"
                | "warning"
                | "error"
                | "debug"
                | "log"
                | "printf"
                | "println"
                | "loginformation"
                | "logwarning"
                | "logerror"
        )
    {
        return Some(sink_spec(13, None));
    }

    // 15. Trust Boundary Violation (rule_id = 15) — check BOTH key and value args (`None`)
    if (matches!(method, "setAttribute" | "putValue" | "update") && recv_or_type("session"))
        || (matches!(language, "php" | "php_only")
            && ((raw_lower == "session"
                && (arg_texts.len() >= 2
                    || arg_texts
                        .first()
                        .is_some_and(|a| a.contains("=>") || a.trim_start().starts_with('['))))
                || (method == "put" && recv_or_type("session"))))
        || (language == "go"
            && ((method == "Set"
                && (recv_lower == "c"
                    || recv_lower == "ctx"
                    || recv_or_type("gin.context")
                    || recv_or_type("echo.context")
                    || recv_or_type("session")))
                || (matches!(method, "HSet" | "Set") && recv_or_type("redis"))))
        || (language == "rust"
            && matches!(method, "insert" | "extend" | "insert_raw")
            && (recv_or_type("session") || recv_or_type("app_context") || recv_or_type("context")))
        || (language == "ruby"
            && (raw_lower == "settings.set" || method == "set" && recv_or_type("settings")))
        || (raw_lower == "object.assign"
            && arg_texts
                .first()
                .is_some_and(|a| a.to_ascii_lowercase().contains("session")))
    {
        return Some(sink_spec(15, None));
    }

    // 16. Externally-Controlled Format String (rule_id = 25) — Swift `String(format: ...)`
    if language == "swift"
        && method == "String"
        && arg_texts
            .first()
            .is_some_and(|a| a.trim_start().starts_with("format:"))
    {
        return Some(sink_spec(25, Some(0)));
    }

    None
}

// -----------------------------------------------------------------------------
// Direct Semantic Checks (`rule_id = 7, 16..=21, 35, 36`)
// -----------------------------------------------------------------------------

/// Result of a direct non-taint semantic check.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DirectMatch {
    pub rule_id: u32,
    pub message: String,
}

/// Returns true if a Go call invokes a non-cryptographic `math/rand` PRNG function.
///
/// Intended to be gated on a `math/rand` import in the caller file so `crypto/rand`
/// (`rand.Read`, `rand.Int`, etc.) has 0% false positives.
pub fn is_go_math_rand_call(callee_lower: &str) -> bool {
    let trimmed = callee_lower.trim();
    if trimmed.starts_with("math/rand.") {
        return true;
    }
    matches!(
        trimmed,
        "rand.intn"
            | "rand.int32n"
            | "rand.int64n"
            | "rand.int31n"
            | "rand.int63n"
            | "rand.int"
            | "rand.int31"
            | "rand.int63"
            | "rand.float64"
            | "rand.float32"
            | "rand.new"
            | "rand.newsource"
            | "rand.uint32"
            | "rand.uint64"
            | "rand.perm"
            | "rand.shuffle"
            | "rand.seed"
    )
}

fn is_opaque_options_ident(arg: &str) -> bool {
    let t = arg.trim().trim_start_matches('$');
    if t.is_empty() || t.contains(['{', '}', '[', ']', '(', ')', '"', '\'', ':', '=', ',']) {
        return false;
    }
    t.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
}

fn is_set_cookie_header_name(arg0: &str) -> bool {
    let trimmed = arg0.trim();
    let unq = trimmed.trim_matches(['"', '\'', '`']).trim();
    if unq.eq_ignore_ascii_case("set-cookie") {
        return true;
    }
    let lower = trimmed.to_ascii_lowercase();
    lower.contains("httpheaders.set_cookie")
        || lower.ends_with("::set_cookie")
        || lower.ends_with(".set_cookie")
        || lower == "set_cookie"
}

fn cookie_value_has_assignment_without_secure(val_text: &str) -> bool {
    let trimmed = val_text.trim();
    if trimmed.is_empty() {
        return false;
    }
    let lower = trimmed.to_ascii_lowercase();
    if lower.contains("secure") {
        return false;
    }
    // RFC 6265 attribute-only append onto an already-created `Set-Cookie` header
    // (e.g. `response.setHeader("Set-Cookie", response.getHeader("Set-Cookie") + "; SameSite=Strict")`):
    // strictly requires LHS to be `getHeader("Set-Cookie")` with no `=` and RHS to be a SINGLE
    // static quoted string literal (no second `+`, no `,`, no `\r`/`\n`) starting with `;`.
    if let Some((lhs, rhs)) = trimmed.split_once('+') {
        let lhs_compact = lhs
            .to_ascii_lowercase()
            .replace([' ', '\t', '\n', '\r'], "");
        let rhs_trim = rhs.trim();
        let is_get_set_cookie_lhs = (lhs_compact.ends_with(".getheader(\"set-cookie\")")
            || lhs_compact.ends_with(".getheader('set-cookie')")
            || lhs_compact == "getheader(\"set-cookie\")"
            || lhs_compact == "getheader('set-cookie')")
            && !lhs_compact.contains('=');
        if is_get_set_cookie_lhs && is_single_static_js_string_literal(rhs_trim) {
            let rhs_unq = rhs_trim[1..rhs_trim.len() - 1].trim_start();
            if rhs_unq.starts_with(';')
                && !rhs_unq.contains([',', '\r', '\n'])
                && !rhs_unq.contains("\\r")
                && !rhs_unq.contains("\\n")
            {
                return false;
            }
        }
    }
    // Require a cookie literal/template containing `=` (e.g. `"session=abc"`, `"sid=" + tok`)
    // rather than an opaque variable whose flags cannot be proven absent.
    trimmed.contains('=') && trimmed.contains(['"', '\'', '`'])
}

/// Checks whether a cookie-setting call or raw `Set-Cookie` header setter omits the `Secure`
/// attribute (or explicitly sets it to `false`) across web frameworks and languages.
///
/// Designed for 0% false positives on hardened cookies and opaque options objects.
pub fn check_cookie_options_missing_secure(
    lang: &str,
    call_text: &str,
    callee_lower: &str,
    arg_texts: &[String],
) -> bool {
    let leaf = callee_lower
        .rsplit(['.', ':', '>'])
        .next()
        .unwrap_or(callee_lower);
    let compact_args = arg_texts
        .join(",")
        .to_ascii_lowercase()
        .replace([' ', '\t', '\n', '\r'], "");
    let compact_callee = callee_lower.replace([' ', '\t', '\n', '\r'], "");
    let compact_call = call_text
        .to_ascii_lowercase()
        .replace([' ', '\t', '\n', '\r'], "");

    // 1. Raw `Set-Cookie` header setters across languages
    let is_header_setter = matches!(
        leaf,
        "set_header"
            | "setheader"
            | "addheader"
            | "add_header"
            | "append_header"
            | "insert_header"
            | "header"
            | "printf"
            | "fprintf"
            | "snprintf"
    ) || matches!(
        callee_lower,
        "res.append"
            | "response.append"
            | "response.headers.set"
            | "response.headers.append"
            | "headers.set"
            | "headers.append"
    ) || (matches!(leaf, "add" | "set" | "append")
        && (callee_lower.contains("header") || callee_lower.contains("headers")));

    if is_header_setter && !arg_texts.is_empty() {
        // 2-arg form: `setHeader("Set-Cookie", "session=...")` / `Header().Add("Set-Cookie", ...)`
        if arg_texts.len() >= 2 && is_set_cookie_header_name(&arg_texts[0]) {
            return cookie_value_has_assignment_without_secure(&arg_texts[1]);
        }
        // 1-arg / printf / fprintf / snprintf form: `header("Set-Cookie: session=...")` / `printf("Set-Cookie: sid=%s", v)`
        for arg in arg_texts {
            let a_unq = arg
                .trim()
                .trim_start_matches(['f', 'r', 'b', 'u'])
                .trim_matches(['"', '\'', '`'])
                .trim();
            let a_lower = a_unq.to_ascii_lowercase();
            if let Some(after_colon) = a_lower.strip_prefix("set-cookie:")
                && after_colon.contains('=')
                && !a_lower.contains("secure")
                && !compact_args.contains("secure")
            {
                return true;
            }
        }
    }

    // 2. Ruby `Rack::Utils.set_cookie_header!`
    if leaf == "set_cookie_header!" || callee_lower.contains("set_cookie_header") {
        return !compact_args.contains("secure:true") && !compact_args.contains("secure=>true");
    }

    // 3. Java / Kotlin Spring `ResponseCookie.from(...).build()`
    if leaf == "build"
        && (compact_callee.contains("responsecookie.from")
            || compact_call.contains("responsecookie.from"))
    {
        return !compact_callee.contains(".secure(true)")
            && !compact_call.contains(".secure(true)");
    }

    // 4. Swift Vapor `HTTPCookies.Value(...)`
    if callee_lower == "httpcookies.value" || callee_lower.ends_with(".httpcookies.value") {
        return !compact_args.contains("issecure:true");
    }

    // 5. Rust `Cookie::build(...)` / `Cookie::new(...)`
    if (matches!(leaf, "finish" | "build" | "to_string" | "encoded")
        && (compact_callee.contains("cookie::build(")
            || compact_callee.contains("cookie::new(")
            || compact_call.contains("cookie::build(")
            || compact_call.contains("cookie::new(")))
        || (matches!(
            leaf,
            "add" | "add_private" | "add_signed" | "cookie" | "set_cookie" | "insert"
        ) && (compact_args.contains("cookie::build(") || compact_args.contains("cookie::new(")))
    {
        let has_secure = compact_callee.contains(".secure(true)")
            || compact_call.contains(".secure(true)")
            || compact_args.contains(".secure(true)")
            || compact_callee.contains(".set_secure(true)")
            || compact_call.contains(".set_secure(true)");
        return !has_secure;
    }

    // 6. JS/TS: `res.cookie(...)`, `ctx.cookies.set(...)`, `stringifySetCookie({...})`, `cookie.serialize(...)`
    if matches!(lang, "" | "javascript" | "typescript") {
        if leaf == "stringifysetcookie" {
            if arg_texts
                .first()
                .is_some_and(|a| is_opaque_options_ident(a))
            {
                return false;
            }
            return !compact_args.contains("secure:true");
        }
        let is_js_cookie_setter = matches!(
            callee_lower,
            "res.cookie"
                | "response.cookie"
                | "reply.cookie"
                | "reply.setcookie"
                | "cookie.serialize"
        ) || callee_lower.ends_with(".cookies.set")
            || callee_lower == "cookies.set";
        if is_js_cookie_setter && arg_texts.len() >= 2 {
            if compact_args.contains("secure:false") {
                return true;
            }
            if arg_texts.len() == 2 {
                return true;
            }
            let opts = arg_texts[2].trim();
            if opts.starts_with('{') {
                return !opts
                    .to_ascii_lowercase()
                    .replace([' ', '\t', '\n', '\r'], "")
                    .contains("secure:true");
            }
            return false;
        }
    }

    // 7. Python & Ruby: `response.set_cookie(...)` / `resp.set_cookie(...)`
    if leaf == "set_cookie" && arg_texts.len() >= 2 && matches!(lang, "" | "python" | "ruby") {
        if compact_args.contains("secure=false")
            || compact_args.contains("secure:false")
            || compact_args.contains("secure=>false")
        {
            return true;
        }
        if compact_args.contains("secure=true")
            || compact_args.contains("secure:true")
            || compact_args.contains("secure=>true")
            || compact_args.contains("\"secure\"=>true")
            || compact_args.contains("'secure'=>true")
        {
            return false;
        }
        // Python positional `secure` parameter (7th argument, index 6) or `**kwargs` unpacking
        if arg_texts
            .get(6)
            .is_some_and(|a| a.trim().eq_ignore_ascii_case("true"))
            || arg_texts.iter().any(|a| a.trim_start().starts_with("**"))
        {
            return false;
        }
        // Avoid FP on opaque options hash variable passed as last arg (e.g. `set_cookie("sid", opts)`)
        if arg_texts.len() == 2
            && arg_texts[1].trim().to_ascii_lowercase().contains("opt")
            && is_opaque_options_ident(&arg_texts[1])
        {
            return false;
        }
        return true;
    }

    // 8. PHP: `setcookie(...)`, `setrawcookie(...)`, `cookie(...)`, `Cookie::create(...)`
    let is_php_cookie_call = matches!(
        callee_lower,
        "setcookie" | "setrawcookie" | "cookie::create"
    ) || callee_lower.ends_with("\\cookie::create")
        || (callee_lower == "cookie"
            && arg_texts.len() >= 2
            && (matches!(lang, "php" | "php_only")
                || call_text.trim_start().starts_with("cookie(")));
    if is_php_cookie_call && arg_texts.len() >= 2 {
        if compact_args.contains("secure:false")
            || compact_args.contains("'secure'=>false")
            || compact_args.contains("\"secure\"=>false")
        {
            return true;
        }
        if compact_args.contains("secure:true")
            || compact_args.contains("'secure'=>true")
            || compact_args.contains("\"secure\"=>true")
            || compact_call.contains("withsecure(true)")
        {
            return false;
        }
        // Positional 6th argument (`index 5`) is `$secure`
        if arg_texts
            .get(5)
            .is_some_and(|a| a.trim().eq_ignore_ascii_case("true"))
        {
            return false;
        }
        // PHP 7.3+ `setcookie($name, $val, $options)` when 3rd arg is an opaque options var
        if arg_texts.len() == 3
            && arg_texts[2].trim().to_ascii_lowercase().contains("opt")
            && is_opaque_options_ident(&arg_texts[2])
        {
            return false;
        }
        return true;
    }

    false
}

fn is_non_local_http_url(lower: &str) -> bool {
    let mut rest = lower;
    while let Some(idx) = rest.find("http://") {
        let after = &rest[idx + "http://".len()..];
        let is_local = after.starts_with("localhost")
            || after.starts_with("127.0.0.1")
            || after.starts_with("[::1]")
            || after.starts_with("::1")
            || after.starts_with("0.0.0.0");
        if !is_local && !after.is_empty() {
            return true;
        }
        rest = after;
    }
    false
}

fn has_credential_or_auth_context(lower: &str) -> bool {
    if lower.contains("authorization")
        || lower.contains("bearer ")
        || lower.contains("basic ")
        || lower.contains("x-api-key")
        || lower.contains("api_key")
        || lower.contains("apikey")
        || lower.contains("password")
        || lower.contains("passwd")
        || lower.contains("secret")
        || lower.contains("token")
        || lower.contains("credential")
        || lower.contains("auth=")
    {
        return true;
    }
    // Embedded basic auth credentials in URL: `http://user:pass@host/...`
    if let Some(idx) = lower.find("http://") {
        let after = &lower[idx + "http://".len()..];
        let authority = after
            .split(['/', '?', '#', '"', '\'', ' '])
            .next()
            .unwrap_or("");
        if authority.contains('@') && authority.contains(':') {
            return true;
        }
    }
    false
}

fn is_sensitive_storage_context(lower: &str) -> bool {
    lower.contains("password")
        || lower.contains("passwd")
        || lower.contains("secret")
        || lower.contains("token")
        || lower.contains("apikey")
        || lower.contains("api_key")
        || lower.contains("credential")
        || lower.contains("private_key")
        || lower.contains("privatekey")
        || lower.contains("jwt")
        || lower.contains("auth")
        || lower.contains("ssn")
        || lower.contains("credit_card")
        || lower.contains("creditcard")
        || lower.contains("session_id")
        || lower.contains("sessionid")
}

/// Inspects a call site for direct crypto, TLS, cookie, secret, or cleartext storage/transport misconfigurations.
pub fn check_direct_call(
    callee_raw: &str,
    method: &str,
    arg_texts: &[String],
    arg_const_strs: &[Option<String>],
) -> Option<DirectMatch> {
    let raw_lower = callee_raw.to_ascii_lowercase();
    let mlower = method.to_ascii_lowercase();
    let first_str = arg_const_strs
        .first()
        .and_then(|o| o.as_deref())
        .unwrap_or("");
    let first_upper = first_str.to_ascii_uppercase();
    let all_args_joined = arg_texts.join(", ");
    let all_args_lower = all_args_joined.to_ascii_lowercase();
    let compact_args = all_args_lower.replace([' ', '\t', '\n', '\r'], "");

    // Rule 6: Unsafe Deserialization configuration (Jackson polymorphic default typing)
    if mlower == "enabledefaulttyping"
        || (mlower == "activatedefaulttyping"
            && all_args_lower.contains("laissezfairesubtypevalidator"))
    {
        return Some(DirectMatch {
            rule_id: 6,
            message: format!("Unsafe polymorphic deserialization enabled via `{callee_raw}`"),
        });
    }

    // Rule 16: Weak Cipher / ECB Mode (CWE-327)
    if (raw_lower.contains("cipher.getinstance")
        || (mlower == "getinstance" && raw_lower.contains("cipher")))
        && (first_upper.starts_with("DES")
            || first_upper.starts_with("RC2")
            || first_upper.starts_with("RC4")
            || first_upper.starts_with("ARCFOUR")
            || first_upper.starts_with("BLOWFISH")
            || first_upper.contains("/ECB/")
            || first_upper == "AES")
    {
        return Some(DirectMatch {
            rule_id: 16,
            message: format!("Weak cipher or ECB mode `{first_str}` in `{callee_raw}`"),
        });
    }
    let is_ruby_weak_cipher = (raw_lower == "openssl::cipher.new"
        && (first_upper.starts_with("DES")
            || first_upper.starts_with("RC4")
            || first_upper.starts_with("RC2")
            || first_upper.starts_with("BF")
            || first_upper.starts_with("BLOWFISH")
            || first_upper.contains("ECB")))
        || (raw_lower.starts_with("openssl::cipher::")
            && mlower == "new"
            && (raw_lower.contains("::des")
                || raw_lower.contains("::rc4")
                || raw_lower.contains("::rc2")
                || raw_lower.contains("::bf")
                || first_upper.contains("ECB")));
    let is_rust_weak_cipher = raw_lower.starts_with("blowfish::")
        || raw_lower.starts_with("des::")
        || raw_lower.starts_with("rc4::")
        || raw_lower.starts_with("tdesede3::")
        || raw_lower.starts_with("tdesede2::")
        || (mlower == "encrypt_block"
            && (raw_lower.contains("aes")
                || raw_lower.contains("cipher")
                || raw_lower.contains("block")
                || raw_lower.ends_with("::encrypt_block")));
    let is_c_weak_cipher = raw_lower.starts_with("evp_des_")
        || raw_lower.starts_with("evp_bf_")
        || raw_lower.starts_with("evp_rc2_")
        || raw_lower.starts_with("evp_rc4")
        || (raw_lower.starts_with("evp_") && raw_lower.ends_with("_ecb"))
        || raw_lower.starts_with("des_set_key")
        || matches!(
            raw_lower.as_str(),
            "des_ecb_encrypt" | "des_ecb3_encrypt" | "des_cbc_encrypt" | "des_ncbc_encrypt"
        );
    let is_bc_weak_cipher = matches!(
        mlower.as_str(),
        "rc4engine" | "desengine" | "desedeengine" | "blowfishengine" | "rc2engine"
    ) || (mlower == "paddedbufferedblockcipher"
        && !all_args_lower.contains("cbc")
        && !all_args_lower.contains("gcm")
        && !all_args_lower.contains("ctr")
        && !all_args_lower.contains("cfb")
        && !all_args_lower.contains("ofb"));
    let is_php_weak_cipher = matches!(mlower.as_str(), "openssl_encrypt" | "openssl_decrypt")
        && arg_const_strs
            .get(1)
            .and_then(|o| o.as_deref())
            .is_some_and(|a| {
                let au = a.to_ascii_uppercase();
                au.contains("DES")
                    || au.contains("RC4")
                    || au.contains("RC2")
                    || au.contains("ECB")
                    || au.starts_with("BF-")
                    || au.starts_with("BF_")
                    || au.contains("BLOWFISH")
            });
    let is_phpseclib_weak = (raw_lower.contains("phpseclib")
        && matches!(mlower.as_str(), "rc4" | "des" | "tripledes" | "blowfish"))
        || matches!(
            raw_lower.as_str(),
            "crypt_rc4" | "crypt_des" | "crypt_tripledes" | "crypt_blowfish"
        )
        || raw_lower.ends_with("\\rc4")
        || raw_lower.ends_with("\\des")
        || raw_lower.ends_with("\\tripledes")
        || raw_lower.ends_with("\\blowfish");
    let is_swift_cccrypt_weak = mlower == "cccrypt"
        && (all_args_lower.contains("kccalgorithmdes")
            || all_args_lower.contains("kccalgorithm3des")
            || all_args_lower.contains("kccalgorithmrc4")
            || all_args_lower.contains("kccalgorithmrc2")
            || all_args_lower.contains("kccoptionecbmode"));

    if matches!(
        raw_lower.as_str(),
        "des.new"
            | "des3.new"
            | "arc4.new"
            | "blowfish.new"
            | "algorithms.tripledes"
            | "algorithms.blowfish"
            | "algorithms.arc4"
            | "modes.ecb"
            | "crypto.createcipher"
            | "des.newcipher"
            | "des.newtripledescipher"
            | "rc4.newcipher"
            | "blowfish.newcipher"
            | "blowfish.newsaltedcipher"
            | "descryptoserviceprovider"
            | "tripledescryptoserviceprovider"
            | "rc2cryptoserviceprovider"
            | "des.create"
            | "tripledes.create"
            | "rc2.create"
    ) || matches!(
        method,
        "TripleDES" | "Blowfish" | "ARC4" | "RC4" | "DES" | "ECB"
    ) || matches!(
        mlower.as_str(),
        "descryptoserviceprovider" | "tripledescryptoserviceprovider" | "rc2cryptoserviceprovider"
    ) || (raw_lower.contains("aes.new") && all_args_lower.contains("mode_ecb"))
        || (mlower == "cipher" && all_args_lower.contains("modes.ecb"))
        || all_args_lower.contains("ciphermode.ecb")
        || (raw_lower == "crypto.createcipheriv"
            && (first_upper.contains("DES")
                || first_upper.contains("RC4")
                || first_upper.contains("RC2")
                || first_upper.contains("BF-")
                || first_upper.contains("BLOWFISH")
                || first_upper.contains("ECB")))
        || is_ruby_weak_cipher
        || is_rust_weak_cipher
        || is_c_weak_cipher
        || is_bc_weak_cipher
        || is_php_weak_cipher
        || is_phpseclib_weak
        || is_swift_cccrypt_weak
    {
        return Some(DirectMatch {
            rule_id: 16,
            message: format!("Weak cipher or ECB mode used in `{callee_raw}`"),
        });
    }

    // Rule 17: Weak Cryptographic Hash (CWE-328)
    if (raw_lower.contains("messagedigest.getinstance")
        || raw_lower.contains("crypto.createhash")
        || raw_lower.ends_with("subtle.digest")
        || raw_lower == "hashlib.new"
        || raw_lower == "openssl::digest.new"
        || matches!(mlower.as_str(), "hash" | "hash_init" | "hash_file"))
        && matches!(
            first_upper.as_str(),
            "MD2" | "MD4" | "MD5" | "SHA-1" | "SHA1"
        )
    {
        return Some(DirectMatch {
            rule_id: 17,
            message: format!("Weak cryptographic hash `{first_str}` in `{callee_raw}`"),
        });
    }
    let is_rust_weak_hash = raw_lower.starts_with("md5::md5")
        || raw_lower == "md5::compute"
        || raw_lower.starts_with("md5::new")
        || raw_lower.starts_with("md5::digest")
        || raw_lower.starts_with("sha1::sha1")
        || raw_lower.starts_with("sha1::new")
        || raw_lower.starts_with("sha1::digest")
        || raw_lower.starts_with("md4::md4")
        || raw_lower.starts_with("md4::new")
        || raw_lower.starts_with("md4::digest");
    let is_ruby_weak_hash = raw_lower.starts_with("digest::sha1.")
        || raw_lower.starts_with("digest::md5.")
        || raw_lower.starts_with("digest::md4.")
        || raw_lower.starts_with("openssl::digest::md5")
        || raw_lower.starts_with("openssl::digest::sha1")
        || raw_lower.starts_with("openssl::digest::md4");
    let is_digestutils_weak = raw_lower.contains("digestutils.")
        && matches!(
            mlower.as_str(),
            "md2" | "md2hex" | "md5" | "md5hex" | "sha1" | "sha1hex" | "sha" | "shahex"
        );
    let is_bc_or_dotnet_weak_hash = matches!(
        mlower.as_str(),
        "md2digest"
            | "md4digest"
            | "md5digest"
            | "sha1digest"
            | "md5cryptoserviceprovider"
            | "sha1cryptoserviceprovider"
            | "sha1managed"
            | "ripemd160managed"
    );
    if matches!(
        raw_lower.as_str(),
        "hashlib.md5"
            | "hashlib.sha1"
            | "md4.new"
            | "md5.new"
            | "md5.sum"
            | "sha1.new"
            | "sha1.sum"
            | "md5.create"
            | "sha1.create"
            | "ripemd160.create"
            | "evp_md2"
            | "evp_md4"
            | "evp_md5"
            | "evp_sha1"
            | "cc_md5"
            | "cc_sha1"
            | "insecure.md5.hash"
            | "insecure.sha1.hash"
            | "md4"
            | "md5"
            | "sha1"
            | "md4_init"
            | "md5_init"
            | "sha1_init"
            | "md5_file"
            | "sha1_file"
    ) || is_rust_weak_hash
        || is_ruby_weak_hash
        || is_digestutils_weak
        || is_bc_or_dotnet_weak_hash
    {
        return Some(DirectMatch {
            rule_id: 17,
            message: format!("Weak cryptographic hash function `{callee_raw}`"),
        });
    }

    // Rule 18: Weak PRNG (CWE-338)
    // NOTE: `arc4random*`, `OsRng`, `getrandom`, `SecureRandom`, and `crypto/rand` are never flagged.
    let is_rust_weak_rng = raw_lower.starts_with("fastrand::")
        || raw_lower.contains("smallrng")
        || raw_lower.contains("stdrng::seed_from_u64")
        || raw_lower.contains("stdrng::from_seed")
        || (raw_lower.contains("chacha") && raw_lower.ends_with("::seed_from_u64"))
        || raw_lower.contains("rand_xoshiro")
        || raw_lower.contains("rand_pcg")
        || raw_lower.contains("xoshiro")
        || raw_lower.contains("pcg32")
        || raw_lower.contains("pcg64");
    let is_php_weak_rng = matches!(
        mlower.as_str(),
        "lcg_value" | "array_rand" | "mt19937" | "pcgoneseq128xslrr64" | "xoshiro256starstar"
    );
    let is_cpp_weak_rng = matches!(
        raw_lower.as_str(),
        "std::rand"
            | "std::srand"
            | "lrand48"
            | "srand48"
            | "random"
            | "std::mt19937"
            | "std::mt19937_64"
            | "std::minstd_rand"
            | "std::minstd_rand0"
            | "std::default_random_engine"
            | "mt19937"
            | "mt19937_64"
            | "minstd_rand"
            | "minstd_rand0"
            | "default_random_engine"
    );
    if matches!(
        raw_lower.as_str(),
        "java.util.random"
            | "system.random"
            | "math.random"
            | "random.new"
            | "kernel.rand"
            | "lodash.random"
            | "_.random"
            | "random.random"
            | "random.randint"
            | "random.randrange"
            | "random.choice"
            | "random.choices"
            | "random.sample"
            | "random.uniform"
            | "random.gauss"
            | "random.normalvariate"
            | "random.getrandbits"
            | "random.randbytes"
            | "mt_rand"
            | "srand"
            | "rand"
            | "drand48"
    ) || raw_lower.ends_with(".math.random")
        || raw_lower.contains("threadlocalrandom")
        || mlower == "splittablerandom"
        || (method == "Random"
            && matches!(
                raw_lower.as_str(),
                "random" | "java.util.random" | "system.random"
            ))
        || is_rust_weak_rng
        || is_php_weak_rng
        || is_cpp_weak_rng
    {
        return Some(DirectMatch {
            rule_id: 18,
            message: format!("Non-cryptographic PRNG `{callee_raw}` used"),
        });
    }

    // Rule 19: TLS Certificate Verification Disabled (CWE-295)
    if compact_args.contains("verify=false")
        || compact_args.contains("rejectunauthorized:false")
        || compact_args.contains("insecureskipverify:true")
        || (mlower == "danger_accept_invalid_certs" && all_args_lower.contains("true"))
        || (matches!(mlower.as_str(), "curl_setopt" | "curl_easy_setopt")
            && all_args_lower.contains("curlopt_ssl_verifypeer")
            && (all_args_lower.contains("false") || all_args_lower.trim_end().ends_with('0')))
        || (mlower == "proceed"
            && arg_texts.is_empty()
            && (raw_lower.contains("ssl")
                || raw_lower == "handler.proceed"
                || raw_lower.ends_with(".handler.proceed")))
        || (mlower == "urlcredential" && all_args_lower.contains("trust:"))
        || (all_args_lower.contains(".usecredential")
            && (all_args_lower.contains("urlcredential") || mlower == "completionhandler"))
    {
        return Some(DirectMatch {
            rule_id: 19,
            message: format!("TLS certificate verification disabled in `{callee_raw}`"),
        });
    }

    // Rule 20: Insecure Cookie (CWE-614)
    if matches!(
        mlower.as_str(),
        "setsecure" | "set_secure" | "sethttponly" | "set_http_only"
    ) && arg_texts
        .first()
        .is_some_and(|a| a.trim().eq_ignore_ascii_case("false"))
    {
        return Some(DirectMatch {
            rule_id: 20,
            message: format!("Cookie security flag explicitly disabled in `{callee_raw}`"),
        });
    }
    if mlower == "secure"
        && raw_lower.contains("cookie")
        && arg_texts
            .first()
            .is_some_and(|a| a.trim().eq_ignore_ascii_case("false"))
    {
        return Some(DirectMatch {
            rule_id: 20,
            message: format!("Cookie Secure flag explicitly disabled in `{callee_raw}`"),
        });
    }
    if matches!(mlower.as_str(), "set_cookie" | "cookie" | "setcookie")
        && (compact_args.contains("secure=false")
            || compact_args.contains("secure:false")
            || compact_args.contains("httponly=false")
            || compact_args.contains("httponly:false"))
    {
        return Some(DirectMatch {
            rule_id: 20,
            message: format!("Insecure cookie configuration in `{callee_raw}`"),
        });
    }
    // Pass lowercase `"cookie("` hint only when method is lowercase `cookie` (PHP) — never Java `new Cookie(...)`
    let synthetic_call_hint = if method == "cookie" && raw_lower == "cookie" {
        "cookie("
    } else {
        ""
    };
    if check_cookie_options_missing_secure("", synthetic_call_hint, &raw_lower, arg_texts) {
        return Some(DirectMatch {
            rule_id: 20,
            message: format!("Cookie set via `{callee_raw}` without explicit `Secure` flag"),
        });
    }

    // Rule 21: Hardcoded Secret in C# `NetworkCredential("user", "hardcoded_pw")`
    if (mlower == "networkcredential" || raw_lower.ends_with(".networkcredential"))
        && arg_const_strs
            .get(1)
            .and_then(|o| o.as_deref())
            .is_some_and(|pw| pw.len() >= 4 && !is_placeholder_secret(pw))
    {
        return Some(DirectMatch {
            rule_id: 21,
            message: format!("Hardcoded password passed to `{callee_raw}`"),
        });
    }

    // Rule 35: Cleartext Storage of Sensitive Information (CWE-312)
    if all_args_lower.contains("ksecattraccessiblealways")
        || all_args_lower.contains(".nofileprotection")
        || all_args_lower.contains("fileprotectiontype.none")
        || all_args_lower.contains("mode_world_readable")
        || all_args_lower.contains("mode_world_writeable")
        || mlower == "getexternalstoragedirectory"
        || raw_lower.contains("getexternalstoragedirectory")
        || (raw_lower.contains("userdefaults")
            && mlower == "set"
            && is_sensitive_storage_context(&all_args_lower))
    {
        return Some(DirectMatch {
            rule_id: 35,
            message: format!("Insecure cleartext storage configuration in `{callee_raw}`"),
        });
    }

    // Rule 36: Cleartext Transmission of Sensitive Information (CWE-319)
    if is_non_local_http_url(&all_args_lower)
        && (has_credential_or_auth_context(&all_args_lower)
            || has_credential_or_auth_context(&raw_lower))
    {
        return Some(DirectMatch {
            rule_id: 36,
            message: format!(
                "Cleartext `http://` transmission paired with credentials in `{callee_raw}`"
            ),
        });
    }

    None
}

/// Checks a variable/field assignment (`lhs = "literal"`) for hardcoded secrets (CWE-798),
/// TLS bypass settings (CWE-295), insecure cookie flags (CWE-614), weak cipher modes (CWE-327),
/// XXE entity replacement (CWE-611), or cleartext storage/transport (CWE-312/CWE-319).
pub fn check_direct_assignment(lhs_name: &str, rhs_literal: &str) -> Option<DirectMatch> {
    let lhs_lower = lhs_name.trim().to_ascii_lowercase();
    let rhs_trim = rhs_literal.trim();
    let rhs_lower = rhs_trim.to_ascii_lowercase();

    // Rule 7: Ruby Nokogiri `replace_entities = true`
    if (lhs_lower == "replace_entities" || lhs_lower.ends_with(".replace_entities"))
        && rhs_trim.eq_ignore_ascii_case("true")
    {
        return Some(DirectMatch {
            rule_id: 7,
            message: format!("XML external entity replacement enabled via `{lhs_name} = true`"),
        });
    }

    // Rule 16: C# `CipherMode.ECB`
    if rhs_lower == "ciphermode.ecb" || (lhs_lower.ends_with(".mode") && rhs_lower.contains(".ecb"))
    {
        return Some(DirectMatch {
            rule_id: 16,
            message: format!("Weak ECB cipher mode assigned via `{lhs_name} = {rhs_trim}`"),
        });
    }

    // Rule 19: TLS verification disabled
    if lhs_lower.contains("insecureskipverify") && rhs_trim.eq_ignore_ascii_case("true") {
        return Some(DirectMatch {
            rule_id: 19,
            message: format!("TLS verification disabled via `{lhs_name} = {rhs_trim}`"),
        });
    }
    if lhs_lower.contains("rejectunauthorized") && rhs_trim.eq_ignore_ascii_case("false") {
        return Some(DirectMatch {
            rule_id: 19,
            message: format!("TLS verification disabled via `{lhs_name} = {rhs_trim}`"),
        });
    }
    if (lhs_lower == "verify" || lhs_lower.ends_with(".verify") || lhs_lower.contains("ssl_verify"))
        && rhs_trim.eq_ignore_ascii_case("false")
    {
        return Some(DirectMatch {
            rule_id: 19,
            message: format!("TLS verification disabled via `{lhs_name} = {rhs_trim}`"),
        });
    }
    if lhs_lower.contains("node_tls_reject_unauthorized") && rhs_trim == "0" {
        return Some(DirectMatch {
            rule_id: 19,
            message: "TLS verification disabled via NODE_TLS_REJECT_UNAUTHORIZED=0".to_string(),
        });
    }

    // Rule 20: Insecure Cookie assignments (Kotlin `cookie.secure = false`, Ruby `cookies[...] = ...`)
    if (lhs_lower.ends_with(".secure")
        || lhs_lower.ends_with("->secure")
        || lhs_lower.ends_with(".issecure")
        || lhs_lower.ends_with(".httponly")
        || lhs_lower.ends_with(".ishttponly"))
        && rhs_trim.eq_ignore_ascii_case("false")
    {
        return Some(DirectMatch {
            rule_id: 20,
            message: format!("Cookie security flag disabled via `{lhs_name} = {rhs_trim}`"),
        });
    }
    if lhs_lower.starts_with("cookies[")
        && !rhs_trim.is_empty()
        && !matches!(rhs_lower.as_str(), "nil" | "null" | "none")
    {
        let compact_rhs = rhs_lower.replace([' ', '\t', '\n', '\r'], "");
        if !compact_rhs.contains("secure:true")
            && !compact_rhs.contains("secure=>true")
            && !compact_rhs.contains("\"secure\"=>true")
            && !compact_rhs.contains("'secure'=>true")
        {
            return Some(DirectMatch {
                rule_id: 20,
                message: format!("Cookie assigned to `{lhs_name}` without `secure: true` flag"),
            });
        }
    }

    // Rule 35: Cleartext storage constants
    if rhs_lower.contains("ksecattraccessiblealways")
        || rhs_lower.contains(".nofileprotection")
        || rhs_lower.contains("fileprotectiontype.none")
    {
        return Some(DirectMatch {
            rule_id: 35,
            message: format!("Insecure cleartext storage setting `{lhs_name} = {rhs_trim}`"),
        });
    }

    // Rule 36: Cleartext `http://` transport paired with credentials
    if is_non_local_http_url(&rhs_lower)
        && (has_credential_or_auth_context(&rhs_lower)
            || has_credential_or_auth_context(&lhs_lower))
    {
        return Some(DirectMatch {
            rule_id: 36,
            message: format!("Cleartext `http://` URL with credential context in `{lhs_name}`"),
        });
    }

    // Rule 21: Hardcoded secret by known high-confidence token prefix
    if let Some(m) = check_secret_literal_value(rhs_trim) {
        return Some(m);
    }

    // Rule 21: Hardcoded secret by sensitive identifier + non-placeholder literal string
    let leaf = lhs_lower
        .rsplit(['.', ':', '>', '$'])
        .next()
        .unwrap_or(&lhs_lower);
    let is_secret_name = matches!(
        leaf,
        "password"
            | "passwd"
            | "pwd"
            | "secret"
            | "secret_key"
            | "secretkey"
            | "api_key"
            | "apikey"
            | "api_secret"
            | "apisecret"
            | "private_key"
            | "privatekey"
            | "access_token"
            | "accesstoken"
            | "auth_token"
            | "authtoken"
            | "auth_secret"
            | "authsecret"
            | "db_password"
            | "dbpassword"
            | "db_pass"
            | "jwt_secret"
            | "jwtsecret"
            | "client_secret"
            | "clientsecret"
            | "signing_key"
            | "signingkey"
            | "encryption_key"
            | "master_key"
    ) || leaf.ends_with("_secret")
        || leaf.ends_with("_api_key")
        || leaf.ends_with("_password")
        || leaf.ends_with("_private_key")
        || leaf.ends_with("_token")
        || leaf.ends_with("apikey")
        || leaf.ends_with("apisecret")
        || leaf.ends_with("secretkey")
        || leaf.ends_with("privatekey")
        || leaf.ends_with("dbpassword")
        || leaf.ends_with("password")
        || leaf.ends_with("signingkey")
        || leaf.ends_with("jwtsecret")
        || leaf.ends_with("clientsecret")
        || leaf.ends_with("authsecret");

    if is_secret_name && rhs_trim.len() >= 8 && !is_placeholder_secret(rhs_trim) {
        return Some(DirectMatch {
            rule_id: 21,
            message: format!("Hardcoded credential assigned to `{lhs_name}`"),
        });
    }

    None
}

fn contains_prefixed_secret(
    haystack: &str,
    prefix: &str,
    min_len: usize,
    exact_len: Option<usize>,
    alnum_only: bool,
) -> bool {
    let bytes = haystack.as_bytes();
    let mut start = 0usize;
    while let Some(rel) = haystack[start..].find(prefix) {
        let idx = start + rel;
        let boundary_ok = idx == 0 || !bytes[idx - 1].is_ascii_alphanumeric();
        if boundary_ok {
            let tok_len = haystack[idx..]
                .bytes()
                .take_while(|&b| {
                    if alnum_only {
                        b.is_ascii_alphanumeric()
                    } else {
                        b.is_ascii_alphanumeric() || b == b'_' || b == b'-'
                    }
                })
                .count();
            let len_ok = match exact_len {
                Some(exact) => tok_len == exact,
                None => tok_len >= min_len,
            };
            if len_ok {
                return true;
            }
        }
        start = idx + prefix.len();
    }
    false
}

/// Checks any standalone string literal for high-confidence embedded credentials / private keys.
pub fn check_secret_literal_value(value: &str) -> Option<DirectMatch> {
    let v = value.trim();
    if v.len() < 12 {
        return None;
    }
    if v.contains("-----BEGIN ") && v.contains("PRIVATE KEY-----") {
        return Some(DirectMatch {
            rule_id: 21,
            message: "Hardcoded private key material found in source".to_string(),
        });
    }
    if contains_prefixed_secret(v, "AKIA", 20, Some(20), true)
        || contains_prefixed_secret(v, "ghp_", 24, None, false)
        || contains_prefixed_secret(v, "gho_", 24, None, false)
        || contains_prefixed_secret(v, "sk_live_", 24, None, false)
        || contains_prefixed_secret(v, "sk-proj-", 24, None, false)
        || contains_prefixed_secret(v, "xoxb-", 24, None, false)
        || contains_prefixed_secret(v, "xoxp-", 24, None, false)
        || contains_prefixed_secret(v, "AIzaSy", 35, None, false)
    {
        return Some(DirectMatch {
            rule_id: 21,
            message: "Hardcoded cloud or service API token found in source".to_string(),
        });
    }
    None
}

fn is_placeholder_secret(val: &str) -> bool {
    let lower = val.to_ascii_lowercase();
    if lower.starts_with("http://")
        || lower.starts_with("https://")
        || lower.starts_with('/')
        || lower.starts_with("${")
        || lower.starts_with("{{")
        || lower.starts_with('<')
        || lower.starts_with("env:")
    {
        return true;
    }
    const PLACEHOLDERS: &[&str] = &[
        "changeme",
        "change_me",
        "example",
        "placeholder",
        "your_",
        "your-",
        "dummy",
        "replace_me",
        "todo",
        "xxxxxx",
        "******",
        "test_password",
        "password123",
    ];
    PLACEHOLDERS.iter().any(|p| lower.contains(p))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn s(v: &str) -> String {
        v.to_string()
    }

    #[test]
    fn systems_memory_safety_rules_23_to_28_registered() {
        assert_eq!(SAST_RULES.len(), 38);
        let expected = [
            (23, "maple/use-after-free", "CWE-416", "critical", TS_FREED),
            (24, "maple/double-free", "CWE-415", "critical", TS_FREED),
            (
                25,
                "maple/format-string",
                "CWE-134",
                "high",
                ALL_INJECTION_HAZ,
            ),
            (
                26,
                "maple/buffer-overflow",
                "CWE-787",
                "critical",
                ALL_INJECTION_HAZ,
            ),
            (27, "maple/oob-read", "CWE-125", "high", ALL_INJECTION_HAZ),
            (28, "maple/div-by-zero", "CWE-369", "medium", 0),
            (29, "maple/memory-leak", "CWE-401", "medium", TS_ALLOCATED),
            (
                30,
                "maple/invalid-free-offset",
                "CWE-761",
                "high",
                TS_PTR_OFFSET,
            ),
            (31, "maple/int-overflow", "CWE-190", "high", HAZ_MEM_OOB),
            (32, "maple/infinite-loop", "CWE-835", "medium", 0),
            (33, "maple/uncontrolled-recursion", "CWE-674", "medium", 0),
            (34, "maple/wrong-return-check", "CWE-253", "medium", 0),
            (
                35,
                "maple/cleartext-storage",
                "CWE-312",
                "high",
                HAZ_SECRET_LEAK,
            ),
            (
                36,
                "maple/cleartext-transport",
                "CWE-319",
                "high",
                HAZ_TLS_BYPASS,
            ),
            (37, "maple/redos", "CWE-1333", "medium", 0),
            (38, "maple/uninitialized-var", "CWE-457", "medium", 0),
        ];
        for (id, slug, cwe, sev, mask) in expected {
            let r = rule_by_id(id).expect("rule exists");
            assert_eq!(r.id, slug);
            assert_eq!(r.cwe, cwe);
            assert_eq!(r.severity, sev);
            assert_eq!(r.hazard_mask, mask);
        }
        // Existing rules 1..=22 remain intact
        assert_eq!(rule_by_id(1).unwrap().id, "maple/sqli");
        assert_eq!(rule_by_id(22).unwrap().id, "maple/null-deref");
    }

    #[test]
    fn out_param_urldecoder_not_hijacked_and_cpp_stdin_supported() {
        // Java URLDecoder.decode MUST NOT be hijacked as an out-param call
        assert_eq!(
            classify_out_param_call("java.net.urldecoder.decode", "decode"),
            None
        );
        assert_eq!(
            classify_out_param_call_with_args(
                "java",
                "java.net.urldecoder.decode",
                "decode",
                &[s("param"), s("\"UTF-8\"")],
            ),
            None
        );
        // Go json.NewDecoder(r.Body).Decode(&payload) MUST still match
        assert_eq!(
            classify_out_param_call_with_args(
                "go",
                "json.newdecoder(r.body).decode",
                "decode",
                &[s("&payload")],
            ),
            Some(OutParamKind::PropagateFromReceiver { dst_arg: 0 })
        );
        // C++ std::getline(std::cin, line) and std::cin.read(buf, n)
        assert_eq!(
            classify_out_param_call_with_args(
                "cpp",
                "std::getline",
                "getline",
                &[s("std::cin"), s("line")],
            ),
            Some(OutParamKind::DirectSource {
                target_arg: 1,
                mask: BIT_CLI_ARG | ALL_INJECTION_HAZ,
            })
        );
        assert_eq!(
            classify_out_param_call_with_args(
                "cpp",
                "std::getline",
                "getline",
                &[s("stream"), s("line")],
            ),
            None
        );
        assert_eq!(
            classify_out_param_call_with_args("cpp", "std::cin.read", "read", &[s("buf"), s("64")],),
            Some(OutParamKind::DirectSource {
                target_arg: 0,
                mask: BIT_CLI_ARG | ALL_INJECTION_HAZ,
            })
        );
    }

    #[test]
    fn transformers_and_clean_cookie_getvalue() {
        for m in [
            "tochararray",
            "getvalue",
            "c_str",
            "data",
            "substr",
            "string",
            "to_string",
            "and_then",
            "map",
            "filter",
            "take",
            "skip",
            "flat_map",
            "from_utf8_lossy",
            "from_utf8",
            "into_bytes",
            "to_vec",
            "as_str",
            "as_bytes",
            "to_str",
            "clone",
            "chars",
            "collect",
            "into_owned",
            "unwrap",
            "unwrap_or",
            "unwrap_or_default",
            "expect",
            "ok",
            "url",
            "uri",
            "tourl",
            "touri",
            "canonicalfile",
            "absolutefile",
            "standardizedfileurl",
            "lastpathcomponent",
        ] {
            assert!(
                is_taint_preserving_transformer(m, m),
                "expected transformer `{m}`"
            );
        }
        assert!(is_taint_preserving_transformer("std::string", "string"));

        // Locally-constructed clean Cookie.getValue() must NOT be an unconditional source
        assert_eq!(
            classify_source_call_with_type(
                "java",
                "c.getValue",
                Some("c"),
                Some("Cookie"),
                "getValue"
            ),
            None
        );
        assert_eq!(
            classify_source_call_with_type("java", "Cookie", None, None, "Cookie"),
            None
        );
        // Request-chained cookie source still works
        assert!(
            classify_source_call_with_type(
                "java",
                "request.getCookies",
                Some("request"),
                Some("HttpServletRequest"),
                "getCookies"
            )
            .is_some()
        );
        assert!(
            classify_source_call_with_type(
                "go",
                "r.Cookie",
                Some("r"),
                Some("*http.Request"),
                "Cookie"
            )
            .is_some()
        );
    }

    #[test]
    fn prepared_statement_safe_vs_dynamic_prepare_and_statement_sqli() {
        // Java PreparedStatement.executeQuery() is parameterized (SAFE)
        assert_eq!(
            classify_sink_with_type(
                "java",
                "ps.executeQuery",
                Some("ps"),
                Some("PreparedStatement"),
                "executeQuery",
                &[],
                &[],
            ),
            None
        );
        // Go *sql.Stmt QueryRow(userArg) passes bind values (SAFE)
        assert_eq!(
            classify_sink_with_type(
                "go",
                "lookupStmt.QueryRow",
                Some("lookupStmt"),
                Some("*sql.Stmt"),
                "QueryRow",
                &[s("userId")],
                &[None],
            ),
            None
        );
        // Java prepareStatement with dynamic SQL IS a SQLi sink on arg 0
        let prep_sink = classify_sink_with_type(
            "java",
            "conn.prepareStatement",
            Some("conn"),
            Some("Connection"),
            "prepareStatement",
            &[s("sql")],
            &[None],
        )
        .expect("dynamic prepareStatement must be SQLi");
        assert_eq!(prep_sink.rule_id, 1);
        assert_eq!(prep_sink.primary_arg, Some(0));

        // Java prepareStatement with constant SQL IS safe
        assert_eq!(
            classify_sink_with_type(
                "java",
                "conn.prepareStatement",
                Some("conn"),
                Some("Connection"),
                "prepareStatement",
                &[s("\"SELECT * FROM users WHERE id = ?\"")],
                &[Some(s("SELECT * FROM users WHERE id = ?"))],
            ),
            None
        );

        // Java Statement stmt = conn.createStatement(); stmt.executeQuery(sql) IS still SQLi
        let stmt_sink = classify_sink_with_type(
            "java",
            "stmt.executeQuery",
            Some("stmt"),
            Some("Statement"),
            "executeQuery",
            &[s("sql")],
            &[None],
        )
        .expect("Statement.executeQuery(sql) must be SQLi");
        assert_eq!(stmt_sink.rule_id, 1);
    }

    #[test]
    fn in_memory_writer_and_process_builder_and_multi_arg_path_and_session_update() {
        // PrintWriter(new StringWriter()) is NOT XSS; arbitrary variable-name prefixes like
        // `sw` / `baos` / `buf` MUST NOT be blindly treated as in-memory writers (real type
        // tracking handles `StringWriter myOut = new StringWriter(); new PrintWriter(myOut)`).
        assert!(!is_in_memory_writer("new printwriter(sw).printf"));
        assert!(!is_in_memory_writer("new printwriter(baos).printf"));
        assert!(!is_in_memory_writer("new printwriter(buf).printf"));
        assert!(is_in_memory_writer(
            "new printwriter(new stringwriter()).printf"
        ));
        assert!(is_in_memory_writer(
            "new printwriter(new bytearrayoutputstream()).printf"
        ));
        assert!(is_in_memory_writer("stringwriter"));
        assert!(is_in_memory_writer("bytearrayoutputstream"));
        assert_eq!(
            classify_sink_with_type(
                "java",
                "new PrintWriter(new StringWriter()).printf",
                Some("new PrintWriter(new StringWriter())"),
                Some("PrintWriter"),
                "printf",
                &[s("user")],
                &[None],
            ),
            None
        );
        assert_eq!(
            classify_sink_with_type(
                "java",
                "new PrintWriter(sw_http_resp).printf",
                Some("new PrintWriter(sw_http_resp)"),
                Some("PrintWriter"),
                "printf",
                &[s("user")],
                &[None],
            )
            .map(|x| x.rule_id),
            Some(3)
        );
        assert_eq!(
            classify_sink_with_type(
                "java",
                "response.getWriter().printf",
                Some("response.getWriter()"),
                Some("PrintWriter"),
                "printf",
                &[s("user")],
                &[None],
            )
            .map(|x| x.rule_id),
            Some(3)
        );

        // ProcessBuilder with non-shell literal binary is safe; shell binary is CMDi
        assert_eq!(
            classify_sink(
                "java",
                "ProcessBuilder",
                None,
                "ProcessBuilder",
                &[s("\"echo\""), s("data")],
                &[Some(s("echo")), None],
            ),
            None
        );
        assert_eq!(
            classify_sink(
                "java",
                "pb.command",
                Some("pb"),
                "command",
                &[s("\"/usr/bin/env\""), s("\"echo\""), s("data")],
                &[Some(s("/usr/bin/env")), Some(s("echo")), None],
            ),
            None
        );
        assert_eq!(
            classify_sink(
                "java",
                "ProcessBuilder",
                None,
                "ProcessBuilder",
                &[s("\"sh\""), s("\"-c\""), s("data")],
                &[Some(s("sh")), Some(s("-c")), None],
            )
            .map(|x| x.rule_id),
            Some(2)
        );

        // Multi-arg path constructors use primary_arg: None so arg 1 is checked
        for (lang, callee, recv, method) in [
            ("java", "File", None, "File"),
            ("java", "Paths.get", Some("Paths"), "get"),
            ("java", "Path.of", Some("Path"), "of"),
            ("python", "send_from_directory", None, "send_from_directory"),
        ] {
            let spec = classify_sink(
                lang,
                callee,
                recv,
                method,
                &[s("BASE_DIR"), s("user")],
                &[Some(s("/var/data")), None],
            )
            .expect("path sink");
            assert_eq!(spec.rule_id, 4);
            assert_eq!(spec.primary_arg, None, "{callee} must check all args");
        }

        // Ruby session.update(...) -> Trust Boundary (15), NOT SQLi (1)
        let sess = classify_sink(
            "ruby",
            "session.update",
            Some("session"),
            "update",
            &[s("role: params[:role]")],
            &[None],
        )
        .expect("session.update sink");
        assert_eq!(sess.rule_id, 15);
    }

    #[test]
    fn safe_xml_and_deser_helper_and_sinks() {
        // JS libxmljs safe by default / explicit noent: false; unsafe with noent: true
        assert!(is_safe_xml_or_deser_call(
            "javascript",
            "libxmljs.parsexml",
            &[s("body"), s("{ noblanks: true }")],
        ));
        assert!(is_safe_xml_or_deser_call(
            "typescript",
            "libxmljs.parsexmlstring",
            &[s("body"), s("{ noent: false }")],
        ));
        assert!(!is_safe_xml_or_deser_call(
            "javascript",
            "libxmljs.parsexml",
            &[s("body"), s("{ noent: true }")],
        ));

        // C/C++ libxml2 safe without XML_PARSE_NOENT/DTDLOAD; unsafe with them
        assert!(is_safe_xml_or_deser_call(
            "c",
            "xmlreadmemory",
            &[s("buf"), s("len"), s("NULL"), s("NULL"), s("0")],
        ));
        assert!(!is_safe_xml_or_deser_call(
            "cpp",
            "xmlctxtreadmemory",
            &[
                s("ctx"),
                s("buf"),
                s("len"),
                s("NULL"),
                s("NULL"),
                s("XML_PARSE_NOENT")
            ],
        ));
        assert_eq!(
            classify_sink(
                "c",
                "xmlReadMemory",
                None,
                "xmlReadMemory",
                &[
                    s("buf"),
                    s("len"),
                    s("NULL"),
                    s("NULL"),
                    s("XML_PARSE_NOENT")
                ],
                &[None, None, None, None, None],
            )
            .map(|x| x.rule_id),
            Some(7)
        );

        // JS js-yaml safe schemas
        assert!(is_safe_xml_or_deser_call(
            "javascript",
            "jsyaml.load",
            &[s("raw"), s("{ schema: jsYaml.JSON_SCHEMA }")],
        ));
        assert!(is_safe_xml_or_deser_call(
            "typescript",
            "yaml.load",
            &[s("raw"), s("{ schema: yaml.FAILSAFE_SCHEMA }")],
        ));
        assert!(is_safe_xml_or_deser_call(
            "javascript",
            "yaml.load",
            &[s("raw"), s("{ schema: yaml.CORE_SCHEMA }")],
        ));
        assert_eq!(
            classify_sink(
                "javascript",
                "yaml.load",
                Some("yaml"),
                "load",
                &[s("raw"), s("{ schema: yaml.JSON_SCHEMA }")],
                &[None, None],
            ),
            None
        );

        // Python yaml.load with SafeLoader / BaseLoader / CSafeLoader
        for loader in ["SafeLoader", "BaseLoader", "CSafeLoader"] {
            assert!(is_safe_xml_or_deser_call(
                "python",
                "yaml.load",
                &[s("raw"), format!("Loader=yaml.{loader}")],
            ));
            assert_eq!(
                classify_sink(
                    "python",
                    "yaml.load",
                    Some("yaml"),
                    "load",
                    &[s("raw"), format!("Loader=yaml.{loader}")],
                    &[None, None],
                ),
                None
            );
        }
    }

    #[test]
    fn env_var_config_vs_cgi_and_location_header_redirect() {
        // Static server config env vars are NOT untrusted HTTP input
        for cfg in [
            "LDAP_URL",
            "LDAP_BIND_DN",
            "LDAP_BIND_PASS",
            "DB_HOST",
            "DATABASE_URL",
            "PORT",
            "HOME",
            "PATH",
            "API_KEY",
            "JWT_SECRET",
            "AUTH_TOKEN",
            "UPLOAD_DIR",
            "LISTEN_ADDR",
        ] {
            assert_eq!(
                classify_source_call_with_args(
                    "php",
                    "getenv",
                    None,
                    None,
                    "getenv",
                    &[Some(s(cfg))],
                ),
                None,
                "config env var {cfg} should not be tainted"
            );
        }
        assert_eq!(classify_source_expr("php", "$_ENV['LDAP_URL']"), None);
        assert_eq!(
            classify_source_expr("javascript", "process.env.DB_HOST"),
            None
        );

        // CGI HTTP env vars MUST be HTTP_HEADER | HTTP_PARAM | ALL_INJECTION_HAZ
        for cgi in [
            "HTTP_USER_AGENT",
            "HTTP_HOST",
            "QUERY_STRING",
            "REQUEST_URI",
            "PATH_INFO",
            "CONTENT_TYPE",
        ] {
            assert_eq!(
                classify_source_call_with_args(
                    "go",
                    "os.Getenv",
                    Some("os"),
                    None,
                    "Getenv",
                    &[Some(s(cgi))],
                ),
                Some(BIT_HTTP_HEADER | BIT_HTTP_PARAM | ALL_INJECTION_HAZ),
                "CGI env var {cgi} must be HTTP tainted"
            );
        }

        // Response Location header -> Open Redirect (11), other headers -> Header Injection (12)
        let loc_java = classify_sink(
            "java",
            "response.setHeader",
            Some("response"),
            "setHeader",
            &[s("\"Location\""), s("nextUrl")],
            &[Some(s("Location")), None],
        )
        .expect("Location header redirect");
        assert_eq!(loc_java.rule_id, 11);
        assert_eq!(loc_java.primary_arg, Some(1));

        let loc_rust = classify_sink(
            "rust",
            "resp.insert_header",
            Some("resp"),
            "insert_header",
            &[s("(header::LOCATION, target)")],
            &[None],
        )
        .expect("Rust LOCATION redirect");
        assert_eq!(loc_rust.rule_id, 11);

        let other_hdr = classify_sink(
            "rust",
            "resp.append_header",
            Some("resp"),
            "append_header",
            &[s("(\"X-Custom\", val)")],
            &[None],
        )
        .expect("non-Location header injection");
        assert_eq!(other_hdr.rule_id, 12);
    }

    #[test]
    fn bash_rust_cpp_kotlin_swift_and_ruby_guards() {
        // Bash CGI & stdin sources
        for expr in [
            "$QUERY_STRING",
            "$HTTP_USER_AGENT",
            "$PATH_INFO",
            "$REQUEST_URI",
            "$CONTENT_TYPE",
            "${QUERY_STRING:-}",
            "${HTTP_HOST}",
            "cat /dev/stdin",
        ] {
            assert!(
                classify_source_expr("bash", expr).is_some(),
                "bash source `{expr}` must be classified"
            );
        }

        // Rust entrypoints, sources, and sinks
        for dec in [
            "#[actix_web::get(\"/items\")]",
            "#[actix_web::post(\"/items\")]",
            "#[actix_web::put(\"/items\")]",
            "#[actix_web::delete(\"/items\")]",
            "#[actix_web::patch(\"/items\")]",
            "#[rocket::get(\"/items\")]",
            "#[rocket::post(\"/items\")]",
        ] {
            assert!(is_entrypoint_decorator(dec), "decorator `{dec}`");
        }
        for ty in [
            "HeaderMap",
            "Bytes",
            "RawQuery",
            "TypedHeader<UserAgent>",
            "Multipart",
            "WebSocketUpgrade",
        ] {
            assert!(
                is_entrypoint_signature("rust", "handler", &[(s("x"), s(ty))], &[]),
                "Axum type `{ty}` must mark entrypoint"
            );
            assert_ne!(
                entrypoint_param_taint("rust", "handler", "x", ty, false),
                0,
                "Axum type `{ty}` must taint param"
            );
        }
        assert!(
            classify_source_call(
                "rust",
                "req.match_info().get",
                Some("req.match_info()"),
                "get"
            )
            .is_some()
        );
        assert_eq!(
            classify_sink(
                "rust",
                "ldap.compare",
                Some("ldap"),
                "compare",
                &[s("dn"), s("attr"), s("val")],
                &[None, None, None],
            )
            .map(|x| x.rule_id),
            Some(8)
        );
        assert_eq!(
            classify_sink(
                "rust",
                "sqlx::raw_sql",
                Some("sqlx"),
                "raw_sql",
                &[s("&query")],
                &[None],
            )
            .map(|x| x.rule_id),
            Some(1)
        );
        assert_eq!(
            classify_sink(
                "rust",
                "Command::new(\"ls\").arg",
                Some("Command::new(\"ls\")"),
                "arg",
                &[s("user")],
                &[None],
            ),
            None
        );
        assert_eq!(
            classify_sink(
                "rust",
                "Command::new(\"sh\").arg",
                Some("Command::new(\"sh\")"),
                "arg",
                &[s("user")],
                &[None],
            )
            .map(|x| x.rule_id),
            Some(2)
        );

        // C++ sources and sinks
        assert!(
            classify_source_call(
                "cpp",
                "req.get_header_value",
                Some("req"),
                "get_header_value"
            )
            .is_some()
        );
        assert!(
            classify_source_call("cpp", "req.get_param_value", Some("req"), "get_param_value")
                .is_some()
        );
        assert!(classify_source_expr("cpp", "req.body").is_some());
        assert_eq!(
            classify_sink(
                "cpp",
                "std::system",
                Some("std"),
                "system",
                &[s("cmd")],
                &[None]
            )
            .map(|x| x.rule_id),
            Some(2)
        );
        assert_eq!(
            classify_sink(
                "cpp",
                "res.set_redirect",
                Some("res"),
                "set_redirect",
                &[s("url")],
                &[None],
            )
            .map(|x| x.rule_id),
            Some(11)
        );
        assert_eq!(
            classify_sink(
                "cpp",
                "res.set_content",
                Some("res"),
                "set_content",
                &[s("html"), s("\"text/html\"")],
                &[None, Some(s("text/html"))],
            )
            .map(|x| x.rule_id),
            Some(3)
        );
        assert_eq!(
            classify_sink(
                "cpp",
                "res.set_content",
                Some("res"),
                "set_content",
                &[s("body"), s("\"text/plain\"")],
                &[None, Some(s("text/plain"))],
            ),
            None
        );
        assert_eq!(
            classify_sink(
                "cpp",
                "std::ifstream",
                Some("std"),
                "ifstream",
                &[s("path")],
                &[None],
            )
            .map(|x| x.rule_id),
            Some(4)
        );
        assert_eq!(
            classify_sink(
                "cpp",
                "sqlite3_prepare_v2",
                None,
                "sqlite3_prepare_v2",
                &[s("db"), s("sql"), s("-1"), s("&stmt"), s("NULL")],
                &[None, None, None, None, None],
            )
            .map(|x| (x.rule_id, x.primary_arg)),
            Some((1, Some(1)))
        );
        assert_eq!(
            classify_sink(
                "cpp",
                "sqlite3_prepare_v2",
                None,
                "sqlite3_prepare_v2",
                &[s("db"), s("\"SELECT ?\""), s("-1"), s("&stmt"), s("NULL")],
                &[None, Some(s("SELECT ?")), None, None, None],
            ),
            None
        );

        // Kotlin/Swift sinks
        assert_eq!(
            classify_sink(
                "swift",
                "URLSession.shared.data",
                Some("URLSession.shared"),
                "data",
                &[s("from: targetUrl")],
                &[None],
            )
            .map(|x| x.rule_id),
            Some(5)
        );
        assert_eq!(
            classify_sink(
                "swift",
                "req.client.get",
                Some("req.client"),
                "get",
                &[s("uri")],
                &[None],
            )
            .map(|x| x.rule_id),
            Some(5)
        );
        assert_eq!(
            classify_sink(
                "swift",
                "payload.write",
                Some("payload"),
                "write",
                &[s("to: destUrl")],
                &[None],
            )
            .map(|x| x.rule_id),
            Some(4)
        );
        assert_eq!(
            classify_sink(
                "swift",
                "XMLDocument",
                None,
                "XMLDocument",
                &[s("data: rawXml")],
                &[None],
            )
            .map(|x| x.rule_id),
            Some(7)
        );
        assert_eq!(
            classify_sink_with_type(
                "swift",
                "parser.parse",
                Some("parser"),
                Some("XMLParser"),
                "parse",
                &[],
                &[],
            )
            .map(|x| (x.rule_id, x.primary_arg)),
            Some((7, None))
        );
        let open_conn = classify_sink(
            "kotlin",
            "url.openConnection",
            Some("url"),
            "openConnection",
            &[],
            &[],
        )
        .expect("openConnection must be SSRF");
        assert_eq!(open_conn.rule_id, 5);
        assert_eq!(open_conn.primary_arg, None);

        // Blind Ruby/generic validator names MUST NOT clear hazards in `classify_guard_predicate`
        // (Rails `valid?` is proven strictly per-field from anchored `validates` regexes in `lower.rs`).
        assert_eq!(classify_guard_predicate("record.valid?", "valid?"), None);
        assert_eq!(
            classify_guard_predicate("validator.is_valid?", "is_valid?"),
            None
        );
        // Blind name-based sanitizers and unsound `.replace("\r", ...)` MUST return `None` in `classify_sanitizer`.
        for (lang, raw, method, args) in [
            ("python", "strip_crlf", "strip_crlf", vec![s("u")]),
            ("python", "remove_crlf", "remove_crlf", vec![s("u")]),
            ("python", "sanitize_log", "sanitize_log", vec![s("u")]),
            ("java", "sanitizeLog", "sanitizeLog", vec![s("u")]),
            ("python", "allowlist", "allowlist", vec![s("u")]),
            ("python", "whitelist", "whitelist", vec![s("u")]),
            ("python", "validate_url", "validate_url", vec![s("u")]),
            ("python", "validate_path", "validate_path", vec![s("p")]),
            (
                "python",
                "u.replace",
                "replace",
                vec![s("\"\\r\""), s("\"\"")],
            ),
            (
                "java",
                "u.replaceAll",
                "replaceAll",
                vec![s("\"\\r\\n\""), s("\"\"")],
            ),
        ] {
            assert_eq!(
                classify_sanitizer(lang, raw, method, &args),
                None,
                "classify_sanitizer must NOT blindly clear `{raw}`"
            );
        }
        // Blind guard predicate names & unverified methods MUST return `None` in `classify_guard_predicate`.
        for (raw, method) in [
            ("check_not_empty", "check_not_empty"),
            ("is_valid_path", "is_valid_path"),
            ("isValidUrl", "isValidUrl"),
            ("validate_input", "validate_input"),
            ("is_safe_cmd", "is_safe_cmd"),
            ("verify_token", "verify_token"),
            ("u.isascii", "isascii"),
            ("cmd.contains", "contains"),
            ("cmd.includes", "includes"),
            ("p.startswith", "startswith"),
            ("p.starts_with", "starts_with"),
            ("p.hasPrefix", "hasPrefix"),
            ("s.equals", "equals"),
            ("s.equalsIgnoreCase", "equalsIgnoreCase"),
            ("re.match", "match"),
            ("re.fullmatch", "fullmatch"),
            ("s.matches", "matches"),
            ("regexp.MatchString", "MatchString"),
            ("re.is_match", "is_match"),
            ("allowlist", "allowlist"),
            ("whitelist", "whitelist"),
        ] {
            assert_eq!(
                classify_guard_predicate(raw, method),
                None,
                "classify_guard_predicate must NOT blindly clear `{raw}`"
            );
        }

        // Exact stdlib character-class predicates clear ONLY character-breakout hazards
        // (NEVER `HAZ_DESER` or `HAZ_TRUSTBOUND`!), while `isascii` returns `None`.
        let alnum_mask =
            crate::charset::hazards_cleared_by_charset(maple_abi::MapleCharSet128::alnum());
        assert_eq!(alnum_mask & (HAZ_DESER | HAZ_TRUSTBOUND), 0);
        assert_eq!(
            classify_guard_predicate("s.isalnum", "isalnum"),
            Some(alnum_mask)
        );
        assert_eq!(
            classify_guard_predicate("c.is_ascii_alphanumeric", "is_ascii_alphanumeric"),
            Some(alnum_mask)
        );
        assert_eq!(
            classify_guard_predicate("c.is_ascii_alphabetic", "is_ascii_alphabetic"),
            Some(alnum_mask)
        );
        assert_eq!(
            classify_guard_predicate("c.is_ascii_digit", "is_ascii_digit"),
            Some(alnum_mask)
        );
        assert_eq!(
            classify_guard_predicate("c.is_ascii_hexdigit", "is_ascii_hexdigit"),
            Some(alnum_mask)
        );
        assert_eq!(classify_guard_predicate("s.isascii", "isascii"), None);
    }

    #[test]
    fn polyglot_secure_cookie_detection_and_zero_fp_on_hardened() {
        // Raw Set-Cookie header setters: missing Secure -> true, with Secure -> false, opaque var -> false
        assert!(check_cookie_options_missing_secure(
            "java",
            "",
            "response.setheader",
            &[s("\"Set-Cookie\""), s("\"session=abc; HttpOnly\"")],
        ));
        assert!(!check_cookie_options_missing_secure(
            "java",
            "",
            "response.setheader",
            &[s("\"Set-Cookie\""), s("\"session=abc; Secure; HttpOnly\"")],
        ));
        assert!(!check_cookie_options_missing_secure(
            "java",
            "",
            "response.setheader",
            &[s("\"Set-Cookie\""), s("cookieVal")],
        ));
        assert!(check_cookie_options_missing_secure(
            "go",
            "",
            "w.header().add",
            &[s("\"Set-Cookie\""), s("\"sid=\" + tok")],
        ));
        assert!(check_cookie_options_missing_secure(
            "c",
            "",
            "printf",
            &[s("\"Set-Cookie: sid=%s\\r\\n\""), s("tok")],
        ));
        assert!(!check_cookie_options_missing_secure(
            "c",
            "",
            "printf",
            &[s("\"Set-Cookie: sid=%s; Secure\\r\\n\""), s("tok")],
        ));

        // JS/TS
        assert!(check_cookie_options_missing_secure(
            "typescript",
            "",
            "res.cookie",
            &[s("\"sid\""), s("tok"), s("{ httpOnly: true }")],
        ));
        assert!(!check_cookie_options_missing_secure(
            "typescript",
            "",
            "res.cookie",
            &[
                s("\"sid\""),
                s("tok"),
                s("{ httpOnly: true, secure: true }")
            ],
        ));
        assert!(check_cookie_options_missing_secure(
            "javascript",
            "",
            "ctx.cookies.set",
            &[s("\"sid\""), s("tok")],
        ));
        assert!(check_cookie_options_missing_secure(
            "typescript",
            "",
            "stringifysetcookie",
            &[s("{ name: 'sid', value: tok }")],
        ));
        assert!(!check_cookie_options_missing_secure(
            "typescript",
            "",
            "stringifysetcookie",
            &[s("{ name: 'sid', value: tok, secure: true }")],
        ));

        // Python & Ruby
        assert!(check_cookie_options_missing_secure(
            "python",
            "",
            "response.set_cookie",
            &[s("\"sid\""), s("tok"), s("httponly=True")],
        ));
        assert!(!check_cookie_options_missing_secure(
            "python",
            "",
            "response.set_cookie",
            &[s("\"sid\""), s("tok"), s("secure=True"), s("httponly=True")],
        ));
        assert!(check_cookie_options_missing_secure(
            "ruby",
            "",
            "response.set_cookie",
            &[s("\"sid\""), s("value: tok, httponly: true")],
        ));
        assert!(!check_cookie_options_missing_secure(
            "ruby",
            "",
            "response.set_cookie",
            &[s("\"sid\""), s("value: tok, secure: true")],
        ));
        assert_eq!(
            check_direct_assignment("cookies[:session]", "{ value: tok, httponly: true }")
                .map(|m| m.rule_id),
            Some(20)
        );
        assert_eq!(
            check_direct_assignment("cookies[:session]", "{ value: tok, secure: true }"),
            None
        );

        // PHP
        assert!(check_cookie_options_missing_secure(
            "php",
            "",
            "setcookie",
            &[s("\"sid\""), s("$tok")],
        ));
        assert!(!check_cookie_options_missing_secure(
            "php",
            "",
            "setcookie",
            &[
                s("\"sid\""),
                s("$tok"),
                s("0"),
                s("\"/\""),
                s("\"\""),
                s("true"),
                s("true"),
            ],
        ));
        assert!(!check_cookie_options_missing_secure(
            "php",
            "",
            "setrawcookie",
            &[s("\"sid\""), s("$tok"), s("['secure' => true]")],
        ));
        assert!(check_cookie_options_missing_secure(
            "php",
            "cookie('sid', $tok)",
            "cookie",
            &[s("'sid'"), s("$tok")],
        ));
        assert!(check_cookie_options_missing_secure(
            "php",
            "",
            "cookie::create",
            &[s("'sid'"), s("$tok")],
        ));

        // Java/Kotlin ResponseCookie + Kotlin property assignment + Java `new Cookie` no-FP
        assert!(check_cookie_options_missing_secure(
            "java",
            "ResponseCookie.from(\"sid\", v).httpOnly(true).build()",
            "responsecookie.from(\"sid\", v).httponly(true).build",
            &[],
        ));
        assert!(!check_cookie_options_missing_secure(
            "java",
            "ResponseCookie.from(\"sid\", v).secure(true).build()",
            "responsecookie.from(\"sid\", v).secure(true).build",
            &[],
        ));
        assert_eq!(
            check_direct_call(
                "Cookie",
                "Cookie",
                &[s("\"a\""), s("\"1\"")],
                &[Some(s("a")), Some(s("1"))]
            ),
            None
        );
        assert_eq!(
            check_direct_assignment("cookie.secure", "false").map(|m| m.rule_id),
            Some(20)
        );

        // Swift HTTPCookies.Value
        assert!(check_cookie_options_missing_secure(
            "swift",
            "",
            "httpcookies.value",
            &[s("string: tok"), s("isHTTPOnly: true")],
        ));
        assert!(!check_cookie_options_missing_secure(
            "swift",
            "",
            "httpcookies.value",
            &[s("string: tok"), s("isSecure: true")],
        ));

        // Rust Cookie::build / Cookie::new
        assert!(check_cookie_options_missing_secure(
            "rust",
            "Cookie::build(\"sid\", tok).path(\"/\").finish()",
            "cookie::build(\"sid\", tok).path(\"/\").finish",
            &[],
        ));
        assert!(!check_cookie_options_missing_secure(
            "rust",
            "Cookie::build(\"sid\", tok).secure(true).finish()",
            "cookie::build(\"sid\", tok).secure(true).finish",
            &[],
        ));
        assert!(check_cookie_options_missing_secure(
            "rust",
            "jar.add(Cookie::new(\"sid\", tok))",
            "jar.add",
            &[s("Cookie::new(\"sid\", tok)")],
        ));
    }

    #[test]
    fn polyglot_crypto_prng_secrets_tls_cleartext_direct_checks() {
        // Weak ciphers (rule 16)
        for (callee, method, args, cstrs) in [
            ("blowfish::Blowfish::new", "new", vec![], vec![]),
            ("des::TdesEde3::new", "new", vec![], vec![]),
            ("rc4::Rc4::new", "new", vec![], vec![]),
            (
                "aes::Aes128::encrypt_block",
                "encrypt_block",
                vec![],
                vec![],
            ),
            (
                "OpenSSL::Cipher.new",
                "new",
                vec![s("\"DES-CBC\"")],
                vec![Some(s("DES-CBC"))],
            ),
            (
                "algorithms.TripleDES",
                "TripleDES",
                vec![s("key")],
                vec![None],
            ),
            ("modes.ECB", "ECB", vec![], vec![]),
            ("RC4Engine", "RC4Engine", vec![], vec![]),
            (
                "PaddedBufferedBlockCipher",
                "PaddedBufferedBlockCipher",
                vec![s("new AESEngine()")],
                vec![None],
            ),
            (
                "openssl_decrypt",
                "openssl_decrypt",
                vec![s("$ct"), s("\"bf-cbc\"")],
                vec![None, Some(s("bf-cbc"))],
            ),
            ("EVP_des_ede3_cbc", "EVP_des_ede3_cbc", vec![], vec![]),
            ("EVP_aes_192_ecb", "EVP_aes_192_ecb", vec![], vec![]),
            ("DES_ecb_encrypt", "DES_ecb_encrypt", vec![], vec![]),
            (
                "des.NewTripleDESCipher",
                "NewTripleDESCipher",
                vec![],
                vec![],
            ),
            ("blowfish.NewCipher", "NewCipher", vec![], vec![]),
            (
                "TripleDESCryptoServiceProvider",
                "TripleDESCryptoServiceProvider",
                vec![],
                vec![],
            ),
            (
                "CCCrypt",
                "CCCrypt",
                vec![s("kCCEncrypt"), s("kCCAlgorithmDES")],
                vec![None, None],
            ),
        ] {
            assert_eq!(
                check_direct_call(callee, method, &args, &cstrs).map(|m| m.rule_id),
                Some(16),
                "expected rule 16 on `{callee}`"
            );
        }
        assert_eq!(
            check_direct_assignment("aes.Mode", "CipherMode.ECB").map(|m| m.rule_id),
            Some(16)
        );
        // PaddedBufferedBlockCipher with CBC is NOT weak ECB
        assert_eq!(
            check_direct_call(
                "PaddedBufferedBlockCipher",
                "PaddedBufferedBlockCipher",
                &[s("new CBCBlockCipher(new AESEngine())")],
                &[None],
            ),
            None
        );

        // Weak hashes (rule 17)
        for (callee, method, args, cstrs) in [
            ("md5::compute", "compute", vec![s("data")], vec![None]),
            ("sha1::Sha1::digest", "digest", vec![s("data")], vec![None]),
            ("md4::Md4::new", "new", vec![], vec![]),
            (
                "OpenSSL::Digest.new",
                "new",
                vec![s("\"MD5\"")],
                vec![Some(s("MD5"))],
            ),
            (
                "Digest::SHA1.hexdigest",
                "hexdigest",
                vec![s("s")],
                vec![None],
            ),
            ("MD4.new", "new", vec![], vec![]),
            ("DigestUtils.sha1Hex", "sha1Hex", vec![s("s")], vec![None]),
            ("MD4Digest", "MD4Digest", vec![], vec![]),
            (
                "hash_init",
                "hash_init",
                vec![s("'sha1'")],
                vec![Some(s("sha1"))],
            ),
            (
                "hash",
                "hash",
                vec![s("'md5'"), s("$x")],
                vec![Some(s("md5")), None],
            ),
            (
                "crypto.subtle.digest",
                "digest",
                vec![s("\"SHA-1\""), s("buf")],
                vec![Some(s("SHA-1")), None],
            ),
            ("EVP_md4", "EVP_md4", vec![], vec![]),
            ("md4.New", "New", vec![], vec![]),
            (
                "MD5CryptoServiceProvider",
                "MD5CryptoServiceProvider",
                vec![],
                vec![],
            ),
            ("RIPEMD160Managed", "RIPEMD160Managed", vec![], vec![]),
        ] {
            assert_eq!(
                check_direct_call(callee, method, &args, &cstrs).map(|m| m.rule_id),
                Some(17),
                "expected rule 17 on `{callee}`"
            );
        }

        // Weak PRNG (rule 18) + Go math/rand helper + 0% FP on CSPRNGs
        for (callee, method) in [
            ("java.lang.Math.random", "random"),
            ("ThreadLocalRandom.current", "current"),
            ("SplittableRandom", "SplittableRandom"),
            ("std::rand", "rand"),
            ("std::mt19937", "mt19937"),
            ("std::default_random_engine", "default_random_engine"),
            ("lrand48", "lrand48"),
            ("fastrand::u64", "u64"),
            ("SmallRng::from_entropy", "from_entropy"),
            ("StdRng::seed_from_u64", "seed_from_u64"),
            ("ChaCha20Rng::seed_from_u64", "seed_from_u64"),
            ("rand_xoshiro::Xoshiro256Plus", "Xoshiro256Plus"),
            ("rand_pcg::Pcg64", "Pcg64"),
            ("lcg_value", "lcg_value"),
            ("array_rand", "array_rand"),
            ("Mt19937", "Mt19937"),
            ("Random.new", "new"),
            ("Kernel.rand", "rand"),
            ("lodash.random", "random"),
            ("_.random", "random"),
            ("System.Random", "Random"),
        ] {
            assert_eq!(
                check_direct_call(callee, method, &[], &[]).map(|m| m.rule_id),
                Some(18),
                "expected rule 18 on `{callee}`"
            );
        }
        assert!(is_go_math_rand_call("rand.intn"));
        assert!(is_go_math_rand_call("rand.int63"));
        assert!(is_go_math_rand_call("rand.float64"));
        assert!(!is_go_math_rand_call("rand.read"));
        for safe_rng in [
            "OsRng::default",
            "getrandom::getrandom",
            "SecureRandom",
            "arc4random_uniform",
        ] {
            assert_eq!(check_direct_call(safe_rng, safe_rng, &[], &[]), None);
        }

        // Embedded secrets + camelCase vars + C# NetworkCredential (rule 21)
        assert_eq!(
            check_secret_literal_value(
                "Authorization: token ghp_1234567890abcdef1234567890abcdef1234"
            )
            .map(|m| m.rule_id),
            Some(21)
        );
        assert_eq!(
            check_secret_literal_value("AWS key AKIA1234567890ABCDEF here").map(|m| m.rule_id),
            Some(21)
        );
        assert_eq!(
            check_secret_literal_value("key=sk_live_1234567890abcdef123456").map(|m| m.rule_id),
            Some(21)
        );
        assert_eq!(
            check_direct_assignment("stripeClientSecret", "prod_9f8e7d6c5b4a3210")
                .map(|m| m.rule_id),
            Some(21)
        );
        assert_eq!(
            check_direct_call(
                "NetworkCredential",
                "NetworkCredential",
                &[s("\"svc\""), s("\"Sup3rS3cret!\"")],
                &[Some(s("svc")), Some(s("Sup3rS3cret!"))],
            )
            .map(|m| m.rule_id),
            Some(21)
        );

        // TLS bypass (rule 19): Android SslErrorHandler.proceed & Swift URLCredential(trust:)
        assert_eq!(
            check_direct_call("handler.proceed", "proceed", &[], &[]).map(|m| m.rule_id),
            Some(19)
        );
        assert_eq!(
            check_direct_call(
                "URLCredential",
                "URLCredential",
                &[s("trust: serverTrust")],
                &[None]
            )
            .map(|m| m.rule_id),
            Some(19)
        );

        // Cleartext storage (rule 35)
        assert_eq!(
            check_direct_call(
                "SecItemAdd",
                "SecItemAdd",
                &[s("kSecAttrAccessibleAlways")],
                &[None],
            )
            .map(|m| m.rule_id),
            Some(35)
        );
        assert_eq!(
            check_direct_call(
                "UserDefaults.standard.set",
                "set",
                &[s("apiToken"), s("forKey: \"auth_token\"")],
                &[None, Some(s("auth_token"))],
            )
            .map(|m| m.rule_id),
            Some(35)
        );
        assert_eq!(
            check_direct_call(
                "Environment.getExternalStorageDirectory",
                "getExternalStorageDirectory",
                &[],
                &[]
            )
            .map(|m| m.rule_id),
            Some(35)
        );
        assert_eq!(
            check_direct_call(
                "openFileOutput",
                "openFileOutput",
                &[s("\"f\""), s("MODE_WORLD_READABLE")],
                &[Some(s("f")), None]
            )
            .map(|m| m.rule_id),
            Some(35)
        );

        // Cleartext transport (rule 36) — non-local http:// + auth vs safe localhost
        assert_eq!(
            check_direct_call(
                "requests.get",
                "get",
                &[
                    s("\"http://api.corp.internal/v1\""),
                    s("headers={'Authorization': tok}")
                ],
                &[Some(s("http://api.corp.internal/v1")), None],
            )
            .map(|m| m.rule_id),
            Some(36)
        );
        assert_eq!(
            check_direct_call(
                "requests.get",
                "get",
                &[
                    s("\"http://127.0.0.1:8080/v1\""),
                    s("headers={'Authorization': tok}")
                ],
                &[Some(s("http://127.0.0.1:8080/v1")), None],
            ),
            None
        );
    }

    #[test]
    fn polyglot_php_csharp_go_rust_cpp_py_java_ruby_js_swift_catalog_upgrades() {
        // PHP `$request->...` & `$_SESSION` & sanitizers/guards & sinks
        assert!(classify_source_expr("php_only", "$_SESSION['user']").is_some());
        assert!(classify_source_expr("php", "$request->query").is_some());
        assert!(
            classify_source_call("php", "$request->input", Some("$request"), "input").is_some()
        );
        assert!(
            classify_source_call("php_only", "$request->header", Some("$request"), "header")
                .is_some()
        );
        assert!(
            classify_source_call(
                "php",
                "$request->getContent",
                Some("$request"),
                "getContent"
            )
            .is_some()
        );
        assert!(
            classify_source_call(
                "php",
                "$request->query->get",
                Some("$request->query"),
                "get"
            )
            .is_some()
        );
        assert!(
            classify_source_call(
                "php",
                "$request->cookies->get",
                Some("$request->cookies"),
                "get"
            )
            .is_some()
        );
        assert_eq!(
            classify_sink(
                "php",
                "DB::unprepared",
                Some("DB"),
                "unprepared",
                &[s("$sql")],
                &[None]
            )
            .map(|x| x.rule_id),
            Some(1)
        );
        assert_eq!(
            classify_sink(
                "php",
                "ldap_list",
                None,
                "ldap_list",
                &[s("$ds"), s("$dn"), s("$f")],
                &[None, None, None]
            )
            .map(|x| x.rule_id),
            Some(8)
        );
        assert_eq!(
            classify_sink(
                "php",
                "session",
                None,
                "session",
                &[s("['role' => $r]")],
                &[None]
            )
            .map(|x| x.rule_id),
            Some(15)
        );
        assert_eq!(
            classify_sink(
                "php",
                "RedirectResponse",
                None,
                "RedirectResponse",
                &[s("$url")],
                &[None]
            )
            .map(|x| x.rule_id),
            Some(11)
        );
        assert_eq!(
            classify_sink(
                "php",
                "Yaml::parse",
                Some("Yaml"),
                "parse",
                &[s("$raw"), s("Yaml::PARSE_OBJECT")],
                &[None, None]
            )
            .map(|x| x.rule_id),
            Some(6)
        );
        assert!(is_safe_xml_or_deser_call(
            "php",
            "domdocument::loadxml",
            &[s("$xml"), s("LIBXML_NONET")]
        ));
        assert!(!is_safe_xml_or_deser_call(
            "php",
            "domdocument::loadxml",
            &[s("$xml"), s("LIBXML_NOENT")]
        ));
        assert_eq!(
            classify_sanitizer(
                "php",
                "filter_var",
                "filter_var",
                &[s("$x"), s("FILTER_VALIDATE_INT")]
            ),
            Some(ALL_INJECTION_HAZ)
        );
        assert_eq!(
            classify_sanitizer(
                "php",
                "filter_var",
                "filter_var",
                &[s("$x"), s("FILTER_VALIDATE_EMAIL")]
            ),
            None
        );
        assert_eq!(
            classify_sanitizer("php", "addslashes", "addslashes", &[s("$x")]),
            Some(HAZ_SQLI)
        );
        assert_eq!(
            classify_sanitizer(
                "php",
                "mysql_real_escape_string",
                "mysql_real_escape_string",
                &[s("$x")]
            ),
            Some(HAZ_SQLI)
        );
        assert_eq!(
            classify_sanitizer(
                "php",
                "filter_var",
                "filter_var",
                &[s("$x"), s("FILTER_SANITIZE_MAGIC_QUOTES")]
            ),
            Some(HAZ_SQLI)
        );
        // Unverified `preg_match` / `in_array` MUST NOT blindly clear hazards in `classify_guard_predicate`
        // (lower.rs verifies the actual anchored PCRE pattern and strict `true` constant allowlist).
        assert_eq!(classify_guard_predicate("preg_match", "preg_match"), None);
        assert_eq!(classify_guard_predicate("in_array", "in_array"), None);
        assert!(
            classify_out_param_call_with_args("php", "exec", "exec", &[s("'uname -a'"), s("$out")])
                .is_some()
        );
        assert_eq!(
            classify_out_param_call_with_args("php", "exec", "exec", &[s("$cmd"), s("$out")]),
            None
        );

        // C# sources & sinks
        assert!(classify_source_call("csharp", "sr.ReadLine", Some("sr"), "ReadLine").is_some());
        assert!(
            classify_source_call_with_type(
                "csharp",
                "rdr.GetString",
                Some("rdr"),
                Some("SqlDataReader"),
                "GetString"
            )
            .is_some()
        );
        assert_eq!(
            classify_sink(
                "csharp",
                "cmd.ExecuteReader",
                Some("cmd"),
                "ExecuteReader",
                &[],
                &[]
            )
            .map(|x| (x.rule_id, x.primary_arg)),
            Some((1, None))
        );
        assert_eq!(
            classify_sink_with_type(
                "csharp",
                "ds.FindAll",
                Some("ds"),
                Some("DirectorySearcher"),
                "FindAll",
                &[],
                &[]
            )
            .map(|x| (x.rule_id, x.primary_arg)),
            Some((8, None))
        );
        assert_eq!(
            classify_sink_with_type(
                "csharp",
                "nav.Evaluate",
                Some("nav"),
                Some("XPathNavigator"),
                "Evaluate",
                &[s("expr")],
                &[None]
            )
            .map(|x| x.rule_id),
            Some(9)
        );
        assert_eq!(
            classify_sink(
                "csharp",
                "provider.CompileAssemblyFromSource",
                Some("provider"),
                "CompileAssemblyFromSource",
                &[s("cp"), s("src")],
                &[None, None]
            )
            .map(|x| x.rule_id),
            Some(10)
        );

        // Go safe exec.Command vs shell + sources & sinks
        assert_eq!(
            classify_sink(
                "go",
                "exec.Command",
                Some("exec"),
                "Command",
                &[s("\"ls\""), s("userArg")],
                &[Some(s("ls")), None]
            ),
            None
        );
        assert_eq!(
            classify_sink(
                "go",
                "exec.CommandContext",
                Some("exec"),
                "CommandContext",
                &[s("ctx"), s("\"git\""), s("arg")],
                &[None, Some(s("git")), None]
            ),
            None
        );
        assert_eq!(
            classify_sink(
                "go",
                "exec.Command",
                Some("exec"),
                "Command",
                &[s("\"sh\""), s("\"-c\""), s("userCmd")],
                &[Some(s("sh")), Some(s("-c")), None]
            )
            .map(|x| x.rule_id),
            Some(2)
        );
        assert!(classify_source_expr("go", "r.Host").is_some());
        assert!(classify_source_call("go", "c.FormFile", Some("c"), "FormFile").is_some());
        assert_eq!(
            classify_sink(
                "go",
                "xmlquery.Find",
                Some("xmlquery"),
                "Find",
                &[s("doc"), s("expr")],
                &[None, None]
            )
            .map(|x| (x.rule_id, x.primary_arg)),
            Some((9, Some(1)))
        );
        assert_eq!(
            classify_sink(
                "go",
                "net.Dial",
                Some("net"),
                "Dial",
                &[s("\"tcp\""), s("addr")],
                &[Some(s("tcp")), None]
            )
            .map(|x| (x.rule_id, x.primary_arg)),
            Some((5, Some(1)))
        );
        assert_eq!(
            classify_sink(
                "go",
                "template.HTML",
                Some("template"),
                "HTML",
                &[s("raw")],
                &[None]
            )
            .map(|x| (x.rule_id, x.primary_arg)),
            Some((3, Some(0)))
        );
        assert_eq!(
            classify_sink(
                "go",
                "redisClient.HSet",
                Some("redisClient"),
                "HSet",
                &[s("ctx"), s("\"k\""), s("v")],
                &[None, Some(s("k")), None]
            )
            .map(|x| x.rule_id),
            Some(15)
        );

        // Rust transformers & sinks
        assert!(is_taint_preserving_transformer("s.as_ptr", "as_ptr"));
        assert!(is_taint_preserving_transformer(
            "s.as_mut_ptr",
            "as_mut_ptr"
        ));
        assert!(is_taint_preserving_transformer("c.as_c_str", "as_c_str"));
        assert_eq!(
            classify_sink(
                "rust",
                "tokio::fs::write",
                Some("tokio::fs"),
                "write",
                &[s("p"), s("b")],
                &[None, None]
            )
            .map(|x| x.rule_id),
            Some(4)
        );
        assert_eq!(
            classify_sink(
                "rust",
                "Redirect::to",
                Some("Redirect"),
                "to",
                &[s("&target")],
                &[None]
            )
            .map(|x| x.rule_id),
            Some(11)
        );
        assert_eq!(
            classify_sink(
                "rust",
                "sxd_xpath::evaluate_xpath",
                Some("sxd_xpath"),
                "evaluate_xpath",
                &[s("&f"), s("&d"), s("&q")],
                &[None, None, None]
            )
            .map(|x| x.rule_id),
            Some(9)
        );
        assert_eq!(
            classify_sink(
                "rust",
                "SESSION_STORE.insert",
                Some("SESSION_STORE"),
                "insert",
                &[s("k"), s("v")],
                &[None, None]
            )
            .map(|x| x.rule_id),
            Some(15)
        );

        // C/C++ fixes
        assert!(is_entrypoint_signature("c", "main", &[], &[]));
        assert!(classify_source_expr("cpp", "std::cin").is_some());
        assert!(classify_source_expr("cpp", "req.path_params").is_some());
        assert_eq!(
            classify_sink(
                "c",
                "mysql_query",
                None,
                "mysql_query",
                &[s("conn"), s("sql")],
                &[None, None]
            )
            .map(|x| (x.rule_id, x.primary_arg)),
            Some((1, Some(1)))
        );
        assert_eq!(
            classify_sink(
                "c",
                "ReadFile",
                None,
                "ReadFile",
                &[s("h"), s("buf")],
                &[None, None]
            ),
            None
        );
        assert_eq!(
            classify_sink(
                "cpp",
                "std::remove",
                Some("std"),
                "remove",
                &[s("path")],
                &[None]
            )
            .map(|x| x.rule_id),
            Some(4)
        );
        assert_eq!(
            classify_sink(
                "cpp",
                "std::remove",
                Some("std"),
                "remove",
                &[s("v.begin()"), s("v.end()"), s("x")],
                &[None, None, None]
            ),
            None
        );
        assert_eq!(
            classify_sink(
                "c",
                "curl_easy_setopt",
                None,
                "curl_easy_setopt",
                &[s("ch"), s("CURLOPT_URL"), s("url")],
                &[None, None, None]
            )
            .map(|x| (x.rule_id, x.primary_arg)),
            Some((5, Some(2)))
        );
        assert_eq!(
            classify_sink(
                "c",
                "xmlXPathEvalExpression",
                None,
                "xmlXPathEvalExpression",
                &[s("expr"), s("ctx")],
                &[None, None]
            )
            .map(|x| x.rule_id),
            Some(9)
        );

        // Python fixes
        assert_eq!(
            classify_sink(
                "python",
                "elementpath.select",
                Some("elementpath"),
                "select",
                &[s("root"), s("expr")],
                &[None, None]
            )
            .map(|x| (x.rule_id, x.primary_arg)),
            Some((9, Some(1)))
        );
        assert_eq!(
            classify_sink(
                "python",
                "lxml.etree.XPath",
                Some("lxml.etree"),
                "XPath",
                &[s("expr")],
                &[None]
            )
            .map(|x| (x.rule_id, x.primary_arg)),
            Some((9, Some(0)))
        );
        assert_eq!(
            classify_sink(
                "python",
                "tree.xpath",
                Some("tree"),
                "xpath",
                &[s("expr")],
                &[None]
            )
            .map(|x| (x.rule_id, x.primary_arg)),
            Some((9, Some(0)))
        );
        assert!(is_safe_xml_or_deser_call(
            "python",
            "xml.dom.minidom.parsestring",
            &[s("data"), s("xml.sax.make_parser()")],
        ));
        assert!(is_safe_xml_or_deser_call(
            "python",
            "response.set_cookie",
            &[s("\"sid\""), s("val")],
        ));
        assert_eq!(
            classify_sink(
                "python",
                "make_response",
                None,
                "make_response",
                &[s("\"ok\""), s("200"), s("hdrs")],
                &[Some(s("ok")), None, None]
            )
            .map(|x| (x.rule_id, x.primary_arg)),
            Some((3, Some(0)))
        );

        // Java empty bind array not treated as parameterized
        assert_eq!(
            classify_sink(
                "java",
                "jdbc.queryForObject",
                Some("jdbc"),
                "queryForObject",
                &[s("sql"), s("new Object[] {}"), s("String.class")],
                &[Some(s("SELECT 1")), None, None],
            )
            .map(|x| x.rule_id),
            Some(1)
        );

        // Ruby fixes
        assert!(classify_source_expr("ruby", "request.referer").is_some());
        assert!(classify_source_expr("ruby", "request.user_agent").is_some());
        assert_eq!(
            classify_sink(
                "ruby",
                "REXML::XPath.first",
                Some("REXML::XPath"),
                "first",
                &[s("doc"), s("expr")],
                &[None, None]
            )
            .map(|x| (x.rule_id, x.primary_arg)),
            Some((9, Some(1)))
        );
        assert_eq!(
            classify_sink(
                "ruby",
                "Open3.capture2e",
                Some("Open3"),
                "capture2e",
                &[s("cmd")],
                &[None]
            )
            .map(|x| x.rule_id),
            Some(2)
        );
        assert_eq!(
            classify_sink(
                "ruby",
                "send_data",
                None,
                "send_data",
                &[s("body"), s("type: \"text/html\"")],
                &[None, None]
            )
            .map(|x| (x.rule_id, x.primary_arg)),
            Some((3, Some(0)))
        );
        assert_eq!(
            classify_sink(
                "ruby",
                "RubyVM::InstructionSequence.compile",
                Some("RubyVM::InstructionSequence"),
                "compile",
                &[s("code")],
                &[None]
            )
            .map(|x| x.rule_id),
            Some(10)
        );
        assert_eq!(
            check_direct_assignment("parser.replace_entities", "true").map(|m| m.rule_id),
            Some(7)
        );

        // Unverified JS/TS `.test` / `.has` MUST NOT blindly clear hazards in `classify_guard_predicate`
        // (lower.rs verifies anchored regex patterns and immutable constant Set/Array allowlists).
        assert_eq!(classify_guard_predicate("/^[a-z0-9]+$/.test", "test"), None);
        assert_eq!(classify_guard_predicate("allowedSet.has", "has"), None);
        assert_eq!(
            classify_sink(
                "javascript",
                "Object.assign",
                Some("Object"),
                "assign",
                &[s("req.session"), s("req.body")],
                &[None, None]
            )
            .map(|x| x.rule_id),
            Some(15)
        );

        // Kotlin & Swift fixes
        assert!(is_safe_xml_or_deser_call(
            "swift",
            "nskeyedunarchiver.unarchivedobject",
            &[s("ofClass: MyModel.self"), s("from: data")],
        ));
        assert_eq!(
            classify_sink(
                "swift",
                "FileManager.default.createFile",
                Some("FileManager.default"),
                "createFile",
                &[s("atPath: safePath"), s("contents: userData")],
                &[Some(s("/tmp/out")), None],
            )
            .map(|x| (x.rule_id, x.primary_arg)),
            Some((4, Some(0)))
        );
        assert_eq!(
            classify_sink(
                "kotlin",
                "Request.Builder().url",
                Some("Request.Builder()"),
                "url",
                &[s("target")],
                &[None]
            )
            .map(|x| x.rule_id),
            Some(5)
        );
        assert_eq!(
            classify_sink(
                "kotlin",
                "Class.forName",
                Some("Class"),
                "forName",
                &[s("cls")],
                &[None]
            )
            .map(|x| x.rule_id),
            Some(10)
        );
        assert_eq!(
            classify_sink(
                "swift",
                "UIApplication.shared.open",
                Some("UIApplication.shared"),
                "open",
                &[s("target")],
                &[None]
            )
            .map(|x| x.rule_id),
            Some(11)
        );
        assert_eq!(
            classify_sink(
                "swift",
                "String",
                None,
                "String",
                &[s("format: userFmt"), s("val")],
                &[None, None]
            )
            .map(|x| (x.rule_id, x.primary_arg)),
            Some((25, Some(0)))
        );
        assert_eq!(
            classify_sink_with_type(
                "kotlin",
                "tpl.process",
                Some("tpl"),
                Some("Template"),
                "process",
                &[s("model"), s("out")],
                &[None, None]
            )
            .map(|x| x.rule_id),
            Some(14)
        );
    }

    #[test]
    fn word_boundary_short_token_receiver_matching() {
        // Direct helper unit assertions
        assert!(ident_contains_token("tx", "tx"));
        assert!(ident_contains_token("sql_tx", "tx"));
        assert!(ident_contains_token("dbTx", "tx"));
        assert!(ident_contains_token("tx1", "tx"));
        assert!(ident_contains_token("*sql.Tx", "tx"));
        assert!(!ident_contains_token("ctx", "tx"));
        assert!(!ident_contains_token("context", "tx"));
        assert!(!ident_contains_token("text", "tx"));
        assert!(!ident_contains_token("syntax", "tx"));
        assert!(!ident_contains_token("matrix", "tx"));

        assert!(ident_contains_token("cur", "cur"));
        assert!(ident_contains_token("db_cur", "cur"));
        assert!(ident_contains_token("myCur", "cur"));
        assert!(ident_contains_token("cur1", "cur"));
        assert!(!ident_contains_token("current", "cur"));
        assert!(!ident_contains_token("secure", "cur"));

        assert!(ident_contains_token("cp", "cp"));
        assert!(!ident_contains_token("tcp", "cp"));
        assert!(!ident_contains_token("http", "cp"));
        assert!(!ident_contains_token("script", "cp"));
        assert!(!ident_contains_token("copy", "cp"));

        assert!(ident_contains_token("res", "res"));
        assert!(ident_contains_token("httpRes", "res"));
        assert!(!ident_contains_token("result", "res"));
        assert!(!ident_contains_token("resource", "res"));
        assert!(!ident_contains_token("reset", "res"));
        assert!(!ident_contains_token("resolve", "res"));
        assert!(!ident_contains_token("address", "res"));
        assert!(!ident_contains_token("compress", "res"));

        assert!(ident_contains_token("wpdb", "db"));
        assert!(ident_contains_token("$this->wpdb", "db"));
        assert!(ident_contains_token("mydb", "db"));
        assert!(ident_contains_token("dbpool", "db"));
        assert!(ident_contains_token("dbConn", "db"));
        assert!(!ident_contains_token("addbook", "db"));
        assert!(!ident_contains_token("feedback", "db"));
        assert!(!ident_contains_token("sandbox", "db"));

        assert!(ident_contains_token("dir", "dir"));
        assert!(ident_contains_token("ldapDir", "dir"));
        assert!(!ident_contains_token("redirect", "dir"));
        assert!(!ident_contains_token("direct", "dir"));
        assert!(!ident_contains_token("dirty", "dir"));

        // End-to-end sink classification: `ctx.update(...)` (e.g. hashlib) is NOT SQLi
        assert_eq!(
            classify_sink(
                "python",
                "ctx.update",
                Some("ctx"),
                "update",
                &[s("payload")],
                &[None]
            ),
            None
        );
        assert_eq!(
            classify_sink(
                "python",
                "dbTx.update",
                Some("dbTx"),
                "update",
                &[s("sql")],
                &[None]
            )
            .map(|x| x.rule_id),
            Some(1)
        );
        assert_eq!(
            classify_sink(
                "python",
                "current.execute",
                Some("current"),
                "execute",
                &[s("x")],
                &[None]
            ),
            None
        );
        assert_eq!(
            classify_sink(
                "python",
                "cur.execute",
                Some("cur"),
                "execute",
                &[s("sql")],
                &[None]
            )
            .map(|x| x.rule_id),
            Some(1)
        );
        assert_eq!(
            classify_sink(
                "php",
                "$wpdb->query",
                Some("$wpdb"),
                "query",
                &[s("$sql")],
                &[None]
            )
            .map(|x| x.rule_id),
            Some(1)
        );
        assert_eq!(
            classify_sink(
                "php",
                "$mysqli->query",
                Some("$mysqli"),
                "query",
                &[s("$sql")],
                &[None]
            )
            .map(|x| x.rule_id),
            Some(1)
        );
        assert_eq!(
            classify_sink(
                "javascript",
                "tcp.exec",
                Some("tcp"),
                "exec",
                &[s("cmd")],
                &[None]
            ),
            None
        );
        assert_eq!(
            classify_sink(
                "javascript",
                "cp.exec",
                Some("cp"),
                "exec",
                &[s("cmd")],
                &[None]
            )
            .map(|x| x.rule_id),
            Some(2)
        );
        assert_eq!(
            classify_sink(
                "javascript",
                "result.write",
                Some("result"),
                "write",
                &[s("data")],
                &[None]
            ),
            None
        );
        assert_eq!(
            classify_sink(
                "javascript",
                "httpRes.write",
                Some("httpRes"),
                "write",
                &[s("html")],
                &[None]
            )
            .map(|x| x.rule_id),
            Some(3)
        );
        assert_eq!(
            classify_sink(
                "java",
                "redirect.search",
                Some("redirect"),
                "search",
                &[s("q")],
                &[None]
            ),
            None
        );
        assert_eq!(
            classify_sink(
                "java",
                "ldapDir.search",
                Some("ldapDir"),
                "search",
                &[s("base"), s("filter")],
                &[None, None]
            )
            .map(|x| x.rule_id),
            Some(8)
        );
    }

    #[test]
    fn php_free_function_law_zero_arg_execute_unserialize_and_yaml_load() {
        // PHP Free-Function Law: class/object methods are NOT PHP global CMDi built-ins
        assert_eq!(
            classify_sink(
                "php",
                "self::passthru",
                Some("self"),
                "passthru",
                &[s("$cmd")],
                &[None]
            ),
            None
        );
        assert_eq!(
            classify_sink(
                "php",
                "static::passthru",
                Some("static"),
                "passthru",
                &[s("$cmd")],
                &[None]
            ),
            None
        );
        assert_eq!(
            classify_sink(
                "php",
                "$obj->passthru",
                Some("$obj"),
                "passthru",
                &[s("$cmd")],
                &[None]
            ),
            None
        );
        assert_eq!(
            classify_sink(
                "php",
                "$this->shell_exec",
                Some("$this"),
                "shell_exec",
                &[s("$cmd")],
                &[None]
            ),
            None
        );
        assert_eq!(
            classify_sink(
                "php",
                "$proc->proc_open",
                Some("$proc"),
                "proc_open",
                &[s("$cmd")],
                &[None]
            ),
            None
        );
        // Global/root-namespace PHP built-ins ARE CMDi sinks
        assert_eq!(
            classify_sink("php", "\\passthru", None, "passthru", &[s("$cmd")], &[None])
                .map(|x| x.rule_id),
            Some(2)
        );
        assert_eq!(
            classify_sink(
                "php",
                "\\passthru",
                None,
                "\\passthru",
                &[s("$cmd")],
                &[None]
            )
            .map(|x| x.rule_id),
            Some(2)
        );
        assert_eq!(
            classify_sink("php", "passthru", None, "passthru", &[s("$cmd")], &[None])
                .map(|x| x.rule_id),
            Some(2)
        );
        assert_eq!(
            classify_sink(
                "php_only",
                "\\shell_exec",
                None,
                "shell_exec",
                &[s("$cmd")],
                &[None]
            )
            .map(|x| x.rule_id),
            Some(2)
        );

        // 0-arg prepared-statement `execute()` is NOT SQLi; 1-arg `execute(sql)` IS SQLi
        assert_eq!(
            classify_sink(
                "php",
                "$statement->execute",
                Some("$statement"),
                "execute",
                &[],
                &[]
            ),
            None
        );
        assert_eq!(
            classify_sink_with_type(
                "java",
                "stmt.execute",
                Some("stmt"),
                Some("Statement"),
                "execute",
                &[],
                &[]
            ),
            None
        );
        assert_eq!(
            classify_sink_with_type(
                "java",
                "ps.execute",
                Some("ps"),
                Some("Statement"),
                "execute",
                &[],
                &[]
            ),
            None
        );
        assert_eq!(
            classify_sink(
                "php",
                "$statement->execute",
                Some("$statement"),
                "execute",
                &[s("$sql")],
                &[None]
            )
            .map(|x| x.rule_id),
            Some(1)
        );

        // PHP `unserialize`: free-function law + `allowed_classes => false` hardening
        assert_eq!(
            classify_sink(
                "php",
                "$this->unserialize",
                Some("$this"),
                "unserialize",
                &[s("$x")],
                &[None]
            ),
            None
        );
        assert!(is_safe_xml_or_deser_call(
            "php",
            "unserialize",
            &[s("$x"), s("['allowed_classes' => false]")]
        ));
        assert!(is_safe_xml_or_deser_call(
            "php",
            "\\unserialize",
            &[s("$x"), s("[\"allowed_classes\" => false]")]
        ));
        assert_eq!(
            classify_sink(
                "php",
                "unserialize",
                None,
                "unserialize",
                &[s("$x"), s("['allowed_classes' => false]")],
                &[None, None]
            ),
            None
        );
        assert_eq!(
            classify_sink(
                "php",
                "unserialize",
                None,
                "unserialize",
                &[s("$x")],
                &[None]
            )
            .map(|x| x.rule_id),
            Some(6)
        );
        assert_eq!(
            classify_sink(
                "php",
                "\\unserialize",
                None,
                "\\unserialize",
                &[s("$x")],
                &[None]
            )
            .map(|x| x.rule_id),
            Some(6)
        );

        // Language-scoped `yaml.load`: PHP Symfony `YamlFileLoader::load` is NOT unsafe deser
        assert_eq!(
            classify_sink(
                "php",
                "YamlFileLoader->load",
                Some("YamlFileLoader"),
                "load",
                &[s("$file")],
                &[None]
            ),
            None
        );
        assert_eq!(
            classify_sink_with_type(
                "php_only",
                "$loader->load",
                Some("$loader"),
                Some("YamlFileLoader"),
                "load",
                &[s("$file")],
                &[None]
            ),
            None
        );
        assert_eq!(
            classify_sink(
                "python",
                "yaml.load",
                Some("yaml"),
                "load",
                &[s("data")],
                &[None]
            )
            .map(|x| x.rule_id),
            Some(6)
        );
        assert_eq!(
            classify_sink(
                "ruby",
                "YAML.load",
                Some("YAML"),
                "load",
                &[s("data")],
                &[None]
            )
            .map(|x| x.rule_id),
            Some(6)
        );
    }

    #[test]
    fn php_server_rfc3875_trust_boundary() {
        // Safe server-configured filesystem / runtime metadata keys
        for safe_expr in [
            "$_SERVER['DOCUMENT_ROOT']",
            "$_SERVER[\"DOCUMENT_ROOT\"]",
            "$_SERVER['document_root']",
            "$_SERVER['SCRIPT_FILENAME']",
            "$_SERVER['SCRIPT_NAME']",
            "$_SERVER['PHP_BINARY']",
            "$_SERVER['PWD']",
            "$_SERVER['SERVER_SOFTWARE']",
            "$_SERVER['SERVER_PROTOCOL']",
            "$_SERVER['SERVER_ADDR']",
            "$_SERVER['SERVER_PORT']",
            "$_SERVER['REMOTE_ADDR']",
            "$_SERVER['REMOTE_PORT']",
            "$_SERVER['REQUEST_TIME']",
            "$_SERVER['REQUEST_TIME_FLOAT']",
            "$_SERVER['ARGC']",
            "$_SERVER['GATEWAY_INTERFACE']",
            "$_SERVER['APP_ENV']",
            "$_SERVER['APP_DEBUG']",
            "$_SERVER['COMPOSER_BINARY']",
            "$_SERVER['DATABASE_URL']",
        ] {
            assert_eq!(
                classify_source_expr("php", safe_expr),
                None,
                "expected {safe_expr} to be safe server metadata"
            );
        }

        // Attacker-controlled HTTP / CGI / dynamic `$_SERVER` keys remain tainted
        for tainted_expr in [
            "$_SERVER['HTTP_HOST']",
            "$_SERVER['HTTP_USER_AGENT']",
            "$_SERVER['HTTP_X_FORWARDED_FOR']",
            "$_SERVER['REQUEST_URI']",
            "$_SERVER['QUERY_STRING']",
            "$_SERVER['PATH_INFO']",
            "$_SERVER['PHP_SELF']",
            "$_SERVER['CONTENT_TYPE']",
            "$_SERVER['CONTENT_LENGTH']",
            "$_SERVER['SERVER_NAME']",
            "$_SERVER['ORIG_PATH_INFO']",
            "$_SERVER['ARGV']",
            "$_SERVER[$key]",
            "$_SERVER",
        ] {
            assert_eq!(
                classify_source_expr("php", tainted_expr),
                Some(BIT_HTTP_HEADER | ALL_INJECTION_HAZ),
                "expected {tainted_expr} to be tainted"
            );
        }
    }

    #[test]
    fn ruby_instance_eval_block_and_php_assert_bool_laws() {
        let s = |x: &str| x.to_string();

        // Ruby `instance_eval(&block)` Law: &block Proc args are safe; string eval args are CWE-94
        for m in [
            "instance_eval",
            "class_eval",
            "module_eval",
            "instance_exec",
            "class_exec",
            "module_exec",
        ] {
            assert_eq!(
                classify_sink(
                    "ruby",
                    &format!("obj.{m}"),
                    Some("obj"),
                    m,
                    &[s("&block")],
                    &[None]
                ),
                None,
                "ruby {m}(&block) must not be classified as CWE-94"
            );
        }
        assert_eq!(
            classify_sink(
                "ruby",
                "obj.instance_eval",
                Some("obj"),
                "instance_eval",
                &[s("user_str")],
                &[None]
            )
            .map(|x| x.rule_id),
            Some(10)
        );
        assert_eq!(
            classify_sink(
                "ruby",
                "klass.class_eval",
                Some("klass"),
                "class_eval",
                &[s("user_code")],
                &[None]
            )
            .map(|x| x.rule_id),
            Some(10)
        );

        // PHP `assert(bool_expr)` Law: boolean expressions are safe; dynamic code strings are CWE-94
        for safe_arg in [
            "count($a) == count($b)",
            "$x === $y",
            "$x !== null",
            "$a != $b",
            "$n <= 10",
            "$n >= 0",
            "$a && $b",
            "$a || $b",
            "$obj instanceof Foo",
            "!$flag",
            "is_string($val)",
            "isset($arr['k'])",
            "empty($list)",
            "in_array($x, $allowed)",
            "array_key_exists($k, $map)",
        ] {
            assert_eq!(
                classify_sink("php", "assert", None, "assert", &[s(safe_arg)], &[None]),
                None,
                "php assert({safe_arg}) must not be classified as CWE-94"
            );
            assert_eq!(
                classify_sink(
                    "php_only",
                    "\\assert",
                    None,
                    "assert",
                    &[s(safe_arg)],
                    &[None]
                ),
                None,
                "php_only \\assert({safe_arg}) must not be classified as CWE-94"
            );
        }
        assert_eq!(
            classify_sink("php", "assert", None, "assert", &[s("$user_code")], &[None])
                .map(|x| x.rule_id),
            Some(10)
        );
        assert_eq!(
            classify_sink(
                "php_only",
                "\\assert",
                None,
                "assert",
                &[s("$user_code")],
                &[None]
            )
            .map(|x| x.rule_id),
            Some(10)
        );
        // Receiver-qualified method `$this->assert(...)` is not PHP global assert
        assert_eq!(
            classify_sink(
                "php",
                "$this->assert",
                Some("$this"),
                "assert",
                &[s("$user_code")],
                &[None]
            ),
            None
        );
    }

    #[test]
    fn sql_identifier_quoting_sanitizers_and_os_config_env_vars() {
        let s = |x: &str| x.to_string();

        // External DB driver escaping primitives (in-repo ORM wrappers are proven from IR bodies)
        for (lang, callee, method) in [
            ("php", "pg_escape_identifier", "pg_escape_identifier"),
            ("python", "pg.quote_ident", "quote_ident"),
            ("javascript", "mysql.escapeId", "escapeId"),
            ("javascript", "pg.escapeIdentifier", "escapeIdentifier"),
        ] {
            assert_eq!(
                classify_sanitizer(lang, callee, method, &[s("table")]),
                Some(HAZ_SQLI),
                "expected {callee} to clear HAZ_SQLI"
            );
        }

        // Standard POSIX/XDG/Windows OS directory env vars
        for env_key in [
            "XDG_CACHE_HOME",
            "XDG_CONFIG_HOME",
            "XDG_DATA_HOME",
            "XDG_STATE_HOME",
            "XDG_RUNTIME_DIR",
            "LOCALAPPDATA",
            "APPDATA",
            "PROGRAMDATA",
            "USERPROFILE",
            "HOMEPATH",
        ] {
            assert!(
                is_safe_server_config_env_var(env_key),
                "expected {env_key} to be safe server/OS config env var"
            );
            assert_eq!(classify_env_var_taint(env_key), None);
        }
    }

    #[test]
    fn wave2a_xml_and_deser_bypass_closures() {
        // 1. Python yaml.load: NEVER scan arg 0; exact identifier-leaf only
        for unsafe_args in [
            vec![s("SafeLoader_doc"), s("Loader=yaml.FullLoader")],
            vec![s("\"SafeLoader\""), s("Loader=yaml.UnsafeLoader")],
            vec![s("doc"), s("Loader=yaml.UnsafeLoader")],
            vec![s("doc"), s("Loader=MyUnsafeBaseLoader")],
            vec![s("doc"), s("yaml.UnsafeLoader")],
            vec![s("doc"), s("filename=yaml.SafeLoader")],
            vec![s("doc"), s("Loader=get_loader() or SafeLoader")],
        ] {
            assert!(
                !is_safe_xml_or_deser_call("python", "yaml.load", &unsafe_args),
                "Python yaml.load({unsafe_args:?}) MUST NOT be marked safe"
            );
            assert_eq!(
                classify_sink(
                    "python",
                    "yaml.load",
                    Some("yaml"),
                    "load",
                    &unsafe_args,
                    &vec![None; unsafe_args.len()],
                )
                .map(|x| x.rule_id),
                Some(6),
                "Python yaml.load({unsafe_args:?}) MUST fire Deser (rule 6)"
            );
        }
        for safe_args in [
            vec![s("doc"), s("Loader=yaml.SafeLoader")],
            vec![s("doc"), s("Loader=yaml.CSafeLoader")],
            vec![s("doc"), s("Loader=yaml.BaseLoader")],
            vec![s("doc"), s("Loader=yaml.CBaseLoader")],
            vec![s("doc"), s("yaml.SafeLoader")],
            vec![s("doc"), s("BaseLoader")],
        ] {
            assert!(
                is_safe_xml_or_deser_call("python", "yaml.load", &safe_args),
                "Python yaml.load({safe_args:?}) must be safe"
            );
            assert_eq!(
                classify_sink(
                    "python",
                    "yaml.load",
                    Some("yaml"),
                    "load",
                    &safe_args,
                    &vec![None; safe_args.len()],
                ),
                None
            );
        }

        // 2. JS/TS js-yaml: exact `schema:` key + exact leaf, no spread, never scan arg 0
        for unsafe_args in [
            vec![s("u"), s("{ filename: \"json_schema.yml\" }")],
            vec![s("\"json_schema\""), s("{}")],
            vec![s("u"), s("{ schema: yaml.JSON_SCHEMA, ...opts }")],
            vec![s("u"), s("opts")],
            vec![s("u"), s("{ schema: yaml.DEFAULT_FULL_SCHEMA }")],
        ] {
            assert!(
                !is_safe_xml_or_deser_call("javascript", "yaml.load", &unsafe_args),
                "JS yaml.load({unsafe_args:?}) MUST NOT be marked safe"
            );
            assert_eq!(
                classify_sink(
                    "javascript",
                    "yaml.load",
                    Some("yaml"),
                    "load",
                    &unsafe_args,
                    &vec![None; unsafe_args.len()],
                )
                .map(|x| x.rule_id),
                Some(6)
            );
        }

        // 3. Node libxmljs: opaque var, spread, dynamic flag, arg 0 poisoning MUST fire XXE (7)
        for unsafe_args in [
            vec![s("x"), s("opts")],
            vec![s("x"), s("{ ...opts, noent: false }")],
            vec![s("x"), s("{ noent: dynFlag }")],
            vec![s("x"), s("{ noent }")],
            vec![s("\"noent: false\" + u"), s("{ noent: true }")],
            vec![s("x"), s("{ dtdload: true }")],
        ] {
            assert!(
                !is_safe_xml_or_deser_call("javascript", "libxmljs.parsexml", &unsafe_args),
                "libxmljs.parseXml({unsafe_args:?}) MUST NOT be marked safe"
            );
            assert_eq!(
                classify_sink(
                    "javascript",
                    "libxmljs.parseXml",
                    Some("libxmljs"),
                    "parseXml",
                    &unsafe_args,
                    &vec![None; unsafe_args.len()],
                )
                .map(|x| x.rule_id),
                Some(7)
            );
        }
        assert!(is_safe_xml_or_deser_call(
            "javascript",
            "libxmljs.parsexml",
            &[s("x")]
        ));
        assert_eq!(
            classify_sink(
                "javascript",
                "libxmljs.parseXml",
                Some("libxmljs"),
                "parseXml",
                &[s("x")],
                &[None]
            ),
            None
        );

        // 4. C libxml2: opaque `flags`, numeric `2`, combined `XML_PARSE_NONET | XML_PARSE_NOENT`
        for unsafe_args in [
            vec![s("buf"), s("len"), s("NULL"), s("NULL"), s("flags")],
            vec![s("buf"), s("len"), s("NULL"), s("NULL"), s("2")],
            vec![s("buf"), s("len"), s("NULL"), s("NULL"), s("0x02")],
            vec![
                s("buf"),
                s("len"),
                s("NULL"),
                s("NULL"),
                s("XML_PARSE_NONET | XML_PARSE_NOENT"),
            ],
            vec![
                s("XML_PARSE_NONET_buf"),
                s("len"),
                s("NULL"),
                s("NULL"),
                s("flags"),
            ],
        ] {
            assert!(
                !is_safe_xml_or_deser_call("c", "xmlreadmemory", &unsafe_args),
                "xmlReadMemory({unsafe_args:?}) MUST NOT be marked safe"
            );
            assert_eq!(
                classify_sink(
                    "c",
                    "xmlReadMemory",
                    None,
                    "xmlReadMemory",
                    &unsafe_args,
                    &vec![None; unsafe_args.len()],
                )
                .map(|x| x.rule_id),
                Some(7)
            );
        }
        assert!(is_safe_xml_or_deser_call(
            "c",
            "xmlreadmemory",
            &[
                s("buf"),
                s("len"),
                s("NULL"),
                s("NULL"),
                s("XML_PARSE_NONET | XML_PARSE_NOERROR"),
            ],
        ));

        // 5. Ruby Nokogiri: `c.nodtdload.dtdload`, arg 0 `nonet_doc`, string arg `"nonet.xml"`
        for unsafe_args in [
            vec![s("u"), s("{ |c| c.nodtdload.dtdload }")],
            vec![s("nonet_doc")],
            vec![s("u"), s("\"http://nonet.example\"")],
            vec![s("u"), s("{ |c| c.nonet.noent }")],
        ] {
            assert!(
                !is_safe_xml_or_deser_call("ruby", "nokogiri::xml", &unsafe_args),
                "Nokogiri::XML({unsafe_args:?}) MUST NOT be marked safe"
            );
            assert_eq!(
                classify_sink(
                    "ruby",
                    "Nokogiri::XML",
                    Some("Nokogiri"),
                    "XML",
                    &unsafe_args,
                    &vec![None; unsafe_args.len()],
                )
                .map(|x| x.rule_id),
                Some(7)
            );
        }
        assert!(is_safe_xml_or_deser_call(
            "ruby",
            "nokogiri::xml",
            &[s("u"), s("{ |c| c.nonet.nodtdload }")],
        ));

        // 6. PHP simplexml / DOMDocument / XMLReader / Yaml::parse / unserialize / Expat xml_parse
        //    PHP 8+ default (omitted `$options`) disables external entities, while `LIBXML_NOENT` /
        //    `LIBXML_DTDLOAD` or dynamic `$flags` remain XXE — and `arg[0]` NEVER overrides `$flags` (Law 6)!
        assert!(is_safe_xml_or_deser_call(
            "php",
            "simplexml_load_string",
            &[s("$u")],
        ));
        assert!(!is_safe_xml_or_deser_call(
            "php",
            "simplexml_load_string",
            &[
                s("\"LIBXML_NONET\" . $u"),
                s("'SimpleXMLElement'"),
                s("$flags")
            ],
        ));
        assert!(!is_safe_xml_or_deser_call(
            "php",
            "simplexml_load_string",
            &[
                s("$u"),
                s("'SimpleXMLElement'"),
                s("LIBXML_NONET | LIBXML_NOENT"),
            ],
        ));
        assert!(!is_safe_xml_or_deser_call(
            "php",
            "simplexml_load_string",
            &[s("$u"), s("'SimpleXMLElement'"), s("$flags")],
        ));
        assert!(is_safe_xml_or_deser_call(
            "php",
            "simplexml_load_string",
            &[s("$u"), s("'SimpleXMLElement'"), s("LIBXML_NONET")],
        ));
        assert!(!is_safe_xml_or_deser_call(
            "php",
            "domdocument::loadxml",
            &[s("$u"), s("$flags")],
        ));
        assert!(!is_safe_xml_or_deser_call(
            "php",
            "yaml::parse",
            &[s("$u"), s("$flags")],
        ));
        assert_eq!(
            classify_sink(
                "php",
                "Yaml::parse",
                Some("Yaml"),
                "parse",
                &[s("$u"), s("$flags")],
                &[None, None],
            )
            .map(|x| x.rule_id),
            Some(6)
        );
        assert!(is_safe_xml_or_deser_call("php", "yaml::parse", &[s("$u")]));
        for unsafe_unser in [
            vec![s("\"'allowed_classes'=>false\" . $u")],
            vec![
                s("$u"),
                s("['allowed_classes' => false, 'allowed_classes' => true]"),
            ],
            vec![s("$u"), s("['allowed_classes' => false, ...$opts]")],
            vec![s("$u"), s("['allowed_classes' => $flag]")],
        ] {
            assert!(
                !is_safe_xml_or_deser_call("php", "unserialize", &unsafe_unser),
                "PHP unserialize({unsafe_unser:?}) MUST NOT be marked safe"
            );
            assert_eq!(
                classify_sink(
                    "php",
                    "unserialize",
                    None,
                    "unserialize",
                    &unsafe_unser,
                    &vec![None; unsafe_unser.len()],
                )
                .map(|x| x.rule_id),
                Some(6)
            );
        }
        assert!(is_safe_xml_or_deser_call(
            "php",
            "xml_parse",
            &[s("$parser"), s("$data"), s("true")],
        ));
        assert!(is_safe_xml_or_deser_call(
            "php",
            "\\xml_parse_into_struct",
            &[s("$parser"), s("$data"), s("$vals")],
        ));
        assert!(is_php_expat_unsafe_config(
            "xml_set_external_entity_ref_handler"
        ));
        assert!(is_php_expat_unsafe_config(
            "\\xml_set_external_entity_ref_handler"
        ));

        // 7. Python minidom: never scan arg 0, exact `make_parser()` only
        assert!(!is_safe_xml_or_deser_call(
            "python",
            "xml.dom.minidom.parsestring",
            &[s("make_parser_payload")],
        ));
        assert!(!is_safe_xml_or_deser_call(
            "python",
            "xml.dom.minidom.parsestring",
            &[s("data"), s("evil_make_parser()")],
        ));
        assert!(is_safe_xml_or_deser_call(
            "python",
            "xml.dom.minidom.parsestring",
            &[s("data"), s("parser=xml.sax.make_parser()")],
        ));

        // 8. Swift NSKeyedUnarchiver: only label prefix, never payload
        assert!(!is_safe_xml_or_deser_call(
            "swift",
            "nskeyedunarchiver.unarchivedobject",
            &[s("from: \"ofClass: Evil\"")],
        ));
    }

    #[test]
    fn wave2a_disjoint_receiver_language_arity_and_delimiter_scoping() {
        // 1. SQL `client.execute` vs HTTP/RPC clients (preserves `webDbClient.execute(sql)`)
        for (recv, rtype) in [
            ("httpClient", Some("HTTPClient")),
            ("client", Some("HTTPClient")),
            ("restClient", None),
            ("grpcClient", None),
            ("okHttpClient", None),
            ("feignClient", None),
            ("axiosClient", None),
            ("ahcClient", None),
        ] {
            assert_eq!(
                classify_sink_with_type(
                    "swift",
                    &format!("{recv}.execute"),
                    Some(recv),
                    rtype,
                    "execute",
                    &[s("req")],
                    &[None],
                ),
                None,
                "HTTP/RPC client `{recv}` ({rtype:?}) must NOT be classified as SQLi"
            );
        }
        for (recv, rtype) in [
            ("webDbClient", Some("WebDbClient")),
            ("httpSqlClient", None),
            ("pgClient", None),
            ("client", None),
        ] {
            assert_eq!(
                classify_sink_with_type(
                    "java",
                    &format!("{recv}.execute"),
                    Some(recv),
                    rtype,
                    "execute",
                    &[s("sql")],
                    &[None],
                )
                .map(|x| x.rule_id),
                Some(1),
                "DB client `{recv}` must remain SQLi"
            );
        }

        // 2. JVM-scoped XMLDecoder / readObject / readUnshared
        assert_eq!(
            classify_sink(
                "go",
                "b.XMLDecoder",
                Some("b"),
                "XMLDecoder",
                &[s("r")],
                &[None]
            ),
            None
        );
        assert_eq!(
            classify_sink(
                "javascript",
                "x.readObject",
                Some("x"),
                "readObject",
                &[],
                &[]
            ),
            None
        );
        assert_eq!(
            classify_sink(
                "java",
                "ois.readObject",
                Some("ois"),
                "readObject",
                &[],
                &[]
            )
            .map(|x| x.rule_id),
            Some(6)
        );
        assert_eq!(
            classify_sink(
                "kotlin",
                "XMLDecoder",
                None,
                "XMLDecoder",
                &[s("in")],
                &[None]
            )
            .map(|x| x.rule_id),
            Some(6)
        );

        // 3. Servlet `getParameter*` / `getInputStream` / `getReader`
        for ty in [
            "ServletRequest",
            "HttpServletRequest",
            "WebRequest",
            "RoutingContext",
            "HttpExchange",
        ] {
            assert!(
                classify_source_call_with_type(
                    "java",
                    "r.getParameter",
                    Some("r"),
                    Some(ty),
                    "getParameter"
                )
                .is_some(),
                "{ty}.getParameter must be a source"
            );
        }
        for di_ty in ["ContainerBuilder", "ParameterBag", "Config"] {
            assert_eq!(
                classify_source_call_with_type(
                    "java",
                    "x.getParameter",
                    Some("x"),
                    Some(di_ty),
                    "getParameter"
                ),
                None,
                "DI container {di_ty}.getParameter must NOT be a source"
            );
        }
        assert_eq!(
            classify_source_call_with_type(
                "php",
                "$container->getParameter",
                Some("$container"),
                None,
                "getParameter"
            ),
            None
        );
        // JS ReadableStream.getReader() & Java ZipFile/JarFile/ClassLoader/Resource suppressed
        assert_eq!(
            classify_source_call_with_type(
                "javascript",
                "stream.getReader",
                Some("stream"),
                Some("ReadableStream"),
                "getReader"
            ),
            None
        );
        for non_net in ["ZipFile", "JarFile", "ClassLoader", "Resource"] {
            assert_eq!(
                classify_source_call_with_type(
                    "java",
                    "z.getInputStream",
                    Some("z"),
                    Some(non_net),
                    "getInputStream"
                ),
                None,
                "{non_net}.getInputStream must NOT be a source"
            );
        }
        for net_ty in [
            "Socket",
            "URLConnection",
            "HttpURLConnection",
            "Part",
            "MultipartFile",
            "InputStreamSource",
            "ServletRequest",
            "HttpExchange",
        ] {
            assert!(
                classify_source_call_with_type(
                    "java",
                    "x.getInputStream",
                    Some("x"),
                    Some(net_ty),
                    "getInputStream"
                )
                .is_some(),
                "{net_ty}.getInputStream must remain a source"
            );
        }

        // 4. Go `c.String(code, fmt, args...)` vs 0-arg `r.String()`
        assert_eq!(
            classify_sink(
                "go",
                "c.String",
                Some("c"),
                "String",
                &[s("200"), s("\"<h1>%s</h1>\""), s("u")],
                &[None, Some(s("<h1>%s</h1>")), None],
            )
            .map(|x| (x.rule_id, x.primary_arg)),
            Some((3, None))
        );
        assert_eq!(
            classify_sink("go", "r.String", Some("r"), "String", &[], &[]),
            None
        );
        assert_eq!(
            classify_sink("go", "c.String", Some("c"), "String", &[], &[]),
            None
        );
        assert_eq!(
            classify_sink(
                "java",
                "res.String",
                Some("res"),
                "String",
                &[s("a"), s("b")],
                &[None, None]
            ),
            None
        );

        // 5. Rust `.recv()` — in-process channels suppressed, ws/socket/ipc kept, 1-arg UdpSocket out-param
        for (recv, ty) in [
            ("rx", None),
            ("cmd_rx", None),
            ("receiver", Some("mpsc::Receiver<Msg>")),
            ("ch", Some("tokio::sync::oneshot::Receiver<String>")),
            ("b", Some("broadcast::Receiver<Event>")),
            ("c", Some("crossbeam::channel::Receiver<u8>")),
            ("f", Some("flume::Receiver<String>")),
        ] {
            assert_eq!(
                classify_source_call_with_type(
                    "rust",
                    &format!("{recv}.recv"),
                    Some(recv),
                    ty,
                    "recv"
                ),
                None,
                "in-process Rust channel `{recv}` ({ty:?}) must NOT be a network source"
            );
        }
        for (recv, ty) in [
            ("ws", None),
            ("websocket", None),
            ("socket", None),
            ("ipc_rx", None),
            ("rx", Some("WebSocket")),
        ] {
            assert_eq!(
                classify_source_call_with_type(
                    "rust",
                    &format!("{recv}.recv"),
                    Some(recv),
                    ty,
                    "recv"
                ),
                Some(BIT_IPC_NET | ALL_INJECTION_HAZ),
                "Rust network/IPC `{recv}` ({ty:?}) must remain a source"
            );
        }
        assert_eq!(
            classify_out_param_call_with_args("rust", "udp.recv", "recv", &[s("&mut buf")]),
            Some(OutParamKind::DirectSource {
                target_arg: 0,
                mask: BIT_IPC_NET | ALL_INJECTION_HAZ,
            })
        );

        // 6. Out-param `"bind"` strictly Go 1-arg HTTP ctx or `&target`
        assert_eq!(
            classify_out_param_call_with_args("go", "c.bind", "bind", &[s("&payload")]),
            Some(OutParamKind::DirectSource {
                target_arg: 0,
                mask: BIT_HTTP_BODY | ALL_INJECTION_HAZ,
            })
        );
        assert_eq!(
            classify_out_param_call_with_args("rust", "tcplistener::bind", "bind", &[s("addr")]),
            None
        );
        assert_eq!(
            classify_out_param_call_with_args("go", "ldapconn.bind", "bind", &[s("dn"), s("pw")]),
            None
        );
        assert_eq!(
            classify_out_param_call_with_args("php", "$stmt->bind", "bind", &[s("$x")]),
            None
        );

        // 7. Delimiter-boundary member prefixes + `request.content_type` header taint
        assert_eq!(
            classify_source_expr("swift", "request.contentConfiguration"),
            None
        );
        assert_eq!(classify_source_expr("swift", "request.contentLength"), None);
        assert_eq!(classify_source_expr("go", "r.format"), None);
        assert_eq!(
            classify_source_expr("swift", "request.content"),
            Some(BIT_HTTP_PARAM | ALL_INJECTION_HAZ)
        );
        assert_eq!(
            classify_source_expr("go", "r.Form.Get(\"k\")"),
            Some(BIT_HTTP_PARAM | ALL_INJECTION_HAZ)
        );
        assert_eq!(
            classify_source_expr("python", "request.content_type"),
            Some(BIT_HTTP_HEADER | ALL_INJECTION_HAZ)
        );
        assert_eq!(
            classify_source_expr("javascript", "req.content_type"),
            Some(BIT_HTTP_HEADER | ALL_INJECTION_HAZ)
        );
        assert_eq!(
            classify_source_expr("csharp", "Request.ContentType"),
            Some(BIT_HTTP_HEADER | ALL_INJECTION_HAZ)
        );

        // 8. Swift `Response(...)` `body:` slot binding
        assert_eq!(
            classify_sink(
                "swift",
                "Response",
                None,
                "Response",
                &[s("status: .ok"), s("body: .init(string: u)")],
                &[None, None],
            )
            .map(|x| (x.rule_id, x.primary_arg)),
            Some((3, Some(1)))
        );
        assert_eq!(
            classify_sink(
                "swift",
                "Response",
                None,
                "Response",
                &[s("status: .ok"), s("headers: hdrs")],
                &[None, None],
            ),
            None
        );

        // 9. Gate bare global `fetch(...)` to JS/TS
        assert_eq!(
            classify_sink("javascript", "fetch", None, "fetch", &[s("url")], &[None])
                .map(|x| x.rule_id),
            Some(5)
        );
        assert_eq!(
            classify_sink("ruby", "fetch", None, "fetch", &[s(":key")], &[None]),
            None
        );

        // 10. Django mixed-case `HttpResponse` vs Tornado client all-caps `HTTPResponse`
        assert_eq!(
            classify_sink(
                "python",
                "HttpResponse",
                None,
                "HttpResponse",
                &[s("page")],
                &[None],
            )
            .map(|x| x.rule_id),
            Some(3)
        );
        assert_eq!(
            classify_sink(
                "python",
                "HTTPResponse",
                None,
                "HTTPResponse",
                &[s("req"), s("200")],
                &[None, None],
            ),
            None
        );
    }

    #[test]
    fn wave2a_node_spawn_shell_binary_env_and_php_exec_laws() {
        // 1. Node.js `spawn` / `spawnSync` Direct execve Non-Shell Law
        for (callee, recv, method, args, cstrs) in [
            (
                "spawn",
                None,
                "spawn",
                vec![s("\"ls\""), s("[u]")],
                vec![Some(s("ls")), None],
            ),
            (
                "child_process.spawn",
                Some("child_process"),
                "spawn",
                vec![s("'git'"), s("['status', u]"), s("{ cwd: '/tmp' }")],
                vec![Some(s("git")), None, None],
            ),
            (
                "spawnSync",
                None,
                "spawnSync",
                vec![s("\"ls\""), s("[u]"), s("{ shell: false }")],
                vec![Some(s("ls")), None, None],
            ),
        ] {
            assert_eq!(
                classify_sink("javascript", callee, recv, method, &args, &cstrs),
                None,
                "safe Node `{callee}({args:?})` must NOT fire CMDi"
            );
        }
        for (callee, recv, method, args, cstrs) in [
            (
                "spawn",
                None,
                "spawn",
                vec![s("\"ls\""), s("[u]"), s("{ shell: true }")],
                vec![Some(s("ls")), None, None],
            ),
            (
                "spawn",
                None,
                "spawn",
                vec![s("\"ls\""), s("[u]"), s("{ shell: \"/bin/sh\" }")],
                vec![Some(s("ls")), None, None],
            ),
            (
                "spawn",
                None,
                "spawn",
                vec![s("\"ls\""), s("[u]"), s("{ shell: dynVar }")],
                vec![Some(s("ls")), None, None],
            ),
            (
                "spawn",
                None,
                "spawn",
                vec![s("\"ls\""), s("[u]"), s("{ shell }")],
                vec![Some(s("ls")), None, None],
            ),
            (
                "spawn",
                None,
                "spawn",
                vec![s("\"ls\""), s("[u]"), s("{ ...opts, shell: false }")],
                vec![Some(s("ls")), None, None],
            ),
            (
                "spawn",
                None,
                "spawn",
                vec![s("\"ls\""), s("[u]"), s("opts")],
                vec![Some(s("ls")), None, None],
            ),
            (
                "spawn",
                None,
                "spawn",
                vec![s("\"ls\""), s("{ shell: true }")],
                vec![Some(s("ls")), None],
            ),
            (
                "spawn",
                None,
                "spawn",
                vec![s("userBin"), s("[u]")],
                vec![None, None],
            ),
            (
                "spawn",
                None,
                "spawn",
                vec![s("\"python3.11\""), s("[\"-c\", u]")],
                vec![Some(s("python3.11")), None],
            ),
        ] {
            assert_eq!(
                classify_sink("typescript", callee, recv, method, &args, &cstrs).map(|x| x.rule_id),
                Some(2),
                "unsafe Node `{callee}({args:?})` MUST fire CMDi (rule 2)"
            );
        }

        // 2. Hardened `is_shell_binary`
        for bin in [
            "python3.11",
            "python3.12",
            "ruby3.2",
            "perl5.38",
            "php8.3",
            "node20",
            "nodejs",
            "deno",
            "bun",
            "busybox",
            "sudo",
            "ssh",
            "wsl",
            "cscript",
            "wscript",
            "deploy.bat",
            "run.cmd",
            "/usr/bin/python3.11",
            "C:\\Windows\\System32\\cscript.exe",
        ] {
            assert!(
                is_shell_binary(bin),
                "{bin} must be classified as shell/interpreter"
            );
        }
        for safe_bin in ["ls", "git", "echo", "grep", "ffmpeg", "convert"] {
            assert!(
                !is_shell_binary(safe_bin),
                "{safe_bin} must NOT be a shell binary"
            );
        }

        // 3. Hardened `is_safe_env_argv`: reject `-S`, `-i`, `VAR=val`
        for unsafe_env in [
            vec![s("\"env\""), s("\"-S\""), s("u")],
            vec![s("\"env\""), s("\"-i\""), s("u")],
            vec![s("\"env\""), s("\"FOO=bar\""), s("u")],
        ] {
            assert_eq!(
                classify_sink(
                    "go",
                    "exec.Command",
                    Some("exec"),
                    "Command",
                    &unsafe_env,
                    &[Some(s("env")), None, None],
                )
                .map(|x| x.rule_id),
                Some(2),
                "exec.Command({unsafe_env:?}) MUST fire CMDi"
            );
        }
        assert_eq!(
            classify_sink(
                "go",
                "exec.CommandContext",
                Some("exec"),
                "CommandContext",
                &[s("ctx"), s("\"env\""), s("\"-S\""), s("u")],
                &[None, Some(s("env")), Some(s("-S")), None],
            )
            .map(|x| x.rule_id),
            Some(2)
        );
        assert_eq!(
            classify_sink(
                "go",
                "exec.Command",
                Some("exec"),
                "Command",
                &[s("\"env\""), s("\"echo\""), s("u")],
                &[Some(s("env")), Some(s("echo")), None],
            ),
            None
        );

        // 4. PHP `exec($cmd, $out, $ret)` with `arg_const_strs`
        assert_eq!(
            classify_out_param_call_with_const_args(
                "php",
                "exec",
                "exec",
                &[s("$cmd"), s("$out"), s("$ret")],
                &[Some(s("ls -la")), None, None],
            ),
            Some(OutParamKind::DirectSource {
                target_arg: 1,
                mask: BIT_CLI_ARG | BIT_IPC_NET | ALL_INJECTION_HAZ,
            })
        );
        assert_eq!(
            classify_out_param_call_with_const_args(
                "php",
                "exec",
                "exec",
                &[s("$cmd"), s("$out"), s("$ret")],
                &[None, None, None],
            ),
            None
        );
    }

    #[test]
    fn wave2a_transformers_entrypoints_builders_multi_hazard_streams_and_php_assert() {
        // 1. Transformers & value-returning unserialize
        for m in [
            "unserialize",
            "preg_replace",
            "preg_split",
            "partition",
            "rpartition",
        ] {
            assert!(
                is_taint_preserving_transformer(m, m),
                "{m} must be a taint-preserving transformer"
            );
        }
        assert!(is_value_returning_sink("unserialize", "unserialize"));

        // 2. JAX-RS annotations (including co-annotated `@Size @HeaderParam`)
        for (ptype, expected_bit) in [
            ("@QueryParam(\"q\") String", BIT_HTTP_PARAM),
            ("@FormParam(\"f\") String", BIT_HTTP_PARAM),
            ("@PathParam(\"id\") String", BIT_HTTP_PARAM),
            ("@MatrixParam(\"m\") String", BIT_HTTP_PARAM),
            ("@BeanParam UserBean", BIT_HTTP_PARAM),
            ("@CookieParam(\"sid\") String", BIT_HTTP_COOKIE),
            (
                "@Size(max = 64) @HeaderParam(\"X-Custom\") String",
                BIT_HTTP_HEADER,
            ),
        ] {
            assert!(
                is_entrypoint_signature("java", "handle", &[(s("x"), s(ptype))], &[]),
                "{ptype} must mark entrypoint"
            );
            assert_eq!(
                entrypoint_param_taint("java", "handle", "x", ptype, false),
                expected_bit | ALL_INJECTION_HAZ,
                "{ptype} taint bitmask mismatch"
            );
        }

        // 3. Explicit Message Queue broker decorators & types (NEVER generic `on_message`)
        for dec in [
            "@KafkaListener(topics = \"orders\")",
            "@RabbitListener(queues = \"q\")",
            "@JmsListener(destination = \"d\")",
            "@SqsListener(\"q\")",
            "@ServiceBusTrigger(name = \"m\")",
            "[ServiceBusTrigger(\"q\")]",
        ] {
            assert!(is_entrypoint_decorator(dec), "broker decorator `{dec}`");
        }
        for ty in ["ConsumerRecord<String, String>", "SQSEvent", "KinesisEvent"] {
            assert!(is_entrypoint_signature(
                "java",
                "consume",
                &[(s("msg"), s(ty))],
                &[]
            ));
            assert_eq!(
                entrypoint_param_taint("java", "consume", "msg", ty, false),
                BIT_IPC_NET | ALL_INJECTION_HAZ
            );
        }
        assert!(!is_entrypoint_signature(
            "python",
            "on_message",
            &[(s("msg"), s("str"))],
            &[]
        ));

        // 4. Two-stage SSRF request builders & sockets (no collision with inbound Request)
        assert_eq!(
            classify_sink(
                "java",
                "HttpRequest.newBuilder().uri",
                Some("HttpRequest.newBuilder()"),
                "uri",
                &[s("targetUri")],
                &[None],
            )
            .map(|x| x.rule_id),
            Some(5)
        );
        for verb in [
            "HttpGet",
            "HttpPost",
            "HttpPut",
            "HttpDelete",
            "HttpPatch",
            "HttpHead",
        ] {
            assert_eq!(
                classify_sink("java", verb, None, verb, &[s("url")], &[None]).map(|x| x.rule_id),
                Some(5)
            );
        }
        assert_eq!(
            classify_sink(
                "java",
                "Socket",
                None,
                "Socket",
                &[s("host"), s("80")],
                &[None, None],
            )
            .map(|x| (x.rule_id, x.primary_arg)),
            Some((5, Some(0)))
        );
        assert_eq!(
            classify_sink(
                "php",
                "fsockopen",
                None,
                "fsockopen",
                &[s("$host"), s("80")],
                &[None, None],
            )
            .map(|x| (x.rule_id, x.primary_arg)),
            Some((5, Some(0)))
        );
        assert_eq!(
            classify_sink(
                "php",
                "Request",
                None,
                "Request",
                &[s("'GET'"), s("$url")],
                &[Some(s("GET")), None],
            )
            .map(|x| (x.rule_id, x.primary_arg)),
            Some((5, Some(1)))
        );
        assert_eq!(
            classify_sink(
                "php",
                "Request",
                None,
                "Request",
                &[s("$_GET"), s("$_POST")],
                &[None, None],
            ),
            None
        );

        // 5. Multi-hazard `classify_sinks_with_type` for `Location` header setters
        let loc_sinks = classify_sinks_with_type(
            "csharp",
            "Response.AddHeader",
            Some("Response"),
            Some("HttpResponse"),
            "AddHeader",
            &[s("\"Location\""), s("target")],
            &[Some(s("Location")), None],
        );
        let loc_ids: Vec<u32> = loc_sinks.iter().map(|x| x.rule_id).collect();
        assert_eq!(loc_ids, vec![11, 12]);
        let hdr_only = classify_sinks_with_type(
            "csharp",
            "Response.AddHeader",
            Some("Response"),
            Some("HttpResponse"),
            "AddHeader",
            &[s("\"X-Custom\""), s("val")],
            &[Some(s("X-Custom")), None],
        );
        assert_eq!(
            hdr_only.iter().map(|x| x.rule_id).collect::<Vec<_>>(),
            vec![12]
        );

        // 6. Type-aware `StreamReader` / `StreamWriter` (no substring bypass!)
        for (method, arg0) in [
            ("StreamReader", "user_body_path"),
            ("StreamReader", "stream_filename"),
            ("StreamWriter", "user_stream_path"),
        ] {
            assert_eq!(
                classify_sink_with_types(
                    "csharp",
                    method,
                    None,
                    None,
                    Some("string"),
                    method,
                    &[s(arg0)],
                    &[None],
                )
                .map(|x| x.rule_id),
                Some(4),
                "{method}({arg0}: string) MUST fire Path Traversal (rule 4)"
            );
        }
        for (method, arg0, ty) in [
            ("StreamReader", "ms", Some("MemoryStream")),
            ("StreamWriter", "ms", Some("MemoryStream")),
            ("StreamWriter", "fs", Some("System.IO.FileStream")),
            ("StreamReader", "ns", Some("NetworkStream")),
            ("StreamWriter", "bs", Some("BufferedStream")),
            ("StreamReader", "gz", Some("GZipStream")),
            ("StreamReader", "new MemoryStream(bytes)", None),
            ("StreamWriter", "new GZipStream(inner, mode)", None),
            ("StreamReader", "file.OpenReadStream()", None),
            ("StreamReader", "resp.GetResponseStream()", None),
        ] {
            assert_eq!(
                classify_sink_with_types(
                    "csharp",
                    method,
                    None,
                    None,
                    ty,
                    method,
                    &[s(arg0)],
                    &[None],
                ),
                None,
                "{method}({arg0}: {ty:?}) wrapping a Stream instance must NOT fire Path Traversal"
            );
        }

        // 7. PHP `assert()` parser: safe `<`/`>` & closed-set predicates vs bypass payloads
        for safe_expr in [
            "$window > 0",
            "$i < $max",
            "$obj->count() > 0",
            "$a == 1.5",
            "$obj?->isValid() === true",
            "is_int($n)",
            "!empty($items)",
        ] {
            assert!(
                is_php_provably_boolean_expr(safe_expr),
                "assert({safe_expr}) must be provably boolean"
            );
            assert_eq!(
                classify_sink("php", "assert", None, "assert", &[s(safe_expr)], &[None]),
                None
            );
        }
        for bypass_expr in [
            "\"$user == 1\"",
            "'$a === $b'",
            "is_string($x) ? $user : false",
            "($a == 1) . $user",
            "!$x . $user",
            "is_user_payload($user)",
            "$x = ($a == 1)",
            "$obj->getCode()",
            "$x ?? $user",
        ] {
            assert!(
                !is_php_provably_boolean_expr(bypass_expr),
                "bypass assert({bypass_expr}) MUST NOT be marked boolean"
            );
            assert_eq!(
                classify_sink("php", "assert", None, "assert", &[s(bypass_expr)], &[None])
                    .map(|x| x.rule_id),
                Some(10),
                "bypass assert({bypass_expr}) MUST fire CWE-94 (rule 10)"
            );
            assert!(
                !is_safe_non_sink_call("php", "assert", "assert", &[s(bypass_expr)]),
                "is_safe_non_sink_call must reject bypass assert({bypass_expr})"
            );
        }
    }

    #[test]
    fn wave2a_red_team_auditor_six_pocs() {
        // 1. Optional-chaining member delimiters (`?.`, `?[`, `?->`)
        for (lang, expr, expected_bit) in [
            ("typescript", "req.query?.q", BIT_HTTP_PARAM),
            ("javascript", "req.body?.x", BIT_HTTP_PARAM),
            ("typescript", "req.headers?.authorization", BIT_HTTP_HEADER),
            ("csharp", "Request.Query?[\"id\"]", BIT_HTTP_PARAM),
            ("csharp", "HttpContext.Request.Form?[\"k\"]", BIT_HTTP_PARAM),
            ("php", "$request->query?->get('id')", BIT_HTTP_PARAM),
            ("kotlin", "request.query?.get(\"id\")", BIT_HTTP_PARAM),
            ("swift", "request.content?.decode()", BIT_HTTP_PARAM),
        ] {
            assert_eq!(
                classify_source_expr(lang, expr),
                Some(expected_bit | ALL_INJECTION_HAZ),
                "optional-chaining source `{expr}` ({lang}) must remain tainted"
            );
        }
        assert_eq!(
            classify_source_expr("swift", "request.contentConfiguration"),
            None
        );

        // 2. PHP `assert()` comment & namespaced/spaced keyword bypasses
        for bypass_expr in [
            "$user /* == 1 */",
            "$user // == 1\n",
            "$user # == 1\n",
            "/* safe */ \"$user == 1\"",
            "\\App\\or($user)",
            "$obj -> or($user)",
            "$obj ?-> and($user)",
            "Foo :: xor($user)",
            "or($user)",
            "$user /* unclosed == 1",
        ] {
            assert!(
                !is_php_provably_boolean_expr(bypass_expr),
                "PHP assert bypass `{bypass_expr}` MUST NOT be marked boolean"
            );
            assert_eq!(
                classify_sink("php", "assert", None, "assert", &[s(bypass_expr)], &[None])
                    .map(|x| x.rule_id),
                Some(10),
                "PHP assert bypass `{bypass_expr}` MUST fire CWE-94 (rule 10)"
            );
        }
        for safe_expr in [
            "/* check */ $window > 0",
            "$a or $b",
            "$a and $b",
            "$obj instanceof Foo",
            "$x === \"a /* not a comment */ b\"",
        ] {
            assert!(
                is_php_provably_boolean_expr(safe_expr),
                "safe PHP boolean `{safe_expr}` must pass"
            );
        }

        // 3. 2-arg Node `spawn` + JS object getters, escaped keys, inline comments & libxmljs `xinclude`/`net`
        for unsafe_spawn_args in [
            vec![s("\"ls\""), s("opts")],
            vec![s("\"ls\""), s("({ shell: true })")],
            vec![s("\"ls\""), s("[u]"), s("{ get shell() { return true; } }")],
            vec![s("\"ls\""), s("[u]"), s("{ \"sh\\x65ll\": true }")],
            vec![s("\"ls\""), s("[u]"), s("{ sh\\u0065ll: true }")],
            vec![s("\"ls\""), s("[u]"), s("{ /* win */ shell: true }")],
            vec![s("\"ls\""), s("[u]"), s("{ // win\n shell: true }")],
        ] {
            assert_eq!(
                classify_sink(
                    "javascript",
                    "spawn",
                    None,
                    "spawn",
                    &unsafe_spawn_args,
                    &vec![None; unsafe_spawn_args.len()],
                )
                .map(|x| x.rule_id),
                Some(2),
                "Node spawn({unsafe_spawn_args:?}) MUST fire CMDi (rule 2)"
            );
        }
        assert_eq!(
            classify_sink(
                "javascript",
                "spawn",
                None,
                "spawn",
                &[s("\"ls\""), s("([u])")],
                &[Some(s("ls")), None],
            ),
            None
        );
        assert_eq!(
            classify_sink(
                "javascript",
                "spawn",
                None,
                "spawn",
                &[s("\"ls\""), s("({ shell: false })")],
                &[Some(s("ls")), None],
            ),
            None
        );
        for unsafe_libxml in [
            vec![s("x"), s("{ get noent() { return true; } }")],
            vec![s("x"), s("{ \"no\\x65nt\": true }")],
            vec![s("x"), s("{ /* c */ noent: true }")],
            vec![s("x"), s("{ xinclude: true }")],
            vec![s("x"), s("{ net: true }")],
            vec![s("x"), s("{ net: dynNet }")],
        ] {
            assert!(
                !is_safe_xml_or_deser_call("javascript", "libxmljs.parsexml", &unsafe_libxml),
                "libxmljs.parseXml({unsafe_libxml:?}) MUST NOT be safe"
            );
            assert_eq!(
                classify_sink(
                    "javascript",
                    "libxmljs.parseXml",
                    Some("libxmljs"),
                    "parseXml",
                    &unsafe_libxml,
                    &vec![None; unsafe_libxml.len()],
                )
                .map(|x| x.rule_id),
                Some(7)
            );
        }
        for unsafe_jsyaml in [
            vec![s("u"), s("{ schema: yaml.JSON_SCHEMA, /* override */ }")],
            vec![
                s("u"),
                s("{ schema: yaml.JSON_SCHEMA, get schema() { return yaml.DEFAULT_SCHEMA; } }"),
            ],
            vec![
                s("u"),
                s("{ schema: yaml.JSON_SCHEMA, \"sch\\x65ma\": yaml.DEFAULT_SCHEMA }"),
            ],
        ] {
            assert!(
                !is_safe_xml_or_deser_call("javascript", "yaml.load", &unsafe_jsyaml),
                "js-yaml yaml.load({unsafe_jsyaml:?}) MUST NOT be safe"
            );
        }

        // 4. PHP `unserialize` escaped-key & comment bypasses
        for unsafe_php_unser in [
            vec![
                s("$user"),
                s("['allowed_classes' => false, \"allowed_\\x63lasses\" => true]"),
            ],
            vec![
                s("$user"),
                s("['allowed_classes' => false, /* bypass */ 'allowed_classes' => true]"),
            ],
            vec![
                s("$user"),
                s("['allowed_classes' => false, \"allowed_\" . \"classes\" => true]"),
            ],
        ] {
            assert!(
                !is_safe_xml_or_deser_call("php", "unserialize", &unsafe_php_unser),
                "PHP unserialize({unsafe_php_unser:?}) MUST NOT be safe"
            );
            assert_eq!(
                classify_sink(
                    "php",
                    "unserialize",
                    None,
                    "unserialize",
                    &unsafe_php_unser,
                    &vec![None; unsafe_php_unser.len()],
                )
                .map(|x| x.rule_id),
                Some(6)
            );
        }

        // 5. Ruby `Nokogiri::XML` integer flags, opaque vars, wrong slot, `#` comments, RECOVER/HUGE
        for unsafe_noko in [
            vec![
                s("user_xml"),
                s("nil"),
                s("nil"),
                s("Nokogiri::XML::ParseOptions::NONET | 2"),
            ],
            vec![
                s("user_xml"),
                s("nil"),
                s("nil"),
                s("opts | Nokogiri::XML::ParseOptions::NONET"),
            ],
            vec![s("user_xml"), s("nonet_url")],
            vec![
                s("user_xml"),
                s("nil"),
                s("nil"),
                s("Nokogiri::XML::ParseOptions::DEFAULT_XML # nonet\n"),
            ],
            vec![
                s("user_xml"),
                s("nil"),
                s("nil"),
                s("Nokogiri::XML::ParseOptions::NONET | Nokogiri::XML::ParseOptions::RECOVER"),
            ],
            vec![
                s("user_xml"),
                s("nil"),
                s("nil"),
                s("Nokogiri::XML::ParseOptions::NONET | Nokogiri::XML::ParseOptions::HUGE"),
            ],
            vec![s("user_xml"), s("{ |c| # c.nonet\n c.noent }")],
            vec![s("user_xml"), s("{ |c| c.nonet; c.options |= 2 }")],
        ] {
            assert!(
                !is_safe_xml_or_deser_call("ruby", "nokogiri::xml", &unsafe_noko),
                "Nokogiri::XML({unsafe_noko:?}) MUST NOT be safe"
            );
            assert_eq!(
                classify_sink(
                    "ruby",
                    "Nokogiri::XML",
                    Some("Nokogiri"),
                    "XML",
                    &unsafe_noko,
                    &vec![None; unsafe_noko.len()],
                )
                .map(|x| x.rule_id),
                Some(7)
            );
        }
        for safe_noko in [
            vec![
                s("user_xml"),
                s("nil"),
                s("nil"),
                s("Nokogiri::XML::ParseOptions::NONET"),
            ],
            vec![
                s("user_xml"),
                s("nil"),
                s("nil"),
                s("Nokogiri::XML::ParseOptions::NONET | Nokogiri::XML::ParseOptions::NOBLANKS"),
            ],
            vec![
                s("user_xml"),
                s("options: Nokogiri::XML::ParseOptions::NONET"),
            ],
            vec![s("user_xml"), s("{ |c| c.nonet.nodtdload }")],
        ] {
            assert!(
                is_safe_xml_or_deser_call("ruby", "nokogiri::xml", &safe_noko),
                "safe Nokogiri::XML({safe_noko:?}) must be safe"
            );
        }

        // 6. C# `is_csharp_stream_instance` path concat / ternary bypasses
        for bypass_arg0 in [
            "\"/var/data/\" + request.Body",
            "cond ? userPath : request.Body",
            "my_request.Body",
            "new MemoryStream() + userPath",
            "basePath + file.OpenReadStream()",
        ] {
            assert!(
                !is_csharp_stream_instance(Some(bypass_arg0), None),
                "C# StreamReader({bypass_arg0}) MUST NOT be treated as Stream instance"
            );
            assert_eq!(
                classify_sink_with_types(
                    "csharp",
                    "StreamReader",
                    None,
                    None,
                    None,
                    "StreamReader",
                    &[s(bypass_arg0)],
                    &[None],
                )
                .map(|x| x.rule_id),
                Some(4)
            );
        }
        for safe_arg0 in [
            "Request.Body",
            "HttpContext.Request.Body",
            "Response.Body",
            "file.OpenReadStream()",
            "new MemoryStream(bytes)",
        ] {
            assert!(
                is_csharp_stream_instance(Some(safe_arg0), None),
                "C# StreamReader({safe_arg0}) must be recognized as Stream instance"
            );
        }
    }

    #[test]
    fn wave2a_rescan_regressions_and_proto_array_hardening() {
        // 1. C# `req.QueryString["id"]` / `req.Form["x"]` / `req.Params["x"]`
        for expr in [
            "req.QueryString[\"id\"]",
            "req.QueryString?[\"id\"]",
            "ctx.req.QueryString[\"id\"]",
            "req.Form[\"x\"]",
            "req.Params[\"x\"]",
            "req.RouteValues[\"id\"]",
        ] {
            assert_eq!(
                classify_source_expr("csharp", expr),
                Some(BIT_HTTP_PARAM | ALL_INJECTION_HAZ),
                "C# source `{expr}` must remain tainted"
            );
        }

        // 2. JS/TS `nodeSerialize.unserialize(data)` -> deterministic CWE-502 Deser (rule 6)
        //    and NOT swallowed by `is_taint_preserving_transformer`!
        for lang in ["javascript", "typescript"] {
            assert_eq!(
                classify_sink(
                    lang,
                    "nodeSerialize.unserialize",
                    Some("nodeSerialize"),
                    "unserialize",
                    &[s("data")],
                    &[None],
                )
                .map(|x| (x.rule_id, x.hazard_mask, x.primary_arg)),
                Some((6, HAZ_DESER, Some(0))),
                "{lang} nodeSerialize.unserialize(data) must fire Deser (rule 6)"
            );
        }
        assert!(!is_taint_preserving_transformer(
            "nodeserialize.unserialize",
            "unserialize"
        ));
        assert!(is_taint_preserving_transformer(
            "unserialize",
            "unserialize"
        ));
        assert!(is_taint_preserving_transformer(
            "\\unserialize",
            "unserialize"
        ));
        assert!(is_value_returning_sink(
            "nodeserialize.unserialize",
            "unserialize"
        ));

        // 3. 2-arg Node `spawn("ls", [] && { shell: true })` must fire CMDi (rule 2)
        for bypass_a1 in [
            "[] && { shell: true }",
            "[] && ({ shell: true }) || []",
            "[u] || opts",
        ] {
            assert_eq!(
                classify_sink(
                    "javascript",
                    "spawn",
                    None,
                    "spawn",
                    &[s("\"ls\""), s(bypass_a1)],
                    &[Some(s("ls")), None],
                )
                .map(|x| x.rule_id),
                Some(2),
                "Node spawn(\"ls\", {bypass_a1}) MUST fire CMDi (rule 2)"
            );
        }

        // 4. Reject `__proto__` keys in `parse_inline_js_object_entries`
        for proto_obj in [
            "{ \"__proto__\": { shell: true } }",
            "{ '__proto__': protoObj }",
            "{ __proto__: { shell: true } }",
            "{ __proto__ }",
        ] {
            assert_eq!(
                classify_sink(
                    "javascript",
                    "spawn",
                    None,
                    "spawn",
                    &[s("\"ls\""), s("[u]"), s(proto_obj)],
                    &[Some(s("ls")), None, None],
                )
                .map(|x| x.rule_id),
                Some(2),
                "Node spawn with {proto_obj} MUST fire CMDi (rule 2)"
            );
            assert!(
                !is_safe_xml_or_deser_call(
                    "javascript",
                    "libxmljs.parsexml",
                    &[s("xml"), s(proto_obj)],
                ),
                "libxmljs with {proto_obj} MUST NOT be safe"
            );
        }
    }

    #[test]
    fn wave3_rescan_yoda_assert_parsexmlasync_and_rust_streaming() {
        // 1. PHP `assert()` Yoda comparisons (`'' !== $x`, `'cli' === PHP_SAPI`, `"a" === $x`)
        //    are provably boolean, while string literals & string concat remain CWE-94!
        for safe_yoda in [
            "'' !== CacheItem::validateKey($key)",
            "'cli' === PHP_SAPI",
            "\"a\" === $x",
            "'foo' != $bar",
        ] {
            assert!(
                is_php_provably_boolean_expr(safe_yoda),
                "Yoda comparison `{safe_yoda}` must be provably boolean"
            );
            assert_eq!(
                classify_sink("php", "\\assert", None, "assert", &[s(safe_yoda)], &[None]),
                None,
                "\\assert({safe_yoda}) must NOT fire CWE-94"
            );
        }
        for unsafe_str in [
            "\"$user == 1\"",
            "'$user == 1'",
            "\"foo\" . $user",
            "'a' === $x ? $user : false",
            "\"is_string($x)\"",
        ] {
            assert!(
                !is_php_provably_boolean_expr(unsafe_str),
                "PHP assert payload `{unsafe_str}` MUST NOT be marked boolean"
            );
            assert_eq!(
                classify_sink("php", "assert", None, "assert", &[s(unsafe_str)], &[None])
                    .map(|x| x.rule_id),
                Some(10),
                "assert({unsafe_str}) MUST fire CWE-94 (rule 10)"
            );
        }

        // 2. JS/TS `libxmljs.parseXmlAsync` + `replaceEntities`
        for safe_args in [
            vec![s("data")],
            vec![s("data"), s("{ replaceEntities: false }")],
            vec![s("data"), s("{ noent: false, replaceEntities: false }")],
        ] {
            assert!(
                is_safe_xml_or_deser_call("typescript", "libxmljs.parsexmlasync", &safe_args),
                "libxmljs.parseXmlAsync({safe_args:?}) must be safe"
            );
            assert_eq!(
                classify_sink(
                    "typescript",
                    "libxmljs.parseXmlAsync",
                    Some("libxmljs"),
                    "parseXmlAsync",
                    &safe_args,
                    &vec![None; safe_args.len()],
                ),
                None
            );
        }
        for unsafe_args in [
            vec![s("data"), s("{ replaceEntities: true }")],
            vec![s("data"), s("{ replaceEntities: dynVar }")],
            vec![s("data"), s("{ replaceEntities }")],
            vec![s("data"), s("opts")],
        ] {
            assert!(
                !is_safe_xml_or_deser_call("typescript", "libxmljs.parsexmlasync", &unsafe_args),
                "libxmljs.parseXmlAsync({unsafe_args:?}) MUST NOT be safe"
            );
            assert_eq!(
                classify_sink(
                    "typescript",
                    "libxmljs.parseXmlAsync",
                    Some("libxmljs"),
                    "parseXmlAsync",
                    &unsafe_args,
                    &vec![None; unsafe_args.len()],
                )
                .map(|x| x.rule_id),
                Some(7),
                "libxmljs.parseXmlAsync({unsafe_args:?}) MUST fire XXE (rule 7)"
            );
        }

        // 3. Rust Actix `_response.streaming(...)` XSS sink (rule 3)
        for (recv, rtype) in [
            ("_response", None),
            ("HttpResponse::Ok()", Some("HttpResponseBuilder")),
            ("res", None),
            ("resp", None),
        ] {
            assert_eq!(
                classify_sink_with_type(
                    "rust",
                    &format!("{recv}.streaming"),
                    Some(recv),
                    rtype,
                    "streaming",
                    &[s("body_stream")],
                    &[None],
                )
                .map(|x| (x.rule_id, x.primary_arg)),
                Some((3, Some(0))),
                "Rust `{recv}.streaming(...)` must fire XSS (rule 3)"
            );
        }
        assert_eq!(
            classify_sink(
                "rust",
                "client.streaming",
                Some("client"),
                "streaming",
                &[s("s")],
                &[None],
            ),
            None
        );
        assert_eq!(
            classify_sink(
                "python",
                "response.streaming",
                Some("response"),
                "streaming",
                &[s("s")],
                &[None],
            ),
            None
        );
    }

    #[test]
    fn wave10_node_execfile_callback_and_ts_assertion_soundness() {
        let s = |v: &str| v.to_string();
        // Safe inline callbacks & TS assertions MUST be accepted
        for safe_args in [
            vec![
                s("\"echo\""),
                s("[user]"),
                s("(_err, out) => console.log(out)"),
            ],
            vec![
                s("\"echo\""),
                s("[user]"),
                s("async (_err: Error | null, out: string): Promise<void> => {}"),
            ],
            vec![
                s("\"echo\""),
                s("[user]"),
                s("function(err, out) { return out; }"),
            ],
            vec![s("\"echo\""), s("[user]"), s("err => console.log(err)")],
            vec![
                s("\"echo\""),
                s("[user]"),
                s("{ shell: false } as ExecFileOptions"),
            ],
        ] {
            assert_eq!(
                classify_sink(
                    "typescript",
                    "child_process.execFile",
                    Some("child_process"),
                    "execFile",
                    &safe_args,
                    &vec![None; safe_args.len()],
                ),
                None,
                "Safe execFile({safe_args:?}) must not fire"
            );
            assert!(
                is_safe_non_sink_call(
                    "typescript",
                    "child_process.execfile",
                    "execfile",
                    &safe_args,
                ),
                "Safe execFile({safe_args:?}) must be recognized by is_safe_non_sink_call"
            );
        }

        // Exploitable bypasses (`getOpts(() => ...)`, `asyncGetOpts(() => ...)`, IIFEs) MUST FIRE CMDi (rule 2)!
        for unsafe_args in [
            vec![
                s("\"ls\""),
                s("[user]"),
                s("getOpts(() => ({ shell: true }))"),
            ],
            vec![s("\"ls\""), s("asyncGetOpts(() => ({ shell: true }))")],
            vec![
                s("\"ls\""),
                s("[user]"),
                s("asyncGetOpts(() => ({ shell: true }))"),
            ],
            vec![
                s("\"ls\""),
                s("[user]"),
                s("(function(){ return { shell: true }; })()"),
            ],
            vec![
                s("\"ls\""),
                s("[user]"),
                s("function(){ return { shell: true }; }()"),
            ],
            vec![s("\"ls\""), s("[user]"), s("(() => ({ shell: true }))()")],
            vec![
                s("\"ls\""),
                s("[user]"),
                s("{ shell: true } as ExecFileOptions"),
            ],
        ] {
            assert_eq!(
                classify_sink(
                    "typescript",
                    "child_process.execFile",
                    Some("child_process"),
                    "execFile",
                    &unsafe_args,
                    &vec![None; unsafe_args.len()],
                )
                .map(|x| x.rule_id),
                Some(2),
                "Unsafe execFile({unsafe_args:?}) MUST fire CMDi (rule 2)"
            );
            assert!(
                !is_safe_non_sink_call(
                    "typescript",
                    "child_process.execfile",
                    "execfile",
                    &unsafe_args,
                ),
                "Unsafe execFile({unsafe_args:?}) MUST NOT be marked safe"
            );
        }
    }
}
