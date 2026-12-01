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
    ALL_INJECTION_HAZ, BIT_CLI_ARG, BIT_ENV_VAR, BIT_FILE_INPUT, BIT_HTTP_BODY, BIT_HTTP_COOKIE,
    BIT_HTTP_HEADER, BIT_HTTP_PARAM, BIT_IPC_NET, HAZ_CMDI, HAZ_CODEI, HAZ_COOKIE_INSEC,
    HAZ_CRYPTO_WEAK, HAZ_DESER, HAZ_HEADER, HAZ_LDAPI, HAZ_LOGI, HAZ_PATH, HAZ_REDIRECT,
    HAZ_SECRET_LEAK, HAZ_SQLI, HAZ_SSRF, HAZ_SSTI, HAZ_TLS_BYPASS, HAZ_TRUSTBOUND, HAZ_XPATHI,
    HAZ_XSS, HAZ_XXE, TS_MAYBE_NULL,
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

/// Complete built-in Maple SAST rule catalog (`rule_id = 1..=22`).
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
        "@get" | "@post" | "@put" | "@delete" | "@patch" | "@head" | "@options"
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
    if func_name == "main"
        && matches!(language, "c" | "cpp" | "java" | "csharp" | "kotlin")
        && params
            .iter()
            .any(|(n, _)| matches!(n.as_str(), "argv" | "args"))
    {
        return true;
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
            || tl.contains("fromquery")
            || tl.contains("frombody")
            || tl.contains("fromroute")
            || tl.contains("axum::extract::")
            || tl.contains("web::query")
            || tl.contains("web::path")
            || tl.contains("web::json")
            || tl.contains("web::form")
            || (language == "rust"
                && (tl.contains("form<")
                    || tl.contains("query<")
                    || tl.contains("path<")
                    || tl.contains("json<")))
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
    if tl.contains("requestheader")
        || tl.contains("fromheader")
        || tl.contains("@headers")
        || tl.contains("@header")
    {
        return BIT_HTTP_HEADER | ALL_INJECTION_HAZ;
    }
    if tl.contains("requestbody")
        || tl.contains("frombody")
        || tl.contains("web::json")
        || tl.contains("json<")
        || tl.contains("@body")
    {
        return BIT_HTTP_BODY | ALL_INJECTION_HAZ;
    }
    if tl.contains("cookievalue") {
        return BIT_HTTP_COOKIE | ALL_INJECTION_HAZ;
    }
    if tl.contains("requestparam")
        || tl.contains("pathvariable")
        || tl.contains("fromquery")
        || tl.contains("fromroute")
        || tl.contains("query<")
        || tl.contains("path<")
        || tl.contains("form<")
        || tl.contains("@query")
        || tl.contains("@param")
    {
        return BIT_HTTP_PARAM | ALL_INJECTION_HAZ;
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

/// Classifies a member access, subscript, or identifier expression as a taint source.
pub fn classify_source_expr(language: &str, expr_text: &str) -> Option<u64> {
    let t = expr_text.trim();
    if t.is_empty() {
        return None;
    }
    let lower = t.to_ascii_lowercase();

    // PHP superglobals
    if matches!(language, "php" | "php_only") {
        if t.starts_with("$_GET")
            || t.starts_with("$_POST")
            || t.starts_with("$_REQUEST")
            || t.starts_with("$_FILES")
        {
            return Some(BIT_HTTP_PARAM | ALL_INJECTION_HAZ);
        }
        if t.starts_with("$_COOKIE") {
            return Some(BIT_HTTP_COOKIE | ALL_INJECTION_HAZ);
        }
        if t.starts_with("$_SERVER") {
            return Some(BIT_HTTP_HEADER | ALL_INJECTION_HAZ);
        }
        if t.starts_with("$_ENV") {
            return Some(BIT_ENV_VAR | ALL_INJECTION_HAZ);
        }
        if t.starts_with("$argv") {
            return Some(BIT_CLI_ARG | ALL_INJECTION_HAZ);
        }
    }

    // Bash positional arguments `$1`..`$9`, `$@`, `$*`, `${1}`
    if language == "bash"
        && (matches!(
            t,
            "$1" | "$2" | "$3" | "$4" | "$5" | "$6" | "$7" | "$8" | "$9" | "$@" | "$*"
        ) || (t.starts_with("${") && t.len() >= 4 && t.as_bytes()[2].is_ascii_digit()))
    {
        return Some(BIT_CLI_ARG | ALL_INJECTION_HAZ);
    }

    // Ruby Rails/Sinatra/stdlib globals
    if language == "ruby" {
        if t == "params" || t.starts_with("params[") || lower.starts_with("request.params") {
            return Some(BIT_HTTP_PARAM | ALL_INJECTION_HAZ);
        }
        if t == "cookies" || t.starts_with("cookies[") || lower.starts_with("request.cookies") {
            return Some(BIT_HTTP_COOKIE | ALL_INJECTION_HAZ);
        }
        if lower.starts_with("request.headers") || lower.starts_with("request.env") {
            return Some(BIT_HTTP_HEADER | ALL_INJECTION_HAZ);
        }
        if t == "ARGV" || t.starts_with("ARGV[") {
            return Some(BIT_CLI_ARG | ALL_INJECTION_HAZ);
        }
        if t == "ENV" || t.starts_with("ENV[") {
            return Some(BIT_ENV_VAR | ALL_INJECTION_HAZ);
        }
    }

    // Python Flask / Django / FastAPI / stdlib
    if language == "python" {
        if lower.starts_with("request.args")
            || lower.starts_with("request.form")
            || lower.starts_with("request.values")
            || lower.starts_with("request.json")
            || lower.starts_with("request.data")
            || lower.starts_with("request.files")
            || lower.starts_with("request.query_params")
            || lower.starts_with("request.path_params")
            || lower.starts_with("request.body")
            || t.starts_with("request.GET")
            || t.starts_with("request.POST")
        {
            return Some(BIT_HTTP_PARAM | ALL_INJECTION_HAZ);
        }
        if lower.starts_with("request.headers") || t.starts_with("request.META") {
            return Some(BIT_HTTP_HEADER | ALL_INJECTION_HAZ);
        }
        if lower.starts_with("request.cookies") || t.starts_with("request.COOKIES") {
            return Some(BIT_HTTP_COOKIE | ALL_INJECTION_HAZ);
        }
        if lower.starts_with("sys.argv") {
            return Some(BIT_CLI_ARG | ALL_INJECTION_HAZ);
        }
        if lower.starts_with("os.environ") {
            return Some(BIT_ENV_VAR | ALL_INJECTION_HAZ);
        }
    }

    // JS / TS Express, Fastify, NestJS, Koa, Browser, Node
    if matches!(language, "typescript" | "javascript") {
        if lower.starts_with("req.query")
            || lower.starts_with("req.params")
            || lower.starts_with("req.body")
            || lower.starts_with("request.query")
            || lower.starts_with("request.params")
            || lower.starts_with("request.body")
            || lower.starts_with("ctx.query")
            || lower.starts_with("ctx.params")
            || lower.starts_with("ctx.request.body")
            || lower.starts_with("location.search")
            || lower.starts_with("location.hash")
            || lower.starts_with("window.location")
            || lower.starts_with("document.url")
        {
            return Some(BIT_HTTP_PARAM | ALL_INJECTION_HAZ);
        }
        if lower.starts_with("req.headers") || lower.starts_with("request.headers") {
            return Some(BIT_HTTP_HEADER | ALL_INJECTION_HAZ);
        }
        if lower.starts_with("req.cookies")
            || lower.starts_with("request.cookies")
            || lower == "document.cookie"
        {
            return Some(BIT_HTTP_COOKIE | ALL_INJECTION_HAZ);
        }
        if lower.starts_with("process.argv") {
            return Some(BIT_CLI_ARG | ALL_INJECTION_HAZ);
        }
        if lower.starts_with("process.env") {
            return Some(BIT_ENV_VAR | ALL_INJECTION_HAZ);
        }
    }

    // Go / C# / Kotlin / Swift member-based request inputs
    if lower.starts_with("os.args")
        || lower.starts_with("commandline.arguments")
        || lower.starts_with("argv[")
    {
        return Some(BIT_CLI_ARG | ALL_INJECTION_HAZ);
    }
    if lower.starts_with("processinfo.processinfo.environment") {
        return Some(BIT_ENV_VAR | ALL_INJECTION_HAZ);
    }
    if lower.starts_with("request.querystring")
        || lower.starts_with("request.query")
        || lower.starts_with("request.form")
        || lower.starts_with("request.params")
        || lower.starts_with("request.body")
        || lower.starts_with("request.content")
        || lower.starts_with("request.routevalues")
        || lower.starts_with("call.parameters")
        || lower.starts_with("call.request.queryparameters")
        || lower.starts_with("req.query")
        || lower.starts_with("req.parameters")
        || lower.starts_with("req.content")
        || lower.starts_with("req.body")
        || (language == "go"
            && (lower == "r.body"
                || lower.starts_with("r.form")
                || lower.starts_with("r.postform")
                || lower.starts_with("r.url.rawquery")
                || lower.starts_with("req.url.rawquery")))
    {
        return Some(BIT_HTTP_PARAM | ALL_INJECTION_HAZ);
    }
    if lower.starts_with("request.headers")
        || lower.starts_with("req.headers")
        || (language == "go" && (lower.starts_with("r.header") || lower.starts_with("req.header")))
    {
        return Some(BIT_HTTP_HEADER | ALL_INJECTION_HAZ);
    }
    if lower.starts_with("request.cookies") || lower.starts_with("req.cookies") {
        return Some(BIT_HTTP_COOKIE | ALL_INJECTION_HAZ);
    }

    None
}

/// Returns true if a receiver identifier/path represents an HTTP request or handler context
/// object (e.g. `req`, `request`, `self.request`, `r`, `ctx`, `c`) rather than an outbound HTTP
/// client library such as Python's `requests` or Rust's `reqwest`.
fn is_http_request_receiver(recv_lower: &str) -> bool {
    matches!(
        recv_lower,
        "req" | "request" | "http_req" | "httprequest" | "http_request" | "r" | "ctx" | "c"
    ) || recv_lower.ends_with(".request")
        || recv_lower.ends_with(".req")
        || recv_lower.ends_with("->request")
        || recv_lower.ends_with("->req")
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
    matches!(
        leaf.as_str(),
        "sh" | "bash"
            | "zsh"
            | "dash"
            | "ash"
            | "csh"
            | "tcsh"
            | "ksh"
            | "fish"
            | "cmd"
            | "cmd.exe"
            | "command.com"
            | "powershell"
            | "powershell.exe"
            | "pwsh"
            | "pwsh.exe"
            | "env"
            | "python"
            | "python3"
            | "perl"
            | "ruby"
            | "node"
            | "php"
            | "awk"
            | "xargs"
    )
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
    // Strip trailing/embedded `()` on chained method receivers (e.g. Go `r.URL.Query().Get("host")`).
    let recv_lower = receiver
        .unwrap_or("")
        .to_ascii_lowercase()
        .replace("()", "");
    let recv_type_lower = receiver_type.unwrap_or("").to_ascii_lowercase();
    let is_req_recv = is_http_request_receiver(&recv_lower)
        || recv_type_lower.contains("httpservletrequest")
        || recv_type_lower.contains("http.request")
        || recv_type_lower.contains("httprequest")
        || recv_type_lower == "request"
        || recv_type_lower.contains("gin.context")
        || recv_type_lower.contains("echo.context")
        || recv_type_lower.contains("fiber.ctx")
        || recv_type_lower.contains("applicationcall");

    // Ruby Rails strong parameters: `params.require(...).permit(...)`
    if language == "ruby"
        && matches!(method, "require" | "permit" | "fetch")
        && (recv_lower == "params" || recv_lower.starts_with("params."))
    {
        return Some(BIT_HTTP_PARAM | ALL_INJECTION_HAZ);
    }

    // First check if the receiver itself is a known source container (e.g., `request.args.get("id")`,
    // `request.form.keys()`, `request.headers.items()`)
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
        )
    {
        return Some(mask);
    }

    // HTTP Parameters / Body (Java Servlet, Spring, Go net/http/Gin/Echo/Fiber, PHP, Swift, Kotlin, Python, JS)
    match method {
        "getParameter" | "getParameterValues" | "getParameterMap" | "getParameterNames"
        | "getQueryString" | "getPathInfo" | "getRequestURI" | "getRequestURL" | "getPart"
        | "getParts" | "getInputStream" | "getReader" | "FormValue" | "PostFormValue"
        | "PathValue" | "QueryParam" | "DefaultQuery" | "PostForm" | "get_json" | "get_data"
        | "getStringExtra" | "getData" | "query_string" | "match_info" => {
            return Some(BIT_HTTP_PARAM | ALL_INJECTION_HAZ);
        }
        "getHeader" | "getHeaders" | "getHeaderNames" | "GetHeader" | "getRemoteUser" => {
            return Some(BIT_HTTP_HEADER | ALL_INJECTION_HAZ);
        }
        "getCookies" | "Cookie" | "Cookies" => {
            if is_req_recv
                || recv_lower.contains("req")
                || recv_lower.contains("ctx")
                || recv_lower.is_empty()
            {
                return Some(BIT_HTTP_COOKIE | ALL_INJECTION_HAZ);
            }
        }
        "getValue" => {
            if recv_lower.contains("cookie")
                || recv_lower.contains("param")
                || recv_lower.contains("header")
                || recv_type_lower.contains("cookie")
            {
                return Some(BIT_HTTP_COOKIE | ALL_INJECTION_HAZ);
            }
        }
        "getName" if recv_lower.contains("cookie") || recv_type_lower.contains("cookie") => {
            return Some(BIT_HTTP_COOKIE | ALL_INJECTION_HAZ);
        }
        _ => {}
    }

    // Receiver-qualified HTTP calls
    if is_req_recv
        || recv_lower.contains("ctx")
        || recv_lower == "call"
        || recv_lower.ends_with(".call")
        || recv_lower.contains("searchparams")
        || recv_lower.ends_with(".query")
        || recv_lower.ends_with(".parameters")
        || recv_lower.ends_with(".content")
        || recv_lower.ends_with(".header")
        || recv_lower.ends_with(".headers")
        || recv_lower.ends_with(".url")
    {
        match method {
            "Query" | "Param" | "Params" | "Body" | "input" | "query" | "post" | "all"
            | "receive" | "receiveText" | "decode" | "require" => {
                return Some(BIT_HTTP_PARAM | ALL_INJECTION_HAZ);
            }
            "header" | "Header" | "Get" | "first" if recv_lower.contains("header") => {
                return Some(BIT_HTTP_HEADER | ALL_INJECTION_HAZ);
            }
            "Get"
                if recv_lower.contains("query")
                    || recv_lower.contains("url")
                    || recv_lower.contains("searchparams") =>
            {
                return Some(BIT_HTTP_PARAM | ALL_INJECTION_HAZ);
            }
            "get"
                if is_req_recv
                    || recv_lower.contains("searchparams")
                    || recv_lower.ends_with(".parameters")
                    || recv_lower.ends_with(".query")
                    || recv_lower.ends_with(".headers") =>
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
    if matches!(
        raw_lower.as_str(),
        "os.getenv"
            | "os.environ.get"
            | "system.getenv"
            | "system.getproperty"
            | "os.lookupenv"
            | "std::env::var"
            | "env::var"
            | "std::env::var_os"
            | "env::var_os"
            | "environment.getenvironmentvariable"
            | "getenv"
            | "secure_getenv"
    ) || matches!(
        method,
        "getenv" | "Getenv" | "LookupEnv" | "GetEnvironmentVariable"
    ) {
        return Some(BIT_ENV_VAR | ALL_INJECTION_HAZ);
    }

    // CLI / stdin / interactive inputs
    if matches!(
        raw_lower.as_str(),
        "input"
            | "raw_input"
            | "std::env::args"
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
            | "scanf"
            | "fscanf"
            | "getline"
            | "getchar"
            | "read"
    ) || matches!(method, "readLine" | "nextLine" | "read_line" | "ReadString")
    {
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
        return Some(BIT_IPC_NET | ALL_INJECTION_HAZ);
    }

    None
}

// -----------------------------------------------------------------------------
// Bitmask Sanitizers
// -----------------------------------------------------------------------------

/// Maps a sanitizer function/method call to the exact hazard bitmask it clears.
pub fn classify_sanitizer(
    _language: &str,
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

    // 5. SQL escaping / parameterized binding -> HAZ_SQLI
    if matches!(
        method_lower.as_str(),
        "escape_string"
            | "real_escape_string"
            | "mysqli_real_escape_string"
            | "pg_escape_string"
            | "quote_ident"
            | "quote_literal"
            | "encodeforsql"
    ) || (method == "escape" && (raw_lower.contains("sql") || raw_lower.contains("mysql")))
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

    // 7. URL encoding -> clears SSRF/Redirect/Header injection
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
    ) || matches!(
        method_lower.as_str(),
        "encodeuricomponent" | "queryescape" | "pathescape" | "encodeforurl"
    ) {
        return Some(HAZ_REDIRECT | HAZ_HEADER | HAZ_XSS);
    }

    // 8. CRLF stripping via `.replace("\r", ...)` / `.replace("\n", ...)` / `strip_crlf`
    if matches!(
        method_lower.as_str(),
        "strip_crlf" | "remove_crlf" | "sanitize_log" | "sanitizelog"
    ) {
        return Some(HAZ_HEADER | HAZ_LOGI);
    }
    if matches!(method_lower.as_str(), "replace" | "replaceall" | "gsub")
        && arg_texts
            .first()
            .is_some_and(|a| a.contains("\\r") || a.contains("\\n") || a.contains("[\\r\\n]"))
    {
        return Some(HAZ_HEADER | HAZ_LOGI);
    }

    // 9. Explicit allowlist/validation sanitizers
    if matches!(
        method_lower.as_str(),
        "allowlist"
            | "whitelist"
            | "validate_url"
            | "validateurl"
            | "validate_path"
            | "validatepath"
    ) {
        return Some(HAZ_SSRF | HAZ_PATH | HAZ_REDIRECT);
    }

    None
}

// -----------------------------------------------------------------------------
// Guard Predicates (`OP_GUARD_SANITIZE`)
// -----------------------------------------------------------------------------

/// Classifies a boolean validator call used in a branch condition (`if ...`),
/// returning the hazard bits cleared on the validated branch.
pub fn classify_guard_predicate(callee_raw: &str, method: &str) -> Option<u64> {
    let raw_lower = callee_raw.to_ascii_lowercase();
    let method_lower = method.to_ascii_lowercase();

    if method_lower.starts_with("isvalid")
        || method_lower.starts_with("is_valid")
        || method_lower.starts_with("validate")
        || method_lower.starts_with("is_safe")
        || method_lower.starts_with("issafe")
        || method_lower.starts_with("verify_")
        || method_lower.starts_with("check_")
    {
        if method_lower.contains("url")
            || method_lower.contains("host")
            || method_lower.contains("redirect")
        {
            return Some(HAZ_SSRF | HAZ_REDIRECT);
        }
        if method_lower.contains("path") || method_lower.contains("file") {
            return Some(HAZ_PATH);
        }
        return Some(ALL_INJECTION_HAZ);
    }

    if matches!(
        method_lower.as_str(),
        "matches"
            | "fullmatch"
            | "ismatch"
            | "matchstring"
            | "isalnum"
            | "isalpha"
            | "isdigit"
            | "isnumeric"
            | "isdecimal"
            | "isascii"
            | "is_alphanumeric"
            | "is_numeric"
            | "is_ascii_alphanumeric"
    ) || raw_lower.contains("regex") && method_lower == "test"
    {
        return Some(ALL_INJECTION_HAZ);
    }

    if matches!(
        method_lower.as_str(),
        "startswith" | "starts_with" | "hasprefix"
    ) {
        return Some(HAZ_PATH | HAZ_SSRF | HAZ_REDIRECT);
    }

    if matches!(
        method_lower.as_str(),
        "contains" | "includes" | "allowlist" | "whitelist" | "equals" | "equalsignorecase"
    ) {
        return Some(HAZ_SSRF | HAZ_PATH | HAZ_REDIRECT | HAZ_CMDI | HAZ_SQLI | HAZ_XSS);
    }

    None
}

// -----------------------------------------------------------------------------
// Pure Taint-Preserving Transformers & Out-Param Sources
// -----------------------------------------------------------------------------

/// Returns true if a standard-library or runtime function/method is a pure
/// string, bytes, encoding, path, collection, or option/result transformer
/// that preserves input taint across its return value.
pub fn is_taint_preserving_transformer(callee_lower: &str, method_lower: &str) -> bool {
    if matches!(
        callee_lower,
        "os.path.join"
            | "path.join"
            | "path.resolve"
            | "filepath.join"
            | "path::new"
            | "std::path::path::new"
            | "pathbuf::from"
            | "new file"
            | "file"
            | "json.parse"
            | "json.loads"
            | "format!"
            | "fmt.sprintf"
            | "string.format"
            | "urldecoder.decode"
            | "urllib.parse.unquote"
            | "urllib.parse.unquote_plus"
            | "base64.b64decode"
            | "base64.b64encode"
            | "json.newdecoder"
    ) {
        return true;
    }

    if matches!(
        method_lower,
        // String / encoding / bytes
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
            | "decodebase64"
            | "encodebase64"
            | "encodetostring"
            | "atob"
            | "btoa"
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
            | "trim"
            | "trimspace"
            | "trimstart"
            | "trimend"
            | "trim_start"
            | "trim_end"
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
            | "to_owned"
            | "as_str"
            | "as_bytes"
            | "to_s"
            | "getbytes"
            | "asbytes"
            | "tobytearray"
            | "getvalue"
            | "chars"
            | "explode"
            | "implode"
            | "sprintf"
            | "format"
            | "fmt"
            | "nextelement"
            | "next"
            | "valueof"
            | "loads"
            | "unmarshal"
            | "stringbuilder"
            | "stringbuffer"
            | "newdecoder"
            // Path / URL builders
            | "appendingpathcomponent"
            | "resolve"
            | "urlparse"
            | "urlsplit"
            // Option / Result / Iterator unwrappers
            | "unwrap"
            | "unwrap_or"
            | "unwrap_or_default"
            | "expect"
            | "cloned"
            | "copied"
            | "ok"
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
/// `json.Unmarshal(b, &x)`, `Decode(&x)`).
pub fn classify_out_param_call(callee_lower: &str, method_lower: &str) -> Option<OutParamKind> {
    if matches!(
        method_lower,
        "shouldbindjson" | "bindjson" | "shouldbind" | "bind" | "shouldbindxml" | "shouldbindyaml"
    ) {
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
        && (callee_lower.contains("decoder")
            || callee_lower.contains("json")
            || callee_lower.contains("body")
            || callee_lower.contains("xml"))
    {
        return Some(OutParamKind::PropagateFromReceiver { dst_arg: 0 });
    }
    None
}

/// Returns true if a sink call is also a value-returning constructor/builder expression
/// (such as `new File(x)`, `Paths.get(x)`, `Command::new(x)`, `ProcessBuilder(x)`) whose
/// return value should continue propagating taint into enclosing calls.
pub fn is_value_returning_sink(callee_lower: &str, method_lower: &str) -> bool {
    matches!(
        callee_lower,
        "paths.get"
            | "path.of"
            | "pathlib.path"
            | "java.io.file"
            | "command::new"
            | "std::process::command::new"
            | "sqlalchemy.text"
            | "sa.text"
    ) || matches!(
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
    )
}

// -----------------------------------------------------------------------------
// Polyglot Taint Sinks
// -----------------------------------------------------------------------------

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
            | "mysqli_query"
            | "pg_query"
            | "sqlite3_exec"
    ) || (matches!(mlower.as_str(), "fetchall" | "fetchone" | "fetchcursor")
        && arg_const_strs.first().is_some_and(Option::is_none)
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
    let raw_lower = callee_raw.to_ascii_lowercase();
    let recv_lower = receiver.unwrap_or("").to_ascii_lowercase();
    let recv_type_lower = receiver_type.unwrap_or("").to_ascii_lowercase();
    let mlower = method.to_ascii_lowercase();
    let recv_or_type = |pat: &str| recv_lower.contains(pat) || recv_type_lower.contains(pat);

    // 1. SQL Injection (rule_id = 1)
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
    let is_sqlite_prepare = method == "prepare"
        && (recv_or_type("db")
            || recv_or_type("sqlite")
            || recv_or_type("conn")
            || recv_or_type("sql")
            || recv_or_type("database"));

    if matches!(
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
            | "sql_query"
            | "find_by_sql"
            | "mysqli_query"
            | "pg_query"
            | "sqlite3_exec"
            | "mysql_query"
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
        || is_sqlite_prepare
        || (matches!(
            method,
            "execute" | "query" | "Query" | "Exec" | "raw" | "Raw" | "update"
        ) && (recv_or_type("db")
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
            || recv_or_type("client")
            || recv_or_type("pdo")
            || recv_or_type("repo")
            || recv_or_type("jdbc")
            || recv_or_type("jdbctemplate")
            || recv_or_type("database")
            || recv_lower.is_empty() && matches!(language, "php" | "php_only")))
    {
        if is_parameterized_sql_call(callee_raw, method, arg_const_strs) {
            return None;
        }
        let primary = if is_swift_grdb {
            None
        } else if matches!(
            mlower.as_str(),
            "querycontext"
                | "queryrowcontext"
                | "execcontext"
                | "mysqli_query"
                | "pg_query"
                | "sqlite3_exec"
        ) {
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
    let is_rust_command_method = language == "rust"
        && matches!(method, "arg" | "args" | "output" | "status" | "spawn")
        && (recv_or_type("command") || recv_lower.contains("cmd"));
    let is_swift_process_run = language == "swift"
        && matches!(method, "run" | "launch")
        && (recv_type_lower == "process"
            || recv_lower.contains("proc")
            || recv_lower.contains("process")
            || recv_lower.contains("task"));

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
            | "process.start"
            | "open3.capture2"
            | "open3.capture3"
            | "open3.popen3"
            | "kernel.system"
            | "kernel.exec"
            | "shell_exec"
            | "passthru"
            | "proc_open"
            | "popen"
            | "system"
    ) || matches!(
        method,
        "execSync" | "spawnSync" | "shell_exec" | "passthru" | "proc_open" | "ProcessBuilder"
    ) || is_java_process_builder
        || is_rust_command_method
        || is_swift_process_run
        || (method == "exec"
            && (recv_or_type("runtime")
                || recv_lower.contains("child_process")
                || recv_lower.contains("cp")
                || recv_lower.is_empty()
                    && matches!(language, "php" | "php_only" | "c" | "cpp" | "ruby")))
        || (method == "Command" && recv_lower.contains("exec"))
        || (language == "bash" && matches!(method, "eval" | "sh" | "bash"))
    {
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
        // Java `ProcessBuilder("echo", data)` / `pb.command("echo", data)` with non-shell literal binary is safe.
        if (method == "ProcessBuilder" || is_java_process_builder)
            && arg_const_strs.len() >= 2
            && let Some(Some(bin)) = arg_const_strs.first()
            && !is_shell_binary(bin)
        {
            return None;
        }
        // Java `Runtime.exec(cmd, envp, workingDir)`: check ONLY `arg 0` (`cmd`), never `workingDir`!
        let primary = if method == "exec" && recv_or_type("runtime") {
            Some(0)
        } else {
            None
        };
        return Some(sink_spec(2, primary));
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

    // 4. Cross-Site Scripting (XSS) (rule_id = 3)
    let is_swift_response_body =
        language == "swift" && method == "Response" && !arg_texts.is_empty();
    if matches!(
        raw_lower.as_str(),
        "document.write"
            | "document.writeln"
            | "res.send"
            | "res.write"
            | "res.end"
            | "response.write"
            | "make_response"
            | "httpresponse"
            | "mark_safe"
            | "markup"
            | "fmt.fprintf"
            | "io.writestring"
    ) || matches!(
        method,
        "insertAdjacentHTML"
            | "html_safe"
            | "mark_safe"
            | "respondText"
            | "respondHtml"
            | "loadHTMLString"
            | "evaluateJavaScript"
    ) || is_swift_response_body
        || (matches!(
            method,
            "write" | "print" | "println" | "printf" | "format" | "Write" | "HTML" | "String"
        ) && (recv_or_type("writer")
            || recv_or_type("response")
            || recv_or_type("res")
            || recv_lower == "out"
            || recv_lower == "w"
            || recv_lower == "c"
            || recv_or_type("outputstream"))
            && !recv_or_type("stringwriter")
            && !recv_or_type("stringio")
            && !recv_or_type("bytesio"))
        || (matches!(language, "php" | "php_only") && matches!(method, "echo" | "print"))
    {
        let primary = if matches!(raw_lower.as_str(), "fmt.fprintf" | "io.writestring")
            || matches!(method, "HTML" | "String")
        {
            Some(1)
        } else if matches!(
            method,
            "respondText" | "respondHtml" | "loadHTMLString" | "evaluateJavaScript"
        ) {
            Some(0)
        } else {
            None
        };
        return Some(sink_spec(3, primary));
    }

    // 5. Path Traversal (rule_id = 4)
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
            || (matches!(
                method,
                "contents" | "contentsOfDirectory" | "removeItem" | "createFile"
            ) && recv_or_type("filemanager")));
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
            | "path.of"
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
            | "readfile"
            | "file.read"
            | "file.open"
            | "file.readalltext"
            | "file.openread"
    ) || matches!(
        method,
        "FileInputStream"
            | "FileOutputStream"
            | "FileReader"
            | "FileWriter"
            | "sendFile"
            | "send_file"
            | "readFile"
            | "readFileSync"
            | "writeFile"
            | "writeFileSync"
            | "createReadStream"
            | "ReadAllText"
            | "OpenRead"
    ) || (method == "File" && (recv_lower.is_empty() || recv_lower == "java.io"))
        || (language == "python" && method == "Path" && recv_lower.is_empty())
        || is_py_pathlib_method
        || is_swift_path_sink
    {
        let primary = if raw_lower == "http.servefile" {
            Some(2)
        } else if is_swift_path_sink || is_py_pathlib_method {
            None
        } else {
            Some(0)
        };
        return Some(sink_spec(4, primary));
    }

    // 6. SSRF (rule_id = 5)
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
            | "fetch"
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
            | "reqwest::get"
            | "net::http.get"
            | "uri.open"
            | "curl_setopt"
    ) || matches!(
        method,
        "openConnection"
            | "getForObject"
            | "GetAsync"
            | "GetStringAsync"
            | "dataTask"
            | "newBuilder"
    ) && (recv_or_type("url")
        || recv_or_type("http")
        || recv_or_type("rest")
        || recv_or_type("client")
        || recv_or_type("session")
        || recv_or_type("webclient"))
    {
        let primary = if raw_lower == "http.newrequest" {
            Some(1)
        } else if raw_lower == "http.newrequestwithcontext" || raw_lower == "curl_setopt" {
            Some(2)
        } else {
            Some(0)
        };
        return Some(sink_spec(5, primary));
    }

    // 7. Unsafe Deserialization (rule_id = 6)
    let args_joined_nospace = arg_texts.join(",").to_ascii_lowercase().replace(' ', "");
    let is_ruby_json_unsafe = (raw_lower == "json.parse"
        && (args_joined_nospace.contains("create_additions:true")
            || args_joined_nospace.contains("create_additions=>true")))
        || (language == "ruby" && raw_lower == "json.load");
    let is_yaml_unsafe_load = (raw_lower == "yaml.load"
        || (method == "load" && recv_or_type("yaml")))
        && !arg_texts
            .iter()
            .any(|a| a.contains("SafeLoader") || a.contains("SafeConstructor"));
    if matches!(
        raw_lower.as_str(),
        "pickle.loads"
            | "pickle.load"
            | "cpickle.loads"
            | "yaml.unsafe_load"
            | "marshal.loads"
            | "shelve.open"
            | "marshal.load"
            | "unserialize"
            | "binaryformatter.deserialize"
            | "soapformatter.deserialize"
            | "netdatacontractserializer.deserialize"
    ) || is_yaml_unsafe_load
        || is_ruby_json_unsafe
        || matches!(
            method,
            "readObject" | "readUnshared" | "XMLDecoder" | "fromXML"
        )
    {
        let primary = if is_ruby_json_unsafe || is_yaml_unsafe_load {
            Some(0)
        } else {
            None
        };
        return Some(sink_spec(6, primary));
    }

    // 8. XXE (rule_id = 7)
    let is_nokogiri_safe = raw_lower == "nokogiri::xml"
        && (args_joined_nospace.contains("nonet") || args_joined_nospace.contains("nodtdload"))
        && !args_joined_nospace.contains("noent");
    let is_libxml_noent = matches!(method, "parseXmlString" | "parseXml")
        && args_joined_nospace.contains("noent:true");
    if (!is_nokogiri_safe
        && matches!(
            raw_lower.as_str(),
            "xml.etree.elementtree.fromstring"
                | "xml.dom.minidom.parsestring"
                | "lxml.etree.fromstring"
                | "lxml.etree.xml"
                | "simplexml_load_string"
                | "domdocument::loadxml"
                | "nokogiri::xml"
        ))
        || is_libxml_noent
        || matches!(method, "loadXML" | "LoadXml")
        || (method == "parse"
            && (recv_or_type("builder")
                || recv_or_type("sax")
                || recv_or_type("xml")
                || recv_or_type("unmarshaller")))
    {
        return Some(sink_spec(7, Some(0)));
    }

    // 9. LDAP Injection (rule_id = 8)
    if matches!(
        method,
        "search_s" | "search_ext" | "search_ext_s" | "ldap_search"
    ) || (method == "search"
        && (recv_or_type("ldap")
            || recv_or_type("dir")
            || recv_or_type("dircontext")
            || recv_or_type("ctx")))
    {
        return Some(sink_spec(8, None));
    }

    // 10. XPath Injection (rule_id = 9)
    if matches!(
        method,
        "SelectNodes" | "SelectSingleNode" | "selectNodes" | "selectSingleNode"
    ) || (matches!(method, "evaluate" | "compile" | "query") && recv_or_type("xpath"))
    {
        return Some(sink_spec(9, Some(0)));
    }

    // 11. Code Injection / Eval (rule_id = 10)
    if matches!(
        raw_lower.as_str(),
        "eval"
            | "exec"
            | "vm.runincontext"
            | "vm.runinnewcontext"
            | "vm.runinthiscontext"
            | "create_function"
            | "ognl.getvalue"
            | "mvel.eval"
    ) || matches!(
        method,
        "instance_eval" | "class_eval" | "module_eval" | "parseExpression"
    ) || (method == "eval"
        && (recv_lower.is_empty() || recv_or_type("engine") || recv_or_type("script")))
    {
        return Some(sink_spec(10, Some(0)));
    }

    // 12. Open Redirect (rule_id = 11)
    if matches!(
        method,
        "sendRedirect"
            | "redirect"
            | "redirect_to"
            | "Redirect"
            | "LocalRedirect"
            | "RedirectPermanent"
    ) {
        let primary = if raw_lower == "http.redirect" {
            Some(2)
        } else if recv_lower == "c" && method == "Redirect" {
            Some(1)
        } else {
            Some(0)
        };
        return Some(sink_spec(11, primary));
    }

    // 13. HTTP Header / CRLF Injection (rule_id = 12)
    if matches!(
        method,
        "setHeader" | "addHeader" | "set_header" | "add_header"
    ) || (matches!(method, "Set" | "Add") && recv_or_type("header"))
        || (matches!(language, "php" | "php_only") && method == "header")
    {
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
    if matches!(method, "setAttribute" | "putValue" | "update") && recv_or_type("session") {
        return Some(sink_spec(15, None));
    }

    None
}

// -----------------------------------------------------------------------------
// Direct Semantic Checks (`rule_id = 16..=21`)
// -----------------------------------------------------------------------------

/// Result of a direct non-taint semantic check.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DirectMatch {
    pub rule_id: u32,
    pub message: String,
}

/// Inspects a call site for direct crypto, TLS, cookie, or deserialization misconfigurations.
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

    // Rule 16: Weak Cipher / ECB Mode (CWE-327)
    if (raw_lower.contains("cipher.getinstance")
        || mlower == "getinstance" && raw_lower.contains("cipher"))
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
    if matches!(
        raw_lower.as_str(),
        "des.new"
            | "des3.new"
            | "arc4.new"
            | "blowfish.new"
            | "crypto.createcipher"
            | "des.newcipher"
            | "rc4.newcipher"
            | "descryptoserviceprovider"
            | "rc2cryptoserviceprovider"
            | "evp_des_ecb"
            | "evp_des_cbc"
            | "evp_rc4"
            | "evp_aes_128_ecb"
            | "evp_aes_256_ecb"
    ) || (raw_lower.contains("aes.new") && all_args_lower.contains("mode_ecb"))
        || (raw_lower == "crypto.createcipheriv"
            && (first_upper.contains("DES")
                || first_upper.contains("RC4")
                || first_upper.contains("ECB")))
        || (mlower == "openssl_encrypt"
            && arg_const_strs
                .get(1)
                .and_then(|o| o.as_deref())
                .is_some_and(|a| {
                    let au = a.to_ascii_uppercase();
                    au.contains("DES") || au.contains("RC4") || au.contains("ECB")
                }))
    {
        return Some(DirectMatch {
            rule_id: 16,
            message: format!("Weak cipher or ECB mode used in `{callee_raw}`"),
        });
    }

    // Rule 17: Weak Cryptographic Hash (CWE-328)
    if (raw_lower.contains("messagedigest.getinstance")
        || raw_lower.contains("crypto.createhash")
        || raw_lower == "hashlib.new")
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
    if matches!(
        raw_lower.as_str(),
        "hashlib.md5"
            | "hashlib.sha1"
            | "md5.new"
            | "md5.sum"
            | "sha1.new"
            | "sha1.sum"
            | "md5.create"
            | "sha1.create"
            | "digest::md5.hexdigest"
            | "digest::sha1.hexdigest"
            | "digest::md5.new"
            | "digest::sha1.new"
            | "evp_md5"
            | "evp_sha1"
            | "cc_md5"
            | "cc_sha1"
            | "insecure.md5.hash"
            | "insecure.sha1.hash"
            | "md5"
            | "sha1"
    ) {
        return Some(DirectMatch {
            rule_id: 17,
            message: format!("Weak cryptographic hash function `{callee_raw}`"),
        });
    }

    // Rule 18: Weak PRNG (CWE-338)
    // NOTE: `arc4random*` is cryptographically secure on Apple/BSD platforms and is never flagged.
    if matches!(
        raw_lower.as_str(),
        "java.util.random"
            | "math.random"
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
    ) || (method == "Random" && (raw_lower == "random" || raw_lower == "java.util.random"))
    {
        return Some(DirectMatch {
            rule_id: 18,
            message: format!("Non-cryptographic PRNG `{callee_raw}` used"),
        });
    }

    // Rule 19: TLS Certificate Verification Disabled (CWE-295)
    if all_args_lower.replace(' ', "").contains("verify=false")
        || all_args_lower
            .replace(' ', "")
            .contains("rejectunauthorized:false")
        || all_args_lower
            .replace(' ', "")
            .contains("insecureskipverify:true")
        || (mlower == "danger_accept_invalid_certs" && all_args_lower.contains("true"))
        || (mlower == "curl_setopt"
            && all_args_lower.contains("curlopt_ssl_verifypeer")
            && (all_args_lower.contains("false") || all_args_lower.ends_with('0')))
    {
        return Some(DirectMatch {
            rule_id: 19,
            message: format!("TLS certificate verification disabled in `{callee_raw}`"),
        });
    }

    // Rule 20: Insecure Cookie (CWE-614)
    if (mlower == "setsecure" || mlower == "sethttponly")
        && arg_texts
            .first()
            .is_some_and(|a| a.trim().eq_ignore_ascii_case("false"))
    {
        return Some(DirectMatch {
            rule_id: 20,
            message: format!("Cookie security flag explicitly disabled in `{callee_raw}`"),
        });
    }
    if matches!(mlower.as_str(), "set_cookie" | "cookie" | "setcookie")
        && (all_args_lower.replace(' ', "").contains("secure=false")
            || all_args_lower.replace(' ', "").contains("secure:false")
            || all_args_lower.replace(' ', "").contains("httponly=false")
            || all_args_lower.replace(' ', "").contains("httponly:false"))
    {
        return Some(DirectMatch {
            rule_id: 20,
            message: format!("Insecure cookie configuration in `{callee_raw}`"),
        });
    }
    if mlower == "set_cookie_header!" || raw_lower.contains("set_cookie_header") {
        let compact = all_args_lower.replace(' ', "");
        if !compact.contains("secure:true") && !compact.contains("secure=>true") {
            return Some(DirectMatch {
                rule_id: 20,
                message: format!(
                    "Cookie set via `{callee_raw}` without explicit `secure: true` flag"
                ),
            });
        }
    }

    None
}

/// Checks a variable/field assignment (`lhs = "literal"`) for hardcoded secrets (CWE-798),
/// TLS bypass settings (CWE-295), or insecure cookie flags (CWE-614).
pub fn check_direct_assignment(lhs_name: &str, rhs_literal: &str) -> Option<DirectMatch> {
    let lhs_lower = lhs_name.trim().to_ascii_lowercase();
    let rhs_trim = rhs_literal.trim();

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

    // Hardcoded secret by known high-confidence token prefix
    if let Some(m) = check_secret_literal_value(rhs_trim) {
        return Some(m);
    }

    // Hardcoded secret by sensitive identifier + non-placeholder literal string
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
            | "private_key"
            | "privatekey"
            | "access_token"
            | "accesstoken"
            | "auth_token"
            | "authtoken"
            | "db_password"
            | "db_pass"
            | "jwt_secret"
            | "client_secret"
            | "signing_key"
            | "encryption_key"
            | "master_key"
    ) || leaf.ends_with("_secret")
        || leaf.ends_with("_api_key")
        || leaf.ends_with("_password")
        || leaf.ends_with("_private_key")
        || leaf.ends_with("_token");

    if is_secret_name && rhs_trim.len() >= 8 && !is_placeholder_secret(rhs_trim) {
        return Some(DirectMatch {
            rule_id: 21,
            message: format!("Hardcoded credential assigned to `{lhs_name}`"),
        });
    }

    None
}

/// Checks any standalone string literal for high-confidence embedded credentials / private keys.
pub fn check_secret_literal_value(value: &str) -> Option<DirectMatch> {
    let v = value.trim();
    if v.len() < 12 {
        return None;
    }
    if v.starts_with("-----BEGIN ") && v.contains("PRIVATE KEY-----") {
        return Some(DirectMatch {
            rule_id: 21,
            message: "Hardcoded private key material found in source".to_string(),
        });
    }
    if (v.starts_with("AKIA") && v.len() == 20 && v.bytes().all(|b| b.is_ascii_alphanumeric()))
        || (v.starts_with("ghp_") && v.len() >= 36)
        || (v.starts_with("gho_") && v.len() >= 36)
        || (v.starts_with("sk_live_") && v.len() >= 24)
        || (v.starts_with("sk-proj-") && v.len() >= 24)
        || (v.starts_with("xoxb-") && v.len() >= 24)
        || (v.starts_with("xoxp-") && v.len() >= 24)
        || (v.starts_with("AIzaSy") && v.len() >= 35)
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
