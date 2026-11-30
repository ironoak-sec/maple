//! Polyglot Application SAST rules powered by `ironoak-ir` CFG/taint analysis and semantic call inspection.

use ironoak_ir::{Binding, CallSite, TaintFlow, analyze_intra_taint};

use crate::rules::{FileContext, RulePack};
use crate::{Confidence, Finding, Location, RuleMeta, Severity, TaintStepRecord};

pub fn rules() -> Vec<RuleMeta> {
    vec![
        RuleMeta {
            id: "MAPLE-SAST-001".into(),
            name: "sql-injection".into(),
            short_description: "Untrusted input flows into a dynamically constructed SQL query".into(),
            help: "Use parameterized queries / prepared statements instead of string concatenation or interpolation.".into(),
            severity: Severity::Critical,
            confidence: Confidence::High,
            cwes: vec!["CWE-89".into()],
            languages: vec!["polyglot".into()],
            pack: RulePack::AppSast,
        },
        RuleMeta {
            id: "MAPLE-SAST-002".into(),
            name: "command-injection".into(),
            short_description: "Untrusted input flows into an OS command or shell invocation".into(),
            help: "Avoid shell execution (`shell=True`, `sh -c`, `os.system`) and pass arguments as an explicit argv array.".into(),
            severity: Severity::Critical,
            confidence: Confidence::High,
            cwes: vec!["CWE-78".into()],
            languages: vec!["polyglot".into()],
            pack: RulePack::AppSast,
        },
        RuleMeta {
            id: "MAPLE-SAST-003".into(),
            name: "path-traversal".into(),
            short_description: "Untrusted input flows into a filesystem path without canonicalization".into(),
            help: "Resolve the canonical path and verify it starts with the intended base directory before opening.".into(),
            severity: Severity::High,
            confidence: Confidence::Medium,
            cwes: vec!["CWE-22".into()],
            languages: vec!["polyglot".into()],
            pack: RulePack::AppSast,
        },
        RuleMeta {
            id: "MAPLE-SAST-004".into(),
            name: "cross-site-scripting".into(),
            short_description: "Untrusted input flows into an unescaped HTML or template sink".into(),
            help: "Use context-aware HTML escaping or auto-escaping templates instead of raw HTML interpolation.".into(),
            severity: Severity::High,
            confidence: Confidence::High,
            cwes: vec!["CWE-79".into()],
            languages: vec!["polyglot".into()],
            pack: RulePack::AppSast,
        },
        RuleMeta {
            id: "MAPLE-SAST-005".into(),
            name: "ssrf".into(),
            short_description: "Untrusted URL flows into a server-side outbound HTTP request".into(),
            help: "Validate target schemes and hostnames against an explicit allowlist and block private/link-local IPs.".into(),
            severity: Severity::High,
            confidence: Confidence::Medium,
            cwes: vec!["CWE-918".into()],
            languages: vec!["polyglot".into()],
            pack: RulePack::AppSast,
        },
        RuleMeta {
            id: "MAPLE-SAST-006".into(),
            name: "unsafe-deserialization".into(),
            short_description: "Untrusted data passed to an unsafe deserialization API".into(),
            help: "Use safe data-only formats (JSON) or safe loaders (`yaml.safe_load`, secure coding, allowlisted classes).".into(),
            severity: Severity::Critical,
            confidence: Confidence::High,
            cwes: vec!["CWE-502".into()],
            languages: vec!["polyglot".into()],
            pack: RulePack::AppSast,
        },
        RuleMeta {
            id: "MAPLE-SAST-007".into(),
            name: "weak-cipher".into(),
            short_description: "Use of broken cryptographic cipher or ECB block mode".into(),
            help: "Replace DES, 3DES, RC4, Blowfish, and ECB mode with authenticated encryption (AES-256-GCM or ChaCha20-Poly1305).".into(),
            severity: Severity::High,
            confidence: Confidence::High,
            cwes: vec!["CWE-327".into()],
            languages: vec!["polyglot".into()],
            pack: RulePack::AppSast,
        },
        RuleMeta {
            id: "MAPLE-SAST-008".into(),
            name: "weak-hash".into(),
            short_description: "Use of broken cryptographic hash algorithm (MD5 or SHA-1)".into(),
            help: "Use SHA-256 / SHA-3 for integrity hashing and Argon2id / bcrypt / scrypt for passwords.".into(),
            severity: Severity::Medium,
            confidence: Confidence::High,
            cwes: vec!["CWE-328".into()],
            languages: vec!["polyglot".into()],
            pack: RulePack::AppSast,
        },
        RuleMeta {
            id: "MAPLE-SAST-009".into(),
            name: "tls-verification-disabled".into(),
            short_description: "TLS certificate or hostname verification explicitly disabled".into(),
            help: "Keep certificate chain and hostname verification enabled in all TLS clients.".into(),
            severity: Severity::High,
            confidence: Confidence::High,
            cwes: vec!["CWE-295".into()],
            languages: vec!["polyglot".into()],
            pack: RulePack::AppSast,
        },
        RuleMeta {
            id: "MAPLE-SAST-010".into(),
            name: "hardcoded-secret".into(),
            short_description: "Hardcoded secret, password, or bearer token literal in source code".into(),
            help: "Load secrets from environment variables or a dedicated secret manager instead of committing literals.".into(),
            severity: Severity::High,
            confidence: Confidence::High,
            cwes: vec!["CWE-798".into()],
            languages: vec!["polyglot".into()],
            pack: RulePack::AppSast,
        },
    ]
}

fn is_source_binding(b: &Binding) -> bool {
    if b.kind == ironoak_ir::BindingKind::Param {
        let low = b.name.to_ascii_lowercase();
        return !matches!(
            low.as_str(),
            "self" | "this" | "cls" | "ctx" | "context" | "db" | "conn" | "pool"
        );
    }
    let rhs = b.rhs_text.to_ascii_lowercase();
    rhs.contains("req.query")
        || rhs.contains("req.params")
        || rhs.contains("req.body")
        || rhs.contains("request.args")
        || rhs.contains("request.form")
        || rhs.contains("request.getparameter")
        || rhs.contains("request.headers")
        || rhs.contains("r.url.query")
        || rhs.contains("params[")
        || rhs.contains("$_get")
        || rhs.contains("$_post")
        || rhs.contains("$_request")
        || rhs.contains("os.getenv")
        || rhs.contains("env::var")
}

fn is_source_call(c: &CallSite) -> bool {
    let low = c.callee.to_ascii_lowercase();
    matches!(
        c.callee_name.as_str(),
        "getParameter"
            | "getHeader"
            | "getQueryString"
            | "getCookies"
            | "getenv"
            | "FormValue"
            | "Query"
            | "Param"
            | "read_line"
            | "input"
    ) || low.contains("request.args.get")
        || low.contains("request.form.get")
        || low.contains("request.headers.get")
}

fn is_sanitizer_call(c: &CallSite) -> bool {
    let name = c.callee_name.to_ascii_lowercase();
    name.contains("escape")
        || name.contains("sanitize")
        || name.contains("quote")
        || name.contains("encode")
        || name.contains("basename")
        || name.contains("canonical")
        || name.contains("parseint")
        || name.contains("validate")
        || name.contains("allowlist")
        || name.contains("whitelist")
        || name == "int"
        || name == "float"
        || name == "atoi"
        || name == "uuid"
}

fn has_dynamic_expr(c: &CallSite) -> bool {
    c.args.iter().any(|a| {
        !a.is_literal
            && (a.text.contains('+')
                || a.text.contains("${")
                || a.text.contains("#{")
                || a.text.contains("f\"")
                || a.text.contains("f'")
                || a.text.contains(".format(")
                || a.text.contains('%')
                || a.text.contains('$')
                || !a.identifiers.is_empty())
    })
}

fn is_sql_sink(c: &CallSite) -> bool {
    let name = c.callee_name.as_str();
    let is_exec = matches!(
        name,
        "executeQuery"
            | "executeUpdate"
            | "execute"
            | "rawQuery"
            | "raw_query"
            | "execSQL"
            | "query"
            | "Query"
            | "QueryRow"
            | "Exec"
            | "find_by_sql"
            | "where"
    );
    if !is_exec || c.args.is_empty() {
        return false;
    }
    // Parameterized query guard: `execute("SELECT ... WHERE id = ?", [id])` or `$1` / `:id`
    if let Some(first) = c.args.first()
        && first.is_literal
        && (first.text.contains('?')
            || first.text.contains("$1")
            || first.text.contains("%s") && c.args.len() >= 2)
    {
        return false;
    }
    has_dynamic_expr(c)
}

fn is_cmd_sink(c: &CallSite) -> bool {
    let low = c.callee.to_ascii_lowercase();
    let name = c.callee_name.as_str();
    let shell_call = matches!(
        name,
        "system" | "popen" | "shell_exec" | "passthru" | "execSync" | "exec"
    ) || low == "os.system"
        || low == "os.popen"
        || low.contains("runtime.getruntime")
        || low.contains("child_process.exec")
        || (low.contains("subprocess.")
            && c.args
                .iter()
                .any(|a| a.text.replace(' ', "").contains("shell=True")));
    shell_call && has_dynamic_expr(c)
}

fn is_xss_sink(c: &CallSite) -> bool {
    let name = c.callee_name.as_str();
    let xss_call = matches!(
        name,
        "render_template_string" | "html_safe" | "write" | "writeln" | "send" | "loadData"
    ) || c.callee.contains("HttpServletResponse")
        || c.callee.contains("document.write");
    xss_call
        && c.args.iter().any(|a| {
            !a.is_literal
                && (a.text.contains('<') || a.text.contains("html") || a.text.contains("body"))
        })
}

fn is_ssrf_sink(c: &CallSite) -> bool {
    let low = c.callee.to_ascii_lowercase();
    let http_call = low == "requests.get"
        || low == "requests.post"
        || low == "urllib.request.urlopen"
        || low == "http.get"
        || low == "fetch"
        || low == "axios.get"
        || low.ends_with(".datatask")
        || low.ends_with(".openconnection");
    http_call && c.args.first().is_some_and(|a| !a.is_literal)
}

pub fn analyze(ctx: &FileContext<'_>) -> Vec<Finding> {
    // Skip non-application config/data formats handled by dedicated IaC packs
    if matches!(
        ctx.language,
        "dockerfile" | "json" | "toml" | "yaml" | "hcl" | "sql" | "html" | "asm"
    ) {
        return Vec::new();
    }

    let mut out = Vec::new();

    // 1. CFG-based intra-procedural taint flows via ironoak-ir
    let sqli_flows = analyze_intra_taint(
        ctx.ir,
        &is_source_binding,
        &is_source_call,
        &is_sanitizer_call,
        &is_sql_sink,
    );
    emit_flows(
        &mut out,
        ctx,
        &sqli_flows,
        "MAPLE-SAST-001",
        "sql-injection",
        Severity::Critical,
        Confidence::High,
        &["CWE-89"],
        "Tainted input reaches SQL execution sink without parameterization",
    );

    let cmd_flows = analyze_intra_taint(
        ctx.ir,
        &is_source_binding,
        &is_source_call,
        &is_sanitizer_call,
        &is_cmd_sink,
    );
    emit_flows(
        &mut out,
        ctx,
        &cmd_flows,
        "MAPLE-SAST-002",
        "command-injection",
        Severity::Critical,
        Confidence::High,
        &["CWE-78"],
        "Tainted input reaches OS command execution sink",
    );

    let xss_flows = analyze_intra_taint(
        ctx.ir,
        &is_source_binding,
        &is_source_call,
        &is_sanitizer_call,
        &is_xss_sink,
    );
    emit_flows(
        &mut out,
        ctx,
        &xss_flows,
        "MAPLE-SAST-004",
        "cross-site-scripting",
        Severity::High,
        Confidence::High,
        &["CWE-79"],
        "Tainted input flows into an unescaped HTML rendering sink",
    );

    let ssrf_flows = analyze_intra_taint(
        ctx.ir,
        &is_source_binding,
        &is_source_call,
        &is_sanitizer_call,
        &is_ssrf_sink,
    );
    emit_flows(
        &mut out,
        ctx,
        &ssrf_flows,
        "MAPLE-SAST-005",
        "ssrf",
        Severity::High,
        Confidence::Medium,
        &["CWE-918"],
        "Tainted URL flows into outbound server-side HTTP request",
    );

    // 2. High-precision semantic call & literal checks over IR
    for call in &ctx.ir.calls {
        let low_callee = call.callee.to_ascii_lowercase();
        let line = call.span.start_line.max(1);

        // Unsafe deserialization (CWE-502)
        let unsafe_deser = low_callee == "pickle.loads"
            || low_callee == "pickle.load"
            || low_callee == "marshal.load"
            || low_callee == "marshal.loads"
            || call.callee_name == "unserialize"
            || (low_callee == "yaml.load"
                && !call
                    .args
                    .iter()
                    .any(|a| a.text.contains("SafeLoader") || a.text.contains("CSafeLoader")));
        if unsafe_deser {
            emit_point(
                &mut out,
                ctx,
                "MAPLE-SAST-006",
                "unsafe-deserialization",
                Severity::Critical,
                Confidence::High,
                &["CWE-502"],
                line,
                format!("Unsafe deserialization call `{}`", call.callee),
            );
        }

        // Weak ciphers & ECB mode (CWE-327)
        if matches!(
            call.callee_name.as_str(),
            "getInstance" | "createCipheriv" | "createCipher" | "new" | "CCCrypt"
        ) {
            let weak_alg = call.args.iter().any(|a| {
                let t = a.text.to_ascii_uppercase();
                t.contains("\"DES\"")
                    || t.contains("'DES'")
                    || t.contains("DES/")
                    || t.contains("DESEDE")
                    || t.contains("RC4")
                    || t.contains("ARC4")
                    || t.contains("BLOWFISH")
                    || t.contains("/ECB/")
                    || t.contains("AES-128-ECB")
                    || t.contains("AES-256-ECB")
                    || t.contains("KCCOPTIONECBMODE")
            });
            if weak_alg {
                emit_point(
                    &mut out,
                    ctx,
                    "MAPLE-SAST-007",
                    "weak-cipher",
                    Severity::High,
                    Confidence::High,
                    &["CWE-327"],
                    line,
                    format!("Broken cipher or ECB mode configured in `{}`", call.callee),
                );
            }
        }

        // Weak hashes: MD5 / SHA-1 (CWE-328)
        let is_weak_hash_call = low_callee == "hashlib.md5"
            || low_callee == "hashlib.sha1"
            || low_callee == "md5.new"
            || low_callee == "sha1.new"
            || low_callee == "insecure.md5.hash"
            || low_callee == "insecure.sha1.hash"
            || call.callee_name == "CC_MD5"
            || call.callee_name == "CC_SHA1"
            || (matches!(call.callee_name.as_str(), "getInstance" | "createHash")
                && call.args.iter().any(|a| {
                    let t = a.text.trim_matches(['"', '\'']).to_ascii_uppercase();
                    matches!(t.as_str(), "MD5" | "SHA1" | "SHA-1")
                }));
        if is_weak_hash_call {
            emit_point(
                &mut out,
                ctx,
                "MAPLE-SAST-008",
                "weak-hash",
                Severity::Medium,
                Confidence::High,
                &["CWE-328"],
                line,
                format!(
                    "Broken cryptographic hash algorithm used in `{}`",
                    call.callee
                ),
            );
        }

        // TLS verification disabled (CWE-295)
        let tls_disabled = call.args.iter().any(|a| {
            let compact = a.text.replace(' ', "");
            compact.contains("verify=False")
                || compact.contains("rejectUnauthorized:false")
                || compact.contains("InsecureSkipVerify:true")
                || compact.contains("CURLOPT_SSL_VERIFYPEER,false")
                || compact.contains("CURLOPT_SSL_VERIFYPEER,0")
        });
        if tls_disabled {
            emit_point(
                &mut out,
                ctx,
                "MAPLE-SAST-009",
                "tls-verification-disabled",
                Severity::High,
                Confidence::High,
                &["CWE-295"],
                line,
                format!("TLS certificate verification disabled in `{}`", call.callee),
            );
        }
    }

    // 3. Hardcoded high-confidence secrets in bindings (CWE-798)
    for binding in &ctx.ir.bindings {
        let Some(ref lit) = binding.rhs_literal else {
            continue;
        };
        if is_secret_binding_name(&binding.name) && is_plausible_secret_literal(lit) {
            emit_point(
                &mut out,
                ctx,
                "MAPLE-SAST-010",
                "hardcoded-secret",
                Severity::High,
                Confidence::High,
                &["CWE-798"],
                binding.span.start_line.max(1),
                format!("Hardcoded secret literal assigned to `{}`", binding.name),
            );
        }
    }

    out
}

fn is_secret_binding_name(name: &str) -> bool {
    let up = name.to_ascii_uppercase();
    [
        "API_KEY",
        "API_SECRET",
        "SECRET_KEY",
        "JWT_SECRET",
        "PRIVATE_KEY",
        "DB_PASSWORD",
        "DATABASE_PASSWORD",
        "AUTH_TOKEN",
        "ACCESS_TOKEN",
        "CLIENT_SECRET",
    ]
    .iter()
    .any(|pat| up.contains(pat))
}

fn is_plausible_secret_literal(lit: &str) -> bool {
    let clean = lit.trim_matches(['"', '\'', '`']);
    if clean.len() < 12 || clean.contains(' ') {
        return false;
    }
    let low = clean.to_ascii_lowercase();
    if low.starts_with("http://")
        || low.starts_with("https://")
        || low.contains("placeholder")
        || low.contains("changeme")
        || low.contains("example")
        || low.contains("your_")
        || low.starts_with("env:")
    {
        return false;
    }
    let has_alpha = clean.chars().any(|c| c.is_ascii_alphabetic());
    let has_digit = clean.chars().any(|c| c.is_ascii_digit());
    has_alpha && has_digit
}

#[allow(clippy::too_many_arguments)]
fn emit_flows(
    out: &mut Vec<Finding>,
    ctx: &FileContext<'_>,
    flows: &[TaintFlow],
    rule_id: &str,
    rule_name: &str,
    severity: Severity,
    confidence: Confidence,
    cwes: &[&str],
    message: &str,
) {
    for flow in flows {
        let trace = flow
            .trace
            .iter()
            .map(|step| TaintStepRecord {
                location: Location::from_span(ctx.rel_path, step.span),
                message: step.description.clone(),
            })
            .collect();
        let line = flow.sink_span.start_line.max(1);
        out.push(Finding {
            rule_id: rule_id.into(),
            rule_name: rule_name.into(),
            message: format!("{message} (via `{}`)", flow.source_var),
            severity,
            confidence,
            cwes: cwes.iter().map(|s| (*s).to_string()).collect(),
            language: ctx.language.to_string(),
            location: Location::from_span(ctx.rel_path, flow.sink_span),
            snippet: ctx.line_snippet(line),
            trace,
        });
    }
}

#[allow(clippy::too_many_arguments)]
fn emit_point(
    out: &mut Vec<Finding>,
    ctx: &FileContext<'_>,
    rule_id: &str,
    rule_name: &str,
    severity: Severity,
    confidence: Confidence,
    cwes: &[&str],
    line: u32,
    message: impl Into<String>,
) {
    out.push(Finding {
        rule_id: rule_id.into(),
        rule_name: rule_name.into(),
        message: message.into(),
        severity,
        confidence,
        cwes: cwes.iter().map(|s| (*s).to_string()).collect(),
        language: ctx.language.to_string(),
        location: Location::from_line(ctx.rel_path, line),
        snippet: ctx.line_snippet(line),
        trace: Vec::new(),
    });
}
