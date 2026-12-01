//! General Ironoak-CST static security analyzers for `asm`, `html`, `sql`,
//! `toml`, and application-configuration `json`.
//!
//! All checks operate directly over Ironoak concrete syntax trees (with comment
//! nodes / comment trivia excluded) and emit [`IacFinding`] records backed by
//! [`IacRuleMeta`] descriptors so the host engine can render findings uniformly
//! in SARIF, JSON, and text output.

use std::collections::{HashMap, HashSet};

use ironoak::{NodeRef, Tree};

use crate::iac::{IacFinding, IacRuleMeta, Severity};

// =============================================================================
// Rule Catalog (29 Rules: 6 ASM + 6 HTML + 6 SQL + 11 Config TOML/JSON)
// =============================================================================

pub static POLYGLOT_STATIC_RULES: &[IacRuleMeta] = &[
    // --- Assembly (6 rules) ---
    IacRuleMeta {
        id: "MAPLE-ASM-001",
        cwe: "CWE-120",
        severity: Severity::High,
        title: "Unsafe unbounded C library call in assembly",
        description: "An assembly instruction transfers control to an unbounded buffer-writing or format-reading C library function (e.g., gets, strcpy, strcat, sprintf, vsprintf, or unbounded scanf %s).",
        remediation: "Replace unbounded C library calls with length-bounded alternatives such as fgets, strlcpy/strncpy, snprintf, or width-bounded scanf specifiers.",
    },
    IacRuleMeta {
        id: "MAPLE-ASM-002",
        cwe: "CWE-78",
        severity: Severity::High,
        title: "OS command execution call in assembly",
        description: "An assembly routine invokes system, popen, or execve with a shell interpreter (/bin/sh or /bin/bash).",
        remediation: "Avoid spawning a shell from assembly; invoke direct system APIs or execve with a fixed executable path and validated argument vector.",
    },
    IacRuleMeta {
        id: "MAPLE-ASM-003",
        cwe: "CWE-134",
        severity: Severity::High,
        title: "Uncontrolled format string passed to variadic formatting function",
        description: "A call to printf, fprintf, or syslog passes a non-constant format pointer instead of a read-only format string literal.",
        remediation: "Load a constant read-only format literal (such as \"%s\") into the format register and pass untrusted data as a subsequent argument, or use puts.",
    },
    IacRuleMeta {
        id: "MAPLE-ASM-004",
        cwe: "CWE-327",
        severity: Severity::High,
        title: "Weak cryptographic cipher, broken hash, or insecure PRNG call in assembly",
        description: "An assembly routine calls a deprecated cipher (DES/RC4/AES-ECB), broken hash (MD5/SHA-1), or predictable PRNG (rand/srand/random).",
        remediation: "Use modern primitives such as AES-GCM or ChaCha20-Poly1305, SHA-256/SHA-3, and CSPRNG APIs (getrandom, RAND_bytes, arc4random_buf).",
    },
    IacRuleMeta {
        id: "MAPLE-ASM-005",
        cwe: "CWE-693",
        severity: Severity::High,
        title: "Executable stack or RWX memory protection in assembly",
        description: "The assembly unit marks .note.GNU-stack as executable or invokes mprotect with simultaneous read, write, and execute permissions (PROT_READ|PROT_WRITE|PROT_EXEC).",
        remediation: "Emit `.section .note.GNU-stack,\"\",@progbits` to enforce non-executable stacks and maintain W^X memory protections.",
    },
    IacRuleMeta {
        id: "MAPLE-ASM-006",
        cwe: "CWE-798",
        severity: Severity::Critical,
        title: "Hardcoded secret in assembly data section",
        description: "A string directive (.asciz, .ascii, .string) embeds a hardcoded credential, API key, token, or private key.",
        remediation: "Remove embedded secrets from assembly sources and load credentials securely at runtime from environment or secret storage.",
    },
    // --- HTML (6 rules) ---
    IacRuleMeta {
        id: "MAPLE-HTML-001",
        cwe: "CWE-79",
        severity: Severity::High,
        title: "Cross-Site Scripting (XSS) via inline handler, dangerous URI, or DOM sink",
        description: "An HTML element contains an inline JavaScript event handler, a javascript:/data:text/html URI, or an inline script passing untrusted data to a dangerous DOM sink.",
        remediation: "Move event logic to external scripts with strict CSP, allowlist safe URL schemes (https:/relative), and use textContent instead of innerHTML/document.write/eval.",
    },
    IacRuleMeta {
        id: "MAPLE-HTML-002",
        cwe: "CWE-1022",
        severity: Severity::Medium,
        title: "Reverse tabnabbing via target=\"_blank\" without rel=\"noopener\"",
        description: "An external link opens in a new browsing context with target=\"_blank\" without rel=\"noopener\" or rel=\"noreferrer\".",
        remediation: "Add rel=\"noopener noreferrer\" to every external link that uses target=\"_blank\".",
    },
    IacRuleMeta {
        id: "MAPLE-HTML-003",
        cwe: "CWE-353",
        severity: Severity::Medium,
        title: "Missing Subresource Integrity (SRI) on external script or stylesheet",
        description: "An HTML document loads an external script or stylesheet over HTTP/HTTPS without an integrity attribute.",
        remediation: "Add a cryptographic integrity=\"sha384-...\" attribute (and crossorigin=\"anonymous\") or self-host the asset.",
    },
    IacRuleMeta {
        id: "MAPLE-HTML-004",
        cwe: "CWE-319",
        severity: Severity::High,
        title: "Cleartext HTTP transport in HTML resource or form action",
        description: "An HTML form, script, iframe, or resource link transmits or loads content over unencrypted HTTP.",
        remediation: "Use HTTPS URLs for all external resources and form submission endpoints.",
    },
    IacRuleMeta {
        id: "MAPLE-HTML-005",
        cwe: "CWE-601",
        severity: Severity::Medium,
        title: "Open redirect via meta http-equiv=\"refresh\"",
        description: "A <meta http-equiv=\"refresh\"> directive redirects the browser to an external or dynamically interpolated URL.",
        remediation: "Avoid meta-refresh redirects to external or untrusted targets; perform server-side allowlisted redirects instead.",
    },
    IacRuleMeta {
        id: "MAPLE-HTML-006",
        cwe: "CWE-693",
        severity: Severity::Medium,
        title: "Insecure HTML security policy, iframe sandbox, or browser hardening directive",
        description: "An HTML document weakens Content-Security-Policy ('unsafe-inline', 'unsafe-eval', or wildcard *), combines allow-scripts with allow-same-origin in an iframe sandbox, enables password autocomplete, or sets an unsafe referrer policy.",
        remediation: "Enforce a strict nonce/hash-based CSP, never combine allow-scripts and allow-same-origin on untrusted iframes, and use strict-origin-when-cross-origin referrer policy.",
    },
    // --- SQL (6 rules) ---
    IacRuleMeta {
        id: "MAPLE-SQL-001",
        cwe: "CWE-89",
        severity: Severity::Critical,
        title: "Dynamic SQL injection in stored procedure or prepared statement",
        description: "A dynamic SQL execution statement (EXEC, EXECUTE IMMEDIATE, sp_executesql, PREPARE FROM) executes a query built by concatenating variables or parameters.",
        remediation: "Use static SQL with bound parameters (e.g., USING clauses or parameterized sp_executesql) instead of string concatenation.",
    },
    IacRuleMeta {
        id: "MAPLE-SQL-002",
        cwe: "CWE-269",
        severity: Severity::High,
        title: "Excessive database privileges granted",
        description: "A SQL GRANT statement assigns overly broad privileges (ALL, SUPER, DBA, CONTROL SERVER, SYSADMIN, or WITH GRANT OPTION).",
        remediation: "Grant only the minimal object-level privileges required by the application role without WITH GRANT OPTION.",
    },
    IacRuleMeta {
        id: "MAPLE-SQL-003",
        cwe: "CWE-284",
        severity: Severity::High,
        title: "Public or wildcard-host database access",
        description: "A SQL GRANT or CREATE USER statement exposes privileges to PUBLIC or permits connections from any remote host ('%').",
        remediation: "Restrict grants to explicit application roles and bind database accounts to specific internal hostnames or subnets.",
    },
    IacRuleMeta {
        id: "MAPLE-SQL-004",
        cwe: "CWE-328",
        severity: Severity::High,
        title: "Weak cryptographic hash function in SQL",
        description: "A SQL query invokes a broken hash function (MD5, SHA1, SHA, PASSWORD, or HASHBYTES with MD5/SHA1).",
        remediation: "Use SHA-256/SHA-512 for integrity digests and adaptive password hashing (Argon2id/bcrypt/PBKDF2) for credentials.",
    },
    IacRuleMeta {
        id: "MAPLE-SQL-005",
        cwe: "CWE-798",
        severity: Severity::Critical,
        title: "Hardcoded credential in SQL statement",
        description: "A SQL DDL or DCL statement embeds a plaintext literal password (IDENTIFIED BY, WITH PASSWORD, or PASSWORD =).",
        remediation: "Provision database credentials through IAM authentication, secrets management, or deployment-time parameterized variables.",
    },
    IacRuleMeta {
        id: "MAPLE-SQL-006",
        cwe: "CWE-693",
        severity: Severity::High,
        title: "Insecure database configuration or security control disabled",
        description: "A SQL configuration statement weakens database hardening (local_infile, TRUSTWORTHY ON, xp_cmdshell, empty sql_mode, REQUIRE NONE, ssl = off, or DISABLE ROW LEVEL SECURITY).",
        remediation: "Keep TLS required, disable local_infile and xp_cmdshell, maintain strict sql_mode, and enforce row-level security policies.",
    },
    // --- TOML & Application-Config JSON (11 rules) ---
    IacRuleMeta {
        id: "MAPLE-CFG-001",
        cwe: "CWE-798",
        severity: Severity::Critical,
        title: "Hardcoded secret in configuration file",
        description: "A configuration key embeds a literal password, API key, private key, signing secret, or access token.",
        remediation: "Reference secrets dynamically from environment variables or a dedicated secret manager rather than committing literals.",
    },
    IacRuleMeta {
        id: "MAPLE-CFG-002",
        cwe: "CWE-295",
        severity: Severity::High,
        title: "TLS certificate verification disabled in configuration",
        description: "A configuration setting disables TLS/SSL certificate or hostname verification.",
        remediation: "Enable certificate and hostname verification and configure trusted CA certificates instead of bypassing TLS validation.",
    },
    IacRuleMeta {
        id: "MAPLE-CFG-003",
        cwe: "CWE-327",
        severity: Severity::High,
        title: "Weak cipher or deprecated TLS protocol in configuration",
        description: "A configuration setting selects a broken cipher (DES/3DES/RC4/ECB) or deprecated protocol version (SSLv3/TLSv1.0/TLSv1.1).",
        remediation: "Enforce TLS 1.2 or TLS 1.3 and authenticated encryption suites such as AES-256-GCM or ChaCha20-Poly1305.",
    },
    IacRuleMeta {
        id: "MAPLE-CFG-004",
        cwe: "CWE-328",
        severity: Severity::High,
        title: "Weak cryptographic hash algorithm in configuration",
        description: "A configuration setting selects a broken hash algorithm (MD5 or SHA-1).",
        remediation: "Use SHA-256/SHA-512 for digests and Argon2id, bcrypt, or scrypt for password hashing.",
    },
    IacRuleMeta {
        id: "MAPLE-CFG-005",
        cwe: "CWE-347",
        severity: Severity::Critical,
        title: "Disabled JWT or signature verification in configuration",
        description: "A configuration setting disables cryptographic signature verification or permits the unsigned 'none' JWT algorithm.",
        remediation: "Require signature verification and restrict accepted JWT algorithms to explicit strong algorithms (e.g., RS256, ES256, EdDSA).",
    },
    IacRuleMeta {
        id: "MAPLE-CFG-006",
        cwe: "CWE-614",
        severity: Severity::Medium,
        title: "Insecure cookie security flag in configuration",
        description: "A configuration setting disables the Secure attribute on session or authentication cookies.",
        remediation: "Set cookie Secure=true (and HttpOnly=true with appropriate SameSite) so cookies are transmitted only over HTTPS.",
    },
    IacRuleMeta {
        id: "MAPLE-CFG-007",
        cwe: "CWE-942",
        severity: Severity::High,
        title: "Permissive wildcard CORS origin in configuration",
        description: "A CORS configuration allows wildcard '*' origins, exposing cross-origin API access to arbitrary sites.",
        remediation: "Replace '*' with an explicit allowlist of trusted application origins.",
    },
    IacRuleMeta {
        id: "MAPLE-CFG-008",
        cwe: "CWE-284",
        severity: Severity::High,
        title: "Disabled authentication, anonymous access, or unrestricted bind in configuration",
        description: "A configuration disables authentication, enables anonymous/public access, allowlists 0.0.0.0/0, or binds a sensitive/unprotected service to 0.0.0.0.",
        remediation: "Require authentication, restrict network bind addresses to localhost or private interfaces, and scope IP allowlists.",
    },
    IacRuleMeta {
        id: "MAPLE-CFG-009",
        cwe: "CWE-250",
        severity: Severity::High,
        title: "Excessive privilege or root execution in configuration",
        description: "A configuration enables root execution, privileged mode, privilege escalation, or grants admin privileges to a default/guest role.",
        remediation: "Run services as a dedicated unprivileged user with privileged=false and allow_privilege_escalation=false.",
    },
    IacRuleMeta {
        id: "MAPLE-CFG-010",
        cwe: "CWE-693",
        severity: Severity::Medium,
        title: "Debug mode enabled or security protection disabled in configuration",
        description: "A configuration enables debug/stack-trace exposure or disables CSRF, XSS, rate-limiting, sandbox, or security-header protections.",
        remediation: "Disable debug mode in production and keep CSRF, sandbox, rate limiting, and security header protections enabled.",
    },
    IacRuleMeta {
        id: "MAPLE-CFG-011",
        cwe: "CWE-78",
        severity: Severity::High,
        title: "Command injection or remote pipe to shell in configuration script",
        description: "A script or hook command pipes remote curl/wget output directly into a shell or passes interpolated variables to eval/sh -c.",
        remediation: "Avoid piping remote scripts into shells and do not pass dynamic variables to eval or shell command strings.",
    },
];

/// Returns metadata for all built-in polyglot static security rules (`asm`,
/// `html`, `sql`, `toml`, and application-configuration `json`).
pub fn all_polyglot_static_rules() -> &'static [IacRuleMeta] {
    POLYGLOT_STATIC_RULES
}

fn rule_meta(id: &'static str) -> &'static IacRuleMeta {
    POLYGLOT_STATIC_RULES
        .iter()
        .find(|r| r.id == id)
        .expect("unknown polyglot static rule id")
}

/// Runs general CST-backed static security checks for `asm`, `html`, `sql`,
/// `toml`, and application-configuration `json`.
///
/// For `"json"`, CloudFormation, Azure ARM, Kubernetes, and Terraform JSON
/// manifests are skipped so they never produce duplicate findings or false
/// positives alongside [`crate::iac::analyze_iac_file`].
pub fn analyze_polyglot_static_file(lang: &str, tree: &Tree<'_>) -> Vec<IacFinding> {
    let source = tree.source();
    let mut findings = Vec::new();
    match lang {
        "asm" => analyze_asm(tree, source, &mut findings),
        "html" => analyze_html(tree, source, &mut findings),
        "sql" => analyze_sql(tree, source, &mut findings),
        "toml" => analyze_toml(tree, source, &mut findings),
        "json" => analyze_json(tree, source, &mut findings),
        _ => return findings,
    }

    findings.sort_by(|a, b| {
        a.line
            .cmp(&b.line)
            .then(a.byte_span.0.cmp(&b.byte_span.0))
            .then(a.rule_id.cmp(b.rule_id))
    });
    findings.dedup_by(|a, b| {
        a.rule_id == b.rule_id
            && a.line == b.line
            && a.byte_span == b.byte_span
            && a.message == b.message
    });
    findings
}

// =============================================================================
// Shared Helpers
// =============================================================================

#[allow(clippy::too_many_arguments)]
fn emit_finding(
    findings: &mut Vec<IacFinding>,
    rule_id: &'static str,
    cwe_override: Option<&'static str>,
    provider: &str,
    resource_kind: &str,
    resource_name: &str,
    byte_span: (usize, usize),
    source: &str,
    message: String,
) {
    let meta = rule_meta(rule_id);
    let start = byte_span.0.min(source.len());
    let end = byte_span.1.min(source.len()).max(start);
    let line = line_for_byte(source, start);
    let trimmed_name = truncate_label(resource_name.trim(), 80);
    findings.push(IacFinding {
        rule_id: meta.id,
        cwe: cwe_override.unwrap_or(meta.cwe),
        severity: meta.severity,
        message,
        resource_kind: resource_kind.to_string(),
        resource_name: trimmed_name,
        provider: provider.to_string(),
        byte_span: (start, end),
        line,
    });
}

fn truncate_label(s: &str, max_chars: usize) -> String {
    let first_line = s.lines().next().unwrap_or("").trim();
    if first_line.chars().count() <= max_chars {
        first_line.to_string()
    } else {
        let mut out: String = first_line.chars().take(max_chars).collect();
        out.push_str("...");
        out
    }
}

fn node_text<'a>(node: NodeRef<'a, '_>) -> &'a str {
    std::str::from_utf8(node.text()).unwrap_or("")
}

fn node_span(node: NodeRef<'_, '_>) -> (usize, usize) {
    let r = node.byte_range();
    (r.start, r.end)
}

fn line_for_byte(source: &str, byte_offset: usize) -> usize {
    let clamped = byte_offset.min(source.len());
    source[..clamped].bytes().filter(|&b| b == b'\n').count() + 1
}

fn canon_key(k: &str) -> String {
    k.chars()
        .filter(|&c| c != '_' && c != '-')
        .map(|c| c.to_ascii_lowercase())
        .collect()
}

fn unquote_simple(s: &str) -> String {
    let t = s.trim();
    if t.len() >= 2
        && ((t.starts_with('"') && t.ends_with('"')) || (t.starts_with('\'') && t.ends_with('\'')))
    {
        t[1..t.len() - 1].to_string()
    } else {
        t.to_string()
    }
}

fn unquote_toml_string(s: &str) -> String {
    let t = s.trim();
    if t.len() >= 6
        && ((t.starts_with("\"\"\"") && t.ends_with("\"\"\""))
            || (t.starts_with("'''") && t.ends_with("'''")))
    {
        t[3..t.len() - 3].to_string()
    } else {
        unquote_simple(t)
    }
}

fn has_known_secret_prefix(val: &str) -> bool {
    let trimmed = val.trim();
    if trimmed.contains("-----BEGIN RSA PRIVATE KEY-----")
        || trimmed.contains("-----BEGIN PRIVATE KEY-----")
        || trimmed.contains("-----BEGIN EC PRIVATE KEY-----")
        || trimmed.contains("-----BEGIN OPENSSH PRIVATE KEY-----")
        || trimmed.contains("-----BEGIN DSA PRIVATE KEY-----")
    {
        return true;
    }
    if trimmed.starts_with("ghp_")
        || trimmed.starts_with("gho_")
        || trimmed.starts_with("ghs_")
        || trimmed.starts_with("github_pat_")
        || trimmed.starts_with("sk_live_")
        || trimmed.starts_with("rk_live_")
        || trimmed.starts_with("sk-proj-")
        || trimmed.starts_with("sk-ant-")
        || trimmed.starts_with("xoxb-")
        || trimmed.starts_with("xoxp-")
    {
        return trimmed.len() >= 12 && !is_placeholder_secret(trimmed);
    }
    // AWS Access Key ID: AKIA + 16 uppercase alphanumerics
    if let Some(rest) = trimmed.strip_prefix("AKIA")
        && rest.len() == 16
        && rest
            .bytes()
            .all(|b| b.is_ascii_uppercase() || b.is_ascii_digit())
    {
        return true;
    }
    false
}

fn is_env_or_secret_ref(val: &str) -> bool {
    let t = val.trim();
    let lower = t.to_ascii_lowercase();
    t.starts_with("${")
        || t.starts_with('$')
        || t.starts_with("{{")
        || t.starts_with("{%")
        || t.starts_with('%') && t.ends_with('%')
        || lower.starts_with("env:")
        || lower.starts_with("vault:")
        || lower.starts_with("arn:")
        || lower.starts_with("ssm:")
        || lower.starts_with("kms:")
        || lower.starts_with("secret:")
        || lower.starts_with("secretsmanager:")
        || lower.starts_with("op://")
        || lower.starts_with("file:")
        || lower.starts_with("ref:")
        || lower.starts_with("gcp:")
        || lower.starts_with("azure:")
        || lower.starts_with("keyvault:")
}

fn is_placeholder_secret(val: &str) -> bool {
    let t = val.trim();
    if t.is_empty() {
        return true;
    }
    if (t.starts_with('<') && t.ends_with('>'))
        || (t.starts_with('[') && t.ends_with(']'))
        || t.starts_with('{') && t.ends_with('}')
    {
        return true;
    }
    // Repeated single character (e.g., "********", "xxxxxxxx", "00000000")
    if let Some(first) = t.chars().next()
        && t.chars().all(|c| c == first)
    {
        return true;
    }
    let lower = t.to_ascii_lowercase();
    const PLACEHOLDERS: &[&str] = &[
        "changeme",
        "change_me",
        "change-me",
        "placeholder",
        "example",
        "your_",
        "your-",
        "replace_me",
        "replace-me",
        "insert_",
        "xxx",
        "***",
        "todo",
        "dummy",
        "redacted",
        "not_set",
        "unset",
        "none",
        "null",
    ];
    PLACEHOLDERS.iter().any(|p| lower.contains(p))
}

fn is_secret_key_name(key: &str) -> bool {
    let lower = key.trim().to_ascii_lowercase();
    let canon = canon_key(&lower);

    // Exclude non-secret metadata / policy / path / reference keys.
    const EXCLUDE_SUBSTRS: &[&str] = &[
        "public",
        "arn",
        "example",
        "sample",
        "schema",
        "hint",
        "label",
        "prompt",
        "header",
        "policy",
        "rotation",
        "provider",
        "source",
        "length",
        "expiry",
        "expire",
        "timeout",
        "enabled",
        "required",
        "format",
        "algorithm",
        "algo",
        "hashing",
        "hash",
        "salt",
        "rounds",
        "cost",
        "iterations",
        "regex",
        "pattern",
        "message",
        "error",
    ];
    if EXCLUDE_SUBSTRS.iter().any(|e| lower.contains(e)) {
        return false;
    }
    const EXCLUDE_SUFFIXES: &[&str] = &[
        "_env", "_var", "_file", "_path", "_dir", "_url", "_uri", "_host", "_port", "_name", "_id",
        "_type", "_mode", "_ttl", "_ref", "_from", "_key_id", "_len", "_size", "_count",
    ];
    if EXCLUDE_SUFFIXES.iter().any(|s| lower.ends_with(s)) {
        return false;
    }

    const EXACT_OR_SUFFIX_CANON: &[&str] = &[
        "password",
        "passwd",
        "dbpass",
        "dbpassword",
        "databasepassword",
        "secret",
        "apikey",
        "accesskey",
        "secretkey",
        "secretaccesskey",
        "privatekey",
        "authtoken",
        "accesstoken",
        "refreshtoken",
        "bearertoken",
        "jwtsecret",
        "signingkey",
        "clientsecret",
        "masterkey",
        "encryptionkey",
        "webhooksecret",
        "sessionsecret",
        "cookiesecret",
        "smtppassword",
        "redispassword",
        "apitoken",
    ];
    if EXACT_OR_SUFFIX_CANON
        .iter()
        .any(|p| canon == *p || canon.ends_with(p))
    {
        return true;
    }
    // Bare "token" key (e.g. `token = "..."` or `auth.token = "..."`)
    canon == "token"
}

// =============================================================================
// 1. Assembly (`asm`) Analyzer
// =============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
enum RegValState {
    ConstLabel(Option<String>),
    NonConst,
    ImmediateInt(i64),
}

#[derive(Debug, Clone, Default)]
struct AsmFnCryptoState {
    fn_name: Option<String>,
    saw_ret: bool,
    has_real_cipher: bool,
    xor_const_site: Option<((usize, usize), String)>,
}

fn is_crypto_fn_name(name: &str) -> bool {
    let lower = name.to_ascii_lowercase();
    lower.contains("encrypt") || lower.contains("cipher") || lower.contains("obfuscate")
}

fn flush_asm_fn_crypto(state: &mut AsmFnCryptoState, source: &str, findings: &mut Vec<IacFinding>) {
    if let Some(ref fn_name) = state.fn_name
        && is_crypto_fn_name(fn_name)
        && !state.has_real_cipher
        && let Some((span, instr_text)) = state.xor_const_site.take()
    {
        emit_finding(
            findings,
            "MAPLE-ASM-004",
            Some("CWE-327"),
            "asm",
            "asm.instruction",
            fn_name,
            span,
            source,
            format!(
                "Assembly routine `{fn_name}` uses naive constant-key XOR (`{instr_text}`) instead of a strong cryptographic cipher."
            ),
        );
    }
    *state = AsmFnCryptoState::default();
}

fn analyze_asm(tree: &Tree<'_>, source: &str, findings: &mut Vec<IacFinding>) {
    // First pass: collect label -> string literal mappings from data directives
    // (`.asciz`, `.ascii`, `.string`, `.string8`, etc.) in CST order.
    let mut label_strings: HashMap<String, String> = HashMap::new();
    let mut active_label: Option<String> = None;

    walk_asm_statements(tree.root(), source, &mut |node| match node.kind() {
        "label" => {
            let lbl = extract_asm_label_name(node);
            if !lbl.is_empty() {
                active_label = Some(lbl);
            }
        }
        "directive" => {
            if let Some((dir_name, args)) = extract_asm_directive(node) {
                if is_asm_string_directive(&dir_name) {
                    if let Some(first_str) = args.iter().find_map(|a| extract_quoted_string(a))
                        && let Some(ref lbl) = active_label
                    {
                        label_strings
                            .entry(lbl.clone())
                            .or_insert_with(|| first_str.clone());
                    }
                } else if matches!(
                    dir_name.as_str(),
                    ".text" | ".bss" | ".section" | ".globl" | ".global" | ".func"
                ) {
                    active_label = None;
                }
            }
        }
        "instruction" => {
            active_label = None;
        }
        _ => {}
    });

    // Second pass: evaluate directives, secrets, calls, format strings, weak XOR crypto, and mprotect.
    let mut current_label: Option<String> = None;
    let mut reg_state: HashMap<String, RegValState> = HashMap::new();
    let mut arg2_written_since_call = false;
    let mut fn_crypto = AsmFnCryptoState::default();

    walk_asm_statements(tree.root(), source, &mut |node| match node.kind() {
        "label" => {
            let lbl = extract_asm_label_name(node);
            if !lbl.is_empty() {
                if !lbl.starts_with('.') {
                    // New function / top-level symbol resets intra-function register tracking.
                    reg_state.clear();
                    arg2_written_since_call = false;
                    if fn_crypto.fn_name.is_none() || fn_crypto.saw_ret || is_crypto_fn_name(&lbl) {
                        flush_asm_fn_crypto(&mut fn_crypto, source, findings);
                        fn_crypto.fn_name = Some(lbl.clone());
                    }
                }
                current_label = Some(lbl);
            }
        }
        "directive" => {
            if let Some((dir_name, args)) = extract_asm_directive(node) {
                check_asm_directive(
                    node,
                    &dir_name,
                    &args,
                    current_label.as_deref(),
                    source,
                    findings,
                );
                if matches!(
                    dir_name.as_str(),
                    ".text" | ".data" | ".rodata" | ".bss" | ".section" | ".globl" | ".global"
                ) {
                    flush_asm_fn_crypto(&mut fn_crypto, source, findings);
                    current_label = None;
                }
            }
        }
        "instruction" => {
            current_label = None;
            check_asm_instruction(
                node,
                &label_strings,
                &mut reg_state,
                &mut arg2_written_since_call,
                &mut fn_crypto,
                source,
                findings,
            );
        }
        _ => {}
    });

    flush_asm_fn_crypto(&mut fn_crypto, source, findings);
}

/// Walks top-level and label-tailed assembly statements in exact source order,
/// skipping lines that begin with `;` (Intel/NASM comment lines).
fn walk_asm_statements<'t, 'g, F>(root: NodeRef<'t, 'g>, source: &str, visitor: &mut F)
where
    F: FnMut(NodeRef<'t, 'g>),
{
    let mut stack: Vec<NodeRef<'t, 'g>> = vec![root];
    while let Some(node) = stack.pop() {
        match node.kind() {
            "label" | "directive" | "instruction" | "assignment" => {
                if !is_semicolon_comment_line(source, node.byte_range().start) {
                    visitor(node);
                }
                continue;
            }
            "preprocessor_directive" => {
                continue;
            }
            _ => {}
        }
        let mut kids: Vec<_> = node.children().collect();
        kids.reverse();
        stack.extend(kids);
    }
}

fn is_semicolon_comment_line(source: &str, byte_offset: usize) -> bool {
    let clamped = byte_offset.min(source.len());
    let line_start = source[..clamped].rfind('\n').map_or(0, |i| i + 1);
    let prefix = source[line_start..clamped].trim_start();
    prefix.starts_with(';')
}

fn extract_asm_label_name(node: NodeRef<'_, '_>) -> String {
    node_text(node).trim().trim_end_matches(':').to_string()
}

fn extract_asm_directive(node: NodeRef<'_, '_>) -> Option<(String, Vec<String>)> {
    let mut dir_name = None;
    let mut args = Vec::new();
    let mut stack: Vec<NodeRef<'_, '_>> = node.children().collect();
    stack.reverse();
    while let Some(cur) = stack.pop() {
        match cur.kind() {
            "directive_name" => {
                dir_name = Some(node_text(cur).trim().to_ascii_lowercase());
            }
            "directive_arg" => {
                args.push(node_text(cur).trim().to_string());
            }
            _ => {
                let mut kids: Vec<_> = cur.children().collect();
                kids.reverse();
                stack.extend(kids);
            }
        }
    }
    dir_name.map(|n| (n, args))
}

fn is_asm_string_directive(dir_name: &str) -> bool {
    matches!(
        dir_name,
        ".asciz" | ".ascii" | ".string" | ".string8" | ".string16" | ".string32"
    )
}

fn extract_quoted_string(arg: &str) -> Option<String> {
    let t = arg.trim();
    if t.len() >= 2 && t.starts_with('"') && t.ends_with('"') {
        Some(t[1..t.len() - 1].to_string())
    } else {
        None
    }
}

fn check_asm_directive(
    node: NodeRef<'_, '_>,
    dir_name: &str,
    args: &[String],
    current_label: Option<&str>,
    source: &str,
    findings: &mut Vec<IacFinding>,
) {
    let span = node_span(node);

    // MAPLE-ASM-005: Executable GNU stack section (`.section .note.GNU-stack,"x"`)
    if matches!(dir_name, ".section" | ".pushsection" | ".sect") && args.len() >= 2 {
        let sec_name = unquote_simple(&args[0]);
        if sec_name.eq_ignore_ascii_case(".note.GNU-stack") {
            let flags = unquote_simple(&args[1]);
            if flags.contains('x') || flags.contains('X') {
                emit_finding(
                    findings,
                    "MAPLE-ASM-005",
                    None,
                    "asm",
                    "asm.directive",
                    node_text(node),
                    span,
                    source,
                    format!(
                        "Executable stack section `{}` enables stack execution (flags `{flags}`).",
                        sec_name
                    ),
                );
            }
        }
    }

    // MAPLE-ASM-006: Hardcoded secret in assembly string directive
    if is_asm_string_directive(dir_name) {
        for arg in args {
            let Some(val) = extract_quoted_string(arg) else {
                continue;
            };
            if has_known_secret_prefix(&val) {
                emit_finding(
                    findings,
                    "MAPLE-ASM-006",
                    None,
                    "asm",
                    "asm.directive",
                    current_label.unwrap_or(dir_name),
                    span,
                    source,
                    "Hardcoded credential or private key literal embedded in assembly data section."
                        .to_string(),
                );
                continue;
            }
            if let Some(lbl) = current_label
                && is_secret_key_name(lbl)
                && val.trim().len() >= 6
                && !is_env_or_secret_ref(&val)
                && !is_placeholder_secret(&val)
                && !looks_like_format_or_prompt(&val)
            {
                emit_finding(
                    findings,
                    "MAPLE-ASM-006",
                    None,
                    "asm",
                    "asm.directive",
                    lbl,
                    span,
                    source,
                    format!(
                        "Assembly data symbol `{lbl}` embeds a hardcoded secret string literal."
                    ),
                );
            }
        }
    }
}

fn looks_like_format_or_prompt(val: &str) -> bool {
    let trimmed = val.trim();
    trimmed.ends_with(':')
        || trimmed.contains("%s")
        || trimmed.contains("%d")
        || trimmed.contains("%x")
        || trimmed.contains("%p")
        || trimmed.to_ascii_lowercase().starts_with("enter ")
        || trimmed.to_ascii_lowercase().starts_with("invalid ")
        || trimmed.to_ascii_lowercase().starts_with("missing ")
}

fn extract_asm_instruction(node: NodeRef<'_, '_>) -> Option<(String, Vec<String>)> {
    let mut mnemonic = None;
    let mut operands = Vec::new();
    let mut stack: Vec<NodeRef<'_, '_>> = node.children().collect();
    stack.reverse();
    while let Some(cur) = stack.pop() {
        match cur.kind() {
            "mnemonic" => {
                mnemonic = Some(node_text(cur).trim().to_ascii_lowercase());
            }
            "operand" => {
                operands.push(node_text(cur).trim().to_string());
            }
            _ => {
                let mut kids: Vec<_> = cur.children().collect();
                kids.reverse();
                stack.extend(kids);
            }
        }
    }
    mnemonic.map(|m| (m, operands))
}

fn normalize_asm_symbol(raw_operand: &str) -> String {
    let mut s = raw_operand.trim();
    // Strip indirect `*` or Intel `plt`/`offset` prefix.
    s = s.trim_start_matches('*').trim();
    if let Some(rest) = s.strip_prefix("plt ") {
        s = rest.trim();
    }
    // Strip ELF/Mach-O relocation suffixes (`@PLT`, `@GOTPCREL(%rip)`, `@PAGE`, etc.)
    if let Some(idx) = s.find('@') {
        s = &s[..idx];
    }
    if let Some(idx) = s.find('(') {
        s = &s[..idx];
    }
    let s = s.trim();
    // Strip leading single Mach-O underscore (`_strcpy` -> `strcpy`), but keep `__` internals intact unless known.
    if let Some(stripped) = s.strip_prefix('_')
        && !stripped.starts_with('_')
        && !stripped.is_empty()
    {
        return stripped.to_string();
    }
    s.to_string()
}

fn canonical_reg_slot(raw: &str) -> Option<&'static str> {
    let r = raw.trim().trim_start_matches('%').to_ascii_lowercase();
    match r.as_str() {
        "rdi" | "edi" | "di" | "dil" | "x0" | "w0" | "r0" | "a0" => Some("arg1"),
        "rsi" | "esi" | "si" | "sil" | "x1" | "w1" | "r1" | "a1" => Some("arg2"),
        "rdx" | "edx" | "dx" | "dl" | "x2" | "w2" | "r2" | "a2" => Some("arg3"),
        "rax" | "eax" | "ax" | "al" => Some("ret"),
        _ => None,
    }
}

fn is_att_syntax_instruction(mnemonic: &str, operands: &[String]) -> bool {
    if operands
        .iter()
        .any(|op| op.contains('%') || op.starts_with('$'))
    {
        return true;
    }
    // AT&T sized mnemonics like `movq`, `movl`, `leaq`, `leal`, `addq`
    matches!(
        mnemonic,
        "movq" | "movl" | "movw" | "movb" | "leaq" | "leal" | "addq" | "addl" | "xorl" | "xorq"
    )
}

fn extract_const_label_from_operand(
    op: &str,
    label_strings: &HashMap<String, String>,
) -> Option<Option<String>> {
    let t = op.trim();
    // Stack / frame-relative addresses are NEVER constant format literals!
    let lower = t.to_ascii_lowercase();
    if lower.contains("rbp")
        || lower.contains("rsp")
        || lower.contains("ebp")
        || lower.contains("esp")
        || lower.contains("[sp")
        || lower.contains("(sp)")
        || lower == "sp"
    {
        return None;
    }

    // Immediate symbol in AT&T (`$.LC0`, `$fmt`)
    if let Some(rest) = t.strip_prefix('$') {
        let sym = rest.trim();
        if !sym.is_empty()
            && !sym
                .bytes()
                .next()
                .is_some_and(|b| b.is_ascii_digit() || b == b'-')
        {
            return Some(Some(sym.to_string()));
        }
        return None;
    }

    // ARM literal pool (`=fmt`)
    if let Some(rest) = t.strip_prefix('=') {
        let sym = rest.trim();
        if !sym.is_empty()
            && !sym
                .bytes()
                .next()
                .is_some_and(|b| b.is_ascii_digit() || b == b'-')
        {
            return Some(Some(sym.to_string()));
        }
        return None;
    }

    // RIP-relative in AT&T (`fmt(%rip)`) or Intel (`[rip + fmt]`)
    if lower.contains("%rip") {
        let sym = t.split('(').next().unwrap_or("").trim();
        if !sym.is_empty() {
            let clean = sym.split('@').next().unwrap_or(sym).trim();
            return Some(Some(clean.to_string()));
        }
    }
    if lower.starts_with('[') && lower.contains("rip") {
        // e.g. `[rip + .Lfmt]`
        let inner = t.trim_start_matches('[').trim_end_matches(']');
        for part in inner.split(['+', '-']) {
            let p = part.trim();
            if !p.is_empty() && !p.eq_ignore_ascii_case("rip") {
                return Some(Some(p.to_string()));
            }
        }
    }

    // Intel `OFFSET FLAT:fmt` / `offset fmt`
    if lower.starts_with("offset ") {
        let rest = t[7..].trim();
        let sym = rest.rsplit(':').next().unwrap_or(rest).trim();
        if !sym.is_empty() {
            return Some(Some(sym.to_string()));
        }
    }

    // AArch64 relocations (`:lo12:fmt`, `fmt@PAGE`, `fmt@PAGEOFF`)
    if t.contains("@PAGE") || t.contains("@page") || t.contains(":lo12:") || t.contains(":got:") {
        let sym = t
            .rsplit(':')
            .next()
            .unwrap_or(t)
            .split('@')
            .next()
            .unwrap_or(t)
            .trim();
        if !sym.is_empty() {
            return Some(Some(sym.to_string()));
        }
    }

    // Direct reference to a known data label from pass 1
    let sym = t.split('@').next().unwrap_or(t).trim();
    if label_strings.contains_key(sym) {
        return Some(Some(sym.to_string()));
    }

    // Bare non-register symbol in `adr`/`adrp`/`lea` (e.g. `adr x0, fmt_str`)
    if !t.starts_with('[')
        && !t.contains('(')
        && !t.starts_with('#')
        && !t.starts_with('%')
        && canonical_reg_slot(t).is_none()
        && !is_common_register(t)
        && parse_asm_immediate(t).is_none()
    {
        return Some(Some(sym.to_string()));
    }

    None
}

fn is_common_register(raw: &str) -> bool {
    let r = raw.trim().trim_start_matches('%').to_ascii_lowercase();
    if matches!(
        r.as_str(),
        "rax"
            | "rbx"
            | "rcx"
            | "rdx"
            | "rsi"
            | "rdi"
            | "rbp"
            | "rsp"
            | "eax"
            | "ebx"
            | "ecx"
            | "edx"
            | "esi"
            | "edi"
            | "ebp"
            | "esp"
            | "sp"
            | "lr"
            | "fp"
            | "pc"
            | "xzr"
            | "wzr"
    ) {
        return true;
    }
    if let Some(rest) = r.strip_prefix('r')
        && rest.bytes().all(|b| b.is_ascii_digit())
        && !rest.is_empty()
    {
        return true;
    }
    if let Some(rest) = r.strip_prefix('x').or_else(|| r.strip_prefix('w'))
        && rest.bytes().all(|b| b.is_ascii_digit())
        && !rest.is_empty()
    {
        return true;
    }
    false
}

fn parse_asm_immediate(raw: &str) -> Option<i64> {
    let t = raw
        .trim()
        .trim_start_matches('#')
        .trim_start_matches('$')
        .trim();
    if let Some(hex) = t.strip_prefix("0x").or_else(|| t.strip_prefix("0X")) {
        i64::from_str_radix(hex, 16).ok()
    } else {
        t.parse::<i64>().ok()
    }
}

fn is_hw_crypto_mnemonic(mnemonic: &str) -> bool {
    matches!(
        mnemonic,
        "aesenc"
            | "aesenclast"
            | "aesdec"
            | "aesdeclast"
            | "aesimc"
            | "aeskeygenassist"
            | "vaesenc"
            | "vaesenclast"
            | "vaesdec"
            | "vaesdeclast"
            | "aese"
            | "aesd"
            | "aesmc"
            | "sm4e"
            | "sm4ekey"
    )
}

fn is_strong_cipher_symbol(sym: &str) -> bool {
    if classify_weak_crypto_symbol(sym).is_some() {
        return false;
    }
    let lower = sym.to_ascii_lowercase();
    lower.starts_with("evp_encrypt")
        || lower.starts_with("evp_cipher")
        || lower.starts_with("evp_aes_")
        || lower.starts_with("evp_chacha20")
        || lower.starts_with("aes_ctr")
        || lower.starts_with("aes_gcm")
        || lower.starts_with("aes_cbc")
        || lower.starts_with("crypto_aead_")
        || lower.starts_with("crypto_stream_")
        || lower.starts_with("chacha20")
        || lower.starts_with("mbedtls_")
        || lower.starts_with("cccrypt")
        || lower.starts_with("wolfssl_")
        || lower.starts_with("sodium_")
        || lower.starts_with("gcry_cipher")
}

fn is_single_byte_const_xor(mnemonic: &str, operands: &[String]) -> bool {
    if !matches!(mnemonic, "xor" | "xorb" | "xorw" | "xorl" | "xorq" | "eor") || operands.len() < 2
    {
        return false;
    }
    operands
        .iter()
        .any(|op| parse_asm_immediate(op).is_some_and(|imm| (1..=255).contains(&imm)))
}

fn check_asm_instruction(
    node: NodeRef<'_, '_>,
    label_strings: &HashMap<String, String>,
    reg_state: &mut HashMap<String, RegValState>,
    arg2_written_since_call: &mut bool,
    fn_crypto: &mut AsmFnCryptoState,
    source: &str,
    findings: &mut Vec<IacFinding>,
) {
    let Some((mnemonic, operands)) = extract_asm_instruction(node) else {
        return;
    };

    if matches!(mnemonic.as_str(), "ret" | "retq" | "retl")
        || (mnemonic == "bx"
            && operands
                .first()
                .is_some_and(|o| o.trim().eq_ignore_ascii_case("lr")))
    {
        fn_crypto.saw_ret = true;
    }

    if is_hw_crypto_mnemonic(&mnemonic) {
        fn_crypto.has_real_cipher = true;
    }

    if is_single_byte_const_xor(&mnemonic, &operands) {
        fn_crypto
            .xor_const_site
            .get_or_insert_with(|| (node_span(node), node_text(node).trim().to_string()));
    }

    // Track register writes for format-string, scanf, execve, and mprotect checks.
    update_asm_reg_state(
        &mnemonic,
        &operands,
        label_strings,
        reg_state,
        arg2_written_since_call,
    );

    let is_call_like = matches!(
        mnemonic.as_str(),
        "call" | "callq" | "calll" | "bl" | "blx" | "jmp" | "jmpq" | "b" | "jal"
    );
    if !is_call_like || operands.is_empty() {
        return;
    }

    let is_direct_call = matches!(
        mnemonic.as_str(),
        "call" | "callq" | "calll" | "bl" | "blx" | "jal"
    );
    let target = normalize_asm_symbol(&operands[0]);
    let span = node_span(node);

    if is_strong_cipher_symbol(&target) {
        fn_crypto.has_real_cipher = true;
    }

    // 1. MAPLE-ASM-001: Unsafe unbounded C library calls (CWE-120)
    if matches!(
        target.as_str(),
        "gets"
            | "strcpy"
            | "strcat"
            | "sprintf"
            | "vsprintf"
            | "wcscpy"
            | "wcscat"
            | "stpcpy"
            | "getwd"
    ) {
        emit_finding(
            findings,
            "MAPLE-ASM-001",
            None,
            "asm",
            "asm.instruction",
            &target,
            span,
            source,
            format!(
                "Assembly instruction `{}` calls unbounded C library function `{target}` (buffer overflow risk).",
                node_text(node).trim()
            ),
        );
    } else if matches!(target.as_str(), "scanf" | "sscanf" | "fscanf") {
        let fmt_slot = if target == "scanf" { "arg1" } else { "arg2" };
        let has_unbounded_fmt = match reg_state.get(fmt_slot) {
            Some(RegValState::ConstLabel(Some(lbl))) => label_strings
                .get(lbl)
                .is_some_and(|fmt| format_has_unbounded_string_spec(fmt)),
            _ => false,
        };
        if has_unbounded_fmt {
            emit_finding(
                findings,
                "MAPLE-ASM-001",
                None,
                "asm",
                "asm.instruction",
                &target,
                span,
                source,
                format!(
                    "Assembly call to `{target}` uses an unbounded `%s`/`%[` format specifier."
                ),
            );
        }
    }

    // 2. MAPLE-ASM-002: OS command execution (CWE-78)
    if matches!(target.as_str(), "system" | "popen") {
        emit_finding(
            findings,
            "MAPLE-ASM-002",
            None,
            "asm",
            "asm.instruction",
            &target,
            span,
            source,
            format!("Assembly instruction invokes shell command execution function `{target}`."),
        );
    } else if target == "execve" {
        let executes_shell = match reg_state.get("arg1") {
            Some(RegValState::ConstLabel(Some(lbl))) => label_strings
                .get(lbl)
                .is_some_and(|s| s.contains("/bin/sh") || s.contains("/bin/bash")),
            _ => false,
        };
        if executes_shell {
            emit_finding(
                findings,
                "MAPLE-ASM-002",
                None,
                "asm",
                "asm.instruction",
                &target,
                span,
                source,
                "Assembly call to `execve` invokes a shell interpreter (`/bin/sh` or `/bin/bash`)."
                    .to_string(),
            );
        }
    }

    // 3. MAPLE-ASM-003: Format string vulnerability (CWE-134)
    let fmt_slot_opt = match target.as_str() {
        "printf" | "vprintf" | "wprintf" => Some("arg1"),
        "fprintf" | "vfprintf" | "dprintf" | "syslog" => Some("arg2"),
        _ => None,
    };
    if let Some(fmt_slot) = fmt_slot_opt {
        let is_non_const = match reg_state.get(fmt_slot) {
            Some(RegValState::ConstLabel(_)) => false,
            Some(RegValState::NonConst) => true,
            // Direct 1-arg `call printf` without loading a constant format literal or arg2.
            _ => is_direct_call && fmt_slot == "arg1" && !*arg2_written_since_call,
        };
        if is_non_const {
            emit_finding(
                findings,
                "MAPLE-ASM-003",
                None,
                "asm",
                "asm.instruction",
                &target,
                span,
                source,
                format!(
                    "Assembly call to `{target}` does not load a constant read-only format string literal into the format argument register."
                ),
            );
        }
    }

    // 4. MAPLE-ASM-004: Weak crypto / hash / PRNG (CWE-327, CWE-328, CWE-338)
    if let Some((cwe, category)) = classify_weak_crypto_symbol(&target) {
        emit_finding(
            findings,
            "MAPLE-ASM-004",
            Some(cwe),
            "asm",
            "asm.instruction",
            &target,
            span,
            source,
            format!("Assembly routine calls {category} function `{target}`."),
        );
    }

    // 5. MAPLE-ASM-005: mprotect with RWX (`PROT_READ|PROT_WRITE|PROT_EXEC` == 7)
    if target == "mprotect" && matches!(reg_state.get("arg3"), Some(RegValState::ImmediateInt(7))) {
        emit_finding(
            findings,
            "MAPLE-ASM-005",
            None,
            "asm",
            "asm.instruction",
            &target,
            span,
            source,
            "Assembly call to `mprotect` requests simultaneous read, write, and execute permissions (RWX = 7)."
                .to_string(),
        );
    }

    // Clobber caller-saved argument registers after a call; return value is non-const.
    reg_state.remove("arg1");
    reg_state.remove("arg2");
    reg_state.remove("arg3");
    reg_state.insert("ret".to_string(), RegValState::NonConst);
    *arg2_written_since_call = false;
}

fn update_asm_reg_state(
    mnemonic: &str,
    operands: &[String],
    label_strings: &HashMap<String, String>,
    reg_state: &mut HashMap<String, RegValState>,
    arg2_written_since_call: &mut bool,
) {
    if operands.len() < 2 {
        return;
    }
    let att = is_att_syntax_instruction(mnemonic, operands);
    let (dst_raw, src_raw) = if att {
        (operands[operands.len() - 1].as_str(), operands[0].as_str())
    } else {
        (operands[0].as_str(), operands[1].as_str())
    };
    let Some(dst_slot) = canonical_reg_slot(dst_raw) else {
        return;
    };
    if dst_slot == "arg2" {
        *arg2_written_since_call = true;
    }

    // AArch64 `add x0, x0, :lo12:sym` or `add x0, x0, sym@PAGEOFF` preserves ConstLabel.
    if matches!(mnemonic, "add" | "addq" | "addl") && operands.len() >= 3 && !att {
        let base_slot = canonical_reg_slot(&operands[1]);
        if base_slot == Some(dst_slot)
            && matches!(reg_state.get(dst_slot), Some(RegValState::ConstLabel(_)))
        {
            if let Some(lbl) = extract_const_label_from_operand(&operands[2], label_strings) {
                reg_state.insert(dst_slot.to_string(), RegValState::ConstLabel(lbl));
            }
            return;
        }
        // `add x0, sp, #16` -> stack pointer -> NonConst
        if operands[1].trim().eq_ignore_ascii_case("sp") {
            reg_state.insert(dst_slot.to_string(), RegValState::NonConst);
            return;
        }
    }

    // `xor reg, reg` zeroes the register (immediate 0).
    if matches!(mnemonic, "xor" | "xorl" | "xorq" | "eor")
        && canonical_reg_slot(src_raw) == Some(dst_slot)
    {
        reg_state.insert(dst_slot.to_string(), RegValState::ImmediateInt(0));
        return;
    }

    let is_load_or_move = matches!(
        mnemonic,
        "mov"
            | "movq"
            | "movl"
            | "movw"
            | "movb"
            | "movz"
            | "movzx"
            | "movsx"
            | "lea"
            | "leaq"
            | "leal"
            | "adr"
            | "adrp"
            | "ldr"
            | "la"
            | "li"
            | "mv"
    );
    if !is_load_or_move {
        return;
    }

    if let Some(imm) = parse_asm_immediate(src_raw) {
        reg_state.insert(dst_slot.to_string(), RegValState::ImmediateInt(imm));
        return;
    }

    if let Some(lbl) = extract_const_label_from_operand(src_raw, label_strings) {
        reg_state.insert(dst_slot.to_string(), RegValState::ConstLabel(lbl));
        return;
    }

    // Copy from another tracked slot preserves its state if known.
    if let Some(src_slot) = canonical_reg_slot(src_raw) {
        let final_state = reg_state
            .get(src_slot)
            .cloned()
            .unwrap_or(RegValState::NonConst);
        reg_state.insert(dst_slot.to_string(), final_state);
        return;
    }

    // Any other register or stack/memory operand is non-constant runtime data.
    reg_state.insert(dst_slot.to_string(), RegValState::NonConst);
}

fn format_has_unbounded_string_spec(fmt: &str) -> bool {
    let bytes = fmt.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] != b'%' {
            i += 1;
            continue;
        }
        i += 1;
        if i >= bytes.len() {
            break;
        }
        if bytes[i] == b'%' {
            i += 1;
            continue;
        }
        let mut suppressed = false;
        let mut has_width = false;
        while i < bytes.len() && matches!(bytes[i], b'*' | b'-' | b'+' | b' ' | b'#' | b'0') {
            if bytes[i] == b'*' {
                suppressed = true;
            }
            i += 1;
        }
        while i < bytes.len() && bytes[i].is_ascii_digit() {
            has_width = true;
            i += 1;
        }
        while i < bytes.len() && matches!(bytes[i], b'h' | b'l' | b'j' | b'z' | b't' | b'L') {
            i += 1;
        }
        if i < bytes.len() && matches!(bytes[i], b's' | b'[') && !has_width && !suppressed {
            return true;
        }
        i += 1;
    }
    false
}

fn classify_weak_crypto_symbol(sym: &str) -> Option<(&'static str, &'static str)> {
    // Broken cryptographic hash functions (CWE-328)
    if matches!(
        sym,
        "MD5"
            | "MD5_Init"
            | "MD5_Update"
            | "MD5_Final"
            | "SHA1"
            | "SHA1_Init"
            | "SHA1_Update"
            | "SHA1_Final"
            | "EVP_md5"
            | "EVP_sha1"
            | "EVP_md4"
            | "EVP_md2"
            | "CC_MD5"
            | "CC_SHA1"
            | "CC_MD4"
            | "CC_MD2"
            | "md5_init"
            | "md5_update"
            | "md5_final"
            | "md5_hash"
            | "sha1_init"
            | "sha1_update"
            | "sha1_final"
            | "sha1_hash"
            | "md4_init"
            | "md4_update"
            | "md4_final"
            | "md4_hash"
            | "md2_init"
    ) || sym.starts_with("MD4")
        || sym.starts_with("MD2")
    {
        return Some(("CWE-328", "weak hash"));
    }

    // Weak symmetric ciphers / ECB mode (CWE-327)
    let lower = sym.to_ascii_lowercase();
    if matches!(
        sym,
        "AES_ecb_encrypt"
            | "BF_ecb_encrypt"
            | "BF_cbc_encrypt"
            | "BF_cfb64_encrypt"
            | "BF_ofb64_encrypt"
            | "BF_set_key"
            | "BF_encrypt"
            | "RC4"
            | "RC2"
    ) || matches!(
        lower.as_str(),
        "des_encrypt"
            | "des_decrypt"
            | "des_ecb_encrypt"
            | "des_cbc_encrypt"
            | "des_set_key"
            | "rc4_crypt"
            | "rc4_init"
            | "rc4_encrypt"
            | "rc4_decrypt"
            | "rc4_setup"
            | "rc2_encrypt"
            | "rc2_decrypt"
            | "bf_encrypt"
            | "bf_ecb_encrypt"
            | "bf_cbc_encrypt"
            | "blowfish_encrypt"
    ) || sym.starts_with("DES_")
        || sym.starts_with("RC2_")
        || sym.starts_with("RC4_")
        || sym.starts_with("CAST_")
        || sym.starts_with("IDEA_")
        || sym.starts_with("EVP_des_")
        || sym.starts_with("EVP_rc4")
        || sym.starts_with("EVP_rc2_")
        || sym.starts_with("EVP_bf_")
        || sym.starts_with("EVP_cast5_")
        || sym.starts_with("EVP_idea_")
        || sym.starts_with("EVP_seed_")
        || (sym.starts_with("EVP_aes_") && sym.ends_with("_ecb"))
        || lower.starts_with("aes_ecb")
    {
        return Some(("CWE-327", "weak cipher"));
    }

    // Predictable non-cryptographic PRNGs (CWE-338)
    if matches!(
        sym,
        "rand" | "srand" | "random" | "srandom" | "rand_r" | "lrand48" | "drand48"
    ) {
        return Some(("CWE-338", "weak PRNG"));
    }

    None
}

// =============================================================================
// 2. HTML (`html`) Analyzer
// =============================================================================

#[derive(Debug, Clone)]
struct HtmlAttr {
    name_lower: String,
    value: String,
    has_value: bool,
    byte_span: (usize, usize),
}

fn analyze_html(tree: &Tree<'_>, source: &str, findings: &mut Vec<IacFinding>) {
    let mut stack: Vec<NodeRef<'_, '_>> = vec![tree.root()];
    while let Some(node) = stack.pop() {
        match node.kind() {
            "comment" | "doctype" => continue,
            "start_tag" | "optional_start_tag" | "void_element" | "self_closing_element" => {
                let (tag_name, attrs) = extract_html_tag_header(node);
                if !tag_name.is_empty() {
                    check_html_element(&tag_name, &attrs, node_span(node), source, findings);
                }
                continue;
            }
            "script_element" => {
                let (_, attrs) = extract_html_tag_header(node);
                check_html_element("script", &attrs, node_span(node), source, findings);
                for child in node.children() {
                    if child.kind() == "raw_text" {
                        check_html_script_body(child, source, findings);
                    }
                }
                continue;
            }
            "style_element" => {
                let (_, attrs) = extract_html_tag_header(node);
                check_html_element("style", &attrs, node_span(node), source, findings);
                continue;
            }
            _ => {}
        }
        let mut kids: Vec<_> = node.children().collect();
        kids.reverse();
        stack.extend(kids);
    }
}

fn extract_html_tag_header(node: NodeRef<'_, '_>) -> (String, Vec<HtmlAttr>) {
    let mut tag_name = String::new();
    let mut attrs = Vec::new();
    let mut stack: Vec<NodeRef<'_, '_>> = node.children().collect();
    stack.reverse();
    while let Some(cur) = stack.pop() {
        match cur.kind() {
            "tag_name" | "void_tag_name" | "optional_end_tag_name" if tag_name.is_empty() => {
                tag_name = node_text(cur).trim().to_ascii_lowercase();
            }
            "attribute" => {
                if let Some(attr) = extract_html_attribute(cur) {
                    attrs.push(attr);
                }
            }
            "raw_text" => {}
            _ => {
                let mut kids: Vec<_> = cur.children().collect();
                kids.reverse();
                stack.extend(kids);
            }
        }
    }
    (tag_name, attrs)
}

fn extract_html_attribute(node: NodeRef<'_, '_>) -> Option<HtmlAttr> {
    let mut name = String::new();
    let mut value = String::new();
    let mut has_value = false;
    for child in node.children() {
        match child.kind() {
            "attribute_name" | "attribute_name_token" => {
                name = node_text(child).trim().to_ascii_lowercase();
            }
            "attribute_value" | "attribute_value_token" => {
                value = unquote_simple(node_text(child));
                has_value = true;
            }
            _ => {}
        }
    }
    if name.is_empty() {
        None
    } else {
        Some(HtmlAttr {
            name_lower: name,
            value,
            has_value,
            byte_span: node_span(node),
        })
    }
}

fn get_html_attr<'a>(attrs: &'a [HtmlAttr], name: &str) -> Option<&'a HtmlAttr> {
    attrs.iter().find(|a| a.name_lower == name)
}

fn is_html_event_handler_attr(name_lower: &str) -> bool {
    matches!(
        name_lower,
        "onabort"
            | "onafterprint"
            | "onanimationend"
            | "onanimationiteration"
            | "onanimationstart"
            | "onauxclick"
            | "onbeforeinput"
            | "onbeforeprint"
            | "onbeforeunload"
            | "onblur"
            | "oncanplay"
            | "oncanplaythrough"
            | "onchange"
            | "onclick"
            | "onclose"
            | "oncontextmenu"
            | "oncopy"
            | "oncut"
            | "ondblclick"
            | "ondrag"
            | "ondragend"
            | "ondragenter"
            | "ondragleave"
            | "ondragover"
            | "ondragstart"
            | "ondrop"
            | "ondurationchange"
            | "onended"
            | "onerror"
            | "onfocus"
            | "onfocusin"
            | "onfocusout"
            | "onformdata"
            | "onhashchange"
            | "oninput"
            | "oninvalid"
            | "onkeydown"
            | "onkeypress"
            | "onkeyup"
            | "onload"
            | "onloadeddata"
            | "onloadedmetadata"
            | "onloadstart"
            | "onmessage"
            | "onmousedown"
            | "onmouseenter"
            | "onmouseleave"
            | "onmousemove"
            | "onmouseout"
            | "onmouseover"
            | "onmouseup"
            | "onoffline"
            | "ononline"
            | "onpagehide"
            | "onpageshow"
            | "onpaste"
            | "onpause"
            | "onplay"
            | "onplaying"
            | "onpointercancel"
            | "onpointerdown"
            | "onpointerenter"
            | "onpointerleave"
            | "onpointermove"
            | "onpointerout"
            | "onpointerover"
            | "onpointerup"
            | "onpopstate"
            | "onreset"
            | "onresize"
            | "onscroll"
            | "onsearch"
            | "onselect"
            | "onstorage"
            | "onsubmit"
            | "ontoggle"
            | "ontouchcancel"
            | "ontouchend"
            | "ontouchmove"
            | "ontouchstart"
            | "ontransitionend"
            | "onunload"
            | "onwaiting"
            | "onwheel"
    )
}

fn is_external_http_url(url: &str) -> bool {
    let lower = url.trim().to_ascii_lowercase();
    if !(lower.starts_with("http://") || lower.starts_with("https://") || lower.starts_with("//")) {
        return false;
    }
    !is_local_or_namespace_url(&lower)
}

fn is_cleartext_http_url(url: &str) -> bool {
    let lower = url.trim().to_ascii_lowercase();
    lower.starts_with("http://") && !is_local_or_namespace_url(&lower)
}

fn is_local_or_namespace_url(lower_url: &str) -> bool {
    let rest = lower_url
        .strip_prefix("http://")
        .or_else(|| lower_url.strip_prefix("https://"))
        .or_else(|| lower_url.strip_prefix("//"))
        .unwrap_or(lower_url);
    let host_part = rest.split(['/', '?', '#']).next().unwrap_or("");
    let host_no_port = if host_part.starts_with('[') {
        host_part
            .split(']')
            .next()
            .unwrap_or("")
            .trim_start_matches('[')
    } else {
        host_part.split(':').next().unwrap_or("")
    };
    matches!(host_no_port, "localhost" | "127.0.0.1" | "::1")
        || host_no_port == "www.w3.org"
        || host_no_port.starts_with("schemas.")
        || host_no_port == "xmlns.com"
}

fn check_html_element(
    tag: &str,
    attrs: &[HtmlAttr],
    tag_span: (usize, usize),
    source: &str,
    findings: &mut Vec<IacFinding>,
) {
    // 1. MAPLE-HTML-001: Inline event handlers & dangerous URL schemes (CWE-79)
    for attr in attrs {
        if is_html_event_handler_attr(&attr.name_lower) && !attr.value.trim().is_empty() {
            emit_finding(
                findings,
                "MAPLE-HTML-001",
                None,
                "html",
                "html.attribute",
                &format!("<{tag} {}>", attr.name_lower),
                attr.byte_span,
                source,
                format!(
                    "Inline JavaScript event handler `{}` on `<{tag}>` creates an XSS attack surface.",
                    attr.name_lower
                ),
            );
        }

        if matches!(
            attr.name_lower.as_str(),
            "href" | "src" | "action" | "formaction" | "xlink:href" | "data" | "poster"
        ) {
            let normalized: String = attr
                .value
                .chars()
                .filter(|c| !c.is_ascii_control() && !c.is_ascii_whitespace())
                .map(|c| c.to_ascii_lowercase())
                .collect();
            if normalized.starts_with("javascript:")
                || normalized.starts_with("vbscript:")
                || normalized.starts_with("data:text/html")
            {
                emit_finding(
                    findings,
                    "MAPLE-HTML-001",
                    None,
                    "html",
                    "html.attribute",
                    &format!("<{tag} {}>", attr.name_lower),
                    attr.byte_span,
                    source,
                    format!(
                        "Dangerous executable URI scheme in `<{tag} {}=\"{}\">` enables XSS.",
                        attr.name_lower,
                        truncate_label(&attr.value, 48)
                    ),
                );
            }
        }
    }

    // 2. MAPLE-HTML-002: Reverse tabnabbing on external target="_blank" links (CWE-1022)
    if matches!(tag, "a" | "area")
        && let Some(target_attr) = get_html_attr(attrs, "target")
        && target_attr.value.trim().eq_ignore_ascii_case("_blank")
        && let Some(href_attr) = get_html_attr(attrs, "href")
        && is_external_http_url(&href_attr.value)
    {
        let has_safe_rel = get_html_attr(attrs, "rel").is_some_and(|rel| {
            rel.value.split_ascii_whitespace().any(|tok| {
                tok.eq_ignore_ascii_case("noopener") || tok.eq_ignore_ascii_case("noreferrer")
            })
        });
        if !has_safe_rel {
            emit_finding(
                findings,
                "MAPLE-HTML-002",
                None,
                "html",
                "html.element",
                &format!("<{tag} target=\"_blank\">"),
                tag_span,
                source,
                format!(
                    "External `<{tag} target=\"_blank\">` link to `{}` is missing `rel=\"noopener\"`.",
                    truncate_label(&href_attr.value, 64)
                ),
            );
        }
    }

    // 3. MAPLE-HTML-003: Missing Subresource Integrity (SRI) on external scripts/stylesheets (CWE-353)
    if tag == "script"
        && let Some(src_attr) = get_html_attr(attrs, "src")
        && is_external_http_url(&src_attr.value)
    {
        let has_integrity =
            get_html_attr(attrs, "integrity").is_some_and(|a| !a.value.trim().is_empty());
        if !has_integrity {
            emit_finding(
                findings,
                "MAPLE-HTML-003",
                None,
                "html",
                "html.element",
                "<script>",
                tag_span,
                source,
                format!(
                    "External `<script src=\"{}\">` is missing a Subresource Integrity (`integrity`) attribute.",
                    truncate_label(&src_attr.value, 64)
                ),
            );
        }
    }
    if tag == "link"
        && let Some(rel_attr) = get_html_attr(attrs, "rel")
        && rel_attr
            .value
            .split_ascii_whitespace()
            .any(|t| t.eq_ignore_ascii_case("stylesheet"))
        && let Some(href_attr) = get_html_attr(attrs, "href")
        && is_external_http_url(&href_attr.value)
    {
        let has_integrity =
            get_html_attr(attrs, "integrity").is_some_and(|a| !a.value.trim().is_empty());
        if !has_integrity {
            emit_finding(
                findings,
                "MAPLE-HTML-003",
                None,
                "html",
                "html.element",
                "<link>",
                tag_span,
                source,
                format!(
                    "External stylesheet `<link href=\"{}\">` is missing a Subresource Integrity (`integrity`) attribute.",
                    truncate_label(&href_attr.value, 64)
                ),
            );
        }
    }

    // 4. MAPLE-HTML-004: Cleartext HTTP transport (CWE-319)
    let cleartext_attr = match tag {
        "form" => get_html_attr(attrs, "action"),
        "script" | "iframe" => get_html_attr(attrs, "src"),
        "link" => {
            let is_non_resource_rel = get_html_attr(attrs, "rel").is_some_and(|rel| {
                rel.value.split_ascii_whitespace().all(|t| {
                    matches!(
                        t.to_ascii_lowercase().as_str(),
                        "canonical" | "alternate" | "author" | "license" | "help" | "prev" | "next"
                    )
                })
            });
            if is_non_resource_rel {
                None
            } else {
                get_html_attr(attrs, "href")
            }
        }
        _ => None,
    };
    if let Some(url_attr) = cleartext_attr
        && is_cleartext_http_url(&url_attr.value)
    {
        emit_finding(
            findings,
            "MAPLE-HTML-004",
            None,
            "html",
            "html.attribute",
            &format!("<{tag} {}>", url_attr.name_lower),
            url_attr.byte_span,
            source,
            format!(
                "Cleartext HTTP URL `{}` used in `<{tag} {}>`.",
                truncate_label(&url_attr.value, 64),
                url_attr.name_lower
            ),
        );
    }

    // 5. MAPLE-HTML-005 & MAPLE-HTML-006 on `<meta>`
    if tag == "meta" {
        if let Some(http_equiv) = get_html_attr(attrs, "http-equiv") {
            let eq_lower = http_equiv.value.trim().to_ascii_lowercase();
            let content = get_html_attr(attrs, "content")
                .map(|a| a.value.as_str())
                .unwrap_or("");
            if eq_lower == "refresh"
                && let Some(target_url) = extract_meta_refresh_url(content)
            {
                let target_lower = target_url.to_ascii_lowercase();
                if target_lower.starts_with("http://")
                    || target_lower.starts_with("https://")
                    || target_lower.starts_with("//")
                    || target_lower.starts_with("javascript:")
                    || target_url.contains("{{")
                    || target_url.contains("${")
                    || target_url.contains("<%")
                {
                    emit_finding(
                        findings,
                        "MAPLE-HTML-005",
                        None,
                        "html",
                        "html.element",
                        "<meta http-equiv=\"refresh\">",
                        tag_span,
                        source,
                        format!(
                            "Meta refresh redirects to external or dynamic URL `{}`.",
                            truncate_label(&target_url, 64)
                        ),
                    );
                }
            } else if eq_lower == "content-security-policy" {
                check_weak_csp(content, tag_span, source, findings);
            }
        }

        if let Some(name_attr) = get_html_attr(attrs, "name")
            && name_attr.value.trim().eq_ignore_ascii_case("referrer")
            && let Some(content_attr) = get_html_attr(attrs, "content")
            && content_attr.value.trim().eq_ignore_ascii_case("unsafe-url")
        {
            emit_finding(
                findings,
                "MAPLE-HTML-006",
                None,
                "html",
                "html.element",
                "<meta name=\"referrer\">",
                tag_span,
                source,
                "Referrer policy `unsafe-url` leaks full URLs and query parameters across origins."
                    .to_string(),
            );
        }
    }

    // 6. MAPLE-HTML-006: Insecure iframe sandbox & password autocomplete="on"
    if tag == "iframe"
        && let Some(sb_attr) = get_html_attr(attrs, "sandbox")
        && sb_attr.has_value
    {
        let tokens: HashSet<String> = sb_attr
            .value
            .split_ascii_whitespace()
            .map(|t| t.to_ascii_lowercase())
            .collect();
        if tokens.contains("allow-scripts") && tokens.contains("allow-same-origin") {
            emit_finding(
                findings,
                "MAPLE-HTML-006",
                None,
                "html",
                "html.attribute",
                "<iframe sandbox>",
                sb_attr.byte_span,
                source,
                "Iframe `sandbox` combines `allow-scripts` and `allow-same-origin`, allowing sandbox escape."
                    .to_string(),
            );
        } else if tokens.contains("allow-top-navigation") {
            emit_finding(
                findings,
                "MAPLE-HTML-006",
                None,
                "html",
                "html.attribute",
                "<iframe sandbox>",
                sb_attr.byte_span,
                source,
                "Iframe `sandbox` permits unrestricted `allow-top-navigation` without user activation."
                    .to_string(),
            );
        }
    }

    if tag == "input"
        && let Some(type_attr) = get_html_attr(attrs, "type")
        && type_attr.value.trim().eq_ignore_ascii_case("password")
        && let Some(ac_attr) = get_html_attr(attrs, "autocomplete")
        && ac_attr.value.trim().eq_ignore_ascii_case("on")
    {
        emit_finding(
            findings,
            "MAPLE-HTML-006",
            None,
            "html",
            "html.attribute",
            "<input type=\"password\" autocomplete=\"on\">",
            ac_attr.byte_span,
            source,
            "Password input explicitly sets `autocomplete=\"on\"`.".to_string(),
        );
    }
}

fn extract_meta_refresh_url(content: &str) -> Option<String> {
    let lower = content.to_ascii_lowercase();
    let idx = lower.find("url=")?;
    let rest = content[idx + 4..].trim();
    let unquoted = unquote_simple(rest);
    if unquoted.is_empty() {
        None
    } else {
        Some(unquoted)
    }
}

fn check_weak_csp(
    content: &str,
    span: (usize, usize),
    source: &str,
    findings: &mut Vec<IacFinding>,
) {
    let lower = content.to_ascii_lowercase();
    if lower.contains("'unsafe-inline'") || lower.contains("'unsafe-eval'") {
        emit_finding(
            findings,
            "MAPLE-HTML-006",
            None,
            "html",
            "html.element",
            "<meta http-equiv=\"Content-Security-Policy\">",
            span,
            source,
            "Content-Security-Policy permits `'unsafe-inline'` or `'unsafe-eval'`.".to_string(),
        );
        return;
    }
    for directive in lower.split(';') {
        let mut tokens = directive.split_ascii_whitespace();
        let Some(name) = tokens.next() else {
            continue;
        };
        if matches!(name, "script-src" | "default-src") && tokens.any(|tok| tok == "*") {
            emit_finding(
                findings,
                "MAPLE-HTML-006",
                None,
                "html",
                "html.element",
                "<meta http-equiv=\"Content-Security-Policy\">",
                span,
                source,
                format!("Content-Security-Policy `{name}` allows wildcard `*` source."),
            );
            return;
        }
    }
}

fn check_html_script_body(raw_node: NodeRef<'_, '_>, source: &str, findings: &mut Vec<IacFinding>) {
    let raw_text = node_text(raw_node);
    if raw_text.trim().is_empty() {
        return;
    }
    let cleaned = strip_js_comments_preserve_len(raw_text);
    let base_offset = raw_node.byte_range().start;

    let has_dom_source = [
        "location.search",
        "location.hash",
        "URLSearchParams",
        "document.URL",
        "document.documentURI",
        "document.referrer",
        "window.name",
    ]
    .iter()
    .any(|src| cleaned.contains(src));

    // Check DOM write / eval sinks with non-literal argument.
    for (pat, label) in [
        ("document.write(", "document.write"),
        ("document.writeln(", "document.writeln"),
        ("eval(", "eval"),
    ] {
        if let Some(rel) = find_js_call_site(&cleaned, pat) {
            let arg = extract_paren_arg_preview(&cleaned[rel + pat.len()..]);
            if !is_pure_js_static_literal(arg) {
                emit_finding(
                    findings,
                    "MAPLE-HTML-001",
                    None,
                    "html",
                    "html.script",
                    label,
                    (base_offset + rel, base_offset + rel + pat.len()),
                    source,
                    format!(
                        "Inline `<script>` invokes dangerous DOM/code execution sink `{label}(...)`."
                    ),
                );
            }
        }
    }

    // Check `.innerHTML =` / `.outerHTML =` assignments with non-literal RHS.
    for prop in [".innerHTML", ".outerHTML"] {
        let mut search_from = 0;
        while let Some(rel) = cleaned[search_from..].find(prop) {
            let pos = search_from + rel;
            let after = &cleaned[pos + prop.len()..];
            let trimmed = after.trim_start();
            let rhs_opt = trimmed
                .strip_prefix("+=")
                .or_else(|| trimmed.strip_prefix('=').filter(|r| !r.starts_with('=')));
            if let Some(rhs) = rhs_opt {
                let expr = rhs.split([';', '\n']).next().unwrap_or("").trim();
                if !is_pure_js_static_literal(expr) {
                    emit_finding(
                        findings,
                        "MAPLE-HTML-001",
                        None,
                        "html",
                        "html.script",
                        prop,
                        (base_offset + pos, base_offset + pos + prop.len()),
                        source,
                        format!(
                            "Inline `<script>` assigns dynamic HTML to `{prop}`, creating a DOM XSS sink."
                        ),
                    );
                    break;
                }
            }
            search_from = pos + prop.len();
        }
    }

    // Check `location.href =` / `location.assign(` / `location.replace(` when DOM taint source is present.
    if has_dom_source {
        for pat in ["location.href", "window.location"] {
            if let Some(pos) = cleaned.find(pat) {
                let after = cleaned[pos + pat.len()..].trim_start();
                if after.starts_with('=') && !after.starts_with("==") {
                    emit_finding(
                        findings,
                        "MAPLE-HTML-001",
                        None,
                        "html",
                        "html.script",
                        pat,
                        (base_offset + pos, base_offset + pos + pat.len()),
                        source,
                        format!(
                            "Inline `<script>` assigns untrusted DOM input to `{pat}` (DOM XSS / open redirect)."
                        ),
                    );
                    break;
                }
            }
        }
    }
}

/// Replaces JS `//` and `/* ... */` comments with spaces while keeping byte
/// offsets identical and ignoring comment markers inside string literals.
fn strip_js_comments_preserve_len(src: &str) -> String {
    let b = src.as_bytes();
    let mut out = b.to_vec();
    let len = b.len();
    let mut i = 0;
    while i < len {
        match b[i] {
            b'\'' | b'"' | b'`' => {
                let q = b[i];
                i += 1;
                while i < len {
                    if b[i] == b'\\' && i + 1 < len {
                        i += 2;
                        continue;
                    }
                    if b[i] == q {
                        i += 1;
                        break;
                    }
                    i += 1;
                }
            }
            b'/' if i + 1 < len && b[i + 1] == b'/' => {
                while i < len && b[i] != b'\n' && b[i] != b'\r' {
                    out[i] = b' ';
                    i += 1;
                }
            }
            b'/' if i + 1 < len && b[i + 1] == b'*' => {
                out[i] = b' ';
                out[i + 1] = b' ';
                i += 2;
                while i + 1 < len && !(b[i] == b'*' && b[i + 1] == b'/') {
                    if b[i] != b'\n' && b[i] != b'\r' {
                        out[i] = b' ';
                    }
                    i += 1;
                }
                if i + 1 < len {
                    out[i] = b' ';
                    out[i + 1] = b' ';
                    i += 2;
                }
            }
            _ => i += 1,
        }
    }
    String::from_utf8(out).unwrap_or_default()
}

fn find_js_call_site(src: &str, pat: &str) -> Option<usize> {
    let mut offset = 0;
    while let Some(rel) = src[offset..].find(pat) {
        let pos = offset + rel;
        let prev_ok = pos == 0
            || !src.as_bytes()[pos - 1].is_ascii_alphanumeric()
                && src.as_bytes()[pos - 1] != b'_'
                && src.as_bytes()[pos - 1] != b'$';
        if prev_ok {
            return Some(pos);
        }
        offset = pos + 1;
    }
    None
}

fn extract_paren_arg_preview(after_lparen: &str) -> &str {
    let mut depth = 1usize;
    let bytes = after_lparen.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        match bytes[i] {
            b'\'' | b'"' | b'`' => {
                let q = bytes[i];
                i += 1;
                while i < bytes.len() {
                    if bytes[i] == b'\\' && i + 1 < bytes.len() {
                        i += 2;
                        continue;
                    }
                    if bytes[i] == q {
                        i += 1;
                        break;
                    }
                    i += 1;
                }
            }
            b'(' => {
                depth += 1;
                i += 1;
            }
            b')' => {
                depth -= 1;
                if depth == 0 {
                    return after_lparen[..i].trim();
                }
                i += 1;
            }
            _ => i += 1,
        }
    }
    after_lparen.trim()
}

fn is_pure_js_static_literal(expr: &str) -> bool {
    let t = expr.trim();
    if t.is_empty() {
        return true;
    }
    if t.len() >= 2
        && ((t.starts_with('"') && t.ends_with('"')) || (t.starts_with('\'') && t.ends_with('\'')))
    {
        let q = t.as_bytes()[0];
        let inner = &t.as_bytes()[1..t.len() - 1];
        let mut i = 0;
        while i < inner.len() {
            if inner[i] == b'\\' {
                i += 2;
                continue;
            }
            if inner[i] == q {
                // Multiple strings joined by `+` or similar -> not a single static literal.
                return false;
            }
            i += 1;
        }
        return true;
    }
    if t.len() >= 2 && t.starts_with('`') && t.ends_with('`') && !t.contains("${") {
        return true;
    }
    false
}

// =============================================================================
// 3. SQL (`sql`) Analyzer
// =============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
enum SqlTokKind {
    Word,
    StringLit,
    Number,
    LParen,
    RParen,
    Comma,
    Semi,
    Plus,
    Concat,
    Eq,
    Assign,
    At,
    Dot,
    Other,
}

#[derive(Debug, Clone)]
struct SqlTok {
    kind: SqlTokKind,
    text: String,
    upper: String,
    start: usize,
    end: usize,
}

fn tokenize_sql(source: &str) -> Vec<SqlTok> {
    let b = source.as_bytes();
    let len = b.len();
    let mut toks = Vec::new();
    let mut i = 0;

    while i < len {
        match b[i] {
            b' ' | b'\t' | b'\r' | b'\n' => i += 1,
            // `--` line comment
            b'-' if i + 1 < len && b[i + 1] == b'-' => {
                i += 2;
                while i < len && b[i] != b'\n' && b[i] != b'\r' {
                    i += 1;
                }
            }
            // `/* ... */` block comment
            b'/' if i + 1 < len && b[i + 1] == b'*' => {
                i += 2;
                while i + 1 < len && !(b[i] == b'*' && b[i + 1] == b'/') {
                    i += 1;
                }
                i = if i + 1 < len { i + 2 } else { len };
            }
            // Single-quoted string literal (including T-SQL `N'...'` handled below)
            b'\'' => {
                let start = i;
                i += 1;
                while i < len {
                    if b[i] == b'\'' {
                        if i + 1 < len && b[i + 1] == b'\'' {
                            i += 2;
                            continue;
                        }
                        i += 1;
                        break;
                    }
                    i += 1;
                }
                let text = source[start..i].to_string();
                let upper = text.to_ascii_uppercase();
                toks.push(SqlTok {
                    kind: SqlTokKind::StringLit,
                    text,
                    upper,
                    start,
                    end: i,
                });
            }
            // T-SQL `N'...'` national string literal
            b'N' | b'n' if i + 1 < len && b[i + 1] == b'\'' => {
                let start = i;
                i += 2;
                while i < len {
                    if b[i] == b'\'' {
                        if i + 1 < len && b[i + 1] == b'\'' {
                            i += 2;
                            continue;
                        }
                        i += 1;
                        break;
                    }
                    i += 1;
                }
                let text = source[start..i].to_string();
                let upper = text.to_ascii_uppercase();
                toks.push(SqlTok {
                    kind: SqlTokKind::StringLit,
                    text,
                    upper,
                    start,
                    end: i,
                });
            }
            // Double-quoted or backtick identifier
            b'"' | b'`' => {
                let q = b[i];
                let start = i;
                i += 1;
                while i < len && b[i] != q {
                    i += 1;
                }
                if i < len {
                    i += 1;
                }
                let text = source[start..i].to_string();
                let upper = text.to_ascii_uppercase();
                toks.push(SqlTok {
                    kind: SqlTokKind::Word,
                    text,
                    upper,
                    start,
                    end: i,
                });
            }
            // Bracket identifier `[foo]`
            b'[' => {
                let start = i;
                i += 1;
                while i < len && b[i] != b']' {
                    i += 1;
                }
                if i < len {
                    i += 1;
                }
                let text = source[start..i].to_string();
                let upper = text.to_ascii_uppercase();
                toks.push(SqlTok {
                    kind: SqlTokKind::Word,
                    text,
                    upper,
                    start,
                    end: i,
                });
            }
            b'|' if i + 1 < len && b[i + 1] == b'|' => {
                toks.push(SqlTok {
                    kind: SqlTokKind::Concat,
                    text: "||".to_string(),
                    upper: "||".to_string(),
                    start: i,
                    end: i + 2,
                });
                i += 2;
            }
            b':' if i + 1 < len && b[i + 1] == b'=' => {
                toks.push(SqlTok {
                    kind: SqlTokKind::Assign,
                    text: ":=".to_string(),
                    upper: ":=".to_string(),
                    start: i,
                    end: i + 2,
                });
                i += 2;
            }
            b'(' => {
                toks.push(SqlTok {
                    kind: SqlTokKind::LParen,
                    text: "(".to_string(),
                    upper: "(".to_string(),
                    start: i,
                    end: i + 1,
                });
                i += 1;
            }
            b')' => {
                toks.push(SqlTok {
                    kind: SqlTokKind::RParen,
                    text: ")".to_string(),
                    upper: ")".to_string(),
                    start: i,
                    end: i + 1,
                });
                i += 1;
            }
            b',' => {
                toks.push(SqlTok {
                    kind: SqlTokKind::Comma,
                    text: ",".to_string(),
                    upper: ",".to_string(),
                    start: i,
                    end: i + 1,
                });
                i += 1;
            }
            b';' => {
                toks.push(SqlTok {
                    kind: SqlTokKind::Semi,
                    text: ";".to_string(),
                    upper: ";".to_string(),
                    start: i,
                    end: i + 1,
                });
                i += 1;
            }
            b'+' => {
                toks.push(SqlTok {
                    kind: SqlTokKind::Plus,
                    text: "+".to_string(),
                    upper: "+".to_string(),
                    start: i,
                    end: i + 1,
                });
                i += 1;
            }
            b'=' => {
                toks.push(SqlTok {
                    kind: SqlTokKind::Eq,
                    text: "=".to_string(),
                    upper: "=".to_string(),
                    start: i,
                    end: i + 1,
                });
                i += 1;
            }
            b'.' => {
                toks.push(SqlTok {
                    kind: SqlTokKind::Dot,
                    text: ".".to_string(),
                    upper: ".".to_string(),
                    start: i,
                    end: i + 1,
                });
                i += 1;
            }
            // `@var` / `@@var` vs standalone `@` (as in `'root'@'%'`)
            b'@' => {
                if i + 1 < len
                    && (b[i + 1].is_ascii_alphabetic() || b[i + 1] == b'_' || b[i + 1] == b'@')
                {
                    let start = i;
                    i += 1;
                    if i < len && b[i] == b'@' {
                        i += 1;
                    }
                    while i < len && (b[i].is_ascii_alphanumeric() || b[i] == b'_') {
                        i += 1;
                    }
                    let text = source[start..i].to_string();
                    let upper = text.to_ascii_uppercase();
                    toks.push(SqlTok {
                        kind: SqlTokKind::Word,
                        text,
                        upper,
                        start,
                        end: i,
                    });
                } else {
                    toks.push(SqlTok {
                        kind: SqlTokKind::At,
                        text: "@".to_string(),
                        upper: "@".to_string(),
                        start: i,
                        end: i + 1,
                    });
                    i += 1;
                }
            }
            b'0'..=b'9' => {
                let start = i;
                while i < len && (b[i].is_ascii_digit() || b[i] == b'.') {
                    i += 1;
                }
                let text = source[start..i].to_string();
                let upper = text.to_ascii_uppercase();
                toks.push(SqlTok {
                    kind: SqlTokKind::Number,
                    text,
                    upper,
                    start,
                    end: i,
                });
            }
            c if c.is_ascii_alphabetic() || c == b'_' || c == b'$' || c == b':' => {
                let start = i;
                i += 1;
                while i < len && (b[i].is_ascii_alphanumeric() || b[i] == b'_' || b[i] == b'$') {
                    i += 1;
                }
                let text = source[start..i].to_string();
                let upper = text.to_ascii_uppercase();
                toks.push(SqlTok {
                    kind: SqlTokKind::Word,
                    text,
                    upper,
                    start,
                    end: i,
                });
            }
            _ => {
                let start = i;
                i += 1;
                let text = source[start..i].to_string();
                let upper = text.to_ascii_uppercase();
                toks.push(SqlTok {
                    kind: SqlTokKind::Other,
                    text,
                    upper,
                    start,
                    end: i,
                });
            }
        }
    }
    toks
}

fn unquote_sql_string(raw: &str) -> String {
    let t = raw.trim();
    let stripped = t
        .strip_prefix("N'")
        .or_else(|| t.strip_prefix("n'"))
        .map(|r| format!("'{r}"))
        .unwrap_or_else(|| t.to_string());
    if stripped.len() >= 2 && stripped.starts_with('\'') && stripped.ends_with('\'') {
        stripped[1..stripped.len() - 1].replace("''", "'")
    } else {
        stripped
    }
}

fn analyze_sql(tree: &Tree<'_>, source: &str, findings: &mut Vec<IacFinding>) {
    // 1. CST-backed function call inspection (comments are already skipped trivia in Ironoak SQL).
    let mut cst_weak_hash_spans: HashSet<(usize, usize)> = HashSet::new();
    let mut stack = vec![tree.root()];
    while let Some(node) = stack.pop() {
        if node.kind() == "function_call" {
            let text = node_text(node);
            if let Some(lp) = text.find('(') {
                let fn_name = text[..lp].trim().to_ascii_uppercase();
                let short_name = fn_name.rsplit('.').next().unwrap_or(&fn_name);
                if matches!(
                    short_name,
                    "MD5" | "SHA1" | "SHA" | "PASSWORD" | "OLD_PASSWORD"
                ) {
                    let span = node_span(node);
                    cst_weak_hash_spans.insert(span);
                    emit_finding(
                        findings,
                        "MAPLE-SQL-004",
                        None,
                        "sql",
                        "sql.function_call",
                        short_name,
                        span,
                        source,
                        format!(
                            "SQL query invokes weak cryptographic hash function `{short_name}(...)`."
                        ),
                    );
                }
            }
        }
        let mut kids: Vec<_> = node.children().collect();
        kids.reverse();
        stack.extend(kids);
    }

    // 2. Comment-stripped, quote-aware SQL token stream analysis across all SQL dialects.
    let toks = tokenize_sql(source);
    let mut dynamic_sql_vars: HashSet<String> = HashSet::new();

    // Split into statement slices on `;` (and track dynamic SQL variable assignments across statements).
    let mut statements: Vec<&[SqlTok]> = Vec::new();
    let mut stmt_start = 0usize;
    while stmt_start < toks.len() {
        let mut stmt_end = stmt_start;
        while stmt_end < toks.len() && toks[stmt_end].kind != SqlTokKind::Semi {
            stmt_end += 1;
        }
        let stmt = &toks[stmt_start..stmt_end];
        if !stmt.is_empty() {
            statements.push(stmt);
        }
        stmt_start = stmt_end + 1;
    }

    for idx in 0..statements.len() {
        let stmt = statements[idx];
        let next_stmt = statements.get(idx + 1).copied();
        analyze_sql_statement(
            stmt,
            next_stmt,
            &mut dynamic_sql_vars,
            &cst_weak_hash_spans,
            source,
            findings,
        );
    }
}

fn analyze_sql_statement(
    stmt: &[SqlTok],
    next_stmt: Option<&[SqlTok]>,
    dynamic_sql_vars: &mut HashSet<String>,
    cst_weak_hash_spans: &HashSet<(usize, usize)>,
    source: &str,
    findings: &mut Vec<IacFinding>,
) {
    // Track dynamic SQL string variable assignments (`SET @sql = ...`, `v_sql := ...`, `SELECT @sql = ...`)
    track_dynamic_sql_assignments(stmt, dynamic_sql_vars);

    // 1. MAPLE-SQL-001: Dynamic SQL injection & raw SQLi payloads
    check_sql_dynamic_exec(stmt, dynamic_sql_vars, source, findings);
    check_sql_raw_injection_payloads(stmt, next_stmt, source, findings);

    // 2. MAPLE-SQL-002 & MAPLE-SQL-003: GRANT / CREATE USER / CREATE POLICY access control
    check_sql_grants_and_users(stmt, source, findings);

    // 3. MAPLE-SQL-004: Weak hash functions (covers dialect statements not lowered into CST function_call)
    check_sql_weak_hashes(stmt, cst_weak_hash_spans, source, findings);

    // 4. MAPLE-SQL-005: Hardcoded credentials (`IDENTIFIED BY`, `WITH PASSWORD`, `PASSWORD =`)
    check_sql_hardcoded_credentials(stmt, source, findings);

    // 5. MAPLE-SQL-006: Insecure DB configuration / disabled controls
    check_sql_insecure_config(stmt, source, findings);
}

fn track_dynamic_sql_assignments(stmt: &[SqlTok], dynamic_sql_vars: &mut HashSet<String>) {
    let mut i = 0;
    while i + 2 < stmt.len() {
        let is_assign = (stmt[i].kind == SqlTokKind::Word
            && stmt[i + 1].kind == SqlTokKind::Assign)
            || (i > 0
                && matches!(stmt[i - 1].upper.as_str(), "SET" | "SELECT")
                && stmt[i].kind == SqlTokKind::Word
                && stmt[i + 1].kind == SqlTokKind::Eq);

        if is_assign {
            let var_name = stmt[i].upper.clone();
            // Collect RHS tokens up to next statement keyword (`EXEC`, `EXECUTE`, `PREPARE`, `SET`, `END`, `BEGIN`)
            let rhs_start = i + 2;
            let mut rhs_end = rhs_start;
            while rhs_end < stmt.len()
                && !matches!(
                    stmt[rhs_end].upper.as_str(),
                    "EXEC" | "EXECUTE" | "PREPARE" | "SET" | "END" | "BEGIN" | "RETURN"
                )
            {
                rhs_end += 1;
            }
            let rhs = &stmt[rhs_start..rhs_end];
            if expr_has_dynamic_sql_concat(rhs, dynamic_sql_vars) {
                dynamic_sql_vars.insert(var_name);
            } else if rhs.len() == 1 && rhs[0].kind == SqlTokKind::StringLit {
                dynamic_sql_vars.remove(&var_name);
            }
            i = rhs_end;
            continue;
        }
        i += 1;
    }
}

fn expr_has_dynamic_sql_concat(expr: &[SqlTok], dynamic_sql_vars: &HashSet<String>) -> bool {
    if expr.is_empty() {
        return false;
    }
    if expr.len() == 1
        && expr[0].kind == SqlTokKind::Word
        && dynamic_sql_vars.contains(&expr[0].upper)
    {
        return true;
    }
    let has_concat_op = expr
        .iter()
        .any(|t| matches!(t.kind, SqlTokKind::Plus | SqlTokKind::Concat))
        || expr
            .windows(2)
            .any(|w| w[0].upper == "CONCAT" && w[1].kind == SqlTokKind::LParen);
    if !has_concat_op {
        return false;
    }
    // Must combine with at least one variable / identifier (not pure `'a' || 'b'` literal concat).
    expr.iter().any(|t| {
        t.kind == SqlTokKind::Word
            && !matches!(
                t.upper.as_str(),
                "CONCAT"
                    | "CAST"
                    | "CONVERT"
                    | "COALESCE"
                    | "AS"
                    | "VARCHAR"
                    | "NVARCHAR"
                    | "TEXT"
                    | "CHAR"
                    | "NULL"
            )
    })
}

fn find_matching_rparen(stmt: &[SqlTok], lparen_idx: usize) -> usize {
    let mut depth = 0usize;
    for (idx, tok) in stmt.iter().enumerate().skip(lparen_idx) {
        match tok.kind {
            SqlTokKind::LParen => depth += 1,
            SqlTokKind::RParen => {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    return idx;
                }
            }
            _ => {}
        }
    }
    stmt.len()
}

fn check_sql_dynamic_exec(
    stmt: &[SqlTok],
    dynamic_sql_vars: &HashSet<String>,
    source: &str,
    findings: &mut Vec<IacFinding>,
) {
    let mut i = 0;
    while i < stmt.len() {
        let u = stmt[i].upper.as_str();

        // Case 1: `EXECUTE IMMEDIATE <expr> [USING ...]`
        if u == "EXECUTE" && i + 2 < stmt.len() && stmt[i + 1].upper == "IMMEDIATE" {
            let expr_start = i + 2;
            let mut expr_end = expr_start;
            while expr_end < stmt.len()
                && !matches!(
                    stmt[expr_end].upper.as_str(),
                    "USING" | "INTO" | "BULK" | "END" | "EXECUTE" | "EXEC"
                )
            {
                expr_end += 1;
            }
            let expr = &stmt[expr_start..expr_end];
            if expr_has_dynamic_sql_concat(expr, dynamic_sql_vars) {
                emit_finding(
                    findings,
                    "MAPLE-SQL-001",
                    None,
                    "sql",
                    "sql.statement",
                    "EXECUTE IMMEDIATE",
                    (stmt[i].start, stmt[expr_end - 1].end),
                    source,
                    "Dynamic SQL statement constructed via string concatenation passed to `EXECUTE IMMEDIATE`."
                        .to_string(),
                );
            }
            i = expr_end;
            continue;
        }

        // Case 2: `EXEC(...)` / `EXECUTE(...)`
        if matches!(u, "EXEC" | "EXECUTE")
            && i + 1 < stmt.len()
            && stmt[i + 1].kind == SqlTokKind::LParen
        {
            let rp = find_matching_rparen(stmt, i + 1);
            let inner = &stmt[i + 2..rp.min(stmt.len())];
            if expr_has_dynamic_sql_concat(inner, dynamic_sql_vars) {
                let end_byte = if rp < stmt.len() {
                    stmt[rp].end
                } else {
                    stmt[stmt.len() - 1].end
                };
                emit_finding(
                    findings,
                    "MAPLE-SQL-001",
                    None,
                    "sql",
                    "sql.statement",
                    u,
                    (stmt[i].start, end_byte),
                    source,
                    format!("Dynamic SQL string concatenation executed via `{u}(...)`."),
                );
            }
            i = (rp + 1).min(stmt.len());
            continue;
        }

        // Case 2b: PL/pgSQL `EXECUTE <concat_expr> [USING ...]` (without IMMEDIATE or parens)
        if u == "EXECUTE"
            && i + 1 < stmt.len()
            && !matches!(
                stmt[i + 1].upper.as_str(),
                "IMMEDIATE" | "PROCEDURE" | "FUNCTION"
            )
            && stmt[i + 1].kind != SqlTokKind::LParen
        {
            let expr_start = i + 1;
            let mut expr_end = expr_start;
            while expr_end < stmt.len()
                && !matches!(
                    stmt[expr_end].upper.as_str(),
                    "USING" | "INTO" | "END" | "EXECUTE" | "EXEC"
                )
            {
                expr_end += 1;
            }
            let expr = &stmt[expr_start..expr_end];
            if expr_has_dynamic_sql_concat(expr, dynamic_sql_vars) {
                emit_finding(
                    findings,
                    "MAPLE-SQL-001",
                    None,
                    "sql",
                    "sql.statement",
                    "EXECUTE",
                    (stmt[i].start, stmt[expr_end - 1].end),
                    source,
                    "Dynamic SQL statement constructed via string concatenation passed to `EXECUTE`."
                        .to_string(),
                );
            }
            i = expr_end;
            continue;
        }

        // Case 3: `sp_executesql <first_arg> [, ...]`
        if u == "SP_EXECUTESQL" && i + 1 < stmt.len() {
            let arg_start = i + 1;
            let mut arg_end = arg_start;
            let mut depth = 0usize;
            while arg_end < stmt.len() {
                match stmt[arg_end].kind {
                    SqlTokKind::LParen => depth += 1,
                    SqlTokKind::RParen => depth = depth.saturating_sub(1),
                    SqlTokKind::Comma if depth == 0 => break,
                    _ => {}
                }
                if depth == 0 && matches!(stmt[arg_end].upper.as_str(), "END" | "EXEC" | "EXECUTE")
                {
                    break;
                }
                arg_end += 1;
            }
            let first_arg = &stmt[arg_start..arg_end];
            if expr_has_dynamic_sql_concat(first_arg, dynamic_sql_vars) {
                emit_finding(
                    findings,
                    "MAPLE-SQL-001",
                    None,
                    "sql",
                    "sql.statement",
                    "sp_executesql",
                    (stmt[i].start, stmt[arg_end - 1].end),
                    source,
                    "Dynamic SQL string concatenation passed to `sp_executesql` without parameterization."
                        .to_string(),
                );
            }
            i = arg_end;
            continue;
        }

        // Case 4: `PREPARE <name> FROM <expr>`
        if u == "PREPARE" && i + 3 < stmt.len() && stmt[i + 2].upper == "FROM" {
            let expr = &stmt[i + 3..];
            if expr_has_dynamic_sql_concat(expr, dynamic_sql_vars) {
                emit_finding(
                    findings,
                    "MAPLE-SQL-001",
                    None,
                    "sql",
                    "sql.statement",
                    "PREPARE ... FROM",
                    (stmt[i].start, stmt[stmt.len() - 1].end),
                    source,
                    "Dynamic SQL string concatenation passed to `PREPARE ... FROM`.".to_string(),
                );
            }
            break;
        }

        i += 1;
    }
}

fn trailing_line_comment(source: &str, after_byte: usize) -> Option<&str> {
    let rest = source.get(after_byte..)?;
    let line_end = rest.find(['\n', '\r']).unwrap_or(rest.len());
    let tail = rest[..line_end].trim();
    let tail = tail.strip_prefix(';').map(str::trim).unwrap_or(tail);
    if let Some(after_dash) = tail.strip_prefix("--") {
        Some(after_dash)
    } else {
        tail.strip_prefix('#')
    }
}

fn is_bare_comment_terminator(comment_body: &str) -> bool {
    let t = comment_body.trim();
    t.is_empty() || t == "-" || t == "--"
}

fn is_sql_identical_literal_eq(lhs: &SqlTok, rhs: &SqlTok) -> bool {
    match (&lhs.kind, &rhs.kind) {
        (SqlTokKind::Number, SqlTokKind::Number) => lhs.text == rhs.text,
        (SqlTokKind::StringLit, SqlTokKind::StringLit) => {
            unquote_sql_string(&lhs.text) == unquote_sql_string(&rhs.text)
        }
        _ => false,
    }
}

fn check_sql_raw_injection_payloads(
    stmt: &[SqlTok],
    next_stmt: Option<&[SqlTok]>,
    source: &str,
    findings: &mut Vec<IacFinding>,
) {
    let stmt_span = (stmt[0].start, stmt[stmt.len() - 1].end);

    // 1. Classic tautology inside a `WHERE` clause: `WHERE ... OR 1=1` / `OR '1'='1'` / `OR 'a'='a'`
    //    (Never flags `WHERE 1=1 AND ...` query-builder idiom or parameterized `WHERE id = ?`.)
    let mut i = 0;
    while i < stmt.len() {
        if stmt[i].upper == "WHERE" {
            let mut j = i + 1;
            let mut found_tautology = false;
            while j < stmt.len()
                && !matches!(
                    stmt[j].upper.as_str(),
                    "GROUP"
                        | "ORDER"
                        | "HAVING"
                        | "LIMIT"
                        | "OFFSET"
                        | "UNION"
                        | "INTERSECT"
                        | "EXCEPT"
                )
            {
                if stmt[j].upper == "OR" {
                    let mut k = j + 1;
                    while k < stmt.len() && stmt[k].kind == SqlTokKind::LParen {
                        k += 1;
                    }
                    if k + 2 < stmt.len()
                        && stmt[k + 1].kind == SqlTokKind::Eq
                        && is_sql_identical_literal_eq(&stmt[k], &stmt[k + 2])
                    {
                        emit_finding(
                            findings,
                            "MAPLE-SQL-001",
                            None,
                            "sql",
                            "sql.statement",
                            "WHERE ... OR tautology",
                            (stmt[j].start, stmt[k + 2].end),
                            source,
                            format!(
                                "SQL `WHERE` clause contains tautological injection predicate `OR {} = {}`.",
                                stmt[k].text,
                                stmt[k + 2].text
                            ),
                        );
                        found_tautology = true;
                        break;
                    }
                }
                j += 1;
            }
            if found_tautology {
                break;
            }
            i = j;
            continue;
        }
        i += 1;
    }

    // 2. Injected `UNION [ALL] SELECT` with explicit injection indicators
    //    (Never flags legitimate `CREATE VIEW`, `WITH ... AS` CTEs, or normal `UNION SELECT` queries.)
    let starts_with_view_or_cte = matches!(stmt[0].upper.as_str(), "CREATE" | "WITH" | "ALTER");
    if !starts_with_view_or_cte {
        let mut u_idx = 0usize;
        while u_idx < stmt.len() {
            if stmt[u_idx].upper != "UNION" {
                u_idx += 1;
                continue;
            }
            let sel_idx = if u_idx + 1 < stmt.len() && stmt[u_idx + 1].upper == "SELECT" {
                Some(u_idx + 1)
            } else if u_idx + 2 < stmt.len()
                && stmt[u_idx + 1].upper == "ALL"
                && stmt[u_idx + 2].upper == "SELECT"
            {
                Some(u_idx + 2)
            } else {
                None
            };
            let Some(s_idx) = sel_idx else {
                u_idx += 1;
                continue;
            };

            // Locate the enclosing `SELECT ... WHERE` preceding this `UNION`
            let prev_select = stmt[..u_idx].iter().rposition(|t| t.upper == "SELECT");
            let prev_where = stmt[..u_idx].iter().rposition(|t| t.upper == "WHERE");
            let has_preceding_select_where = matches!(
                (prev_select, prev_where),
                (Some(ps), Some(pw)) if ps < pw
            );

            // Advance to the end of this `UNION SELECT` clause (stopping at a trailing line comment or next UNION).
            let mut end_idx = s_idx;
            while end_idx + 1 < stmt.len() {
                if trailing_line_comment(source, stmt[end_idx].end).is_some()
                    && line_for_byte(source, stmt[end_idx + 1].start)
                        > line_for_byte(source, stmt[end_idx].end)
                {
                    break;
                }
                if stmt[end_idx + 1].upper == "UNION" {
                    break;
                }
                end_idx += 1;
            }

            if has_preceding_select_where
                && let Some(w_idx) = prev_where
                && let Some(comment_body) = trailing_line_comment(source, stmt[end_idx].end)
            {
                let before_union = &stmt[w_idx..u_idx];
                let after_union = &stmt[s_idx + 1..=end_idx];

                let has_empty_quote_break = before_union.windows(2).any(|w| {
                    w[0].kind == SqlTokKind::Eq
                        && w[1].kind == SqlTokKind::StringLit
                        && unquote_sql_string(&w[1].text).is_empty()
                });
                let has_bare_terminator = is_bare_comment_terminator(comment_body);
                let has_metadata_exfil = after_union.iter().any(|t| {
                    matches!(
                        t.upper.as_str(),
                        "INFORMATION_SCHEMA"
                            | "SQLITE_MASTER"
                            | "SQLITE_SCHEMA"
                            | "PG_SHADOW"
                            | "PG_USER"
                            | "PG_TABLES"
                            | "SYSOBJECTS"
                            | "SYSCOLUMNS"
                            | "LOAD_FILE"
                            | "@@VERSION"
                            | "VERSION"
                            | "USER"
                            | "DATABASE"
                            | "CURRENT_USER"
                            | "SCHEMA"
                    )
                }) || after_union.windows(3).any(|w| {
                    w[0].upper == "MYSQL" && w[1].kind == SqlTokKind::Dot && w[2].upper == "USER"
                });
                let starts_with_placeholder_col = after_union
                    .first()
                    .is_some_and(|t| t.upper == "NULL" || t.kind == SqlTokKind::Number);

                if has_bare_terminator
                    || has_empty_quote_break
                    || has_metadata_exfil
                    || starts_with_placeholder_col
                {
                    emit_finding(
                        findings,
                        "MAPLE-SQL-001",
                        None,
                        "sql",
                        "sql.statement",
                        "UNION SELECT injection",
                        (stmt[u_idx].start, stmt[end_idx].end),
                        source,
                        "Raw SQL query contains an injected `UNION SELECT` payload with trailing comment terminator."
                            .to_string(),
                    );
                }
            }
            u_idx = end_idx + 1;
        }
    }

    // 3. Stacked same-line SQL injection (`SELECT ... WHERE ... ; DROP/DELETE/... --`)
    if !starts_with_view_or_cte
        && let Some(next) = next_stmt
        && !next.is_empty()
        && matches!(
            next[0].upper.as_str(),
            "DROP" | "DELETE" | "TRUNCATE" | "ALTER" | "INSERT" | "UPDATE" | "EXEC" | "SHUTDOWN"
        )
    {
        let stmt_end_line = line_for_byte(source, stmt_span.1);
        let next_start_line = line_for_byte(source, next[0].start);
        let next_end = next[next.len() - 1].end;
        if stmt_end_line == next_start_line && trailing_line_comment(source, next_end).is_some() {
            let same_line_start = stmt
                .iter()
                .position(|t| line_for_byte(source, t.start) == stmt_end_line)
                .unwrap_or(0);
            let same_line_slice = &stmt[same_line_start..];
            if same_line_slice.first().is_some_and(|t| t.upper == "SELECT")
                && same_line_slice.iter().any(|t| t.upper == "WHERE")
            {
                emit_finding(
                    findings,
                    "MAPLE-SQL-001",
                    None,
                    "sql",
                    "sql.statement",
                    "stacked SQL injection",
                    (same_line_slice[0].start, next_end),
                    source,
                    format!(
                        "Raw SQL query contains a stacked `{}` statement terminated by an inline comment.",
                        next[0].upper
                    ),
                );
            }
        }
    }
}

fn check_sql_grants_and_users(stmt: &[SqlTok], source: &str, findings: &mut Vec<IacFinding>) {
    let stmt_span = (stmt[0].start, stmt[stmt.len() - 1].end);

    if stmt[0].upper == "GRANT" {
        let to_idx = stmt
            .iter()
            .position(|t| t.upper == "TO")
            .unwrap_or(stmt.len());
        let priv_slice = &stmt[1..to_idx];

        // MAPLE-SQL-002: Excessive privileges
        let has_all = priv_slice.iter().any(|t| t.upper == "ALL");
        let has_super_or_dba = priv_slice
            .iter()
            .any(|t| matches!(t.upper.as_str(), "SUPER" | "DBA" | "SYSADMIN"));
        let has_control_server = priv_slice
            .windows(2)
            .any(|w| w[0].upper == "CONTROL" && w[1].upper == "SERVER");
        let has_grant_option = stmt
            .windows(3)
            .any(|w| w[0].upper == "WITH" && w[1].upper == "GRANT" && w[2].upper == "OPTION");

        if has_all || has_super_or_dba || has_control_server || has_grant_option {
            emit_finding(
                findings,
                "MAPLE-SQL-002",
                None,
                "sql",
                "sql.grant",
                "GRANT",
                stmt_span,
                source,
                "SQL `GRANT` assigns overly broad privileges (`ALL`, `SUPER`, `DBA`, or `WITH GRANT OPTION`)."
                    .to_string(),
            );
        }

        // MAPLE-SQL-003: `GRANT ... ON *.*` (global server-wide wildcard privilege target)
        let on_wildcard_all = priv_slice.windows(4).any(|w| {
            w[0].upper == "ON"
                && w[1].text == "*"
                && w[2].kind == SqlTokKind::Dot
                && w[3].text == "*"
        });
        if on_wildcard_all {
            emit_finding(
                findings,
                "MAPLE-SQL-003",
                None,
                "sql",
                "sql.grant",
                "GRANT ON *.*",
                stmt_span,
                source,
                "SQL `GRANT ... ON *.*` grants global permissions across all databases and tables."
                    .to_string(),
            );
        }

        // MAPLE-SQL-003: `GRANT ... TO PUBLIC/anon/anonymous/guest/everyone` or wildcard host `@'%'`
        if to_idx < stmt.len() {
            let grantees_all = &stmt[to_idx + 1..];
            let grantee_end = grantees_all
                .iter()
                .position(|t| matches!(t.upper.as_str(), "WITH" | "IDENTIFIED" | "REQUIRE"))
                .unwrap_or(grantees_all.len());
            let grantees = &grantees_all[..grantee_end];

            let public_role = grantees.iter().find_map(|t| {
                let raw = match t.kind {
                    SqlTokKind::Word => t
                        .text
                        .trim_matches(|c| c == '"' || c == '`' || c == '[' || c == ']'),
                    SqlTokKind::StringLit => t.text.trim_matches('\''),
                    _ => return None,
                };
                match raw.to_ascii_uppercase().as_str() {
                    "PUBLIC" => Some("PUBLIC"),
                    "ANON" => Some("anon"),
                    "ANONYMOUS" => Some("anonymous"),
                    "GUEST" => Some("guest"),
                    "EVERYONE" => Some("everyone"),
                    _ => None,
                }
            });
            let to_wildcard_host = has_wildcard_host_spec(grantees);
            if public_role.is_some() || to_wildcard_host {
                emit_finding(
                    findings,
                    "MAPLE-SQL-003",
                    None,
                    "sql",
                    "sql.grant",
                    if let Some(role) = public_role {
                        if role == "PUBLIC" {
                            "GRANT TO PUBLIC"
                        } else {
                            "GRANT TO public/anon role"
                        }
                    } else {
                        "GRANT @'%'"
                    },
                    stmt_span,
                    source,
                    if let Some(role) = public_role {
                        format!(
                            "SQL `GRANT` exposes database privileges to overly permissive role `{role}`."
                        )
                    } else {
                        "SQL `GRANT` permits database access from wildcard host `'%'`.".to_string()
                    },
                );
            }
        }
    }

    // `CREATE POLICY` / `ALTER POLICY` with unconditional `USING (true)` or `WITH CHECK (true)`
    if stmt.len() >= 4
        && matches!(stmt[0].upper.as_str(), "CREATE" | "ALTER")
        && stmt[1].upper == "POLICY"
    {
        let table_name = stmt
            .iter()
            .position(|t| t.upper == "ON")
            .and_then(|on_idx| {
                let mut idx = on_idx + 1;
                let mut last_word = None;
                while idx < stmt.len()
                    && !matches!(
                        stmt[idx].upper.as_str(),
                        "AS" | "FOR" | "TO" | "USING" | "WITH"
                    )
                {
                    if stmt[idx].kind == SqlTokKind::Word {
                        last_word = Some(
                            stmt[idx]
                                .text
                                .trim_matches(|c| c == '"' || c == '`' || c == '[' || c == ']')
                                .to_ascii_lowercase(),
                        );
                    }
                    idx += 1;
                }
                last_word
            })
            .unwrap_or_default();

        let is_select_only = stmt
            .windows(2)
            .any(|w| w[0].upper == "FOR" && w[1].upper == "SELECT");
        let is_explicitly_public_table = table_name.contains("public")
            || table_name.contains("catalog")
            || table_name.contains("lookup")
            || table_name.contains("reference");

        let has_using_true = has_sql_always_true_clause(stmt, &["USING"]);
        let has_with_check_true = has_sql_always_true_clause(stmt, &["WITH", "CHECK"]);

        if has_with_check_true
            || (has_using_true && !(is_select_only && is_explicitly_public_table))
        {
            let clause = if has_with_check_true && has_using_true {
                "USING (true) / WITH CHECK (true)"
            } else if has_with_check_true {
                "WITH CHECK (true)"
            } else {
                "USING (true)"
            };
            emit_finding(
                findings,
                "MAPLE-SQL-003",
                None,
                "sql",
                "sql.policy",
                "CREATE/ALTER POLICY",
                stmt_span,
                source,
                format!(
                    "Row-level security policy on `{}` uses unconditional `{clause}`, bypassing row access control.",
                    if table_name.is_empty() {
                        "table"
                    } else {
                        table_name.as_str()
                    }
                ),
            );
        }
    }

    // `CREATE USER ...@'%'` / `ALTER USER ...@'%'`
    if stmt.len() >= 3
        && matches!(stmt[0].upper.as_str(), "CREATE" | "ALTER")
        && stmt[1].upper == "USER"
        && has_wildcard_host_spec(&stmt[2..])
    {
        emit_finding(
            findings,
            "MAPLE-SQL-003",
            None,
            "sql",
            "sql.user",
            "CREATE/ALTER USER @'%'",
            stmt_span,
            source,
            "Database user account permits connections from any remote host (`@'%'`).".to_string(),
        );
    }
}

fn has_sql_always_true_clause(stmt: &[SqlTok], keywords: &[&str]) -> bool {
    let klen = keywords.len();
    if stmt.len() < klen + 3 {
        return false;
    }
    for i in 0..=stmt.len() - klen - 1 {
        let matched = keywords
            .iter()
            .enumerate()
            .all(|(off, kw)| stmt[i + off].upper == *kw);
        if !matched {
            continue;
        }
        let lp = i + klen;
        if lp >= stmt.len() || stmt[lp].kind != SqlTokKind::LParen {
            continue;
        }
        let rp = find_matching_rparen(stmt, lp);
        if rp <= lp + 1 || rp > stmt.len() {
            continue;
        }
        let inner = &stmt[lp + 1..rp];
        if inner.len() == 1 && inner[0].upper == "TRUE" {
            return true;
        }
        if inner.len() == 3
            && inner[1].kind == SqlTokKind::Eq
            && is_sql_identical_literal_eq(&inner[0], &inner[2])
        {
            return true;
        }
    }
    false
}

fn has_wildcard_host_spec(toks: &[SqlTok]) -> bool {
    toks.windows(2).any(|w| {
        w[0].kind == SqlTokKind::At
            && w[1].kind == SqlTokKind::StringLit
            && unquote_sql_string(&w[1].text) == "%"
    })
}

fn check_sql_weak_hashes(
    stmt: &[SqlTok],
    cst_weak_hash_spans: &HashSet<(usize, usize)>,
    source: &str,
    findings: &mut Vec<IacFinding>,
) {
    let mut i = 0;
    while i + 1 < stmt.len() {
        if stmt[i].kind == SqlTokKind::Word && stmt[i + 1].kind == SqlTokKind::LParen {
            let fn_name = stmt[i].upper.as_str();
            let rp = find_matching_rparen(stmt, i + 1);
            let end_byte = if rp < stmt.len() {
                stmt[rp].end
            } else {
                stmt[i + 1].end
            };
            let span = (stmt[i].start, end_byte);

            if matches!(
                fn_name,
                "MD5" | "SHA1" | "SHA" | "PASSWORD" | "OLD_PASSWORD"
            ) {
                // Avoid duplicate if CST already emitted this exact span.
                let already_covered = cst_weak_hash_spans
                    .iter()
                    .any(|&(s, e)| s <= span.0 && span.0 <= e);
                if !already_covered {
                    emit_finding(
                        findings,
                        "MAPLE-SQL-004",
                        None,
                        "sql",
                        "sql.function_call",
                        fn_name,
                        span,
                        source,
                        format!(
                            "SQL query invokes weak cryptographic hash function `{fn_name}(...)`."
                        ),
                    );
                }
            } else if fn_name == "HASHBYTES"
                && i + 2 < stmt.len()
                && stmt[i + 2].kind == SqlTokKind::StringLit
            {
                let alg = unquote_sql_string(&stmt[i + 2].text).to_ascii_uppercase();
                if matches!(alg.as_str(), "MD2" | "MD4" | "MD5" | "SHA" | "SHA1") {
                    emit_finding(
                        findings,
                        "MAPLE-SQL-004",
                        None,
                        "sql",
                        "sql.function_call",
                        "HASHBYTES",
                        span,
                        source,
                        format!("SQL `HASHBYTES('{alg}', ...)` uses a broken hash algorithm."),
                    );
                }
            }
        }
        i += 1;
    }
}

fn check_sql_hardcoded_credentials(stmt: &[SqlTok], source: &str, findings: &mut Vec<IacFinding>) {
    let mut i = 0;
    while i < stmt.len() {
        // `IDENTIFIED BY '<secret>'`
        if i + 2 < stmt.len()
            && stmt[i].upper == "IDENTIFIED"
            && stmt[i + 1].upper == "BY"
            && stmt[i + 2].kind == SqlTokKind::StringLit
        {
            let pwd = unquote_sql_string(&stmt[i + 2].text);
            if is_hardcoded_sql_password(&pwd) {
                emit_finding(
                    findings,
                    "MAPLE-SQL-005",
                    None,
                    "sql",
                    "sql.credential",
                    "IDENTIFIED BY",
                    (stmt[i].start, stmt[i + 2].end),
                    source,
                    "SQL statement embeds a hardcoded password literal in `IDENTIFIED BY`."
                        .to_string(),
                );
            }
            i += 3;
            continue;
        }

        // `WITH [ENCRYPTED] PASSWORD '<secret>'`
        if stmt[i].upper == "WITH" {
            let pwd_idx = if i + 2 < stmt.len()
                && stmt[i + 1].upper == "PASSWORD"
                && stmt[i + 2].kind == SqlTokKind::StringLit
            {
                Some(i + 2)
            } else if i + 3 < stmt.len()
                && stmt[i + 1].upper == "ENCRYPTED"
                && stmt[i + 2].upper == "PASSWORD"
                && stmt[i + 3].kind == SqlTokKind::StringLit
            {
                Some(i + 3)
            } else {
                None
            };
            if let Some(idx) = pwd_idx {
                let pwd = unquote_sql_string(&stmt[idx].text);
                if is_hardcoded_sql_password(&pwd) {
                    emit_finding(
                        findings,
                        "MAPLE-SQL-005",
                        None,
                        "sql",
                        "sql.credential",
                        "WITH PASSWORD",
                        (stmt[i].start, stmt[idx].end),
                        source,
                        "SQL statement embeds a hardcoded password literal in `WITH PASSWORD`."
                            .to_string(),
                    );
                }
                i = idx + 1;
                continue;
            }
        }

        // `PASSWORD = '<secret>'` (in CREATE/ALTER LOGIN/USER/ROLE/SERVER)
        if i + 2 < stmt.len()
            && stmt[i].upper == "PASSWORD"
            && stmt[i + 1].kind == SqlTokKind::Eq
            && stmt[i + 2].kind == SqlTokKind::StringLit
            && matches!(stmt[0].upper.as_str(), "CREATE" | "ALTER" | "GRANT" | "SET")
        {
            let pwd = unquote_sql_string(&stmt[i + 2].text);
            if is_hardcoded_sql_password(&pwd) {
                emit_finding(
                    findings,
                    "MAPLE-SQL-005",
                    None,
                    "sql",
                    "sql.credential",
                    "PASSWORD =",
                    (stmt[i].start, stmt[i + 2].end),
                    source,
                    "SQL statement embeds a hardcoded password literal (`PASSWORD = '...'`)."
                        .to_string(),
                );
            }
            i += 3;
            continue;
        }

        i += 1;
    }
}

fn is_hardcoded_sql_password(pwd: &str) -> bool {
    let t = pwd.trim();
    if t.is_empty() {
        return false;
    }
    if matches!(t, "?" | "%s" | "$1" | "$2" | ":password" | ":pwd") {
        return false;
    }
    !is_env_or_secret_ref(t) && !is_placeholder_secret(t)
}

fn check_sql_insecure_config(stmt: &[SqlTok], source: &str, findings: &mut Vec<IacFinding>) {
    let stmt_span = (stmt[0].start, stmt[stmt.len() - 1].end);

    // 1. `SET [GLOBAL] local_infile = 1|ON|TRUE`
    for w in stmt.windows(3) {
        if (w[0].upper == "LOCAL_INFILE" || w[0].upper.ends_with(".LOCAL_INFILE"))
            && w[1].kind == SqlTokKind::Eq
            && is_sql_truthy(&w[2])
        {
            emit_finding(
                findings,
                "MAPLE-SQL-006",
                None,
                "sql",
                "sql.config",
                "local_infile",
                (w[0].start, w[2].end),
                source,
                "Enabling `local_infile` permits arbitrary client file reads via `LOAD DATA LOCAL`."
                    .to_string(),
            );
        }
    }

    // 2. `SET TRUSTWORTHY ON`
    for w in stmt.windows(3) {
        if w[0].upper == "SET" && w[1].upper == "TRUSTWORTHY" && w[2].upper == "ON" {
            emit_finding(
                findings,
                "MAPLE-SQL-006",
                None,
                "sql",
                "sql.config",
                "SET TRUSTWORTHY ON",
                (w[0].start, w[2].end),
                source,
                "Enabling `TRUSTWORTHY ON` expands database-to-instance privilege escalation scope."
                    .to_string(),
            );
        }
    }

    // 3. `sp_configure 'xp_cmdshell', 1` or direct `xp_cmdshell` invocation
    for (idx, tok) in stmt.iter().enumerate() {
        if tok.upper == "SP_CONFIGURE"
            && idx + 3 < stmt.len()
            && stmt[idx + 1].kind == SqlTokKind::StringLit
            && stmt[idx + 2].kind == SqlTokKind::Comma
        {
            let opt = unquote_sql_string(&stmt[idx + 1].text).to_ascii_lowercase();
            let val_tok = &stmt[idx + 3];
            let bad = (opt == "xp_cmdshell" && is_sql_truthy(val_tok))
                || (opt == "ole automation procedures" && is_sql_truthy(val_tok))
                || (opt == "clr strict security" && is_sql_falsy(val_tok));
            if bad {
                emit_finding(
                    findings,
                    "MAPLE-SQL-006",
                    None,
                    "sql",
                    "sql.config",
                    &opt,
                    (tok.start, val_tok.end),
                    source,
                    format!("Insecure SQL Server configuration via `sp_configure '{opt}'`."),
                );
            }
        } else if tok.upper == "XP_CMDSHELL" {
            emit_finding(
                findings,
                "MAPLE-SQL-006",
                None,
                "sql",
                "sql.config",
                "xp_cmdshell",
                (tok.start, stmt[stmt.len() - 1].end),
                source,
                "Invocation of `xp_cmdshell` executes operating system commands from SQL."
                    .to_string(),
            );
            break;
        }
    }

    // 4. `SET [GLOBAL|SESSION] sql_mode = ''`
    for w in stmt.windows(3) {
        if (w[0].upper == "SQL_MODE" || w[0].upper.ends_with(".SQL_MODE"))
            && w[1].kind == SqlTokKind::Eq
            && w[2].kind == SqlTokKind::StringLit
            && unquote_sql_string(&w[2].text).trim().is_empty()
        {
            emit_finding(
                findings,
                "MAPLE-SQL-006",
                None,
                "sql",
                "sql.config",
                "sql_mode",
                (w[0].start, w[2].end),
                source,
                "Setting `sql_mode = ''` disables strict SQL data-integrity checks.".to_string(),
            );
        }
    }

    // 5. `REQUIRE NONE`
    for w in stmt.windows(2) {
        if w[0].upper == "REQUIRE" && w[1].upper == "NONE" {
            emit_finding(
                findings,
                "MAPLE-SQL-006",
                None,
                "sql",
                "sql.config",
                "REQUIRE NONE",
                (w[0].start, w[1].end),
                source,
                "`REQUIRE NONE` disables TLS/SSL transport enforcement for the database user."
                    .to_string(),
            );
        }
    }

    // 6. `ALTER SYSTEM SET ssl = off` / `SET ssl = off`
    for w in stmt.windows(3) {
        if w[0].upper == "SSL" && w[1].kind == SqlTokKind::Eq && is_sql_falsy(&w[2]) {
            emit_finding(
                findings,
                "MAPLE-SQL-006",
                None,
                "sql",
                "sql.config",
                "ssl = off",
                (w[0].start, w[2].end),
                source,
                "Database TLS/SSL encryption is explicitly disabled (`ssl = off`).".to_string(),
            );
        }
    }

    // 7. `DISABLE ROW LEVEL SECURITY`
    for w in stmt.windows(4) {
        if w[0].upper == "DISABLE"
            && w[1].upper == "ROW"
            && w[2].upper == "LEVEL"
            && w[3].upper == "SECURITY"
        {
            emit_finding(
                findings,
                "MAPLE-SQL-006",
                None,
                "sql",
                "sql.config",
                "DISABLE ROW LEVEL SECURITY",
                stmt_span,
                source,
                "Row-level security is explicitly disabled (`DISABLE ROW LEVEL SECURITY`)."
                    .to_string(),
            );
        }
    }

    // 8. SQLite `PRAGMA [schema.]trusted_schema = ON | 1 | TRUE` or `PRAGMA trusted_schema(ON | 1)`
    //    (Never flags `OFF` / `0` / `FALSE`!)
    if stmt[0].upper == "PRAGMA" {
        let mut emitted_trusted = false;
        for w in stmt.windows(3) {
            if w[0].upper == "TRUSTED_SCHEMA" && w[1].kind == SqlTokKind::Eq && is_sql_truthy(&w[2])
            {
                emit_finding(
                    findings,
                    "MAPLE-SQL-006",
                    None,
                    "sql",
                    "sql.config",
                    "PRAGMA trusted_schema",
                    (stmt[0].start, w[2].end),
                    source,
                    "SQLite `PRAGMA trusted_schema = ON` allows untrusted schema definitions to invoke dangerous SQL functions."
                        .to_string(),
                );
                emitted_trusted = true;
                break;
            }
        }
        if !emitted_trusted {
            for w in stmt.windows(4) {
                if w[0].upper == "TRUSTED_SCHEMA"
                    && w[1].kind == SqlTokKind::LParen
                    && is_sql_truthy(&w[2])
                    && w[3].kind == SqlTokKind::RParen
                {
                    emit_finding(
                        findings,
                        "MAPLE-SQL-006",
                        None,
                        "sql",
                        "sql.config",
                        "PRAGMA trusted_schema",
                        (stmt[0].start, w[3].end),
                        source,
                        "SQLite `PRAGMA trusted_schema(ON)` allows untrusted schema definitions to invoke dangerous SQL functions."
                            .to_string(),
                    );
                    break;
                }
            }
        }
    }

    // 9. MySQL `SET [GLOBAL|SESSION|PERSIST] [@@[global.]]secure_file_priv = ''`
    if matches!(stmt[0].upper.as_str(), "SET" | "ALTER") {
        for w in stmt.windows(3) {
            if (w[0].upper == "SECURE_FILE_PRIV"
                || w[0].upper == "@@SECURE_FILE_PRIV"
                || w[0].upper.ends_with(".SECURE_FILE_PRIV"))
                && w[1].kind == SqlTokKind::Eq
                && w[2].kind == SqlTokKind::StringLit
                && unquote_sql_string(&w[2].text).trim().is_empty()
            {
                emit_finding(
                    findings,
                    "MAPLE-SQL-006",
                    None,
                    "sql",
                    "sql.config",
                    "secure_file_priv",
                    (w[0].start, w[2].end),
                    source,
                    "Setting `secure_file_priv = ''` permits unrestricted server-side file import/export (`LOAD_FILE` / `INTO OUTFILE`)."
                        .to_string(),
                );
            }
        }
    }
}

fn is_sql_truthy(tok: &SqlTok) -> bool {
    match tok.kind {
        SqlTokKind::Number => tok.text == "1",
        SqlTokKind::Word => matches!(tok.upper.as_str(), "ON" | "TRUE"),
        SqlTokKind::StringLit => matches!(
            unquote_sql_string(&tok.text).to_ascii_uppercase().as_str(),
            "1" | "ON" | "TRUE"
        ),
        _ => false,
    }
}

fn is_sql_falsy(tok: &SqlTok) -> bool {
    match tok.kind {
        SqlTokKind::Number => tok.text == "0",
        SqlTokKind::Word => matches!(tok.upper.as_str(), "OFF" | "FALSE"),
        SqlTokKind::StringLit => matches!(
            unquote_sql_string(&tok.text).to_ascii_uppercase().as_str(),
            "0" | "OFF" | "FALSE"
        ),
        _ => false,
    }
}

// =============================================================================
// 4 & 5. TOML (`toml`) & Application-Config JSON (`json`) Analyzers
// =============================================================================

#[derive(Debug, Clone)]
enum ConfigVal {
    Bool(bool),
    Int(i64),
    Str(String),
    List(Vec<ConfigVal>),
    Map(Vec<ConfigEntry>),
    Null,
}

impl ConfigVal {
    fn as_bool(&self) -> Option<bool> {
        match self {
            Self::Bool(b) => Some(*b),
            Self::Str(s) => match s.trim().to_ascii_lowercase().as_str() {
                "true" => Some(true),
                "false" => Some(false),
                _ => None,
            },
            _ => None,
        }
    }

    fn as_str(&self) -> Option<&str> {
        match self {
            Self::Str(s) => Some(s.as_str()),
            _ => None,
        }
    }
}

#[derive(Debug, Clone)]
struct ConfigEntry {
    path: Vec<String>,
    key: String,
    value: ConfigVal,
    byte_span: (usize, usize),
}

// --- TOML CST Extraction ---

fn analyze_toml(tree: &Tree<'_>, source: &str, findings: &mut Vec<IacFinding>) {
    let entries = extract_toml_entries(tree.root());
    evaluate_config_entries("toml", "toml.pair", &entries, source, findings);
}

fn extract_toml_entries(root: NodeRef<'_, '_>) -> Vec<ConfigEntry> {
    let mut entries = Vec::new();
    let mut current_table: Vec<String> = Vec::new();

    // Walk `document` items in source order.
    let mut stack = vec![root];
    while let Some(node) = stack.pop() {
        match node.kind() {
            "table" | "array_of_tables" => {
                if let Some(key_node) = find_direct_child(node, "key") {
                    current_table = extract_toml_key_parts(key_node);
                }
                continue;
            }
            "pair" => {
                if let Some(entry) = extract_toml_pair(node, &current_table) {
                    entries.push(entry);
                }
                continue;
            }
            _ => {}
        }
        let mut kids: Vec<_> = node.children().collect();
        kids.reverse();
        stack.extend(kids);
    }

    entries
}

fn find_direct_child<'t, 'g>(node: NodeRef<'t, 'g>, kind: &str) -> Option<NodeRef<'t, 'g>> {
    node.children().find(|c| c.kind() == kind)
}

fn split_dotted_config_key(raw_key: &str) -> Vec<String> {
    let trimmed = raw_key.trim();
    if trimmed.contains('.')
        && !trimmed.contains(' ')
        && !trimmed.contains('/')
        && !trimmed.contains('@')
    {
        let segs: Vec<&str> = trimmed.split('.').collect();
        if segs.len() >= 2
            && segs.iter().all(|s| {
                !s.is_empty()
                    && s.bytes()
                        .all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'-')
            })
        {
            return segs.into_iter().map(str::to_string).collect();
        }
    }
    vec![trimmed.to_string()]
}

fn extract_toml_key_parts(key_node: NodeRef<'_, '_>) -> Vec<String> {
    let mut parts = Vec::new();
    let mut stack = vec![key_node];
    while let Some(cur) = stack.pop() {
        match cur.kind() {
            "bare_key" => parts.push(node_text(cur).trim().to_string()),
            "quoted_key" => {
                let unquoted = unquote_simple(node_text(cur));
                parts.extend(split_dotted_config_key(&unquoted));
            }
            _ => {
                let mut kids: Vec<_> = cur.children().collect();
                kids.reverse();
                stack.extend(kids);
            }
        }
    }
    parts
}

fn extract_toml_pair(pair_node: NodeRef<'_, '_>, prefix: &[String]) -> Option<ConfigEntry> {
    let mut key_parts = Vec::new();
    let mut val_node = None;
    for child in pair_node.children() {
        match child.kind() {
            "key" => key_parts = extract_toml_key_parts(child),
            "string" | "integer" | "float" | "boolean" | "datetime" | "array" | "inline_table" => {
                val_node = Some(child);
            }
            "value" => {
                val_node = child.children().find(|c| c.is_named());
            }
            _ => {}
        }
    }
    let leaf_key = key_parts.last()?.clone();
    let mut full_path = prefix.to_vec();
    full_path.extend(key_parts);
    let value = val_node
        .map(|n| toml_node_to_val(n, &full_path))
        .unwrap_or(ConfigVal::Null);
    Some(ConfigEntry {
        path: full_path,
        key: leaf_key,
        value,
        byte_span: node_span(pair_node),
    })
}

fn toml_node_to_val(node: NodeRef<'_, '_>, path: &[String]) -> ConfigVal {
    match node.kind() {
        "string" => ConfigVal::Str(unquote_toml_string(node_text(node))),
        "boolean" => ConfigVal::Bool(node_text(node).trim() == "true"),
        "integer" => {
            let cleaned = node_text(node).trim().replace('_', "");
            cleaned
                .parse::<i64>()
                .map(ConfigVal::Int)
                .unwrap_or_else(|_| ConfigVal::Str(cleaned))
        }
        "float" | "datetime" => ConfigVal::Str(node_text(node).trim().to_string()),
        "array" => {
            let mut items = Vec::new();
            collect_toml_array_items(node, path, &mut items);
            ConfigVal::List(items)
        }
        "inline_table" => {
            let mut sub_entries = Vec::new();
            collect_toml_inline_pairs(node, path, &mut sub_entries);
            ConfigVal::Map(sub_entries)
        }
        _ => {
            for child in node.children() {
                if child.is_named() {
                    return toml_node_to_val(child, path);
                }
            }
            ConfigVal::Null
        }
    }
}

fn collect_toml_array_items(arr_node: NodeRef<'_, '_>, path: &[String], out: &mut Vec<ConfigVal>) {
    let mut stack = vec![arr_node];
    while let Some(cur) = stack.pop() {
        if cur.id() != arr_node.id()
            && matches!(
                cur.kind(),
                "string" | "integer" | "float" | "boolean" | "datetime" | "array" | "inline_table"
            )
        {
            out.push(toml_node_to_val(cur, path));
            continue;
        }
        let mut kids: Vec<_> = cur.children().collect();
        kids.reverse();
        stack.extend(kids);
    }
}

fn collect_toml_inline_pairs(
    tbl_node: NodeRef<'_, '_>,
    path: &[String],
    out: &mut Vec<ConfigEntry>,
) {
    let mut stack = vec![tbl_node];
    while let Some(cur) = stack.pop() {
        if cur.kind() == "pair" {
            if let Some(e) = extract_toml_pair(cur, path) {
                out.push(e);
            }
            continue;
        }
        if cur.id() != tbl_node.id() && cur.kind() == "inline_table" {
            continue;
        }
        let mut kids: Vec<_> = cur.children().collect();
        kids.reverse();
        stack.extend(kids);
    }
}

// --- JSON CST Extraction & IaC Skip Guard ---

fn analyze_json(tree: &Tree<'_>, source: &str, findings: &mut Vec<IacFinding>) {
    let root_val = json_node_to_val(tree.root(), &[]);
    let ConfigVal::Map(entries) = root_val else {
        return;
    };

    // CRITICAL: Never fire on IaC JSON manifests already owned by `iac.rs`
    // (CloudFormation, Azure ARM, Kubernetes, Terraform JSON).
    if is_iac_json_document(&entries) {
        return;
    }

    evaluate_config_entries("json", "json.pair", &entries, source, findings);
}

fn is_iac_json_document(entries: &[ConfigEntry]) -> bool {
    let find_key = |target: &str| entries.iter().find(|e| e.key.eq_ignore_ascii_case(target));

    // 1. CloudFormation (`AWSTemplateFormatVersion`, or `Resources` map with `Type` children)
    if find_key("AWSTemplateFormatVersion").is_some() {
        return true;
    }
    if let Some(res_entry) = find_key("Resources")
        && let ConfigVal::Map(res_map) = &res_entry.value
        && res_map.iter().any(
            |r| matches!(&r.value, ConfigVal::Map(props) if props.iter().any(|p| p.key == "Type")),
        )
    {
        return true;
    }

    // 2. Azure ARM (`$schema` containing `deploymentTemplate`, or `resources` array with `Microsoft.*` type)
    if let Some(schema_entry) = find_key("$schema")
        && let Some(schema_str) = schema_entry.value.as_str()
        && schema_str
            .to_ascii_lowercase()
            .contains("deploymenttemplate")
    {
        return true;
    }
    if let Some(res_entry) = find_key("resources")
        && let ConfigVal::List(items) = &res_entry.value
    {
        if find_key("contentVersion").is_some() {
            return true;
        }
        let has_ms_type = items.iter().any(|item| {
            matches!(item, ConfigVal::Map(m) if m.iter().any(|p| {
                p.key.eq_ignore_ascii_case("type")
                    && p.value
                        .as_str()
                        .is_some_and(|s| s.to_ascii_lowercase().starts_with("microsoft."))
            }))
        });
        if has_ms_type {
            return true;
        }
    }

    // 3. Kubernetes manifest (`apiVersion` + `kind` strings)
    if find_key("apiVersion").is_some_and(|e| e.value.as_str().is_some())
        && find_key("kind").is_some_and(|e| e.value.as_str().is_some())
    {
        return true;
    }

    // 4. Terraform JSON (`.tf.json`: top-level `terraform` block or `resource`/`data` map of provider resources)
    if find_key("terraform").is_some_and(|e| matches!(e.value, ConfigVal::Map(_))) {
        return true;
    }
    for tf_block in ["resource", "data"] {
        if let Some(res_entry) = find_key(tf_block)
            && let ConfigVal::Map(res_map) = &res_entry.value
            && res_map.iter().any(|r| {
                let k = r.key.to_ascii_lowercase();
                k.starts_with("aws_")
                    || k.starts_with("azurerm_")
                    || k.starts_with("google_")
                    || k.starts_with("kubernetes_")
            })
        {
            return true;
        }
    }

    false
}

fn json_node_to_val(node: NodeRef<'_, '_>, path: &[String]) -> ConfigVal {
    match node.kind() {
        "document" | "value" => {
            for child in node.children() {
                if child.is_named() {
                    return json_node_to_val(child, path);
                }
            }
            ConfigVal::Null
        }
        "object" => {
            let mut entries = Vec::new();
            collect_json_pairs(node, path, &mut entries);
            ConfigVal::Map(entries)
        }
        "array" => {
            let mut items = Vec::new();
            collect_json_elements(node, path, &mut items);
            ConfigVal::List(items)
        }
        "string" => ConfigVal::Str(unquote_simple(node_text(node))),
        "number" => {
            let t = node_text(node).trim();
            t.parse::<i64>()
                .map(ConfigVal::Int)
                .unwrap_or_else(|_| ConfigVal::Str(t.to_string()))
        }
        "true" => ConfigVal::Bool(true),
        "false" => ConfigVal::Bool(false),
        "null" => ConfigVal::Null,
        _ => {
            for child in node.children() {
                if child.is_named() {
                    return json_node_to_val(child, path);
                }
            }
            ConfigVal::Null
        }
    }
}

fn collect_json_pairs(obj_node: NodeRef<'_, '_>, path: &[String], out: &mut Vec<ConfigEntry>) {
    let mut stack = vec![obj_node];
    while let Some(cur) = stack.pop() {
        if cur.kind() == "pair" {
            let mut key = None;
            let mut val_node = None;
            for c in cur.children() {
                if c.kind() == "string" && key.is_none() {
                    key = Some(unquote_simple(node_text(c)));
                } else if c.kind() == "value" {
                    val_node = Some(c);
                }
            }
            if let (Some(k), Some(vn)) = (key, val_node) {
                let key_parts = split_dotted_config_key(&k);
                let leaf_key = key_parts.last().cloned().unwrap_or_else(|| k.clone());
                let mut child_path = path.to_vec();
                child_path.extend(key_parts);
                let val = json_node_to_val(vn, &child_path);
                out.push(ConfigEntry {
                    path: child_path,
                    key: leaf_key,
                    value: val,
                    byte_span: node_span(cur),
                });
            }
            continue;
        }
        if cur.id() != obj_node.id() && cur.kind() == "object" {
            continue;
        }
        let mut kids: Vec<_> = cur.children().collect();
        kids.reverse();
        stack.extend(kids);
    }
}

fn collect_json_elements(arr_node: NodeRef<'_, '_>, path: &[String], out: &mut Vec<ConfigVal>) {
    let mut stack = vec![arr_node];
    while let Some(cur) = stack.pop() {
        if cur.kind() == "value" {
            out.push(json_node_to_val(cur, path));
            continue;
        }
        if cur.id() != arr_node.id() && cur.kind() == "array" {
            continue;
        }
        let mut kids: Vec<_> = cur.children().collect();
        kids.reverse();
        stack.extend(kids);
    }
}

// --- Unified Config Rule Evaluator (TOML + App-Config JSON) ---

fn evaluate_config_entries(
    provider: &str,
    kind: &str,
    entries: &[ConfigEntry],
    source: &str,
    findings: &mut Vec<IacFinding>,
) {
    // Pre-scan for file-level unprotected/debug context (used to refine `0.0.0.0` bind checks).
    let mut file_has_unprotected_flag = false;
    scan_unprotected_context(entries, &mut file_has_unprotected_flag);

    evaluate_config_slice(
        provider,
        kind,
        entries,
        file_has_unprotected_flag,
        source,
        findings,
    );
}

fn scan_unprotected_context(entries: &[ConfigEntry], unprotected: &mut bool) {
    for entry in entries {
        let ck = canon_key(&entry.key);
        if matches!(
            ck.as_str(),
            "authenabled" | "requireauth" | "authentication" | "authrequired"
        ) && entry.value.as_bool() == Some(false)
        {
            *unprotected = true;
        }
        if matches!(
            ck.as_str(),
            "allowanonymous" | "publicaccess" | "debug" | "debugmode" | "allowall"
        ) && entry.value.as_bool() == Some(true)
        {
            *unprotected = true;
        }
        if let ConfigVal::Map(sub) = &entry.value {
            scan_unprotected_context(sub, unprotected);
        }
    }
}

fn evaluate_config_slice(
    provider: &str,
    kind: &str,
    entries: &[ConfigEntry],
    file_unprotected: bool,
    source: &str,
    findings: &mut Vec<IacFinding>,
) {
    for entry in entries {
        evaluate_one_config_entry(provider, kind, entry, file_unprotected, source, findings);
        match &entry.value {
            ConfigVal::Map(sub) => {
                evaluate_config_slice(provider, kind, sub, file_unprotected, source, findings);
            }
            ConfigVal::List(items) => {
                for item in items {
                    if let ConfigVal::Map(sub) = item {
                        evaluate_config_slice(
                            provider,
                            kind,
                            sub,
                            file_unprotected,
                            source,
                            findings,
                        );
                    }
                }
            }
            _ => {}
        }
    }
}

fn parent_path_has(path: &[String], keywords: &[&str]) -> bool {
    if path.len() <= 1 {
        return false;
    }
    path[..path.len() - 1].iter().any(|seg| {
        let c = canon_key(seg);
        keywords.iter().any(|kw| c.contains(kw))
    })
}

fn evaluate_one_config_entry(
    provider: &str,
    kind: &str,
    entry: &ConfigEntry,
    file_unprotected: bool,
    source: &str,
    findings: &mut Vec<IacFinding>,
) {
    let ck = canon_key(&entry.key);
    let full_key = entry.path.join(".");
    let span = entry.byte_span;
    let bool_val = entry.value.as_bool();
    let str_val = entry.value.as_str();

    // 1. MAPLE-CFG-001: Hardcoded secrets (CWE-798)
    let in_deps_block = parent_path_has(
        &entry.path,
        &[
            "dependencies",
            "devdependencies",
            "peerdependencies",
            "optionaldependencies",
        ],
    );
    if let Some(s) = str_val {
        let trimmed = s.trim();
        if has_known_secret_prefix(trimmed) {
            emit_finding(
                findings,
                "MAPLE-CFG-001",
                None,
                provider,
                kind,
                &full_key,
                span,
                source,
                format!(
                    "Configuration key `{full_key}` embeds a hardcoded credential or private key."
                ),
            );
        } else if !in_deps_block
            && is_secret_key_name(&entry.key)
            && trimmed.len() >= 6
            && !is_env_or_secret_ref(trimmed)
            && !is_placeholder_secret(trimmed)
        {
            emit_finding(
                findings,
                "MAPLE-CFG-001",
                None,
                provider,
                kind,
                &full_key,
                span,
                source,
                format!("Configuration key `{full_key}` contains a hardcoded secret literal."),
            );
        }
    }

    // 2. MAPLE-CFG-002: Disabled TLS certificate verification (CWE-295)
    let tls_verify_disabled = (bool_val == Some(false)
        && (matches!(
            ck.as_str(),
            "verifyssl"
                | "sslverify"
                | "verifytls"
                | "tlsverify"
                | "rejectunauthorized"
                | "checkhostname"
                | "verifycertificates"
                | "verifycert"
                | "certverify"
                | "validatecerts"
                | "verifyhostname"
                | "sslcheckhostname"
        ) || (ck == "verify" && parent_path_has(&entry.path, &["tls", "ssl", "https"]))))
        || (bool_val == Some(true)
            && (matches!(
                ck.as_str(),
                "insecureskipverify"
                    | "allowinsecuretls"
                    | "allowinsecuressl"
                    | "skipsslverify"
                    | "skiptlsverify"
                    | "disablesslverify"
                    | "disabletlsverify"
                    | "ignoresslerrors"
                    | "ignoretlserrors"
                    | "insecuressl"
                    | "insecuretls"
            ) || (ck == "insecure" && parent_path_has(&entry.path, &["tls", "ssl", "https"]))));
    if tls_verify_disabled {
        emit_finding(
            findings,
            "MAPLE-CFG-002",
            None,
            provider,
            kind,
            &full_key,
            span,
            source,
            format!("TLS certificate verification is disabled via `{full_key}`."),
        );
    }

    // 3. MAPLE-CFG-003: Weak cipher or deprecated TLS protocol (CWE-327)
    let is_cipher_or_tls_key = matches!(
        ck.as_str(),
        "cipher"
            | "ciphers"
            | "ciphername"
            | "ciphersuite"
            | "ciphersuites"
            | "encryption"
            | "encryptionalgorithm"
            | "cryptoalgorithm"
            | "algorithm"
            | "tlsversion"
            | "mintlsversion"
            | "sslversion"
            | "sslprotocol"
            | "minsslprotocol"
            | "tlsprotocol"
            | "mintlsprotocol"
            | "protocolversion"
    );
    if is_cipher_or_tls_key {
        let is_tls_key = ck.contains("tls")
            || ck.contains("ssl")
            || parent_path_has(&entry.path, &["tls", "ssl"]);
        for val_s in collect_string_values(&entry.value) {
            if is_weak_cipher_or_tls_value(val_s, is_tls_key) {
                emit_finding(
                    findings,
                    "MAPLE-CFG-003",
                    None,
                    provider,
                    kind,
                    &full_key,
                    span,
                    source,
                    format!(
                        "Configuration key `{full_key}` selects weak cipher or deprecated TLS protocol `{val_s}`."
                    ),
                );
                break;
            }
        }
    }

    // 4. MAPLE-CFG-004: Weak hash algorithm (CWE-328)
    let is_hash_key = matches!(
        ck.as_str(),
        "hashalgorithm"
            | "passwordhash"
            | "passwordhashing"
            | "digest"
            | "digestalgorithm"
            | "hashing"
            | "hash"
            | "hashfunc"
            | "hashfunction"
            | "checksumalgorithm"
            | "signinghash"
    ) || (ck == "algorithm"
        && parent_path_has(&entry.path, &["hash", "password", "digest"]));
    if is_hash_key {
        for val_s in collect_string_values(&entry.value) {
            if matches!(
                val_s.trim().to_ascii_lowercase().as_str(),
                "md5" | "md4" | "md2" | "sha1" | "sha-1" | "sha_1" | "hmac-md5" | "hmac-sha1"
            ) {
                emit_finding(
                    findings,
                    "MAPLE-CFG-004",
                    None,
                    provider,
                    kind,
                    &full_key,
                    span,
                    source,
                    format!(
                        "Configuration key `{full_key}` selects broken hash algorithm `{val_s}`."
                    ),
                );
                break;
            }
        }
    }

    // 5. MAPLE-CFG-005: Disabled JWT / signature verification (CWE-347)
    let jwt_sig_disabled = (bool_val == Some(false)
        && (matches!(
            ck.as_str(),
            "verifysignature"
                | "jwtverify"
                | "verifyjwt"
                | "checksignature"
                | "validatesignature"
                | "signatureverification"
                | "jwtverifysignature"
                | "verifysig"
                | "verifytokensignature"
        ) || (ck == "verify"
            && parent_path_has(&entry.path, &["jwt", "signature", "token", "auth"]))))
        || (bool_val == Some(true)
            && matches!(
                ck.as_str(),
                "skipsignatureverification"
                    | "skipjwtverification"
                    | "disablesignatureverification"
                    | "allowunsigned"
                    | "allowunsignedjwt"
                    | "allownonealgorithm"
            ))
        || (collect_string_values(&entry.value)
            .iter()
            .any(|s| s.trim().eq_ignore_ascii_case("none"))
            && (matches!(
                ck.as_str(),
                "jwtalgorithm"
                    | "jwtalgorithms"
                    | "jwtalg"
                    | "jwtalgs"
                    | "signingalgorithm"
                    | "tokenalgorithm"
            ) || (matches!(
                ck.as_str(),
                "algorithm" | "algorithms" | "alg" | "algs" | "allowedalgorithms"
            ) && parent_path_has(&entry.path, &["jwt", "auth", "sign", "token"]))));
    if jwt_sig_disabled {
        emit_finding(
            findings,
            "MAPLE-CFG-005",
            None,
            provider,
            kind,
            &full_key,
            span,
            source,
            format!("JWT or signature verification is disabled or set to `none` via `{full_key}`."),
        );
    }

    // 6. MAPLE-CFG-006: Insecure cookie flags (CWE-614)
    if bool_val == Some(false)
        && (matches!(
            ck.as_str(),
            "cookiesecure" | "securecookie" | "sessioncookiesecure"
        ) || (ck == "secure" && parent_path_has(&entry.path, &["cookie", "session"])))
    {
        emit_finding(
            findings,
            "MAPLE-CFG-006",
            None,
            provider,
            kind,
            &full_key,
            span,
            source,
            format!("Cookie `Secure` flag is disabled via `{full_key} = false`."),
        );
    }

    // 7. MAPLE-CFG-007: Permissive CORS wildcard (CWE-942)
    let is_cors_origin_key = matches!(
        ck.as_str(),
        "corsorigin"
            | "corsorigins"
            | "corsalloworigin"
            | "corsallowedorigins"
            | "alloworigin"
            | "alloworigins"
            | "allowedorigin"
            | "allowedorigins"
            | "accesscontrolalloworigin"
    ) || (matches!(ck.as_str(), "origin" | "origins")
        && parent_path_has(&entry.path, &["cors"]));
    if is_cors_origin_key
        && collect_string_values(&entry.value)
            .iter()
            .any(|v| v.trim() == "*")
    {
        emit_finding(
            findings,
            "MAPLE-CFG-007",
            None,
            provider,
            kind,
            &full_key,
            span,
            source,
            format!("CORS configuration `{full_key}` allows wildcard `*` origin."),
        );
    }

    // 8. MAPLE-CFG-008: Missing access control / auth disabled / unrestricted bind (CWE-284)
    let auth_disabled = (bool_val == Some(false)
        && (matches!(
            ck.as_str(),
            "authenabled"
                | "requireauth"
                | "requireauthentication"
                | "authentication"
                | "enableauth"
                | "authrequired"
                | "authorizationenabled"
                | "rbacenabled"
                | "accesscontrol"
        ) || (ck == "enabled"
            && parent_path_has(&entry.path, &["auth", "authentication", "authorization"]))))
        || (bool_val == Some(true)
            && matches!(
                ck.as_str(),
                "allowanonymous"
                    | "anonymousaccess"
                    | "publicaccess"
                    | "allowpublicaccess"
                    | "allowall"
                    | "disableauth"
                    | "noauth"
                    | "skipauth"
                    | "unauthenticatedaccess"
            ));
    if auth_disabled {
        emit_finding(
            findings,
            "MAPLE-CFG-008",
            None,
            provider,
            kind,
            &full_key,
            span,
            source,
            format!("Authentication or access control is weakened via `{full_key}`."),
        );
    }
    if matches!(
        ck.as_str(),
        "ipwhitelist"
            | "allowedips"
            | "allowedcidrs"
            | "ipallowlist"
            | "allowips"
            | "cidrwhitelist"
    ) && collect_string_values(&entry.value)
        .iter()
        .any(|v| matches!(v.trim(), "0.0.0.0/0" | "::/0" | "*"))
    {
        emit_finding(
            findings,
            "MAPLE-CFG-008",
            None,
            provider,
            kind,
            &full_key,
            span,
            source,
            format!("IP allowlist `{full_key}` permits unrestricted `0.0.0.0/0` access."),
        );
    }
    if matches!(
        ck.as_str(),
        "bind" | "bindaddress" | "host" | "listenhost" | "listenaddress"
    ) && str_val.is_some_and(|s| matches!(s.trim(), "0.0.0.0" | "::"))
    {
        let sensitive_section = parent_path_has(
            &entry.path,
            &[
                "admin",
                "debug",
                "internal",
                "metrics",
                "management",
                "database",
                "db",
                "redis",
                "mongo",
                "postgres",
                "mysql",
                "pprof",
            ],
        );
        if sensitive_section || file_unprotected {
            emit_finding(
                findings,
                "MAPLE-CFG-008",
                None,
                provider,
                kind,
                &full_key,
                span,
                source,
                format!(
                    "Unprotected or sensitive service binds to all interfaces (`{full_key} = \"{}\"`).",
                    str_val.unwrap_or("0.0.0.0")
                ),
            );
        }
    }

    // 9. MAPLE-CFG-009: Privilege escalation / running as root (CWE-250 / CWE-269)
    if bool_val == Some(true) {
        if matches!(ck.as_str(), "runasroot" | "privileged") {
            emit_finding(
                findings,
                "MAPLE-CFG-009",
                Some("CWE-250"),
                provider,
                kind,
                &full_key,
                span,
                source,
                format!(
                    "Configuration enables root or privileged execution via `{full_key} = true`."
                ),
            );
        } else if matches!(
            ck.as_str(),
            "allowprivilegeescalation" | "sudo" | "enablesudo"
        ) {
            emit_finding(
                findings,
                "MAPLE-CFG-009",
                Some("CWE-269"),
                provider,
                kind,
                &full_key,
                span,
                source,
                format!("Configuration permits privilege escalation via `{full_key} = true`."),
            );
        } else if matches!(ck.as_str(), "admin" | "isadmin" | "superuser")
            && parent_path_has(
                &entry.path,
                &[
                    "default",
                    "guest",
                    "anonymous",
                    "public",
                    "signup",
                    "registration",
                ],
            )
        {
            emit_finding(
                findings,
                "MAPLE-CFG-009",
                Some("CWE-269"),
                provider,
                kind,
                &full_key,
                span,
                source,
                format!(
                    "Default or guest role grants administrative privileges (`{full_key} = true`)."
                ),
            );
        }
    }
    if matches!(
        ck.as_str(),
        "user" | "runasuser" | "serviceuser" | "processuser"
    ) && (str_val
        .is_some_and(|s| matches!(s.trim().to_ascii_lowercase().as_str(), "root" | "0"))
        || matches!(entry.value, ConfigVal::Int(0)))
    {
        emit_finding(
            findings,
            "MAPLE-CFG-009",
            Some("CWE-250"),
            provider,
            kind,
            &full_key,
            span,
            source,
            format!("Service is configured to run as `root` (`{full_key}`)."),
        );
    }
    if ck == "uid"
        && matches!(entry.value, ConfigVal::Int(0))
        && parent_path_has(
            &entry.path,
            &[
                "security",
                "process",
                "container",
                "service",
                "worker",
                "runtime",
                "server",
            ],
        )
    {
        emit_finding(
            findings,
            "MAPLE-CFG-009",
            Some("CWE-250"),
            provider,
            kind,
            &full_key,
            span,
            source,
            format!("Service is configured to run as root UID 0 (`{full_key}`)."),
        );
    }

    // 10. MAPLE-CFG-010: Disabled security mechanisms or debug mode enabled (CWE-693)
    let debug_enabled = bool_val == Some(true)
        && matches!(
            ck.as_str(),
            "debug"
                | "debugmode"
                | "enabledebug"
                | "serverdebug"
                | "appdebug"
                | "exposestacktraces"
                | "showstacktrace"
                | "showstacktraces"
                | "includestacktrace"
        );
    let protection_disabled = bool_val == Some(false)
        && (matches!(
            ck.as_str(),
            "csrfenabled"
                | "csrfprotection"
                | "enablecsrf"
                | "csrf"
                | "securitycsrf"
                | "xssprotection"
                | "enablexssprotection"
                | "ratelimitenabled"
                | "enableratelimit"
                | "ratelimiting"
                | "sandbox"
                | "enablesandbox"
                | "sandboxenabled"
                | "helmet"
                | "enablehelmet"
                | "securityheaders"
                | "cspenabled"
                | "hstsenabled"
        ) || (matches!(ck.as_str(), "xss" | "ratelimit" | "csp" | "hsts")
            && parent_path_has(
                &entry.path,
                &["security", "http", "web", "server", "headers", "middleware"],
            ))
            || (ck == "enabled"
                && parent_path_has(
                    &entry.path,
                    &[
                        "csrf",
                        "xss",
                        "ratelimit",
                        "sandbox",
                        "helmet",
                        "csp",
                        "hsts",
                        "waf",
                    ],
                )));
    if debug_enabled || protection_disabled {
        emit_finding(
            findings,
            "MAPLE-CFG-010",
            None,
            provider,
            kind,
            &full_key,
            span,
            source,
            if debug_enabled {
                format!("Debug mode or stack-trace exposure is enabled via `{full_key} = true`.")
            } else {
                format!("Security protection mechanism is disabled via `{full_key} = false`.")
            },
        );
    }

    // 11. MAPLE-CFG-011: Command injection / remote pipe to shell in scripts/hooks (CWE-78)
    let is_script_entry = parent_path_has(
        &entry.path,
        &[
            "scripts",
            "hooks",
            "githooks",
            "lifecycle",
            "commands",
            "tasks",
        ],
    ) || matches!(
        ck.as_str(),
        "command" | "cmd" | "preinstall" | "postinstall" | "prepare" | "shell"
    );
    if is_script_entry
        && let Some(cmd) = str_val
        && let Some(reason) = detect_dangerous_script_command(cmd)
    {
        emit_finding(
            findings,
            "MAPLE-CFG-011",
            None,
            provider,
            kind,
            &full_key,
            span,
            source,
            format!("Script command in `{full_key}` {reason}."),
        );
    }
}

fn collect_string_values(val: &ConfigVal) -> Vec<&str> {
    match val {
        ConfigVal::Str(s) => vec![s.as_str()],
        ConfigVal::List(items) => items.iter().filter_map(ConfigVal::as_str).collect(),
        _ => Vec::new(),
    }
}

fn is_weak_cipher_or_tls_value(raw: &str, is_tls_key: bool) -> bool {
    let upper = raw.trim().to_ascii_uppercase();
    // Never flag TLS 1.2 or TLS 1.3
    if upper.contains("1.2")
        || upper.contains("1.3")
        || upper.contains("1_2")
        || upper.contains("1_3")
    {
        return false;
    }
    if matches!(
        upper.as_str(),
        "DES"
            | "3DES"
            | "TRIPLE-DES"
            | "TRIPLEDES"
            | "DES-EDE"
            | "DES-EDE3"
            | "DES-CBC"
            | "DES-ECB"
            | "RC4"
            | "RC2"
            | "ARC4"
            | "ARCFOUR"
            | "BLOWFISH"
            | "BF-CBC"
            | "BF-ECB"
            | "AES-128-ECB"
            | "AES-192-ECB"
            | "AES-256-ECB"
            | "AES128-ECB"
            | "AES256-ECB"
            | "ECB"
            | "SSLV2"
            | "SSL2"
            | "SSL_V2"
            | "SSLV3"
            | "SSL3"
            | "SSL_V3"
            | "TLSV1"
            | "TLSV1.0"
            | "TLS1.0"
            | "TLS1_0"
            | "TLS_V1_0"
            | "TLS_1_0"
            | "TLSV1.1"
            | "TLS1.1"
            | "TLS1_1"
            | "TLS_V1_1"
            | "TLS_1_1"
    ) {
        return true;
    }
    if is_tls_key && matches!(upper.as_str(), "1.0" | "1.1") {
        return true;
    }
    false
}

fn detect_dangerous_script_command(cmd: &str) -> Option<&'static str> {
    let trimmed = cmd.trim();
    if trimmed.is_empty() {
        return None;
    }

    // 1. Remote download piped directly into a shell (`curl ... | sh`, `wget ... | bash`, etc.)
    let segments: Vec<&str> = trimmed.split('|').collect();
    if segments.len() >= 2 {
        for pair in segments.windows(2) {
            let lhs_first = pair[0]
                .split_ascii_whitespace()
                .find(|t| !t.contains('='))
                .unwrap_or("")
                .to_ascii_lowercase();
            let rhs_tokens: Vec<String> = pair[1]
                .split_ascii_whitespace()
                .map(|t| t.to_ascii_lowercase())
                .collect();
            let rhs_cmd = rhs_tokens
                .iter()
                .find(|t| *t != "sudo" && *t != "env" && !t.starts_with('-'))
                .map(String::as_str)
                .unwrap_or("");
            if matches!(lhs_first.as_str(), "curl" | "wget")
                && matches!(
                    rhs_cmd,
                    "sh" | "bash" | "zsh" | "dash" | "ksh" | "/bin/sh" | "/bin/bash"
                )
            {
                return Some("pipes a remote download directly into a shell interpreter");
            }
        }
    }

    // 2. Dynamic `eval` with variable/command substitution (`eval $...`, `eval "$..."`, `eval $(...)`)
    for part in trimmed
        .split("&&")
        .flat_map(|s| s.split("||"))
        .flat_map(|s| s.split(';'))
    {
        let p = part.trim();
        if let Some(rest) = p.strip_prefix("eval ") {
            let r = rest.trim();
            if r.contains('$') || r.contains('`') {
                return Some("executes dynamic shell variable expansion via `eval`");
            }
        }
        // `sh -c "$..."` or `bash -c "$..."` with dynamic variable expansion
        for shell_prefix in ["sh -c ", "bash -c ", "/bin/sh -c ", "/bin/bash -c "] {
            if let Some(rest) = p.strip_prefix(shell_prefix) {
                let r = rest.trim();
                if r.starts_with('"') && (r.contains('$') || r.contains('`')) {
                    return Some("interpolates dynamic shell variables into `sh -c`/`bash -c`");
                }
            }
        }
    }

    None
}
