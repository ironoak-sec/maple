//! Built-in polyglot static security rule catalog (`asm`, `html`, `sql`, `toml`, `json`).

use crate::iac::{IacRuleMeta, Severity};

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

pub(super) fn rule_meta(id: &'static str) -> &'static IacRuleMeta {
    POLYGLOT_STATIC_RULES
        .iter()
        .find(|r| r.id == id)
        .expect("unknown polyglot static rule id")
}
