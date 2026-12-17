//! Unified configuration model and security rule evaluator for TOML and application-config JSON.

use crate::iac::IacFinding;

use super::helpers::{
    FindingTarget, canon_key, emit_finding, has_known_secret_prefix, is_env_or_secret_ref,
    is_placeholder_secret, is_secret_key_name,
};

#[derive(Debug, Clone)]
pub(super) enum ConfigVal {
    Bool(bool),
    Int(i64),
    Str(String),
    List(Vec<ConfigVal>),
    Map(Vec<ConfigEntry>),
    Null,
}

impl ConfigVal {
    pub(super) fn as_bool(&self) -> Option<bool> {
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

    pub(super) fn as_str(&self) -> Option<&str> {
        match self {
            Self::Str(s) => Some(s.as_str()),
            _ => None,
        }
    }
}

#[derive(Debug, Clone)]
pub(super) struct ConfigEntry {
    pub(super) path: Vec<String>,
    pub(super) key: String,
    pub(super) value: ConfigVal,
    pub(super) byte_span: (usize, usize),
}

pub(super) fn split_dotted_config_key(raw_key: &str) -> Vec<String> {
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

// --- Unified Config Rule Evaluator (TOML + App-Config JSON) ---

pub(super) fn evaluate_config_entries(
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
                FindingTarget::new(provider, kind, &full_key, span),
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
                FindingTarget::new(provider, kind, &full_key, span),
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
            FindingTarget::new(provider, kind, &full_key, span),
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
                    FindingTarget::new(provider, kind, &full_key, span),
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
                    FindingTarget::new(provider, kind, &full_key, span),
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
            FindingTarget::new(provider, kind, &full_key, span),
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
            FindingTarget::new(provider, kind, &full_key, span),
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
            FindingTarget::new(provider, kind, &full_key, span),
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
            FindingTarget::new(provider, kind, &full_key, span),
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
            FindingTarget::new(provider, kind, &full_key, span),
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
                FindingTarget::new(provider, kind, &full_key, span),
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
                FindingTarget::new(provider, kind, &full_key, span),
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
                FindingTarget::new(provider, kind, &full_key, span),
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
                FindingTarget::new(provider, kind, &full_key, span),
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
            FindingTarget::new(provider, kind, &full_key, span),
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
            FindingTarget::new(provider, kind, &full_key, span),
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
            FindingTarget::new(provider, kind, &full_key, span),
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
            FindingTarget::new(provider, kind, &full_key, span),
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
