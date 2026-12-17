//! Shared CST utilities, finding emission, and secret/placeholder heuristics.

use ironoak::NodeRef;

use crate::iac::IacFinding;

use super::catalog::rule_meta;

pub(super) struct FindingTarget<'a> {
    pub(super) provider: &'a str,
    pub(super) resource_kind: &'a str,
    pub(super) resource_name: &'a str,
    pub(super) byte_span: (usize, usize),
}

impl<'a> FindingTarget<'a> {
    pub(super) fn new(
        provider: &'a str,
        resource_kind: &'a str,
        resource_name: &'a str,
        byte_span: (usize, usize),
    ) -> Self {
        Self {
            provider,
            resource_kind,
            resource_name,
            byte_span,
        }
    }
}

pub(super) fn emit_finding(
    findings: &mut Vec<IacFinding>,
    rule_id: &'static str,
    cwe_override: Option<&'static str>,
    target: FindingTarget<'_>,
    source: &str,
    message: String,
) {
    let meta = rule_meta(rule_id);
    let start = target.byte_span.0.min(source.len());
    let end = target.byte_span.1.min(source.len()).max(start);
    let line = line_for_byte(source, start);
    let trimmed_name = truncate_label(target.resource_name.trim(), 80);
    findings.push(IacFinding {
        rule_id: meta.id,
        cwe: cwe_override.unwrap_or(meta.cwe),
        severity: meta.severity,
        message,
        resource_kind: target.resource_kind.to_string(),
        resource_name: trimmed_name,
        provider: target.provider.to_string(),
        byte_span: (start, end),
        line,
    });
}

pub(super) fn truncate_label(s: &str, max_chars: usize) -> String {
    let first_line = s.lines().next().unwrap_or("").trim();
    if first_line.chars().count() <= max_chars {
        first_line.to_string()
    } else {
        let mut out: String = first_line.chars().take(max_chars).collect();
        out.push_str("...");
        out
    }
}

pub(super) fn node_text<'a>(node: NodeRef<'a, '_>) -> &'a str {
    std::str::from_utf8(node.text()).unwrap_or("")
}

pub(super) fn node_span(node: NodeRef<'_, '_>) -> (usize, usize) {
    let r = node.byte_range();
    (r.start, r.end)
}

pub(super) fn line_for_byte(source: &str, byte_offset: usize) -> usize {
    let clamped = byte_offset.min(source.len());
    source[..clamped].bytes().filter(|&b| b == b'\n').count() + 1
}

pub(super) fn canon_key(k: &str) -> String {
    k.chars()
        .filter(|&c| c != '_' && c != '-')
        .map(|c| c.to_ascii_lowercase())
        .collect()
}

pub(super) fn unquote_simple(s: &str) -> String {
    let t = s.trim();
    if t.len() >= 2
        && ((t.starts_with('"') && t.ends_with('"')) || (t.starts_with('\'') && t.ends_with('\'')))
    {
        t[1..t.len() - 1].to_string()
    } else {
        t.to_string()
    }
}

pub(super) fn unquote_toml_string(s: &str) -> String {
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

pub(super) fn has_known_secret_prefix(val: &str) -> bool {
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

pub(super) fn is_env_or_secret_ref(val: &str) -> bool {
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

pub(super) fn is_placeholder_secret(val: &str) -> bool {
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

pub(super) fn is_secret_key_name(key: &str) -> bool {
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
