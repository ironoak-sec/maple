//! Shared CST, property, secret/TLS classification, and JSON/HCL parsing helpers.

use ironoak::{Language, NodeRef, Parser};

use super::catalog::rule_meta;
use super::{IacFinding, PropVal, ResourceNode};

// =============================================================================
// Shared Helpers
// =============================================================================

pub(super) fn node_text<'a>(node: NodeRef<'a, '_>) -> &'a str {
    std::str::from_utf8(node.text()).unwrap_or("")
}

pub(super) fn node_span(node: NodeRef<'_, '_>) -> (usize, usize) {
    let r = node.byte_range();
    (r.start, r.end)
}

pub(super) fn node_line(node: NodeRef<'_, '_>) -> usize {
    node.start_position().row + 1
}

pub(super) fn line_for_byte(source: &str, byte_offset: usize) -> usize {
    let clamped = byte_offset.min(source.len());
    source[..clamped].bytes().filter(|&b| b == b'\n').count() + 1
}

pub(super) fn unquote(s: &str) -> String {
    let t = s.trim();
    if t.len() >= 2
        && ((t.starts_with('"') && t.ends_with('"'))
            || (t.starts_with('\'') && t.ends_with('\''))
            || (t.starts_with('`') && t.ends_with('`')))
    {
        t[1..t.len() - 1].to_string()
    } else {
        t.to_string()
    }
}

/// Normalizes a property/method name by lowercasing and stripping `_` and `-`
/// so camelCase (`enforceSSL`) and snake_case (`enforce_ssl`) match seamlessly.
pub(super) fn canon_key(k: &str) -> String {
    k.chars()
        .filter(|&c| c != '_' && c != '-')
        .map(|c| c.to_ascii_lowercase())
        .collect()
}

pub(super) fn get_prop<'a>(props: &'a [(String, PropVal)], name: &str) -> Option<&'a PropVal> {
    let target = canon_key(name);
    props
        .iter()
        .find(|(k, _)| canon_key(k) == target)
        .map(|(_, v)| v)
}

pub(super) fn get_all_props<'a>(props: &'a [(String, PropVal)], name: &str) -> Vec<&'a PropVal> {
    let target = canon_key(name);
    props
        .iter()
        .filter(|(k, _)| canon_key(k) == target)
        .map(|(_, v)| v)
        .collect()
}

pub(super) fn push_finding(
    findings: &mut Vec<IacFinding>,
    rule_id: &'static str,
    cwe_override: Option<&'static str>,
    res: &ResourceNode,
    span_override: Option<((usize, usize), usize)>,
    message: String,
) {
    let meta = rule_meta(rule_id);
    let (byte_span, line) = span_override.unwrap_or((res.byte_span, res.line));
    findings.push(IacFinding {
        rule_id: meta.id,
        cwe: cwe_override.unwrap_or(meta.cwe),
        severity: meta.severity,
        message,
        resource_kind: res.kind.clone(),
        resource_name: res.name.clone(),
        provider: res.provider.clone(),
        byte_span,
        line,
    });
}

pub(super) fn is_secret_key_name(key: &str) -> bool {
    let u = key.to_ascii_uppercase();
    // Avoid false positives on public / non-secret identifiers.
    if u.contains("PUBLIC")
        || u.contains("ARN")
        || u.ends_with("_URL")
        || u.ends_with("_URI")
        || u.ends_with("_HOST")
        || u.ends_with("_PORT")
        || u.ends_with("_NAME")
        || u.ends_with("_ID")
        || u.ends_with("_PATH")
        || u.ends_with("_FILE")
        || u.ends_with("_DIR")
        || u.ends_with("_REGION")
        || u.ends_with("_ENV")
        || u.ends_with("_ENABLED")
    {
        return false;
    }
    const PATTERNS: &[&str] = &[
        "SECRET",
        "PASSWORD",
        "PASSWD",
        "DB_PASS",
        "API_KEY",
        "APIKEY",
        "PRIVATE_KEY",
        "ACCESS_KEY",
        "AUTH_TOKEN",
        "ACCESS_TOKEN",
        "REFRESH_TOKEN",
        "BEARER_TOKEN",
        "JWT_SECRET",
        "SIGNING_KEY",
        "CLIENT_SECRET",
        "MASTER_KEY",
        "ENCRYPTION_KEY",
        "TOKEN",
    ];
    PATTERNS.iter().any(|p| u.contains(p))
}

pub(super) fn is_deprecated_tls_token(raw: &str) -> bool {
    let upper = raw.to_ascii_uppercase();
    // Strip quotes and check exact/delimited tokens so TLS_V1_2_2021 never triggers!
    let cleaned = upper.trim().trim_matches(|c| c == '"' || c == '\'');

    // Explicit safe TLS 1.2 / 1.3 identifiers must NEVER match.
    if cleaned.contains("TLS_V1_2")
        || cleaned.contains("TLS_V1_3")
        || cleaned.contains("TLSV1.2")
        || cleaned.contains("TLSV1.3")
        || cleaned.contains("TLSV1_2")
        || cleaned.contains("TLSV1_3")
        || cleaned.contains("TLS_1_2")
        || cleaned.contains("TLS_1_3")
        || cleaned.contains("TLS1_2")
        || cleaned.contains("TLS1_3")
        || cleaned.contains("TLS-1-2")
        || cleaned.contains("TLS-1-3")
        || cleaned.contains("TLS13")
        || cleaned.contains("TLS12")
        || cleaned == "1.2"
        || cleaned == "1.3"
    {
        return false;
    }

    if matches!(cleaned, "1.0" | "1.1" | "TLSENFORCEMENTDISABLED") {
        return true;
    }

    // Check individual dotted/delimited segments for deprecated protocol markers.
    for seg in cleaned.split(['.', '/', ' ', ',', '(', ')', ':']) {
        let s = seg.trim();
        if matches!(
            s,
            "ALLOW_ALL"
                | "ALLOW-ALL"
                | "SSL_V3"
                | "SSLV3"
                | "SSL3"
                | "TLS_V1_2016"
                | "TLS_V1_1_2016"
                | "TLS_V1_0"
                | "TLS_V1_1"
                | "TLS_1_0"
                | "TLS_1_1"
                | "TLS1_0"
                | "TLS1_1"
                | "TLS10"
                | "TLS11"
                | "TLSV1"
                | "TLSV1_2016"
                | "TLSV1_0"
                | "TLSV1_1"
                | "TLSV1.0"
                | "TLSV1.1"
                | "TLSV1.1_2016"
                | "TLSENFORCEMENTDISABLED"
                | "ELBSECURITYPOLICY-2016-08"
                | "ELBSECURITYPOLICY-TLS-1-0-2015-04"
                | "ELBSECURITYPOLICY-TLS-1-1-2017-01"
                | "POLICY-MIN-TLS-1-0-2019-07"
                | "TLS_V1"
        ) {
            return true;
        }
    }
    false
}

/// Returns `true` when `val` is a hardcoded plaintext string secret (not a
/// Secrets Manager / SSM dynamic reference, CloudFormation intrinsic, Terraform
/// reference, or placeholder).
pub(super) fn is_plaintext_secret_literal(val: &PropVal) -> bool {
    let Some(raw) = val.is_literal_str() else {
        return false;
    };
    let t = raw.trim();
    if t.len() < 6 {
        return false;
    }
    if (t.starts_with('<') && t.ends_with('>'))
        || (t.starts_with('[') && t.ends_with(']'))
        || (t.starts_with('{') && t.ends_with('}'))
    {
        return false;
    }
    if let Some(first) = t.chars().next()
        && t.chars().all(|c| c == first)
    {
        return false;
    }
    let lower = t.to_ascii_lowercase();
    if lower.contains("resolve:secretsmanager")
        || lower.contains("resolve:ssm")
        || lower.contains("aws_secretsmanager")
        || lower.contains("secretsmanager")
        || lower.contains("random_password")
        || t.contains("${")
        || t.contains("{{")
        || t.starts_with('$')
        || t.starts_with("!Ref")
        || t.starts_with("!Sub")
        || t.starts_with("!GetAtt")
        || t.starts_with("!FindInMap")
        || t.starts_with("!ImportValue")
        || t == "Ref"
        || lower.starts_with("fn::")
        || lower.starts_with("var.")
        || lower.starts_with("local.")
        || lower.starts_with("data.")
        || lower.starts_with("module.")
        || lower.starts_with("env:")
        || lower.starts_with("vault:")
        || lower.starts_with("arn:")
        || lower.starts_with("ssm:")
        || lower.starts_with("kms:")
        || lower.starts_with("keyvault:")
    {
        return false;
    }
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
        "dummy",
        "redacted",
        "todo",
        "xxxx",
        "****",
    ];
    !PLACEHOLDERS.iter().any(|p| lower.contains(p))
}

pub(super) fn is_dangerous_host_path(path: &str) -> bool {
    let trimmed = path.trim();
    if trimmed == "/" {
        return true;
    }
    let norm = trimmed.trim_end_matches('/');
    matches!(
        norm,
        "/var/run/docker.sock"
            | "/run/docker.sock"
            | "/var/run/crio/crio.sock"
            | "/run/containerd/containerd.sock"
            | "/etc"
            | "/proc"
            | "/sys"
            | "/dev"
            | "/root"
            | "/var/lib/kubelet"
    ) || norm.starts_with("/etc/")
        || norm.starts_with("/proc/")
        || norm.starts_with("/sys/")
}

pub(super) fn is_dangerous_linux_cap(cap: &str) -> bool {
    let upper = cap.trim().to_ascii_uppercase();
    let stripped = upper.strip_prefix("CAP_").unwrap_or(&upper);
    matches!(
        stripped,
        "ALL"
            | "SYS_ADMIN"
            | "NET_ADMIN"
            | "SYS_PTRACE"
            | "NET_RAW"
            | "DAC_OVERRIDE"
            | "SYS_MODULE"
            | "SYS_RAWIO"
            | "MKNOD"
            | "SETUID"
            | "SETGID"
    )
}

pub(super) fn split_top_level(s: &str, delim: char) -> Vec<&str> {
    let mut parts = Vec::new();
    let mut depth = 0i32;
    let mut in_single = false;
    let mut in_double = false;
    let mut start = 0;
    let chars: Vec<(usize, char)> = s.char_indices().collect();
    let mut idx = 0;
    while idx < chars.len() {
        let (byte_i, ch) = chars[idx];
        if in_single {
            if ch == '\\' {
                idx += 2;
                continue;
            }
            if ch == '\'' {
                in_single = false;
            }
        } else if in_double {
            if ch == '\\' {
                idx += 2;
                continue;
            }
            if ch == '"' {
                in_double = false;
            }
        } else {
            match ch {
                '\'' => in_single = true,
                '"' => in_double = true,
                '(' | '[' | '{' => depth += 1,
                ')' | ']' | '}' => depth -= 1,
                c if c == delim && depth == 0 => {
                    parts.push(&s[start..byte_i]);
                    start = byte_i + c.len_utf8();
                }
                _ => {}
            }
        }
        idx += 1;
    }
    if start <= s.len() {
        parts.push(&s[start..]);
    }
    parts
}
pub(super) fn parse_hcl_or_json_value(raw: &str) -> Option<PropVal> {
    let t = raw.trim();
    if t.is_empty() {
        return None;
    }
    if t == "true" {
        return Some(PropVal::Bool(true));
    }
    if t == "false" {
        return Some(PropVal::Bool(false));
    }
    if t == "null" {
        return Some(PropVal::Null);
    }
    if let Ok(n) = t.parse::<i64>() {
        return Some(PropVal::Int(n));
    }
    if (t.starts_with('"') && t.ends_with('"') && t.len() >= 2) && !t[1..t.len() - 1].contains('"')
    {
        return Some(PropVal::Str(unquote(t)));
    }
    if (t.starts_with('{') && t.ends_with('}')) || (t.starts_with('[') && t.ends_with(']')) {
        // First try Ironoak's real JSON parser (fast & exact for valid JSON!).
        if let Some(v) = parse_embedded_json(t) {
            return Some(v);
        }
        // Fallback for HCL object syntax (`Key = Value` separated by newlines/commas).
        if t.starts_with('{') && t.ends_with('}') {
            let inner = &t[1..t.len() - 1];
            let mut entries = Vec::new();
            for chunk in split_hcl_object_entries(inner) {
                let c = chunk.trim();
                if c.is_empty() {
                    continue;
                }
                if let Some((k, v)) = split_key_value_outside_nested(c) {
                    let key = unquote(k);
                    let val =
                        parse_hcl_or_json_value(v).unwrap_or_else(|| PropVal::Str(unquote(v)));
                    entries.push((key, val));
                }
            }
            return Some(PropVal::Map(entries));
        }
        if t.starts_with('[') && t.ends_with(']') {
            let inner = &t[1..t.len() - 1];
            let items = split_top_level(inner, ',')
                .into_iter()
                .map(str::trim)
                .filter(|s| !s.is_empty())
                .map(|s| parse_hcl_or_json_value(s).unwrap_or_else(|| PropVal::Str(unquote(s))))
                .collect();
            return Some(PropVal::List(items));
        }
    }
    None
}

fn split_hcl_object_entries(s: &str) -> Vec<&str> {
    let mut parts = Vec::new();
    let mut depth = 0i32;
    let mut in_double = false;
    let mut start = 0;
    let bytes = s.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        let b = bytes[i];
        if in_double {
            if b == b'\\' {
                i += 2;
                continue;
            }
            if b == b'"' {
                in_double = false;
            }
        } else {
            match b {
                b'"' => in_double = true,
                b'{' | b'[' | b'(' => depth += 1,
                b'}' | b']' | b')' => depth -= 1,
                b',' | b'\n' if depth == 0 => {
                    parts.push(&s[start..i]);
                    start = i + 1;
                }
                _ => {}
            }
        }
        i += 1;
    }
    if start < s.len() {
        parts.push(&s[start..]);
    }
    parts
}

fn split_key_value_outside_nested(s: &str) -> Option<(&str, &str)> {
    let mut in_double = false;
    let bytes = s.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        let b = bytes[i];
        if in_double {
            if b == b'\\' {
                i += 2;
                continue;
            }
            if b == b'"' {
                in_double = false;
            }
        } else if b == b'"' {
            in_double = true;
        } else if b == b'=' || b == b':' {
            return Some((s[..i].trim(), s[i + 1..].trim()));
        }
        i += 1;
    }
    None
}

pub(super) fn parse_embedded_json(raw: &str) -> Option<PropVal> {
    let mut parser = Parser::new(Language::json());
    let tree = parser.parse(raw).ok()?;
    if tree.root().has_error() {
        return None;
    }
    Some(json_node_to_propval(tree.root()))
}
pub(super) fn json_node_to_propval(node: NodeRef<'_, '_>) -> PropVal {
    match node.kind() {
        "document" | "value" => {
            for child in node.children() {
                if child.is_named() {
                    return json_node_to_propval(child);
                }
            }
            PropVal::Null
        }
        "object" => {
            let mut entries = Vec::new();
            collect_json_pairs(node, &mut entries);
            PropVal::Map(entries)
        }
        "array" => {
            let mut items = Vec::new();
            collect_json_elements(node, &mut items);
            PropVal::List(items)
        }
        "string" => PropVal::Str(unquote(node_text(node))),
        "number" => {
            let t = node_text(node).trim();
            if let Ok(n) = t.parse::<i64>() {
                PropVal::Int(n)
            } else {
                PropVal::Str(t.to_string())
            }
        }
        "true" => PropVal::Bool(true),
        "false" => PropVal::Bool(false),
        "null" => PropVal::Null,
        _ => {
            for child in node.children() {
                if child.is_named() {
                    return json_node_to_propval(child);
                }
            }
            PropVal::Null
        }
    }
}

fn collect_json_pairs(obj_node: NodeRef<'_, '_>, out: &mut Vec<(String, PropVal)>) {
    let mut stack = vec![obj_node];
    while let Some(cur) = stack.pop() {
        if cur.kind() == "pair" {
            let mut key = None;
            let mut val = None;
            for c in cur.children() {
                if c.kind() == "string" && key.is_none() {
                    key = Some(unquote(node_text(c)));
                } else if c.kind() == "value" {
                    val = Some(json_node_to_propval(c));
                }
            }
            if let (Some(k), Some(v)) = (key, val) {
                out.push((k, v));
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

fn collect_json_elements(arr_node: NodeRef<'_, '_>, out: &mut Vec<PropVal>) {
    let mut stack = vec![arr_node];
    while let Some(cur) = stack.pop() {
        if cur.kind() == "value" {
            out.push(json_node_to_propval(cur));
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
