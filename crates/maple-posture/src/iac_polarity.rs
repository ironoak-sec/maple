//! Format-Agnostic Declarative Control-Polarity Lattice (`HCL`, `YAML`, `JSON`).
//!
//! Normalizes attribute keys across `snake_case`, `kebab-case`, `camelCase`, and `PascalCase`
//! into canonical lowercase token sequences, tracks enclosing block/object scope via an
//! indentation/brace stack, and evaluates six monotonic security-control polarity invariants
//! strictly on *explicitly configured* anti-controls (never on omitted optional fields or
//! parameterized expressions).

use crate::iac_vm::{IacVmFinding, iter_code_lines, line_span, parse_kv};

/// Normalized polarity of an explicitly configured scalar leaf value.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
enum ValPol {
    False,
    True,
    WeakTls,
    CleartextProto,
    PublicAcl,
    Other,
}

/// Returns `true` if a YAML or JSON source document is an infrastructure, container,
/// orchestration, automation, or API specification manifest (excluding generic app data
/// such as `package.json` or lockfiles).
pub(crate) fn is_declarative_iac_doc(lang: &str, source: &str, low: &str) -> bool {
    if lang == "hcl" {
        return true;
    }
    // CloudFormation, ARM, Kubernetes, Docker Compose, OpenAPI, Ansible, GCP DM, Serverless.
    source.contains("AWSTemplateFormatVersion")
        || low.contains("\"resources\"")
        || low.contains("\nresources:")
        || low.starts_with("resources:")
        || (low.contains("apiversion") && low.contains("kind"))
        || low.contains("deploymenttemplate.json")
        || low.contains("schema.management.azure.com")
        || (low.contains("services:") && (low.contains("image:") || low.contains("build:")))
        || low.contains("openapi:")
        || low.contains("\"openapi\"")
        || low.contains("swagger:")
        || low.contains("\"swagger\"")
        || (low.contains("- name:") && (low.contains("hosts:") || low.contains("tasks:")))
        || (low.contains("type:") && low.contains("properties:"))
        || (low.contains("\"type\"") && low.contains("\"properties\""))
}

/// Evaluates the Declarative Control-Polarity Lattice across all explicitly assigned
/// key/value pairs in `source`, preserving enclosing block context.
pub(crate) fn eval_declarative_polarity_lattice(
    lang: &str,
    source: &str,
    findings: &mut Vec<IacVmFinding>,
) {
    let low = source.to_ascii_lowercase();
    if !is_declarative_iac_doc(lang, source, &low) {
        return;
    }

    let is_brace_scoped = lang == "hcl" || lang == "json" || source.trim_start().starts_with('{');
    let mut scope_stack: Vec<(usize, String)> = Vec::new();
    let mut brace_depth: usize = 0;

    for (off, raw_line, trimmed) in iter_code_lines(source) {
        let indent = raw_line.len() - raw_line.trim_start_matches([' ', '\t']).len();

        // Update block scope stack before inspecting current line.
        if is_brace_scoped {
            let leading_closes = trimmed
                .bytes()
                .take_while(|&b| b == b'}' || b == b']')
                .count();
            brace_depth = brace_depth.saturating_sub(leading_closes);
            while scope_stack.last().is_some_and(|(d, _)| *d > brace_depth) {
                scope_stack.pop();
            }
        } else {
            while scope_stack.last().is_some_and(|(ind, _)| *ind >= indent) {
                scope_stack.pop();
            }
        }

        // Detect block opener (`block_name {`, `"key": {`, `key:`) and push scope name.
        if let Some(blk_name) = extract_block_header(lang, trimmed) {
            let open_level = if is_brace_scoped {
                brace_depth + 1
            } else {
                indent
            };
            scope_stack.push((open_level, blk_name));
        }

        // Evaluate explicit `key = val` / `key: val` leaf assignments.
        if let Some((key_raw, val_raw)) = parse_kv_preserve_case(trimmed)
            && !val_raw.is_empty()
            && !val_raw.starts_with('{')
            && !val_raw.starts_with('[')
            && !is_parameterized_expr(&val_raw)
        {
            let pol = classify_scalar_polarity(&val_raw);
            if pol != ValPol::Other {
                let parent_key = scope_stack.last().map(|(_, s)| s.as_str()).unwrap_or("");
                let key_norm = canonical_snake(&key_raw);
                let parent_norm = canonical_snake(parent_key);
                let effective = if matches!(
                    key_norm.as_str(),
                    "enabled" | "enable" | "status" | "state" | "active"
                ) && !parent_norm.is_empty()
                {
                    format!("{parent_norm}_{key_norm}")
                } else {
                    key_norm.clone()
                };

                if let Some((rule_id, cwe, reason)) =
                    evaluate_polarity_law(&effective, &key_norm, &parent_norm, pol, &val_raw)
                {
                    findings.push(IacVmFinding {
                        rule_id,
                        cwe,
                        span: line_span(source, off, raw_line.len()),
                        message: format!(
                            "Declarative security control `{}` explicitly violates polarity invariant ({reason})",
                            if parent_key.is_empty() {
                                key_raw
                            } else {
                                format!("{parent_key}.{key_raw}")
                            }
                        ),
                    });
                }
            }
        }

        // Advance brace depth for trailing `{` / `}` on this line.
        if is_brace_scoped {
            let mut in_q: Option<u8> = None;
            let bytes = trimmed.as_bytes();
            let mut skipped_lead = 0usize;
            while skipped_lead < bytes.len()
                && (bytes[skipped_lead] == b'}' || bytes[skipped_lead] == b']')
            {
                skipped_lead += 1;
            }
            let mut i = skipped_lead;
            while i < bytes.len() {
                let b = bytes[i];
                if let Some(q) = in_q {
                    if b == b'\\' && i + 1 < bytes.len() {
                        i += 2;
                        continue;
                    }
                    if b == q {
                        in_q = None;
                    }
                } else {
                    match b {
                        b'"' | b'\'' => in_q = Some(b),
                        b'{' | b'[' => brace_depth += 1,
                        b'}' | b']' => {
                            brace_depth = brace_depth.saturating_sub(1);
                            while scope_stack.last().is_some_and(|(d, _)| *d > brace_depth) {
                                scope_stack.pop();
                            }
                        }
                        _ => {}
                    }
                }
                i += 1;
            }
        }
    }
}

/// Extracts an enclosing block/object key name if `trimmed` opens a nested block.
fn extract_block_header(lang: &str, trimmed: &str) -> Option<String> {
    let s = trimmed.strip_prefix("- ").unwrap_or(trimmed).trim();
    if lang == "hcl" && s.ends_with('{') && !s.contains('=') {
        let head = s.trim_end_matches('{').trim();
        let tok = head.split_whitespace().next()?;
        if matches!(
            tok,
            "resource" | "data" | "module" | "variable" | "output" | "locals" | "provider"
        ) {
            return None;
        }
        let clean = tok.trim_matches(|c| c == '"' || c == '\'');
        if !clean.is_empty()
            && clean
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'-')
        {
            return Some(clean.to_string());
        }
        return None;
    }
    if let Some((k, v)) = parse_kv_preserve_case(s)
        && (v.is_empty() || v == "{" || v == "[" || v == "|-" || v == ">")
    {
        return Some(k);
    }
    None
}

/// Parses a `key: val` or `key = val` line while preserving original key casing for
/// `camelCase`/`PascalCase` tokenization.
fn parse_kv_preserve_case(trimmed: &str) -> Option<(String, String)> {
    let (low_k, v) = parse_kv(trimmed)?;
    let s = trimmed.strip_prefix("- ").unwrap_or(trimmed).trim();
    let sep = s.find([':', '='])?;
    let raw_k = s[..sep]
        .trim()
        .trim_matches(|c| c == '"' || c == '\'')
        .trim();
    if raw_k.eq_ignore_ascii_case(&low_k) && !raw_k.is_empty() {
        Some((raw_k.to_string(), v))
    } else {
        Some((low_k, v))
    }
}

/// Splits `camelCase`, `PascalCase`, `snake_case`, and `kebab-case` into canonical `snake_case`.
pub(crate) fn canonical_snake(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len() + 6);
    let chars: Vec<char> = raw.chars().collect();
    for (i, &c) in chars.iter().enumerate() {
        if matches!(c, '_' | '-' | '.' | '/' | ' ') {
            if !out.is_empty() && !out.ends_with('_') {
                out.push('_');
            }
            continue;
        }
        if c.is_ascii_uppercase() {
            let prev_lower = i > 0 && chars[i - 1].is_ascii_lowercase();
            let next_lower = i + 1 < chars.len() && chars[i + 1].is_ascii_lowercase();
            let prev_upper = i > 0 && chars[i - 1].is_ascii_uppercase();
            if (prev_lower || (prev_upper && next_lower)) && !out.is_empty() && !out.ends_with('_')
            {
                out.push('_');
            }
            out.push(c.to_ascii_lowercase());
        } else if c.is_ascii_alphanumeric() {
            out.push(c.to_ascii_lowercase());
        }
    }
    out.trim_matches('_').to_string()
}

fn is_parameterized_expr(val: &str) -> bool {
    let low = val.to_ascii_lowercase();
    low.contains("${")
        || low.contains("{{")
        || low.contains("var.")
        || low.contains("local.")
        || low.contains("module.")
        || low.starts_with("!ref")
        || low.starts_with("!sub")
        || low.starts_with("!getatt")
        || low.contains("[parameters(")
        || low.contains("[variables(")
}

fn classify_scalar_polarity(val_raw: &str) -> ValPol {
    let unquoted = val_raw
        .trim()
        .trim_matches(|c| c == '"' || c == '\'')
        .trim();
    let low = unquoted.to_ascii_lowercase();
    match low.as_str() {
        "false" | "disabled" | "disable" | "off" | "no" | "none" | "never" => ValPol::False,
        "true" | "enabled" | "enable" | "on" | "yes" | "allow" | "all" | "any" => ValPol::True,
        "tls1_0" | "tls1_1" | "tlsv1" | "tlsv1.0" | "tlsv1.1" | "tls_1_0" | "tls_1_1" | "tls10"
        | "tls11" | "sslv3" | "ssl3" | "tlsv1_2016" | "1.0" | "1.1" => ValPol::WeakTls,
        "http-only" | "http_only" | "allow-all" | "allallowed" | "http" => ValPol::CleartextProto,
        "public"
        | "public-read"
        | "public-read-write"
        | "authenticated-read"
        | "allusers"
        | "allauthenticatedusers"
        | "everyone"
        | "blob"
        | "container"
        | "*" => ValPol::PublicAcl,
        _ => ValPol::Other,
    }
}

fn has_negation_token(s: &str) -> bool {
    s.split('_').any(|t| {
        matches!(
            t,
            "disable" | "disabled" | "no" | "skip" | "unencrypted" | "without"
        )
    })
}

/// Evaluates the 6 universal security-control polarity laws on `(effective_key, leaf, parent, pol)`.
fn evaluate_polarity_law(
    eff: &str,
    leaf: &str,
    parent: &str,
    pol: ValPol,
    val_raw: &str,
) -> Option<(&'static str, Option<&'static str>, &'static str)> {
    let (rule_id, reason) = evaluate_polarity_rule(eff, leaf, parent, pol, val_raw)?;
    let cwe = if rule_id == "MAPLE-IAC-012"
        && (reason.contains("protection")
            || reason.contains("metadata")
            || reason.contains("forwarding"))
    {
        Some("CWE-693")
    } else if reason.contains("CORS") {
        Some("CWE-942")
    } else {
        None
    };
    Some((rule_id, cwe, reason))
}

fn evaluate_polarity_rule(
    eff: &str,
    leaf: &str,
    parent: &str,
    pol: ValPol,
    val_raw: &str,
) -> Option<(&'static str, &'static str)> {
    let val_low = val_raw
        .trim()
        .trim_matches(|c| c == '"' || c == '\'')
        .to_ascii_lowercase();

    // Skip obviously non-security metadata / tag / display / UI keys.
    if matches!(
        parent,
        "tags" | "labels" | "metadata" | "annotations" | "outputs" | "parameters"
    ) || matches!(
        leaf,
        "name" | "description" | "title" | "summary" | "comment" | "id" | "version" | "type"
    ) {
        return None;
    }

    // -------------------------------------------------------------------------
    // Law P1: Encryption at Rest Explicitly Disabled (`MAPLE-IAC-003`, CWE-311)
    // -------------------------------------------------------------------------
    let is_transit_key = eff.contains("transit")
        || eff.contains("https")
        || eff.contains("tls")
        || eff.contains("ssl")
        || eff.contains("node_to_node");
    if !is_transit_key {
        let is_encrypt_ctrl = eff == "encrypted"
            || eff == "encryption_enabled"
            || eff == "enable_encryption"
            || eff == "storage_encrypted"
            || eff == "encrypt_at_rest"
            || eff == "at_rest_encryption_enabled"
            || eff == "disk_encryption_enabled"
            || eff == "volume_encryption_enabled"
            || eff == "sse_enabled"
            || eff == "kms_encryption_enabled"
            || eff == "infrastructure_encryption_enabled"
            || eff == "transparent_data_encryption_enabled"
            || eff == "server_side_encryption_enabled"
            || ((eff.contains("encrypt") || eff.contains("sse"))
                && matches!(leaf, "enabled" | "enable" | "status" | "state"));
        if is_encrypt_ctrl && !has_negation_token(eff) && pol == ValPol::False {
            return Some(("MAPLE-IAC-003", "encryption at rest explicitly disabled"));
        }
        if matches!(
            eff,
            "unencrypted" | "disable_encryption" | "skip_encryption" | "allow_unencrypted"
        ) && pol == ValPol::True
        {
            return Some(("MAPLE-IAC-003", "unencrypted storage explicitly enabled"));
        }
    }

    // -------------------------------------------------------------------------
    // Law P2: Transport Security / TLS / Cert Verification Downgraded (`006` / `009`)
    // -------------------------------------------------------------------------
    if matches!(
        eff,
        "verify_ssl"
            | "ssl_verify"
            | "validate_certs"
            | "verify_tls"
            | "tls_verify"
            | "verify_certificates"
    ) && pol == ValPol::False
    {
        return Some((
            "MAPLE-IAC-009",
            "TLS certificate verification explicitly disabled",
        ));
    }
    if matches!(
        eff,
        "insecure_skip_verify"
            | "skip_tls_verify"
            | "disable_tls_verify"
            | "ignore_ssl_errors"
            | "insecure_skip_tls_verify"
    ) && pol == ValPol::True
    {
        return Some((
            "MAPLE-IAC-009",
            "TLS certificate verification explicitly bypassed",
        ));
    }
    let is_tls_ctrl = matches!(
        eff,
        "https_only"
            | "enable_https_traffic_only"
            | "https_traffic_only"
            | "supports_https_traffic_only"
            | "ssl_enforcement_enabled"
            | "require_ssl"
            | "enforce_ssl"
            | "enforce_https"
            | "transit_encryption_enabled"
            | "in_transit_encryption_enabled"
            | "encrypt_in_transit"
            | "node_to_node_encryption_enabled"
            | "tls_enabled"
            | "ssl_enabled"
            | "enable_tls"
            | "enable_ssl"
            | "require_tls"
            | "force_ssl"
            | "redirect_http_to_https"
    ) || ((eff.contains("transit_encrypt")
        || eff.contains("node_to_node_encrypt"))
        && matches!(leaf, "enabled" | "enable" | "status"));
    if is_tls_ctrl && !has_negation_token(eff) && pol == ValPol::False {
        return Some((
            "MAPLE-IAC-006",
            "TLS/HTTPS transport protection explicitly disabled",
        ));
    }
    if (eff.contains("tls")
        || eff.contains("ssl")
        || eff.contains("protocol_version")
        || eff == "security_policy")
        && pol == ValPol::WeakTls
    {
        return Some((
            "MAPLE-IAC-006",
            "deprecated TLS/SSL protocol version configured",
        ));
    }
    if matches!(
        eff,
        "viewer_protocol_policy" | "origin_protocol_policy" | "ftps_state" | "http_protocol_policy"
    ) && pol == ValPol::CleartextProto
    {
        return Some((
            "MAPLE-IAC-006",
            "cleartext HTTP/FTP transport protocol permitted",
        ));
    }

    // -------------------------------------------------------------------------
    // Law P3: Public / Anonymous Exposure Explicitly Enabled (`MAPLE-IAC-004`, CWE-668)
    // -------------------------------------------------------------------------
    let is_public_exposure_key = matches!(
        eff,
        "publicly_accessible"
            | "public_network_access"
            | "public_network_access_enabled"
            | "allow_blob_public_access"
            | "allow_nested_items_to_be_public"
            | "public_access"
            | "public_access_enabled"
            | "enable_public_access"
            | "allow_public_access"
            | "endpoint_public_access"
            | "is_public"
            | "associate_public_ip_address"
            | "assign_public_ip"
            | "anonymous_access"
            | "allow_anonymous"
            | "allow_anonymous_access"
            | "enable_anonymous_access"
            | "allow_unauthenticated"
            | "unauthenticated_access"
            | "allow_public_read"
    );
    if is_public_exposure_key && matches!(pol, ValPol::True | ValPol::PublicAcl) {
        return Some((
            "MAPLE-IAC-004",
            "public or anonymous network access explicitly enabled",
        ));
    }
    if matches!(
        eff,
        "acl" | "access_control" | "canned_acl" | "public_access_type"
    ) && pol == ValPol::PublicAcl
    {
        return Some(("MAPLE-IAC-004", "public ACL explicitly granted"));
    }
    if matches!(
        eff,
        "allowed_origins" | "allow_origin" | "cors_allowed_origins"
    ) && val_low == "*"
    {
        return Some((
            "MAPLE-IAC-004",
            "wildcard CORS origin `*` explicitly permitted",
        ));
    }
    if matches!(
        eff,
        "block_public_acls"
            | "block_public_policy"
            | "ignore_public_acls"
            | "restrict_public_buckets"
            | "enable_private_endpoint"
            | "enable_private_nodes"
            | "private_cluster_enabled"
    ) && pol == ValPol::False
    {
        return Some((
            "MAPLE-IAC-004",
            "public access block or private isolation explicitly disabled",
        ));
    }

    // -------------------------------------------------------------------------
    // Law P4: Audit Logging / Monitoring / Alerts Explicitly Disabled (`MAPLE-IAC-010`, CWE-778)
    // -------------------------------------------------------------------------
    let is_log_ctrl = matches!(
        eff,
        "enable_logging"
            | "logging_enabled"
            | "audit_logging"
            | "audit_logging_enabled"
            | "audit_log_enabled"
            | "enable_audit_log"
            | "enable_audit_logging"
            | "access_logging"
            | "access_logging_enabled"
            | "access_logs_enabled"
            | "enable_access_logs"
            | "flow_logs_enabled"
            | "enable_flow_logs"
            | "enable_vpc_flow_logs"
            | "enable_log_file_validation"
            | "log_file_validation_enabled"
            | "is_multi_region_trail"
            | "include_global_service_events"
            | "enable_monitoring"
            | "monitoring_enabled"
            | "detailed_monitoring"
            | "enhanced_monitoring"
            | "query_logging_enabled"
            | "slow_log_enabled"
            | "general_log_enabled"
            | "diagnostic_logs_enabled"
            | "enable_diagnostics"
            | "threat_detection_enabled"
            | "email_account_admins"
            | "enable_guardduty"
            | "enable_security_hub"
            | "is_logging"
            | "record_all_supported"
    ) || ((eff.contains("logging")
        || eff.contains("audit")
        || eff.contains("access_log")
        || eff.contains("flow_log")
        || eff.contains("monitoring")
        || eff.contains("cloudtrail")
        || eff.contains("threat_detection")
        || eff.contains("security_alert"))
        && matches!(leaf, "enabled" | "enable" | "status" | "state"));
    if is_log_ctrl && !has_negation_token(eff) && pol == ValPol::False {
        return Some((
            "MAPLE-IAC-010",
            "audit logging or security monitoring explicitly disabled",
        ));
    }
    if matches!(
        eff,
        "disable_logging" | "disable_audit_log" | "disable_monitoring" | "skip_logging"
    ) && pol == ValPol::True
    {
        return Some(("MAPLE-IAC-010", "logging or monitoring explicitly disabled"));
    }

    // -------------------------------------------------------------------------
    // Law P5: Key Rotation Explicitly Disabled (`MAPLE-IAC-008`, CWE-326)
    // -------------------------------------------------------------------------
    if matches!(
        eff,
        "enable_key_rotation"
            | "key_rotation_enabled"
            | "automatic_key_rotation"
            | "auto_rotate"
            | "rotation_enabled"
    ) && pol == ValPol::False
    {
        return Some((
            "MAPLE-IAC-008",
            "automatic key rotation explicitly disabled",
        ));
    }

    // -------------------------------------------------------------------------
    // Law P6: Container Privilege / RBAC / Auth Hardening Weakened (`002` / `005` / `012`)
    // -------------------------------------------------------------------------
    if matches!(
        eff,
        "privileged"
            | "allow_privilege_escalation"
            | "host_network"
            | "host_pid"
            | "host_ipc"
            | "host_uts"
            | "run_as_root"
            | "permit_root_login"
            | "allow_root_login"
            | "enable_root_login"
    ) && pol == ValPol::True
    {
        return Some((
            "MAPLE-IAC-002",
            "privileged execution or host namespace explicitly enabled",
        ));
    }
    if matches!(eff, "read_only_root_filesystem" | "run_as_non_root") && pol == ValPol::False {
        return Some((
            "MAPLE-IAC-002",
            "container root/filesystem isolation explicitly disabled",
        ));
    }
    if matches!(eff, "enable_legacy_abac" | "legacy_abac" | "anonymous_auth") && pol == ValPol::True
    {
        return Some((
            "MAPLE-IAC-005",
            "legacy ABAC or anonymous control-plane auth enabled",
        ));
    }
    if (matches!(eff, "enable_rbac" | "rbac_enabled")
        || (eff.contains("rbac") || eff.contains("role_based_access_control"))
            && matches!(leaf, "enabled" | "enable" | "status"))
        && pol == ValPol::False
    {
        return Some(("MAPLE-IAC-005", "RBAC authorization explicitly disabled"));
    }
    if (eff == "http_tokens" && val_low == "optional")
        || (eff == "image_tag_mutability" && val_low == "mutable")
        || (matches!(
            eff,
            "can_ip_forward" | "ip_forwarding" | "enable_ip_forwarding"
        ) && pol == ValPol::True)
    {
        return Some((
            "MAPLE-IAC-012",
            "weak cloud metadata, IP forwarding, or mutable image-tag setting",
        ));
    }
    let is_auth_ctrl = matches!(
        eff,
        "disable_password_authentication"
            | "local_auth_disabled"
            | "disable_local_auth"
            | "mfa_enabled"
            | "require_mfa"
            | "mfa_delete"
            | "require_auth"
            | "auth_enabled"
            | "authentication_enabled"
            | "iam_database_authentication_enabled"
            | "enable_iam_auth"
            | "require_lowercase_characters"
            | "require_uppercase_characters"
            | "require_numbers"
            | "require_symbols"
    );
    if is_auth_ctrl && pol == ValPol::False {
        return Some((
            "MAPLE-IAC-012",
            "authentication control explicitly disabled",
        ));
    }
    let is_protection_ctrl = matches!(
        eff,
        "enable_shielded_nodes"
            | "enable_secure_boot"
            | "enable_vtpm"
            | "enable_integrity_monitoring"
            | "enable_binary_authorization"
            | "enable_network_policy"
            | "enable_pod_security_policy"
            | "scan_on_push"
            | "vulnerability_scanning_enabled"
            | "deletion_protection"
            | "deletion_protection_enabled"
            | "termination_protection"
            | "point_in_time_recovery_enabled"
            | "versioning_enabled"
            | "backup_enabled"
            | "enable_backup"
            | "waf_enabled"
            | "enable_waf"
            | "auto_upgrade"
            | "auto_repair"
            | "enforce_imdsv2"
    ) || ((eff.contains("versioning")
        || eff.contains("point_in_time_recovery")
        || eff.contains("binary_authorization")
        || eff.contains("network_policy")
        || eff.contains("pod_security_policy")
        || eff.contains("shielded_instance")
        || eff.contains("waf"))
        && matches!(leaf, "enabled" | "enable" | "status"));
    if is_protection_ctrl && pol == ValPol::False {
        return Some((
            "MAPLE-IAC-012",
            "cloud or container protection mechanism explicitly disabled",
        ));
    }
    if matches!(
        eff,
        "disable_auth"
            | "disable_authentication"
            | "skip_auth"
            | "bypass_auth"
            | "allow_password_authentication"
            | "enable_password_authentication"
    ) && pol == ValPol::True
    {
        return Some(("MAPLE-IAC-012", "authentication weakened or bypassed"));
    }

    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::iac_vm::evaluate_declarative_world;

    #[test]
    fn canonical_snake_handles_camel_pascal_kebab_and_snake() {
        assert_eq!(canonical_snake("StorageEncrypted"), "storage_encrypted");
        assert_eq!(
            canonical_snake("publicNetworkAccess"),
            "public_network_access"
        );
        assert_eq!(
            canonical_snake("enable-key-rotation"),
            "enable_key_rotation"
        );
        assert_eq!(canonical_snake("minTLSVersion"), "min_tls_version");
        assert_eq!(
            canonical_snake("readOnlyRootFilesystem"),
            "read_only_root_filesystem"
        );
    }

    #[test]
    fn polarity_lattice_catches_explicit_anti_controls_across_hcl_yaml_json_with_zero_fp() {
        let hcl_bad = r#"
resource "cloud_db" "main" {
  storage_encrypted = false
  publicly_accessible = true
  enable_key_rotation = false
  logging {
    enabled = false
  }
  point_in_time_recovery {
    enabled = false
  }
}
"#;
        let hcl_good = r#"
resource "cloud_db" "main" {
  storage_encrypted = true
  publicly_accessible = false
  enable_key_rotation = true
  logging {
    enabled = true
  }
  point_in_time_recovery {
    enabled = true
  }
}
"#;
        let bf = evaluate_declarative_world("hcl", hcl_bad);
        let rules: Vec<&str> = bf.iter().map(|f| f.rule_id).collect();
        assert!(rules.contains(&"MAPLE-IAC-003"), "expected 003: {rules:?}");
        assert!(rules.contains(&"MAPLE-IAC-004"), "expected 004: {rules:?}");
        assert!(rules.contains(&"MAPLE-IAC-008"), "expected 008: {rules:?}");
        assert!(rules.contains(&"MAPLE-IAC-010"), "expected 010: {rules:?}");
        assert!(rules.contains(&"MAPLE-IAC-012"), "expected 012: {rules:?}");
        assert!(
            evaluate_declarative_world("hcl", hcl_good).is_empty(),
            "hardened HCL must produce 0 findings"
        );

        let arm_bad = r#"{
  "$schema": "https://schema.management.azure.com/schemas/2019-04-01/deploymentTemplate.json#",
  "resources": [{
    "type": "Microsoft.Storage/storageAccounts",
    "properties": {
      "supportsHttpsTrafficOnly": false,
      "minimumTlsVersion": "TLS1_0",
      "allowBlobPublicAccess": true
    }
  }]
}"#;
        let arm_good = r#"{
  "$schema": "https://schema.management.azure.com/schemas/2019-04-01/deploymentTemplate.json#",
  "resources": [{
    "type": "Microsoft.Storage/storageAccounts",
    "properties": {
      "supportsHttpsTrafficOnly": true,
      "minimumTlsVersion": "TLS1_2",
      "allowBlobPublicAccess": false
    }
  }]
}"#;
        let ab: Vec<&str> = evaluate_declarative_world("json", arm_bad)
            .into_iter()
            .map(|f| f.rule_id)
            .collect();
        assert!(ab.contains(&"MAPLE-IAC-006") && ab.contains(&"MAPLE-IAC-004"));
        assert!(evaluate_declarative_world("json", arm_good).is_empty());

        let cfn_yaml_bad = "AWSTemplateFormatVersion: '2010-09-09'\nResources:\n  Trail:\n    Type: AWS::CloudTrail::Trail\n    Properties:\n      IsLogging: false\n      EnableLogFileValidation: false\n";
        let cfn_yaml_good = "AWSTemplateFormatVersion: '2010-09-09'\nResources:\n  Trail:\n    Type: AWS::CloudTrail::Trail\n    Properties:\n      IsLogging: true\n      EnableLogFileValidation: true\n";
        let cb: Vec<&str> = evaluate_declarative_world("yaml", cfn_yaml_bad)
            .into_iter()
            .map(|f| f.rule_id)
            .collect();
        assert!(cb.contains(&"MAPLE-IAC-010"));
        assert!(evaluate_declarative_world("yaml", cfn_yaml_good).is_empty());

        // Non-IaC app JSON must be completely ignored.
        let pkg_json = r#"{"name": "app", "encrypted": false, "logging": false}"#;
        assert!(evaluate_declarative_world("json", pkg_json).is_empty());
    }
}
