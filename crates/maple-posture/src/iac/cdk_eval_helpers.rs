//! Encryption, TLS, and property-predicate helpers for AWS CDK v2 evaluation.

use super::helpers::{
    canon_key, get_prop, is_deprecated_tls_token, is_secret_key_name, push_finding,
};
use super::{IacFinding, PropVal, ResourceNode};

pub(super) fn eval_cdk_009_encryption(
    res: &ResourceNode,
    short_kind: &str,
    full_lower: &str,
    findings: &mut Vec<IacFinding>,
) {
    match short_kind {
        "Volume" | "CfnVolume" | "FileSystem" => {
            let enc = get_prop(&res.properties, "encrypted").and_then(PropVal::as_bool);
            let has_key = get_prop(&res.properties, "encryptionKey").is_some()
                || get_prop(&res.properties, "kmsKey").is_some();
            if enc == Some(false) || (enc.is_none() && !has_key) {
                push_finding(
                    findings,
                    "MAPLE-CDK-009",
                    None,
                    res,
                    None,
                    format!(
                        "{} '{}' does not enable encryption at rest",
                        res.kind, res.name
                    ),
                );
            }
        }
        "Queue" => {
            let enc = get_prop(&res.properties, "encryption").and_then(PropVal::as_str);
            let has_key = get_prop(&res.properties, "encryptionMasterKey").is_some();
            let unenc = enc.is_some_and(|s| s.to_ascii_uppercase().contains("UNENCRYPTED"));
            if unenc || (enc.is_none() && !has_key) {
                push_finding(
                    findings,
                    "MAPLE-CDK-009",
                    None,
                    res,
                    None,
                    format!("SQS Queue '{}' is unencrypted", res.name),
                );
            }
        }
        "Topic" => {
            if get_prop(&res.properties, "masterKey").is_none() {
                push_finding(
                    findings,
                    "MAPLE-CDK-009",
                    None,
                    res,
                    None,
                    format!(
                        "SNS Topic '{}' is not encrypted with a KMS masterKey",
                        res.name
                    ),
                );
            }
        }
        "Stream" => {
            let enc = get_prop(&res.properties, "encryption").and_then(PropVal::as_str);
            let has_key = get_prop(&res.properties, "encryptionKey").is_some();
            let unenc = enc.is_some_and(|s| s.to_ascii_uppercase().contains("UNENCRYPTED"));
            if unenc || (enc.is_none() && !has_key) {
                push_finding(
                    findings,
                    "MAPLE-CDK-009",
                    None,
                    res,
                    None,
                    format!("Kinesis Stream '{}' is unencrypted", res.name),
                );
            }
        }
        "Table" | "TableV2" => {
            let enc = get_prop(&res.properties, "encryption").and_then(PropVal::as_str);
            let has_key = get_prop(&res.properties, "encryptionKey").is_some();
            let sse_disabled = get_prop(&res.properties, "sseSpecification")
                .and_then(PropVal::as_map)
                .and_then(|m| get_prop(m, "sseEnabled"))
                .and_then(PropVal::as_bool)
                == Some(false);
            let unenc = enc.is_some_and(|s| s.to_ascii_uppercase().contains("UNENCRYPTED"));
            let enc_default = enc.is_some_and(|s| {
                let u = s.to_ascii_uppercase();
                u == "DEFAULT" || u.ends_with(".DEFAULT")
            });
            let pitr_enabled = get_prop(&res.properties, "pointInTimeRecovery")
                .and_then(PropVal::as_bool)
                == Some(true)
                || get_prop(&res.properties, "pointInTimeRecoverySpecification")
                    .and_then(PropVal::as_map)
                    .and_then(|m| get_prop(m, "pointInTimeRecoveryEnabled"))
                    .and_then(PropVal::as_bool)
                    == Some(true);
            let default_without_cmk_or_pitr = enc_default && !has_key && !pitr_enabled;
            if unenc || sse_disabled || default_without_cmk_or_pitr || (enc.is_none() && !has_key) {
                push_finding(
                    findings,
                    "MAPLE-CDK-009",
                    None,
                    res,
                    None,
                    format!(
                        "DynamoDB Table '{}' lacks explicit CMK/managed encryption configuration",
                        res.name
                    ),
                );
            }
        }
        "Domain" => {
            let at_rest_off = get_prop(&res.properties, "encryptionAtRest")
                .and_then(PropVal::as_map)
                .and_then(|m| get_prop(m, "enabled"))
                .and_then(PropVal::as_bool)
                == Some(false);
            let node_to_node_off = get_prop(&res.properties, "nodeToNodeEncryption")
                .and_then(PropVal::as_bool)
                == Some(false);
            let missing_enc = get_prop(&res.properties, "encryptionAtRest").is_none();
            if at_rest_off || node_to_node_off || missing_enc {
                push_finding(
                    findings,
                    "MAPLE-CDK-009",
                    None,
                    res,
                    None,
                    format!(
                        "OpenSearch Domain '{}' lacks encryption at rest/in transit",
                        res.name
                    ),
                );
            }
        }
        "Cluster" if full_lower.contains("redshift") => {
            let enc = get_prop(&res.properties, "encrypted").and_then(PropVal::as_bool);
            let has_key = get_prop(&res.properties, "encryptionKey").is_some();
            if enc == Some(false) || (enc.is_none() && !has_key) {
                push_finding(
                    findings,
                    "MAPLE-CDK-009",
                    None,
                    res,
                    None,
                    format!("Redshift Cluster '{}' is unencrypted", res.name),
                );
            }
        }
        "CfnCluster" => {
            let enc = get_prop(&res.properties, "encrypted").and_then(PropVal::as_bool);
            let has_key = get_prop(&res.properties, "kmsKeyId").is_some()
                || get_prop(&res.properties, "encryptionKey").is_some();
            let is_redshift = full_lower.contains("redshift")
                || get_prop(&res.properties, "clusterType").is_some()
                || get_prop(&res.properties, "masterUsername").is_some()
                || get_prop(&res.properties, "nodeType").is_some();
            if enc == Some(false) || (is_redshift && enc.is_none() && !has_key) {
                push_finding(
                    findings,
                    "MAPLE-CDK-009",
                    None,
                    res,
                    None,
                    format!("Redshift CfnCluster '{}' is unencrypted", res.name),
                );
            }
        }
        "LogGroup" | "CfnLogGroup" => {
            let has_key = get_prop(&res.properties, "encryptionKey").is_some()
                || get_prop(&res.properties, "kmsKeyId").is_some();
            if !has_key {
                push_finding(
                    findings,
                    "MAPLE-CDK-009",
                    None,
                    res,
                    None,
                    format!(
                        "CloudWatch LogGroup '{}' is not encrypted with a KMS key",
                        res.name
                    ),
                );
            }
        }
        "CfnReplicationGroup" | "CfnCacheCluster" => {
            let at_rest =
                get_prop(&res.properties, "atRestEncryptionEnabled").and_then(PropVal::as_bool);
            let transit =
                get_prop(&res.properties, "transitEncryptionEnabled").and_then(PropVal::as_bool);
            if at_rest == Some(false)
                || transit == Some(false)
                || (at_rest.is_none() && transit.is_none())
            {
                push_finding(
                    findings,
                    "MAPLE-CDK-009",
                    None,
                    res,
                    None,
                    format!(
                        "ElastiCache '{}' lacks at-rest or in-transit encryption",
                        res.name
                    ),
                );
            }
        }
        _ => {}
    }
}

pub(super) fn eval_cdk_012_tls(
    res: &ResourceNode,
    short_kind: &str,
    findings: &mut Vec<IacFinding>,
) {
    // Scan construct properties recursively for deprecated TLS versions or ALLOW_ALL viewer policies.
    if let Some(bad) = find_deprecated_tls_in_props(&res.properties) {
        push_finding(
            findings,
            "MAPLE-CDK-012",
            None,
            res,
            None,
            format!(
                "{} '{}' uses plaintext HTTP or deprecated TLS policy ({bad})",
                res.kind, res.name
            ),
        );
    }

    if get_prop(&res.properties, "enforceHttps").and_then(PropVal::as_bool) == Some(false) {
        push_finding(
            findings,
            "MAPLE-CDK-012",
            None,
            res,
            None,
            format!("{} '{}' disables enforceHttps", res.kind, res.name),
        );
    }

    // ApplicationListener construct or `lb.addListener(...)` mutator using HTTP without redirect.
    if short_kind == "ApplicationListener" && listener_uses_unredirected_http(&res.properties) {
        push_finding(
            findings,
            "MAPLE-CDK-012",
            None,
            res,
            None,
            format!("Load balancer listener '{}' uses plaintext HTTP", res.name),
        );
    }

    for m in &res.mutation_calls {
        if canon_key(&m.method) == "addlistener" {
            let opts = m
                .args
                .get(1)
                .and_then(PropVal::as_map)
                .or_else(|| m.args.first().and_then(PropVal::as_map));
            let props_slice = opts.unwrap_or(&m.kwargs);
            if let Some(bad) = find_deprecated_tls_in_props(props_slice) {
                push_finding(
                    findings,
                    "MAPLE-CDK-012",
                    None,
                    res,
                    Some((m.byte_span, m.line)),
                    format!(
                        "Listener on '{}' uses deprecated TLS policy ({bad})",
                        res.name
                    ),
                );
            } else if listener_uses_unredirected_http(props_slice) {
                push_finding(
                    findings,
                    "MAPLE-CDK-012",
                    None,
                    res,
                    Some((m.byte_span, m.line)),
                    format!(
                        "Listener on '{}' serves plaintext HTTP without HTTPS redirect",
                        res.name
                    ),
                );
            }
        }
    }
}

pub(super) fn block_devices_has_unencrypted_ebs(val: &PropVal) -> bool {
    match val {
        PropVal::Map(entries) => {
            if get_prop(entries, "encrypted").and_then(PropVal::as_bool) == Some(false) {
                return true;
            }
            entries
                .iter()
                .any(|(_, v)| block_devices_has_unencrypted_ebs(v))
        }
        PropVal::List(items) => items.iter().any(block_devices_has_unencrypted_ebs),
        PropVal::Ident(s) | PropVal::Str(s) => {
            let lower = s.to_ascii_lowercase().replace(' ', "");
            lower.contains("encrypted:false") || lower.contains("encrypted=false")
        }
        _ => false,
    }
}

pub(super) fn find_deprecated_tls_in_props(props: &[(String, PropVal)]) -> Option<String> {
    for (k, v) in props {
        let kc = canon_key(k);
        if matches!(
            kc.as_str(),
            "viewerprotocolpolicy"
                | "minimumprotocolversion"
                | "securitypolicy"
                | "tlssecuritypolicy"
                | "sslpolicy"
                | "mintlsversion"
                | "minimumtlsversion"
                | "minimaltlsversion"
                | "tlsversion"
        ) {
            let s = v.to_summary_string();
            if is_deprecated_tls_token(&s) {
                return Some(s);
            }
        }
        if matches!(
            kc.as_str(),
            "requiressl"
                | "sslenforcementenabled"
                | "enforcehttps"
                | "httpsonly"
                | "enablehttpstrafficonly"
                | "httpstrafficonlyenabled"
                | "supportshttpstrafficonly"
        ) && (v.as_bool() == Some(false)
            || v.as_str()
                .is_some_and(|s| s.trim().eq_ignore_ascii_case("disabled")))
        {
            return Some(format!("{k}={}", v.to_summary_string()));
        }
        if kc == "sslenforcement"
            && v.as_str()
                .is_some_and(|s| s.trim().eq_ignore_ascii_case("disabled"))
        {
            return Some(format!("{k}=Disabled"));
        }
        match v {
            PropVal::Map(sub) => {
                if let Some(found) = find_deprecated_tls_in_props(sub) {
                    return Some(found);
                }
            }
            PropVal::List(items) => {
                for item in items {
                    if let Some(sub) = item.as_map()
                        && let Some(found) = find_deprecated_tls_in_props(sub)
                    {
                        return Some(found);
                    }
                }
            }
            _ => {}
        }
    }
    None
}

fn listener_uses_unredirected_http(props: &[(String, PropVal)]) -> bool {
    let proto = get_prop(props, "protocol")
        .and_then(PropVal::as_str)
        .map(|s| s.to_ascii_uppercase());
    let port = get_prop(props, "port").and_then(PropVal::as_i64);

    let is_http = proto
        .as_deref()
        .is_some_and(|p| p == "HTTP" || p.ends_with(".HTTP"))
        || (port == Some(80) && proto.as_deref().is_none_or(|p| !p.contains("HTTPS")));

    if !is_http {
        return false;
    }

    // Safe if defaultAction redirects to HTTPS.
    let redirects = get_prop(props, "defaultAction")
        .map(PropVal::to_summary_string)
        .is_some_and(|s| {
            let u = s.to_ascii_uppercase();
            u.contains("REDIRECT") && u.contains("HTTPS")
        });
    !redirects
}

pub(super) fn check_cdk_env_secrets(
    res: &ResourceNode,
    env_map: &[(String, PropVal)],
    span_override: Option<((usize, usize), usize)>,
    findings: &mut Vec<IacFinding>,
) {
    for (k, v) in env_map {
        if is_secret_key_name(k)
            && let Some(lit) = v.is_literal_str()
            && !lit.trim().is_empty()
        {
            push_finding(
                findings,
                "MAPLE-CDK-008",
                None,
                res,
                span_override,
                format!(
                    "Hardcoded secret in '{}' environment variable '{k}'",
                    res.name
                ),
            );
        }
    }
}

pub(super) fn is_cdk_block_public_access_all(val: Option<&PropVal>) -> bool {
    let Some(v) = val else {
        return false;
    };
    let s = v.to_summary_string().to_ascii_uppercase();
    if s.contains("BLOCK_ALL") {
        return true;
    }
    if let Some(map) = v.as_map() {
        return get_prop(map, "blockPublicAcls").and_then(PropVal::as_bool) == Some(true)
            && get_prop(map, "blockPublicPolicy").and_then(PropVal::as_bool) == Some(true)
            && get_prop(map, "ignorePublicAcls").and_then(PropVal::as_bool) == Some(true)
            && get_prop(map, "restrictPublicBuckets").and_then(PropVal::as_bool) == Some(true);
    }
    false
}

pub(super) fn is_open_internet_peer(peer: &str) -> bool {
    let c = canon_key(peer);
    c.contains("anyipv4")
        || c.contains("anyipv6")
        || peer.contains("0.0.0.0/0")
        || peer.contains("::/0")
}

pub(super) fn is_only_web_port_80_or_443(port: &str) -> bool {
    let c = canon_key(port);
    if c.contains("alltraffic")
        || c.contains("alltcp")
        || c.contains("alludp")
        || c.contains("allicmp")
        || c.contains("tcprange")
        || c.contains("udprange")
    {
        return false;
    }
    // Extract digits inside `Port.tcp(443)` or `Port.tcp(80)`
    if let Some(lp) = port.find('(')
        && let Some(rp) = port[lp + 1..].find(')')
    {
        let inner = port[lp + 1..lp + 1 + rp].trim();
        if let Ok(p) = inner.parse::<u16>() {
            return p == 80 || p == 443;
        }
    }
    // Also handle Python kwarg summary `{__callee__: ec2.Port.tcp, port: 443}`
    if let Some(idx) = port.find("port:") {
        let rest = port[idx + 5..].trim();
        let num_str: String = rest.chars().take_while(char::is_ascii_digit).collect();
        if let Ok(p) = num_str.parse::<u16>() {
            return p == 80 || p == 443;
        }
    }
    false
}

pub(super) fn prop_contains_wildcard(val: Option<&PropVal>) -> bool {
    let Some(v) = val else {
        return false;
    };
    match v {
        PropVal::Str(s) | PropVal::Ident(s) => {
            let t = s.trim();
            t == "*" || t == "*:*"
        }
        PropVal::List(items) => items.iter().any(|i| prop_contains_wildcard(Some(i))),
        _ => false,
    }
}

pub(super) fn prop_contains_any_principal(val: &PropVal) -> bool {
    let s = val.to_summary_string();
    let c = canon_key(&s);
    c.contains("anyprincipal")
        || c.contains("starprincipal")
        || s.trim() == "\"*\""
        || s.trim() == "*"
}

pub(super) fn is_overly_permissive_managed_policy(name: &str) -> bool {
    let u = name.to_ascii_uppercase();
    u.contains("ADMINISTRATORACCESS")
        || u.contains("POWERUSERACCESS")
        || u.contains("IAMFULLACCESS")
}

pub(super) fn is_auth_type_none(s: &str) -> bool {
    let u = s.trim().trim_matches('"').to_ascii_uppercase();
    u == "NONE" || u.ends_with(".NONE")
}
