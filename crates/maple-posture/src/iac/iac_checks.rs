//! Shared declarative IaC security checks (ingress, encryption, logging, IAM, IMDSv1).

use super::cdk_eval_helpers::prop_contains_wildcard;
use super::helpers::{canon_key, get_all_props, get_prop, parse_embedded_json, push_finding};
use super::{IacFinding, PropVal, ResourceNode};

// =============================================================================
// Rule Evaluator 3: Declarative IaC — Terraform HCL, Kubernetes YAML,
// CloudFormation YAML/JSON, Azure ARM JSON, Docker Compose YAML, Ansible YAML,
// GitHub Actions YAML (MAPLE-IAC-001 .. MAPLE-IAC-012)
// =============================================================================

const SENSITIVE_INGRESS_PORTS: &[i64] = &[
    20, 21, 22, 23, 135, 137, 138, 139, 445, 1433, 1434, 1521, 2375, 2376, 3306, 3389, 5432, 5601,
    5900, 5984, 6379, 6443, 9200, 9300, 11211, 27017,
];

const SENSITIVE_UDP_PORTS: &[i64] = &[137, 138, 1434, 11211];

pub(super) fn sensitive_ports_for_protocol(proto: &str) -> Option<&'static [i64]> {
    let lower = proto.trim().to_ascii_lowercase();
    if matches!(lower.as_str(), "icmp" | "icmpv6" | "1" | "58") {
        return None;
    }
    if matches!(lower.as_str(), "udp" | "17") {
        return Some(SENSITIVE_UDP_PORTS);
    }
    Some(SENSITIVE_INGRESS_PORTS)
}

pub(super) fn find_explicit_encryption_disabled(
    props: &[(String, PropVal)],
    include_arm_infra: bool,
) -> Option<String> {
    for (k, v) in props {
        let kc = canon_key(k);
        if (matches!(
            kc.as_str(),
            "encrypted"
                | "storageencrypted"
                | "atrestencryptionenabled"
                | "transitencryptionenabled"
                | "sseenabled"
                | "sqsmanagedsseenabled"
                | "diskencryptionenabled"
                | "encryptionenabled"
                | "enableencryption"
        ) || (include_arm_infra && kc == "infrastructureencryptionenabled"))
            && v.as_bool() == Some(false)
        {
            return Some(format!("{k}=false"));
        }
        if kc == "encryptiontype"
            && v.as_str()
                .is_some_and(|s| s.trim().eq_ignore_ascii_case("none"))
        {
            return Some(format!("{k}=NONE"));
        }
        if kc == "tdestatus"
            && v.as_str()
                .is_some_and(|s| s.trim().eq_ignore_ascii_case("disabled"))
        {
            return Some(format!("{k}=Disabled"));
        }
        if matches!(
            kc.as_str(),
            "nodetonodeencryption"
                | "nodetonodeencryptionoptions"
                | "encryptatrest"
                | "encryptionatrestoptions"
                | "encryptionatrest"
                | "serversideencryption"
                | "ssespecification"
                | "encryption"
                | "encryptionsettings"
                | "encryptionconfiguration"
                | "encryptionoptions"
        ) && let Some(sub) = v.as_map()
            && map_contains_enabled_false(sub)
        {
            return Some(format!("{k}.enabled=false"));
        }
        match v {
            PropVal::Map(sub) => {
                if let Some(found) = find_explicit_encryption_disabled(sub, include_arm_infra) {
                    return Some(found);
                }
            }
            PropVal::List(items) => {
                for item in items {
                    if let Some(sub) = item.as_map()
                        && let Some(found) =
                            find_explicit_encryption_disabled(sub, include_arm_infra)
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

fn map_contains_enabled_false(map: &[(String, PropVal)]) -> bool {
    for (k, v) in map {
        if canon_key(k) == "enabled" && v.as_bool() == Some(false) {
            return true;
        }
        if let Some(sub) = v.as_map()
            && map_contains_enabled_false(sub)
        {
            return true;
        }
    }
    false
}

pub(super) fn check_audit_logging_disabled(res: &ResourceNode, findings: &mut Vec<IacFinding>) {
    let kind = res.kind.as_str();
    let kind_lower = kind.to_ascii_lowercase();

    // 1. AWS CloudTrail explicitly disabled controls (Terraform & CloudFormation)
    if kind == "aws_cloudtrail" || kind == "AWS::CloudTrail::Trail" {
        for (prop_key, label) in [
            ("enable_log_file_validation", "log file validation"),
            ("is_multi_region_trail", "multi-region trail capture"),
            ("include_global_service_events", "global service events"),
            ("is_logging", "trail logging"),
        ] {
            if get_prop(&res.properties, prop_key).and_then(PropVal::as_bool) == Some(false) {
                push_finding(
                    findings,
                    "MAPLE-IAC-010",
                    None,
                    res,
                    None,
                    format!(
                        "CloudTrail '{}' ({kind}) explicitly disables {label} ({prop_key} = false)",
                        res.name
                    ),
                );
            }
        }
    }

    // 2. Azure auditing / security alert / threat detection resources with state = "Disabled"
    if kind_lower.contains("auditing_policy")
        || kind_lower.contains("auditingsettings")
        || kind_lower.contains("security_alert_policy")
        || kind_lower.contains("securityalertpolicies")
        || kind_lower.contains("threat_detection_policy")
        || kind_lower.contains("threatdetectionpolicies")
    {
        let disabled_state = get_prop(&res.properties, "state")
            .and_then(PropVal::as_str)
            .is_some_and(|s| s.trim().eq_ignore_ascii_case("disabled"));
        let disabled_bool =
            get_prop(&res.properties, "enabled").and_then(PropVal::as_bool) == Some(false);
        if disabled_state || disabled_bool {
            push_finding(
                findings,
                "MAPLE-IAC-010",
                None,
                res,
                None,
                format!(
                    "Audit/security alert policy '{}' ({kind}) is explicitly disabled",
                    res.name
                ),
            );
        }
    }

    // 3. Postgres configuration resource explicitly setting `log_connections = "off"`
    if (kind_lower.contains("postgresql") && kind_lower.contains("configuration"))
        && get_prop(&res.properties, "name")
            .and_then(PropVal::as_str)
            .is_some_and(|n| n.trim().eq_ignore_ascii_case("log_connections"))
        && get_prop(&res.properties, "value").is_some_and(is_falsy_or_off_val)
    {
        push_finding(
            findings,
            "MAPLE-IAC-010",
            None,
            res,
            None,
            format!(
                "PostgreSQL configuration '{}' explicitly disables log_connections",
                res.name
            ),
        );
    }

    // 4. General explicit logging / auditing disabled properties (recursive)
    let mut reasons = Vec::new();
    collect_disabled_logging_reasons(&res.properties, &mut reasons);
    for reason in reasons {
        push_finding(
            findings,
            "MAPLE-IAC-010",
            None,
            res,
            None,
            format!(
                "Resource '{}' ({kind}) explicitly disables logging/auditing ({reason})",
                res.name
            ),
        );
    }
}

pub(super) fn is_falsy_or_off_val(v: &PropVal) -> bool {
    v.as_bool() == Some(false)
        || v.as_i64() == Some(0)
        || v.as_str().is_some_and(|s| {
            matches!(
                s.trim().to_ascii_lowercase().as_str(),
                "off" | "false" | "0" | "disabled" | "no"
            )
        })
}

pub(super) fn is_truthy_str_or_bool(v: &PropVal) -> bool {
    v.as_bool() == Some(true)
        || v.as_i64() == Some(1)
        || v.as_str()
            .is_some_and(|s| matches!(s.trim().to_ascii_lowercase().as_str(), "true" | "1" | "yes"))
}

fn collect_disabled_logging_reasons(props: &[(String, PropVal)], out: &mut Vec<String>) {
    for (k, v) in props {
        let kc = canon_key(k);
        if matches!(kc.as_str(), "loggingenabled" | "enablelogging") && v.as_bool() == Some(false) {
            out.push(format!("{k}=false"));
            continue;
        }
        if kc == "logginglevel"
            && v.as_str()
                .is_some_and(|s| s.trim().eq_ignore_ascii_case("off"))
        {
            out.push(format!("{k}=OFF"));
            continue;
        }
        if kc == "logconnections" && is_falsy_or_off_val(v) {
            out.push(format!("{k}=off"));
            continue;
        }
        if kc == "accesslogs"
            && let Some(sub) = v.as_map()
            && get_prop(sub, "enabled").and_then(PropVal::as_bool) == Some(false)
        {
            out.push("access_logs.enabled=false".to_string());
            continue;
        }
        if kc == "logging"
            && let Some(sub) = v.as_map()
            && (get_prop(sub, "enable").and_then(PropVal::as_bool) == Some(false)
                || get_prop(sub, "enabled").and_then(PropVal::as_bool) == Some(false))
        {
            out.push("logging.enabled=false".to_string());
            continue;
        }
        if kc == "logpublishingoptions" {
            if let Some(sub) = v.as_map() {
                if get_prop(sub, "enabled").and_then(PropVal::as_bool) == Some(false) {
                    out.push("log_publishing_options.enabled=false".to_string());
                } else {
                    for (sub_k, sub_v) in sub {
                        if let Some(opt_map) = sub_v.as_map()
                            && get_prop(opt_map, "enabled").and_then(PropVal::as_bool)
                                == Some(false)
                        {
                            out.push(format!("LogPublishingOptions.{sub_k}.Enabled=false"));
                        }
                    }
                }
            }
            continue;
        }
        if matches!(
            kc.as_str(),
            "threatdetectionpolicy" | "auditingsettings" | "securityalertpolicies"
        ) && let Some(sub) = v.as_map()
            && get_prop(sub, "state")
                .and_then(PropVal::as_str)
                .is_some_and(|s| s.trim().eq_ignore_ascii_case("disabled"))
        {
            out.push(format!("{k}.state=Disabled"));
            continue;
        }
        if matches!(kc.as_str(), "parameter" | "databaseflags")
            && let Some(sub) = v.as_map()
            && get_prop(sub, "name")
                .and_then(PropVal::as_str)
                .is_some_and(|n| n.trim().eq_ignore_ascii_case("log_connections"))
            && get_prop(sub, "value").is_some_and(is_falsy_or_off_val)
        {
            out.push("log_connections=off".to_string());
            continue;
        }
        match v {
            PropVal::Map(sub) => collect_disabled_logging_reasons(sub, out),
            PropVal::List(items) => {
                for item in items {
                    if let Some(sub) = item.as_map() {
                        if matches!(kc.as_str(), "parameters" | "databaseflags")
                            && get_prop(sub, "name")
                                .and_then(PropVal::as_str)
                                .is_some_and(|n| n.trim().eq_ignore_ascii_case("log_connections"))
                            && get_prop(sub, "value").is_some_and(is_falsy_or_off_val)
                        {
                            out.push("log_connections=off".to_string());
                        } else {
                            collect_disabled_logging_reasons(sub, out);
                        }
                    }
                }
            }
            _ => {}
        }
    }
}

pub(super) fn check_nacl_ingress_rule(
    res: &ResourceNode,
    rule: &[(String, PropVal)],
    is_inline_ingress: bool,
    findings: &mut Vec<IacFinding>,
) {
    if !is_inline_ingress && get_prop(rule, "egress").and_then(PropVal::as_bool) == Some(true) {
        return;
    }
    let action_allow = get_prop(rule, "rule_action")
        .or_else(|| get_prop(rule, "action"))
        .and_then(PropVal::as_str)
        .is_some_and(|a| a.trim().eq_ignore_ascii_case("allow"));
    if !action_allow {
        return;
    }
    let has_open_cidr = [
        "cidr_block",
        "ipv6_cidr_block",
        "CidrBlock",
        "Ipv6CidrBlock",
    ]
    .iter()
    .any(|k| {
        get_prop(rule, k).is_some_and(|v| {
            let s = v.to_summary_string();
            s.contains("0.0.0.0/0") || s.contains("::/0")
        })
    });
    if !has_open_cidr {
        return;
    }

    let proto_owned = get_prop(rule, "protocol")
        .map(|v| {
            v.as_str()
                .map(str::to_string)
                .or_else(|| v.as_i64().map(|n| n.to_string()))
                .unwrap_or_default()
        })
        .unwrap_or_default();
    let proto = proto_owned.trim();
    let Some(active_ports) = sensitive_ports_for_protocol(proto) else {
        return;
    };

    let (from_port, to_port) =
        if let Some(pr) = get_prop(rule, "PortRange").and_then(PropVal::as_map) {
            (
                get_prop(pr, "From").and_then(PropVal::as_i64),
                get_prop(pr, "To").and_then(PropVal::as_i64),
            )
        } else {
            (
                get_prop(rule, "from_port").and_then(PropVal::as_i64),
                get_prop(rule, "to_port").and_then(PropVal::as_i64),
            )
        };

    let all_ports = proto == "-1"
        || proto.eq_ignore_ascii_case("all")
        || from_port == Some(-1)
        || to_port == Some(-1)
        || (from_port.is_none() && to_port.is_none())
        || (from_port == Some(0) && (to_port == Some(0) || to_port == Some(65535)));

    let covers_sensitive = match (from_port, to_port) {
        (Some(f), Some(t)) => active_ports.iter().any(|&p| f <= p && p <= t),
        (Some(f), None) => active_ports.contains(&f),
        _ => false,
    };

    if all_ports || covers_sensitive {
        push_finding(
            findings,
            "MAPLE-IAC-001",
            None,
            res,
            None,
            format!(
                "Network ACL '{}' allows 0.0.0.0/0 or ::/0 ingress on sensitive/all ports",
                res.name
            ),
        );
    }
}

pub(super) fn check_iac_ingress_rule(
    res: &ResourceNode,
    rule: &[(String, PropVal)],
    findings: &mut Vec<IacFinding>,
) {
    let mut has_open_cidr = false;
    for key in [
        "cidr_blocks",
        "ipv6_cidr_blocks",
        "cidr_ipv4",
        "cidr_ipv6",
        "CidrIp",
        "CidrIpv6",
    ] {
        if let Some(v) = get_prop(rule, key) {
            let s = v.to_summary_string();
            if s.contains("0.0.0.0/0") || s.contains("::/0") {
                has_open_cidr = true;
                break;
            }
        }
    }
    if !has_open_cidr {
        return;
    }

    let from_port = get_prop(rule, "from_port")
        .or_else(|| get_prop(rule, "FromPort"))
        .and_then(PropVal::as_i64);
    let to_port = get_prop(rule, "to_port")
        .or_else(|| get_prop(rule, "ToPort"))
        .and_then(PropVal::as_i64);
    let proto = get_prop(rule, "protocol")
        .or_else(|| get_prop(rule, "IpProtocol"))
        .and_then(PropVal::as_str)
        .unwrap_or("");

    let Some(active_ports) = sensitive_ports_for_protocol(proto) else {
        return;
    };

    let all_ports = proto == "-1"
        || proto.eq_ignore_ascii_case("all")
        || from_port == Some(-1)
        || to_port == Some(-1)
        || (from_port == Some(0) && (to_port == Some(0) || to_port == Some(65535)));

    let covers_sensitive = match (from_port, to_port) {
        (Some(f), Some(t)) => active_ports.iter().any(|&p| f <= p && p <= t),
        (Some(f), None) => active_ports.contains(&f),
        _ => false,
    };

    if all_ports || covers_sensitive {
        let rule_id = if res.provider == "aws-cdk" {
            "MAPLE-CDK-004"
        } else {
            "MAPLE-IAC-001"
        };
        push_finding(
            findings,
            rule_id,
            None,
            res,
            None,
            format!(
                "Resource '{}' allows 0.0.0.0/0 or ::/0 ingress on sensitive/all ports",
                res.name
            ),
        );
    }
}

pub(super) fn check_privileged_in_propval(
    res: &ResourceNode,
    val: &PropVal,
    findings: &mut Vec<IacFinding>,
) {
    match val {
        PropVal::Map(entries) => {
            if get_prop(entries, "privileged").and_then(PropVal::as_bool) == Some(true) {
                push_finding(
                    findings,
                    "MAPLE-IAC-002",
                    None,
                    res,
                    None,
                    format!(
                        "Container definition in '{}' sets privileged: true",
                        res.name
                    ),
                );
            }
            for (_, v) in entries {
                check_privileged_in_propval(res, v, findings);
            }
        }
        PropVal::List(items) => {
            for item in items {
                check_privileged_in_propval(res, item, findings);
            }
        }
        _ => {}
    }
}

pub(super) fn check_iam_policy_doc_propval(
    res: &ResourceNode,
    val: &PropVal,
    findings: &mut Vec<IacFinding>,
) {
    if let Some(s) = val.is_literal_str()
        && let Some(parsed) = parse_embedded_json(s)
    {
        check_iam_policy_doc_propval(res, &parsed, findings);
        return;
    }
    let Some(map) = val.as_map() else {
        return;
    };
    if let Some(stmt_val) = get_prop(map, "Statement") {
        match stmt_val {
            PropVal::List(stmts) => {
                for st in stmts {
                    if let Some(smap) = st.as_map() {
                        check_iam_statement_map(res, smap, findings);
                    }
                }
            }
            PropVal::Map(smap) => check_iam_statement_map(res, smap, findings),
            _ => {}
        }
    }
}

pub(super) fn check_iam_statement_map(
    res: &ResourceNode,
    stmt: &[(String, PropVal)],
    findings: &mut Vec<IacFinding>,
) {
    let is_deny = get_prop(stmt, "Effect")
        .and_then(PropVal::as_str)
        .is_some_and(|e| e.eq_ignore_ascii_case("Deny"));
    if is_deny {
        return;
    }

    let has_condition = get_prop(stmt, "Condition").is_some_and(|v| {
        !matches!(v, PropVal::Null)
            && v.as_map().is_none_or(|m| !m.is_empty())
            && v.as_list().is_none_or(|l| !l.is_empty())
    });

    let wild_action =
        prop_contains_wildcard(get_prop(stmt, "Action").or_else(|| get_prop(stmt, "actions")));
    let wild_resource =
        prop_contains_wildcard(get_prop(stmt, "Resource").or_else(|| get_prop(stmt, "resources")));
    let wild_principal = !has_condition
        && (is_wildcard_principal(get_prop(stmt, "Principal"))
            || get_all_props(stmt, "principals")
                .into_iter()
                .any(|p| is_wildcard_principal(Some(p))));

    if wild_principal {
        push_finding(
            findings,
            "MAPLE-IAC-005",
            Some("CWE-284"),
            res,
            None,
            format!(
                "IAM policy in '{}' allows wildcard Principal ('*')",
                res.name
            ),
        );
    } else if wild_action && wild_resource {
        push_finding(
            findings,
            "MAPLE-IAC-005",
            None,
            res,
            None,
            format!(
                "IAM policy in '{}' allows wildcard Action ('*') on wildcard Resource ('*')",
                res.name
            ),
        );
    }
}

pub(super) fn check_ec2_imdsv1(
    res: &ResourceNode,
    props: &[(String, PropVal)],
    findings: &mut Vec<IacFinding>,
) {
    let mut check_meta_map = |m: &[(String, PropVal)]| {
        if get_prop(m, "http_endpoint")
            .and_then(PropVal::as_str)
            .is_some_and(|s| s.trim().eq_ignore_ascii_case("disabled"))
        {
            return;
        }
        if get_prop(m, "http_tokens")
            .and_then(PropVal::as_str)
            .is_some_and(|s| s.trim().eq_ignore_ascii_case("optional"))
        {
            push_finding(
                findings,
                "MAPLE-IAC-012",
                Some("CWE-284"),
                res,
                None,
                format!(
                    "EC2 resource '{}' ({}) allows IMDSv1 (http_tokens = optional)",
                    res.name, res.kind
                ),
            );
        }
    };

    for mo in get_all_props(props, "metadata_options") {
        match mo {
            PropVal::Map(m) => check_meta_map(m),
            PropVal::List(items) => {
                for item in items {
                    if let Some(m) = item.as_map() {
                        check_meta_map(m);
                    }
                }
            }
            _ => {}
        }
    }
}

fn is_wildcard_principal(val: Option<&PropVal>) -> bool {
    let Some(v) = val else {
        return false;
    };
    match v {
        PropVal::Str(s) | PropVal::Ident(s) => s.trim() == "*",
        PropVal::List(items) => items.iter().any(|i| is_wildcard_principal(Some(i))),
        PropVal::Map(entries) => {
            // Do NOT flag Terraform `principals { type = "Service" identifiers = [...] }`
            if get_prop(entries, "type")
                .and_then(PropVal::as_str)
                .is_some_and(|t| t.eq_ignore_ascii_case("Service"))
            {
                return false;
            }
            entries.iter().any(|(k, sub)| {
                let kc = canon_key(k);
                matches!(
                    kc.as_str(),
                    "aws" | "identifiers" | "principal" | "federated" | "canonicaluser"
                ) && is_wildcard_principal(Some(sub))
            })
        }
        _ => false,
    }
}
