//! Azure Resource Manager (ARM) JSON and shared Azure NSG/firewall rule evaluator.

use super::cdk_eval_helpers::find_deprecated_tls_in_props;
use super::helpers::{canon_key, get_prop, push_finding};
use super::iac_checks::{
    check_audit_logging_disabled, find_explicit_encryption_disabled, sensitive_ports_for_protocol,
};
use super::{IacFinding, PropVal, ResourceNode};

pub(super) fn check_azure_nsg_rule(
    res: &ResourceNode,
    rule: &[(String, PropVal)],
    findings: &mut Vec<IacFinding>,
) {
    let access_allow = get_prop(rule, "access")
        .and_then(PropVal::as_str)
        .is_some_and(|s| s.eq_ignore_ascii_case("allow"));
    let dir_inbound = get_prop(rule, "direction")
        .and_then(PropVal::as_str)
        .is_some_and(|s| s.eq_ignore_ascii_case("inbound"));
    if !access_allow || !dir_inbound {
        return;
    }

    let proto = get_prop(rule, "protocol")
        .and_then(PropVal::as_str)
        .unwrap_or("*");
    let Some(active_ports) = sensitive_ports_for_protocol(proto) else {
        return;
    };

    let is_open_src = |v: &PropVal| -> bool {
        let check_str = |s: &str| {
            let t = s.trim();
            t == "*"
                || t.eq_ignore_ascii_case("internet")
                || t.eq_ignore_ascii_case("any")
                || t == "0.0.0.0/0"
                || t == "::/0"
                || t == "<nw>/0"
                || t == "/0"
        };
        match v {
            PropVal::Str(s) | PropVal::Ident(s) => check_str(s),
            PropVal::List(items) => items.iter().any(|i| i.as_str().is_some_and(check_str)),
            _ => false,
        }
    };

    let open_src = get_prop(rule, "sourceAddressPrefix").is_some_and(is_open_src)
        || get_prop(rule, "sourceAddressPrefixes").is_some_and(is_open_src);
    if !open_src {
        return;
    }

    let port_spec_is_sensitive = |s: &str| -> bool {
        let t = s.trim();
        if t == "*" || t.is_empty() {
            return true;
        }
        if let Some((a, b)) = t.split_once('-')
            && let (Ok(from), Ok(to)) = (a.trim().parse::<i64>(), b.trim().parse::<i64>())
        {
            return (from == 0 && to == 65535)
                || active_ports.iter().any(|&p| from <= p && p <= to);
        }
        if let Ok(p) = t.parse::<i64>() {
            return active_ports.contains(&p);
        }
        false
    };

    let mut has_port_spec = false;
    let mut sensitive_port = false;
    for key in ["destinationPortRange", "destinationPortRanges"] {
        if let Some(v) = get_prop(rule, key) {
            has_port_spec = true;
            match v {
                PropVal::Str(s) | PropVal::Ident(s) => {
                    if port_spec_is_sensitive(s) {
                        sensitive_port = true;
                    }
                }
                PropVal::Int(n) => {
                    if active_ports.contains(n) {
                        sensitive_port = true;
                    }
                }
                PropVal::List(items)
                    if items.is_empty()
                        || items.iter().any(|i| {
                            i.as_str().is_some_and(port_spec_is_sensitive)
                                || i.as_i64().is_some_and(|n| active_ports.contains(&n))
                        }) =>
                {
                    sensitive_port = true;
                }
                _ => {}
            }
        }
    }

    if !has_port_spec || sensitive_port {
        push_finding(
            findings,
            "MAPLE-IAC-001",
            None,
            res,
            None,
            format!(
                "Azure NSG '{}' allows unrestricted inbound internet access on sensitive/all ports",
                res.name
            ),
        );
    }
}
pub(super) fn eval_azure_arm_resource(res: &ResourceNode, findings: &mut Vec<IacFinding>) {
    let kind_lower = res.kind.to_ascii_lowercase();

    // --- MAPLE-IAC-001: Open NSG rules & SQL/DB firewall open to 0.0.0.0-255.255.255.255 ---
    if kind_lower.ends_with("/networksecuritygroups") {
        if let Some(rules) = get_prop(&res.properties, "securityRules").and_then(PropVal::as_list) {
            for rule in rules {
                if let Some(rmap) = rule.as_map() {
                    let rule_props = get_prop(rmap, "properties")
                        .and_then(PropVal::as_map)
                        .unwrap_or(rmap);
                    check_azure_nsg_rule(res, rule_props, findings);
                }
            }
        }
    } else if kind_lower.ends_with("/securityrules") {
        check_azure_nsg_rule(res, &res.properties, findings);
    }
    check_azure_db_firewall_open(res, &res.properties, findings);

    // --- MAPLE-IAC-006: Weak TLS / cleartext HTTP ---
    if let Some(bad) = find_deprecated_tls_in_props(&res.properties) {
        push_finding(
            findings,
            "MAPLE-IAC-006",
            None,
            res,
            None,
            format!(
                "Azure ARM resource '{}' ({}) uses weak TLS/HTTP policy ({bad})",
                res.name, res.kind
            ),
        );
    }

    // --- MAPLE-IAC-004: Public access ---
    let blob_public =
        get_prop(&res.properties, "allowBlobPublicAccess").and_then(PropVal::as_bool) == Some(true);
    let pub_net = get_prop(&res.properties, "publicNetworkAccess")
        .and_then(PropVal::as_str)
        .is_some_and(|s| s.eq_ignore_ascii_case("enabled"));
    let container_public = get_prop(&res.properties, "publicAccess")
        .and_then(PropVal::as_str)
        .is_some_and(|s| matches!(s.to_ascii_lowercase().as_str(), "blob" | "container"));
    if blob_public || pub_net || container_public {
        push_finding(
            findings,
            "MAPLE-IAC-004",
            None,
            res,
            None,
            format!(
                "Azure ARM resource '{}' ({}) permits public access",
                res.name, res.kind
            ),
        );
    }

    // --- MAPLE-IAC-003: Encryption disabled ---
    let tde_disabled = kind_lower.contains("transparentdataencryption")
        && get_prop(&res.properties, "status")
            .and_then(PropVal::as_str)
            .is_some_and(|s| s.eq_ignore_ascii_case("disabled"));
    if tde_disabled || find_explicit_encryption_disabled(&res.properties, true).is_some() {
        push_finding(
            findings,
            "MAPLE-IAC-003",
            None,
            res,
            None,
            format!(
                "Azure ARM resource '{}' ({}) disables encryption at rest",
                res.name, res.kind
            ),
        );
    }

    // --- MAPLE-IAC-010: Auditing / security alert / threat detection disabled ---
    check_audit_logging_disabled(res, findings);

    // --- MAPLE-IAC-012: Linux VM password auth enabled & networkAcls defaultAction Allow ---
    if has_disable_password_auth_false(&res.properties) {
        push_finding(
            findings,
            "MAPLE-IAC-012",
            None,
            res,
            None,
            format!(
                "Azure ARM resource '{}' ({}) enables password authentication (disablePasswordAuthentication: false)",
                res.name, res.kind
            ),
        );
    }
    for key in ["networkAcls", "networkRuleSet"] {
        if let Some(acls) = get_prop(&res.properties, key).and_then(PropVal::as_map)
            && get_prop(acls, "defaultAction")
                .and_then(PropVal::as_str)
                .is_some_and(|s| s.trim().eq_ignore_ascii_case("allow"))
        {
            push_finding(
                findings,
                "MAPLE-IAC-012",
                Some("CWE-284"),
                res,
                None,
                format!(
                    "Azure ARM resource '{}' ({}) sets {key}.defaultAction = Allow",
                    res.name, res.kind
                ),
            );
        }
    }
}
pub(super) fn check_azure_db_firewall_open(
    res: &ResourceNode,
    props: &[(String, PropVal)],
    findings: &mut Vec<IacFinding>,
) {
    let start_ip = get_prop(props, "start_ip_address")
        .and_then(PropVal::as_str)
        .map(str::trim);
    let end_ip = get_prop(props, "end_ip_address")
        .and_then(PropVal::as_str)
        .map(str::trim);
    // Explicitly requires 0.0.0.0 .. 255.255.255.255 (excludes 0.0.0.0 .. 0.0.0.0 "Allow Azure Services").
    if start_ip == Some("0.0.0.0") && end_ip == Some("255.255.255.255") {
        push_finding(
            findings,
            "MAPLE-IAC-001",
            None,
            res,
            None,
            format!(
                "Azure database firewall rule '{}' opens entire internet range (0.0.0.0-255.255.255.255)",
                res.name
            ),
        );
    }
}

pub(super) fn has_disable_password_auth_false(props: &[(String, PropVal)]) -> bool {
    for (k, v) in props {
        if canon_key(k) == "disablepasswordauthentication" && v.as_bool() == Some(false) {
            return true;
        }
        match v {
            PropVal::Map(sub) if has_disable_password_auth_false(sub) => return true,
            PropVal::List(items)
                if items
                    .iter()
                    .any(|i| i.as_map().is_some_and(has_disable_password_auth_false)) =>
            {
                return true;
            }
            _ => {}
        }
    }
    false
}
