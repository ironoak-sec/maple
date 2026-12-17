//! GitHub Actions, Docker Compose, and Ansible rule evaluators.

use super::cdk_eval_helpers::find_deprecated_tls_in_props;
use super::docker_eval::has_tls_bypass_in_run;
use super::helpers::{get_prop, is_dangerous_host_path, is_dangerous_linux_cap, push_finding};
use super::{IacFinding, PropVal, ResourceNode};

pub(super) fn eval_github_actions_resource(res: &ResourceNode, findings: &mut Vec<IacFinding>) {
    if let Some(run_script) = get_prop(&res.properties, "run").and_then(PropVal::as_str)
        && let Some(expr) = find_gha_untrusted_expression(run_script)
    {
        push_finding(
            findings,
            "MAPLE-IAC-011",
            None,
            res,
            None,
            format!(
                "GitHub Actions step '{}' directly interpolates untrusted expression '${{{{ {expr} }}}}' inside run:",
                res.name
            ),
        );
    }
    let uses_github_script = get_prop(&res.properties, "uses")
        .and_then(PropVal::as_str)
        .is_some_and(|u| u.to_ascii_lowercase().contains("github-script"));
    if uses_github_script
        && let Some(with_map) = get_prop(&res.properties, "with").and_then(PropVal::as_map)
        && let Some(script) = get_prop(with_map, "script").and_then(PropVal::as_str)
        && let Some(expr) = find_gha_untrusted_expression(script)
    {
        push_finding(
            findings,
            "MAPLE-IAC-011",
            None,
            res,
            None,
            format!(
                "GitHub Actions github-script step '{}' directly interpolates untrusted expression '${{{{ {expr} }}}}'",
                res.name
            ),
        );
    }
}

fn find_gha_untrusted_expression(script: &str) -> Option<String> {
    let mut offset = 0;
    while let Some(start_rel) = script[offset..].find("${{") {
        let start = offset + start_rel + 3;
        let Some(end_rel) = script[start..].find("}}") else {
            break;
        };
        let expr = script[start..start + end_rel].trim();
        let lower = expr.to_ascii_lowercase();
        if is_untrusted_gha_expr(&lower) {
            return Some(expr.to_string());
        }
        offset = start + end_rel + 2;
    }
    None
}

fn is_untrusted_gha_expr(expr_lower: &str) -> bool {
    // Tokenize expression into dotted identifier paths (stripping spaces/operators/parens).
    for token in expr_lower.split(|c: char| {
        !(c.is_ascii_alphanumeric() || c == '.' || c == '_' || c == '-' || c == '[' || c == ']')
    }) {
        let t = token.trim_matches('.');
        if t.is_empty() {
            continue;
        }
        if t == "github.head_ref" {
            return true;
        }
        for prefix in [
            "github.event.issue.",
            "github.event.pull_request.",
            "github.event.comment.",
            "github.event.review.",
            "github.event.discussion.",
            "github.event.head_commit.",
            "github.event.commits",
            "github.event.pages",
        ] {
            if t.starts_with(prefix) {
                // Exclude inherently safe numeric/boolean/hex-hash leaf properties.
                let last_seg = t.rsplit('.').next().unwrap_or("");
                let is_safe_leaf = matches!(
                    last_seg,
                    "number"
                        | "id"
                        | "node_id"
                        | "state"
                        | "draft"
                        | "merged"
                        | "locked"
                        | "sha"
                        | "merge_commit_sha"
                        | "commit_id"
                        | "tree_id"
                        | "distinct"
                        | "comments"
                        | "commits"
                        | "additions"
                        | "deletions"
                        | "changed_files"
                        | "created_at"
                        | "updated_at"
                        | "closed_at"
                        | "merged_at"
                        | "submitted_at"
                        | "timestamp"
                        | "action"
                );
                if !is_safe_leaf {
                    return true;
                }
            }
        }
    }
    false
}

fn compose_host_port_is_privileged(spec: &PropVal) -> Option<u16> {
    match spec {
        PropVal::Str(s) | PropVal::Ident(s) => {
            // Strip trailing `/tcp` or `/udp`
            let no_proto = s.trim().split('/').next().unwrap_or("").trim();
            // Only explicit host:container mappings bind a fixed host port.
            let parts: Vec<&str> = no_proto.split(':').collect();
            let host_port_part = match parts.len() {
                2 => parts[0].trim(),
                3 => parts[1].trim(),
                _ => return None,
            };
            if host_port_part.is_empty() {
                return None;
            }
            let first = host_port_part.split('-').next().unwrap_or("").trim();
            let p = first.parse::<u16>().ok()?;
            if (1..1024).contains(&p) {
                Some(p)
            } else {
                None
            }
        }
        PropVal::Map(m) => {
            let p = get_prop(m, "published").and_then(PropVal::as_i64)?;
            if (1..1024).contains(&p) {
                Some(p as u16)
            } else {
                None
            }
        }
        _ => None,
    }
}

pub(super) fn eval_docker_compose_resource(res: &ResourceNode, findings: &mut Vec<IacFinding>) {
    if get_prop(&res.properties, "privileged").and_then(PropVal::as_bool) == Some(true) {
        push_finding(
            findings,
            "MAPLE-IAC-002",
            None,
            res,
            None,
            format!(
                "Docker Compose service '{}' runs in privileged mode",
                res.name
            ),
        );
    }
    for (prop_key, label) in [
        ("network_mode", "network_mode: host"),
        ("pid", "pid: host"),
        ("ipc", "ipc: host"),
    ] {
        if get_prop(&res.properties, prop_key)
            .and_then(PropVal::as_str)
            .is_some_and(|s| s.trim().eq_ignore_ascii_case("host"))
        {
            push_finding(
                findings,
                "MAPLE-IAC-002",
                None,
                res,
                None,
                format!("Docker Compose service '{}' sets {label}", res.name),
            );
        }
    }
    if let Some(caps) = get_prop(&res.properties, "cap_add").and_then(PropVal::as_list) {
        for cap in caps {
            if let Some(c) = cap.as_str()
                && is_dangerous_linux_cap(c)
            {
                push_finding(
                    findings,
                    "MAPLE-IAC-002",
                    None,
                    res,
                    None,
                    format!(
                        "Docker Compose service '{}' adds dangerous capability '{c}'",
                        res.name
                    ),
                );
            }
        }
    }
    if let Some(vols) = get_prop(&res.properties, "volumes").and_then(PropVal::as_list) {
        for vol in vols {
            let host_src = match vol {
                PropVal::Str(s) | PropVal::Ident(s) => s.split(':').next().unwrap_or(""),
                PropVal::Map(m) => get_prop(m, "source")
                    .and_then(PropVal::as_str)
                    .unwrap_or(""),
                _ => "",
            };
            if is_dangerous_host_path(host_src) {
                push_finding(
                    findings,
                    "MAPLE-IAC-002",
                    None,
                    res,
                    None,
                    format!(
                        "Docker Compose service '{}' mounts sensitive host path '{host_src}'",
                        res.name
                    ),
                );
            }
        }
    }
    if let Some(ports) = get_prop(&res.properties, "ports").and_then(PropVal::as_list) {
        for port_spec in ports {
            if let Some(host_port) = compose_host_port_is_privileged(port_spec) {
                push_finding(
                    findings,
                    "MAPLE-IAC-012",
                    Some("CWE-284"),
                    res,
                    None,
                    format!(
                        "Docker Compose service '{}' binds privileged host port {host_port} (< 1024)",
                        res.name
                    ),
                );
            }
        }
    }
    if let Some(user_val) = get_prop(&res.properties, "user") {
        let is_root = match user_val {
            PropVal::Int(0) => true,
            PropVal::Str(s) | PropVal::Ident(s) => {
                let primary = s.split(':').next().unwrap_or(s).trim();
                primary.eq_ignore_ascii_case("root") || primary.parse::<u32>() == Ok(0)
            }
            _ => false,
        };
        if is_root {
            push_finding(
                findings,
                "MAPLE-IAC-002",
                None,
                res,
                None,
                format!("Docker Compose service '{}' runs as root user", res.name),
            );
        }
    }
}

fn ansible_bool(val: &PropVal) -> Option<bool> {
    match val {
        PropVal::Bool(b) => Some(*b),
        PropVal::Str(s) | PropVal::Ident(s) => match s.trim().to_ascii_lowercase().as_str() {
            "true" | "yes" | "on" => Some(true),
            "false" | "no" | "off" => Some(false),
            _ => None,
        },
        _ => None,
    }
}

pub(super) fn eval_ansible_resource(res: &ResourceNode, findings: &mut Vec<IacFinding>) {
    // 1. TLS certificate validation disabled (`validate_certs: false` / `no`, or shell curl -k)
    if get_prop(&res.properties, "validate_certs").and_then(ansible_bool) == Some(false) {
        push_finding(
            findings,
            "MAPLE-IAC-009",
            None,
            res,
            None,
            format!(
                "Ansible task '{}' ({}) disables TLS validation (validate_certs: false)",
                res.name, res.kind
            ),
        );
    }
    let short_mod = res.kind.rsplit('.').next().unwrap_or(res.kind.as_str());
    if matches!(short_mod, "shell" | "command" | "raw") {
        let cmd = get_prop(&res.properties, "cmd")
            .or_else(|| get_prop(&res.properties, "_raw"))
            .and_then(PropVal::as_str)
            .unwrap_or("");
        if has_tls_bypass_in_run(cmd) {
            push_finding(
                findings,
                "MAPLE-IAC-009",
                None,
                res,
                None,
                format!(
                    "Ansible shell task '{}' disables TLS certificate verification",
                    res.name
                ),
            );
        }
    }

    // 2. Public access (`public_access`, `acl: public-read`, `publicly_accessible`)
    let public_acl = get_prop(&res.properties, "acl")
        .or_else(|| get_prop(&res.properties, "permission"))
        .and_then(PropVal::as_str)
        .is_some_and(|a| {
            matches!(
                a.to_ascii_lowercase().as_str(),
                "public-read" | "public-read-write" | "authenticated-read"
            )
        });
    let public_access_bad = get_prop(&res.properties, "public_access").is_some_and(|v| {
        if ansible_bool(v) == Some(true) {
            return true;
        }
        if let Some(m) = v.as_map() {
            return [
                "block_public_acls",
                "block_public_policy",
                "ignore_public_acls",
                "restrict_public_buckets",
            ]
            .iter()
            .any(|k| get_prop(m, k).and_then(ansible_bool) == Some(false));
        }
        false
    });
    if public_acl
        || public_access_bad
        || get_prop(&res.properties, "publicly_accessible").and_then(ansible_bool) == Some(true)
        || get_prop(&res.properties, "allow_blob_public_access").and_then(ansible_bool)
            == Some(true)
    {
        push_finding(
            findings,
            "MAPLE-IAC-004",
            None,
            res,
            None,
            format!(
                "Ansible task '{}' ({}) configures public cloud storage/database access",
                res.name, res.kind
            ),
        );
    }

    // 3. Open CIDR ingress (`rules` list or direct `cidr_ip: 0.0.0.0/0`)
    if let Some(rules) = get_prop(&res.properties, "rules").and_then(PropVal::as_list) {
        for rule in rules {
            if let Some(rmap) = rule.as_map() {
                check_ansible_ingress_rule(res, rmap, findings);
            }
        }
    }
    check_ansible_ingress_rule(res, &res.properties, findings);

    // 4. Explicit encryption disabled / privileged container / weak TLS
    if get_prop(&res.properties, "encrypted").and_then(ansible_bool) == Some(false)
        || get_prop(&res.properties, "storage_encrypted").and_then(ansible_bool) == Some(false)
    {
        push_finding(
            findings,
            "MAPLE-IAC-003",
            None,
            res,
            None,
            format!(
                "Ansible task '{}' ({}) disables encryption at rest",
                res.name, res.kind
            ),
        );
    }
    if get_prop(&res.properties, "privileged").and_then(ansible_bool) == Some(true) {
        push_finding(
            findings,
            "MAPLE-IAC-002",
            None,
            res,
            None,
            format!(
                "Ansible task '{}' ({}) runs container in privileged mode",
                res.name, res.kind
            ),
        );
    }
    if let Some(bad) = find_deprecated_tls_in_props(&res.properties) {
        push_finding(
            findings,
            "MAPLE-IAC-006",
            None,
            res,
            None,
            format!(
                "Ansible task '{}' ({}) uses weak TLS/HTTP policy ({bad})",
                res.name, res.kind
            ),
        );
    }
}

fn check_ansible_ingress_rule(
    res: &ResourceNode,
    rule: &[(String, PropVal)],
    findings: &mut Vec<IacFinding>,
) {
    let has_open_cidr = ["cidr_ip", "cidr_ipv6", "cidr_blocks", "source_ranges"]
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

    let from_port = get_prop(rule, "from_port").and_then(PropVal::as_i64);
    let to_port = get_prop(rule, "to_port").and_then(PropVal::as_i64);
    let ports_prop = get_prop(rule, "ports");
    let proto = get_prop(rule, "proto")
        .or_else(|| get_prop(rule, "protocol"))
        .and_then(PropVal::as_str)
        .unwrap_or("");

    let only_web_from_to = matches!(
        (from_port, to_port),
        (Some(80), Some(80)) | (Some(443), Some(443))
    );
    let only_web_ports = ports_prop.is_some_and(|p| match p {
        PropVal::Int(n) => *n == 80 || *n == 443,
        PropVal::Str(s) => s.trim() == "80" || s.trim() == "443",
        PropVal::List(items) => {
            !items.is_empty()
                && items.iter().all(|i| {
                    i.as_i64().is_some_and(|n| n == 80 || n == 443)
                        || i.as_str()
                            .is_some_and(|s| s.trim() == "80" || s.trim() == "443")
                })
        }
        _ => false,
    });

    if proto.eq_ignore_ascii_case("all") || proto == "-1" || (!only_web_from_to && !only_web_ports)
    {
        push_finding(
            findings,
            "MAPLE-IAC-001",
            None,
            res,
            None,
            format!(
                "Ansible task '{}' allows unrestricted 0.0.0.0/0 ingress",
                res.name
            ),
        );
    }
}
