//! Kubernetes YAML and Terraform Kubernetes-provider rule evaluator.

use super::cdk_eval_helpers::prop_contains_wildcard;
use super::helpers::{
    get_all_props, get_prop, is_dangerous_host_path, is_dangerous_linux_cap,
    is_plaintext_secret_literal, is_secret_key_name, push_finding,
};
use super::{IacFinding, PropVal, ResourceNode};

pub(super) fn eval_tf_k8s_resource(res: &ResourceNode, findings: &mut Vec<IacFinding>) {
    let kind = res.kind.as_str();
    if kind.starts_with("kubernetes_service_account") {
        if get_prop(&res.properties, "automount_service_account_token").and_then(PropVal::as_bool)
            == Some(true)
        {
            push_finding(
                findings,
                "MAPLE-IAC-012",
                Some("CWE-284"),
                res,
                None,
                format!(
                    "Terraform Kubernetes ServiceAccount '{}' sets automount_service_account_token = true",
                    res.name
                ),
            );
        }
        return;
    }
    if kind.starts_with("kubernetes_cluster_role") || kind.starts_with("kubernetes_role") {
        for rule in get_all_props(&res.properties, "rule") {
            if let Some(rmap) = rule.as_map()
                && prop_contains_wildcard(get_prop(rmap, "verbs"))
                && prop_contains_wildcard(get_prop(rmap, "resources"))
            {
                push_finding(
                    findings,
                    "MAPLE-IAC-005",
                    None,
                    res,
                    None,
                    format!(
                        "Terraform Kubernetes RBAC '{}.{}' grants wildcard verbs and resources",
                        kind, res.name
                    ),
                );
            }
        }
        return;
    }

    if let Some(pod_spec) = extract_k8s_pod_spec(&res.properties) {
        check_k8s_pod_spec_common(res, pod_spec, findings);
        for key in ["container", "init_container"] {
            for c in get_all_props(pod_spec, key) {
                if let Some(cmap) = c.as_map() {
                    check_k8s_container_map(res, cmap, findings);
                }
            }
        }
        for vol in get_all_props(pod_spec, "volume") {
            if let Some(vmap) = vol.as_map() {
                check_k8s_volume_map(res, vmap, findings);
            }
        }
    }
}

pub(super) fn eval_k8s_resource(res: &ResourceNode, findings: &mut Vec<IacFinding>) {
    let kind = res.kind.as_str();

    // --- MAPLE-IAC-012: ServiceAccount automountServiceAccountToken: true ---
    if kind == "ServiceAccount"
        && get_prop(&res.properties, "automountServiceAccountToken").and_then(PropVal::as_bool)
            == Some(true)
    {
        push_finding(
            findings,
            "MAPLE-IAC-012",
            Some("CWE-284"),
            res,
            None,
            format!(
                "Kubernetes ServiceAccount '{}' sets automountServiceAccountToken: true",
                res.name
            ),
        );
    }

    // --- MAPLE-IAC-007: Secret with non-empty plaintext stringData ---
    if kind == "Secret"
        && let Some(sd) = get_prop(&res.properties, "stringData").and_then(PropVal::as_map)
        && !sd.is_empty()
        && sd.iter().any(|(_, v)| is_plaintext_secret_literal(v))
    {
        push_finding(
            findings,
            "MAPLE-IAC-007",
            None,
            res,
            None,
            format!(
                "Kubernetes Secret '{}' contains plaintext credentials in stringData",
                res.name
            ),
        );
    }

    // --- MAPLE-IAC-002 / 005 / 006 / 007 / 010 / 012: Pod/Workload checks ---
    if matches!(
        kind,
        "Pod"
            | "StaticPod"
            | "Deployment"
            | "DaemonSet"
            | "StatefulSet"
            | "ReplicaSet"
            | "ReplicationController"
            | "Job"
            | "CronJob"
    ) && let Some(pod_spec) = extract_k8s_pod_spec(&res.properties)
    {
        check_k8s_pod_spec_common(res, pod_spec, findings);
        if let Some(volumes) = get_prop(pod_spec, "volumes").and_then(PropVal::as_list) {
            for vol in volumes {
                if let Some(vmap) = vol.as_map() {
                    check_k8s_volume_map(res, vmap, findings);
                }
            }
        }
        for list_key in ["containers", "initContainers", "ephemeralContainers"] {
            if let Some(containers) = get_prop(pod_spec, list_key).and_then(PropVal::as_list) {
                for c in containers {
                    if let Some(cmap) = c.as_map() {
                        check_k8s_container_map(res, cmap, findings);
                    }
                }
            }
        }
    }

    // --- MAPLE-IAC-005: Wildcard RBAC ClusterRole / Role ---
    if matches!(kind, "ClusterRole" | "Role")
        && let Some(rules) = get_prop(&res.properties, "rules").and_then(PropVal::as_list)
    {
        for rule in rules {
            if let Some(rmap) = rule.as_map()
                && prop_contains_wildcard(get_prop(rmap, "verbs"))
                && prop_contains_wildcard(get_prop(rmap, "resources"))
            {
                push_finding(
                    findings,
                    "MAPLE-IAC-005",
                    None,
                    res,
                    None,
                    format!(
                        "Kubernetes {kind} '{}' grants wildcard verbs and resources",
                        res.name
                    ),
                );
            }
        }
    }
}

fn check_k8s_pod_spec_common(
    res: &ResourceNode,
    pod_spec: &[(String, PropVal)],
    findings: &mut Vec<IacFinding>,
) {
    if get_prop(pod_spec, "hostNetwork").and_then(PropVal::as_bool) == Some(true) {
        push_finding(
            findings,
            "MAPLE-IAC-002",
            None,
            res,
            None,
            format!(
                "Kubernetes {} '{}' enables hostNetwork: true",
                res.kind, res.name
            ),
        );
    }
    if get_prop(pod_spec, "hostPID").and_then(PropVal::as_bool) == Some(true) {
        push_finding(
            findings,
            "MAPLE-IAC-002",
            None,
            res,
            None,
            format!(
                "Kubernetes {} '{}' enables hostPID: true",
                res.kind, res.name
            ),
        );
    }
    if get_prop(pod_spec, "hostIPC").and_then(PropVal::as_bool) == Some(true) {
        push_finding(
            findings,
            "MAPLE-IAC-002",
            None,
            res,
            None,
            format!(
                "Kubernetes {} '{}' enables hostIPC: true",
                res.kind, res.name
            ),
        );
    }
    if get_prop(pod_spec, "shareProcessNamespace").and_then(PropVal::as_bool) == Some(true) {
        push_finding(
            findings,
            "MAPLE-IAC-002",
            None,
            res,
            None,
            format!(
                "Kubernetes {} '{}' enables shareProcessNamespace: true",
                res.kind, res.name
            ),
        );
    }
    if get_prop(pod_spec, "automountServiceAccountToken").and_then(PropVal::as_bool) == Some(true) {
        push_finding(
            findings,
            "MAPLE-IAC-012",
            Some("CWE-284"),
            res,
            None,
            format!(
                "Kubernetes {} '{}' explicitly enables automountServiceAccountToken: true",
                res.kind, res.name
            ),
        );
    }
    if let Some(pod_sc) = get_prop(pod_spec, "securityContext").and_then(PropVal::as_map) {
        check_k8s_security_context(res, "pod", pod_sc, findings);
    }
}

fn check_k8s_volume_map(
    res: &ResourceNode,
    vmap: &[(String, PropVal)],
    findings: &mut Vec<IacFinding>,
) {
    if let Some(hp) = get_prop(vmap, "hostPath").and_then(PropVal::as_map)
        && let Some(path) = get_prop(hp, "path").and_then(PropVal::as_str)
        && is_dangerous_host_path(path)
    {
        push_finding(
            findings,
            "MAPLE-IAC-002",
            None,
            res,
            None,
            format!(
                "Kubernetes {} '{}' mounts sensitive hostPath '{path}'",
                res.kind, res.name
            ),
        );
    }
}

fn check_k8s_container_map(
    res: &ResourceNode,
    cmap: &[(String, PropVal)],
    findings: &mut Vec<IacFinding>,
) {
    let cname = get_prop(cmap, "name")
        .and_then(PropVal::as_str)
        .unwrap_or("container");
    let image = get_prop(cmap, "image")
        .and_then(PropVal::as_str)
        .unwrap_or("");
    if let Some(sc) = get_prop(cmap, "securityContext").and_then(PropVal::as_map) {
        check_k8s_security_context(res, cname, sc, findings);
    }

    // Plaintext secret literals in container `env`
    if let Some(env_list) = get_prop(cmap, "env").and_then(PropVal::as_list) {
        for entry in env_list {
            if let Some(emap) = entry.as_map()
                && get_prop(emap, "valueFrom").is_none()
                && let Some(env_name) = get_prop(emap, "name").and_then(PropVal::as_str)
                && is_secret_key_name(env_name)
                && let Some(env_val) = get_prop(emap, "value")
                && is_plaintext_secret_literal(env_val)
            {
                push_finding(
                    findings,
                    "MAPLE-IAC-007",
                    None,
                    res,
                    None,
                    format!(
                        "Kubernetes {} '{}' ({cname}) embeds plaintext secret in env '{env_name}'",
                        res.kind, res.name
                    ),
                );
            }
        }
    }

    // Control-plane dangerous CLI flags in `command` and `args`
    let mut all_args: Vec<&str> = Vec::new();
    for field in ["command", "args"] {
        if let Some(list) = get_prop(cmap, field).and_then(PropVal::as_list) {
            for item in list {
                if let Some(s) = item.as_str() {
                    for tok in s.split_whitespace() {
                        all_args.push(tok);
                    }
                }
            }
        }
    }
    let looks_like_k8s_cp = {
        let joined_meta = format!(
            "{} {} {} {}",
            res.name.to_ascii_lowercase(),
            cname.to_ascii_lowercase(),
            image.to_ascii_lowercase(),
            all_args.first().copied().unwrap_or("").to_ascii_lowercase()
        );
        joined_meta.contains("kube-")
            || joined_meta.contains("apiserver")
            || joined_meta.contains("controller-manager")
            || joined_meta.contains("scheduler")
            || joined_meta.contains("kubelet")
            || joined_meta.contains("etcd")
            || all_args.iter().any(|a| {
                let l = a.to_ascii_lowercase();
                l.starts_with("--anonymous-auth")
                    || l.starts_with("--authorization-mode")
                    || l.starts_with("--allow-privileged")
                    || l.starts_with("--read-only-port")
                    || l.starts_with("--insecure-port")
                    || l.starts_with("--kubelet-https")
                    || l.starts_with("--profiling")
                    || l.starts_with("--secure-port")
            })
    };

    for (idx, arg) in all_args.iter().enumerate() {
        let lower = arg.to_ascii_lowercase();
        let next_val = all_args.get(idx + 1).copied().unwrap_or("");
        if lower == "--anonymous-auth=true"
            || (lower == "--anonymous-auth" && next_val.eq_ignore_ascii_case("true"))
        {
            push_finding(
                findings,
                "MAPLE-IAC-005",
                Some("CWE-284"),
                res,
                None,
                format!(
                    "Kubernetes {} '{}' ({cname}) enables --anonymous-auth=true",
                    res.kind, res.name
                ),
            );
        }
        if let Some(port_val) = lower.strip_prefix("--insecure-port=") {
            if port_val.trim() != "0" && !port_val.trim().is_empty() {
                push_finding(
                    findings,
                    "MAPLE-IAC-006",
                    None,
                    res,
                    None,
                    format!(
                        "Kubernetes {} '{}' ({cname}) enables non-zero --insecure-port={port_val}",
                        res.kind, res.name
                    ),
                );
            }
        } else if lower == "--insecure-port" && !next_val.is_empty() && next_val != "0" {
            push_finding(
                findings,
                "MAPLE-IAC-006",
                None,
                res,
                None,
                format!(
                    "Kubernetes {} '{}' ({cname}) enables non-zero --insecure-port {next_val}",
                    res.kind, res.name
                ),
            );
        }
        if (lower.contains("--authorization-mode") && lower.contains("alwaysallow"))
            || (lower == "--authorization-mode"
                && next_val.to_ascii_lowercase().contains("alwaysallow"))
        {
            push_finding(
                findings,
                "MAPLE-IAC-005",
                Some("CWE-284"),
                res,
                None,
                format!(
                    "Kubernetes {} '{}' ({cname}) uses --authorization-mode=AlwaysAllow",
                    res.kind, res.name
                ),
            );
        }
        if lower == "--allow-privileged=true"
            || (lower == "--allow-privileged" && next_val.eq_ignore_ascii_case("true"))
        {
            push_finding(
                findings,
                "MAPLE-IAC-005",
                Some("CWE-284"),
                res,
                None,
                format!(
                    "Kubernetes {} '{}' ({cname}) enables --allow-privileged=true",
                    res.kind, res.name
                ),
            );
        }
        if let Some(port_val) = lower.strip_prefix("--read-only-port=") {
            if port_val.trim() != "0" && !port_val.trim().is_empty() {
                push_finding(
                    findings,
                    "MAPLE-IAC-005",
                    Some("CWE-284"),
                    res,
                    None,
                    format!(
                        "Kubernetes {} '{}' ({cname}) enables non-zero --read-only-port={port_val}",
                        res.kind, res.name
                    ),
                );
            }
        } else if lower == "--read-only-port" && !next_val.is_empty() && next_val != "0" {
            push_finding(
                findings,
                "MAPLE-IAC-005",
                Some("CWE-284"),
                res,
                None,
                format!(
                    "Kubernetes {} '{}' ({cname}) enables non-zero --read-only-port {next_val}",
                    res.kind, res.name
                ),
            );
        }
        if looks_like_k8s_cp
            && (lower == "--bind-address=0.0.0.0"
                || (lower == "--bind-address" && next_val == "0.0.0.0")
                || lower == "--insecure-bind-address=0.0.0.0"
                || (lower == "--insecure-bind-address" && next_val == "0.0.0.0"))
        {
            push_finding(
                findings,
                "MAPLE-IAC-005",
                Some("CWE-284"),
                res,
                None,
                format!(
                    "Kubernetes control-plane {} '{}' ({cname}) binds to all interfaces (0.0.0.0)",
                    res.kind, res.name
                ),
            );
        }
        if lower == "--profiling=true"
            || (lower == "--profiling" && next_val.eq_ignore_ascii_case("true"))
        {
            push_finding(
                findings,
                "MAPLE-IAC-010",
                None,
                res,
                None,
                format!(
                    "Kubernetes {} '{}' ({cname}) enables --profiling=true",
                    res.kind, res.name
                ),
            );
        }
        if lower == "--kubelet-https=false"
            || (lower == "--kubelet-https" && next_val.eq_ignore_ascii_case("false"))
        {
            push_finding(
                findings,
                "MAPLE-IAC-006",
                None,
                res,
                None,
                format!(
                    "Kubernetes {} '{}' ({cname}) disables --kubelet-https",
                    res.kind, res.name
                ),
            );
        }
    }
}

fn extract_k8s_pod_spec(props: &[(String, PropVal)]) -> Option<&[(String, PropVal)]> {
    let spec = get_prop(props, "spec")?.as_map()?;
    // CronJob: spec.jobTemplate.spec.template.spec
    if let Some(jt) = get_prop(spec, "jobTemplate").and_then(PropVal::as_map)
        && let Some(jts) = get_prop(jt, "spec").and_then(PropVal::as_map)
        && let Some(tmpl) = get_prop(jts, "template").and_then(PropVal::as_map)
        && let Some(ts) = get_prop(tmpl, "spec").and_then(PropVal::as_map)
    {
        return Some(ts);
    }
    // Deployment / DaemonSet / StatefulSet / ReplicaSet / Job: spec.template.spec
    if let Some(tmpl) = get_prop(spec, "template").and_then(PropVal::as_map)
        && let Some(ts) = get_prop(tmpl, "spec").and_then(PropVal::as_map)
    {
        return Some(ts);
    }
    // Pod: spec directly
    Some(spec)
}

fn check_k8s_security_context(
    res: &ResourceNode,
    target: &str,
    sc: &[(String, PropVal)],
    findings: &mut Vec<IacFinding>,
) {
    if get_prop(sc, "privileged").and_then(PropVal::as_bool) == Some(true) {
        push_finding(
            findings,
            "MAPLE-IAC-002",
            None,
            res,
            None,
            format!(
                "Kubernetes {} '{}' ({target}) sets privileged: true",
                res.kind, res.name
            ),
        );
    }
    if get_prop(sc, "allowPrivilegeEscalation").and_then(PropVal::as_bool) == Some(true) {
        push_finding(
            findings,
            "MAPLE-IAC-002",
            None,
            res,
            None,
            format!(
                "Kubernetes {} '{}' ({target}) sets allowPrivilegeEscalation: true",
                res.kind, res.name
            ),
        );
    }
    if get_prop(sc, "runAsUser").and_then(PropVal::as_i64) == Some(0) {
        push_finding(
            findings,
            "MAPLE-IAC-002",
            None,
            res,
            None,
            format!(
                "Kubernetes {} '{}' ({target}) sets runAsUser: 0 (root)",
                res.kind, res.name
            ),
        );
    }
    if get_prop(sc, "runAsNonRoot").and_then(PropVal::as_bool) == Some(false) {
        push_finding(
            findings,
            "MAPLE-IAC-002",
            None,
            res,
            None,
            format!(
                "Kubernetes {} '{}' ({target}) sets runAsNonRoot: false",
                res.kind, res.name
            ),
        );
    }
    if get_prop(sc, "readOnlyRootFilesystem").and_then(PropVal::as_bool) == Some(false) {
        push_finding(
            findings,
            "MAPLE-IAC-002",
            None,
            res,
            None,
            format!(
                "Kubernetes {} '{}' ({target}) sets readOnlyRootFilesystem: false",
                res.kind, res.name
            ),
        );
    }
    if let Some(caps) = get_prop(sc, "capabilities").and_then(PropVal::as_map)
        && let Some(added) = get_prop(caps, "add").and_then(PropVal::as_list)
    {
        for cap in added {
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
                        "Kubernetes {} '{}' ({target}) adds dangerous Linux capability '{c}'",
                        res.kind, res.name
                    ),
                );
            }
        }
    }
}
