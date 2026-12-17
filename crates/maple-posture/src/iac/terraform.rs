//! Terraform HCL rule evaluator (AWS, GCP, Azure, and Kubernetes providers).

use std::collections::HashSet;

use super::arm::{
    check_azure_db_firewall_open, check_azure_nsg_rule, has_disable_password_auth_false,
};
use super::cdk_eval_helpers::find_deprecated_tls_in_props;
use super::helpers::{
    canon_key, get_all_props, get_prop, is_plaintext_secret_literal, push_finding,
};
use super::iac_checks::{
    check_audit_logging_disabled, check_ec2_imdsv1, check_iac_ingress_rule,
    check_iam_policy_doc_propval, check_iam_statement_map, check_nacl_ingress_rule,
    check_privileged_in_propval, find_explicit_encryption_disabled, is_falsy_or_off_val,
    is_truthy_str_or_bool,
};
use super::k8s::eval_tf_k8s_resource;
use super::{IacFinding, PropVal, ResourceNode};

pub(super) fn extract_tf_s3_bucket_ref(raw: &str) -> Option<String> {
    let idx = raw.find("aws_s3_bucket.")?;
    let after = &raw[idx + "aws_s3_bucket.".len()..];
    let name: String = after
        .chars()
        .take_while(|c| c.is_ascii_alphanumeric() || *c == '_' || *c == '-')
        .collect();
    if name.is_empty() { None } else { Some(name) }
}

pub(super) fn eval_terraform_resource(
    res: &ResourceNode,
    tf_s3_acl_blocked_buckets: &HashSet<String>,
    findings: &mut Vec<IacFinding>,
) {
    let kind = res.kind.as_str();

    // --- Terraform `module` blocks (explicit insecure inputs only) ---
    if kind == "module" {
        if let Some(reason) = find_explicit_encryption_disabled(&res.properties, false) {
            push_finding(
                findings,
                "MAPLE-IAC-003",
                None,
                res,
                None,
                format!(
                    "Terraform module '{}' disables storage encryption ({reason})",
                    res.name
                ),
            );
        }
        let public_acl = get_prop(&res.properties, "acl")
            .and_then(PropVal::as_str)
            .is_some_and(|a| {
                matches!(
                    a.to_ascii_lowercase().as_str(),
                    "public-read" | "public-read-write" | "authenticated-read"
                )
            });
        let block_disabled = [
            "block_public_acls",
            "block_public_policy",
            "restrict_public_buckets",
        ]
        .iter()
        .any(|k| get_prop(&res.properties, k).and_then(PropVal::as_bool) == Some(false));
        if public_acl
            || block_disabled
            || get_prop(&res.properties, "publicly_accessible").and_then(PropVal::as_bool)
                == Some(true)
            || get_prop(&res.properties, "allow_blob_public_access").and_then(PropVal::as_bool)
                == Some(true)
        {
            push_finding(
                findings,
                "MAPLE-IAC-004",
                None,
                res,
                None,
                format!("Terraform module '{}' enables public access", res.name),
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
                    "Terraform module '{}' uses weak TLS/HTTP policy ({bad})",
                    res.name
                ),
            );
        }
        if has_disable_password_auth_false(&res.properties) {
            push_finding(
                findings,
                "MAPLE-IAC-012",
                None,
                res,
                None,
                format!(
                    "Terraform module '{}' enables password authentication (disable_password_authentication = false)",
                    res.name
                ),
            );
        }
        check_audit_logging_disabled(res, findings);
        return;
    }

    // --- MAPLE-IAC-001: Open CIDR ingress on sensitive ports (AWS / Azure / GCP) ---
    if kind == "aws_security_group" {
        for ingress in get_all_props(&res.properties, "ingress") {
            if let Some(map) = ingress.as_map() {
                check_iac_ingress_rule(res, map, findings);
            }
        }
    } else if kind == "aws_security_group_rule" {
        let rule_type = get_prop(&res.properties, "type").and_then(PropVal::as_str);
        if rule_type.is_some_and(|t| t.eq_ignore_ascii_case("ingress")) {
            check_iac_ingress_rule(res, &res.properties, findings);
        }
    } else if kind == "aws_vpc_security_group_ingress_rule" {
        check_iac_ingress_rule(res, &res.properties, findings);
    } else if kind == "aws_network_acl" {
        for ingress in get_all_props(&res.properties, "ingress") {
            if let Some(map) = ingress.as_map() {
                check_nacl_ingress_rule(res, map, true, findings);
            }
        }
    } else if kind == "aws_network_acl_rule" {
        check_nacl_ingress_rule(res, &res.properties, false, findings);
    } else if kind == "aws_db_security_group" {
        for ingress in get_all_props(&res.properties, "ingress") {
            if let Some(map) = ingress.as_map()
                && let Some(cidr) = get_prop(map, "cidr").and_then(PropVal::as_str)
                && (cidr.contains("0.0.0.0/0") || cidr.contains("::/0"))
            {
                push_finding(
                    findings,
                    "MAPLE-IAC-001",
                    None,
                    res,
                    None,
                    format!(
                        "AWS DB security group '{}' allows unrestricted ingress ({cidr})",
                        res.name
                    ),
                );
            }
        }
    } else if kind == "azurerm_network_security_group" {
        for rule in get_all_props(&res.properties, "security_rule") {
            if let Some(map) = rule.as_map() {
                check_azure_nsg_rule(res, map, findings);
            }
        }
    } else if kind == "azurerm_network_security_rule" {
        check_azure_nsg_rule(res, &res.properties, findings);
    } else if kind == "google_compute_firewall" {
        check_gcp_firewall_rule(res, findings);
    }

    // Azure SQL/Postgres/MySQL firewall open to entire internet (`0.0.0.0` - `255.255.255.255`)
    if kind.starts_with("azurerm_") {
        check_azure_db_firewall_open(res, &res.properties, findings);
    }

    // --- MAPLE-IAC-002: Privileged ECS / Kubernetes Terraform workloads ---
    if kind == "aws_ecs_task_definition"
        && let Some(defs) = get_prop(&res.properties, "container_definitions")
    {
        check_privileged_in_propval(res, defs, findings);
    }
    if kind.starts_with("kubernetes_") {
        eval_tf_k8s_resource(res, findings);
    }

    // --- MAPLE-IAC-003: Explicit encryption disabled across any resource (+ EBS omission) ---
    if let Some(reason) = find_explicit_encryption_disabled(&res.properties, false) {
        push_finding(
            findings,
            "MAPLE-IAC-003",
            None,
            res,
            None,
            format!(
                "Terraform resource '{}.{}' explicitly disables encryption ({reason})",
                kind, res.name
            ),
        );
    } else if kind == "aws_ebs_volume"
        && get_prop(&res.properties, "encrypted").is_none()
        && get_prop(&res.properties, "kms_key_id").is_none()
    {
        push_finding(
            findings,
            "MAPLE-IAC-003",
            None,
            res,
            None,
            format!(
                "Terraform EBS volume '{}' omits encryption at rest",
                res.name
            ),
        );
    }

    // --- MAPLE-IAC-004: Public S3 / Azure Storage / GCP Storage / DB ---
    if kind == "aws_s3_bucket" {
        let public_acl = get_prop(&res.properties, "acl")
            .and_then(PropVal::as_str)
            .filter(|acl| {
                matches!(
                    acl.to_ascii_lowercase().as_str(),
                    "public-read" | "public-read-write" | "authenticated-read"
                )
            });
        let blocked_by_companion = tf_s3_acl_blocked_buckets.contains(&res.name)
            || get_prop(&res.properties, "bucket")
                .and_then(PropVal::as_str)
                .is_some_and(|b| tf_s3_acl_blocked_buckets.contains(b.trim()));
        if let Some(acl) = public_acl
            && !blocked_by_companion
        {
            push_finding(
                findings,
                "MAPLE-IAC-004",
                None,
                res,
                None,
                format!("S3 bucket '{}' uses public ACL '{acl}'", res.name),
            );
        }
        // S3 versioning explicitly disabled
        if let Some(ver) = get_prop(&res.properties, "versioning").and_then(PropVal::as_map)
            && get_prop(ver, "enabled").and_then(PropVal::as_bool) == Some(false)
        {
            push_finding(
                findings,
                "MAPLE-IAC-012",
                Some("CWE-284"),
                res,
                None,
                format!(
                    "S3 bucket '{}' explicitly disables object versioning",
                    res.name
                ),
            );
        }
    }
    if kind == "aws_s3_bucket_acl"
        && let Some(acl) = get_prop(&res.properties, "acl").and_then(PropVal::as_str)
        && matches!(
            acl.to_ascii_lowercase().as_str(),
            "public-read" | "public-read-write" | "authenticated-read"
        )
    {
        let blocked_by_companion = get_prop(&res.properties, "bucket")
            .and_then(PropVal::as_str)
            .is_some_and(|b| {
                let t = b.trim();
                tf_s3_acl_blocked_buckets.contains(t)
                    || extract_tf_s3_bucket_ref(t)
                        .is_some_and(|r| tf_s3_acl_blocked_buckets.contains(&r))
            });
        if !blocked_by_companion {
            push_finding(
                findings,
                "MAPLE-IAC-004",
                None,
                res,
                None,
                format!("S3 bucket ACL '{}' uses public ACL '{acl}'", res.name),
            );
        }
    }
    if kind == "aws_s3_bucket_versioning"
        && let Some(vc) =
            get_prop(&res.properties, "versioning_configuration").and_then(PropVal::as_map)
        && get_prop(vc, "status")
            .and_then(PropVal::as_str)
            .is_some_and(|s| {
                matches!(
                    s.trim().to_ascii_lowercase().as_str(),
                    "disabled" | "suspended"
                )
            })
    {
        push_finding(
            findings,
            "MAPLE-IAC-012",
            Some("CWE-284"),
            res,
            None,
            format!(
                "S3 bucket versioning '{}' explicitly disables or suspends versioning",
                res.name
            ),
        );
    }
    if kind == "aws_s3_bucket_public_access_block" {
        let any_false = [
            "block_public_acls",
            "block_public_policy",
            "restrict_public_buckets",
        ]
        .iter()
        .any(|k| get_prop(&res.properties, k).and_then(PropVal::as_bool) == Some(false));
        if any_false {
            push_finding(
                findings,
                "MAPLE-IAC-004",
                None,
                res,
                None,
                format!(
                    "S3 public access block '{}' disables one or more public-block flags",
                    res.name
                ),
            );
        }
    }
    if matches!(
        kind,
        "aws_db_instance"
            | "aws_rds_cluster"
            | "aws_rds_cluster_instance"
            | "aws_redshift_cluster"
            | "aws_dms_replication_instance"
    ) && get_prop(&res.properties, "publicly_accessible").and_then(PropVal::as_bool)
        == Some(true)
    {
        push_finding(
            findings,
            "MAPLE-IAC-004",
            None,
            res,
            None,
            format!("Database '{}.{}' is publicly accessible", kind, res.name),
        );
    }
    if kind == "azurerm_storage_account"
        && (get_prop(&res.properties, "allow_blob_public_access").and_then(PropVal::as_bool)
            == Some(true)
            || get_prop(&res.properties, "allow_nested_items_to_be_public")
                .and_then(PropVal::as_bool)
                == Some(true))
    {
        push_finding(
            findings,
            "MAPLE-IAC-004",
            None,
            res,
            None,
            format!(
                "Azure storage account '{}' allows public blob access",
                res.name
            ),
        );
    }
    if kind == "azurerm_storage_container"
        && let Some(acc) =
            get_prop(&res.properties, "container_access_type").and_then(PropVal::as_str)
        && matches!(acc.to_ascii_lowercase().as_str(), "blob" | "container")
    {
        push_finding(
            findings,
            "MAPLE-IAC-004",
            None,
            res,
            None,
            format!(
                "Azure storage container '{}' allows public access ('{acc}')",
                res.name
            ),
        );
    }
    if kind.starts_with("google_storage_bucket_iam_") {
        let is_gcp_public = ["member", "members", "policy_data"].iter().any(|k| {
            get_prop(&res.properties, k).is_some_and(|v| {
                let s = v.to_summary_string();
                s.contains("allUsers") || s.contains("allAuthenticatedUsers")
            })
        });
        if is_gcp_public {
            push_finding(
                findings,
                "MAPLE-IAC-004",
                None,
                res,
                None,
                format!(
                    "GCP storage bucket IAM '{}.{}' grants public access to allUsers/allAuthenticatedUsers",
                    kind, res.name
                ),
            );
        }
    }
    if kind == "google_sql_database_instance"
        && let Some(settings) = get_prop(&res.properties, "settings").and_then(PropVal::as_map)
        && let Some(ip_cfg) = get_prop(settings, "ip_configuration").and_then(PropVal::as_map)
    {
        let mut saw_open_net = false;
        for net in get_all_props(ip_cfg, "authorized_networks") {
            let s = net.to_summary_string();
            if s.contains("0.0.0.0/0") || s.contains("::/0") {
                saw_open_net = true;
                push_finding(
                    findings,
                    "MAPLE-IAC-001",
                    None,
                    res,
                    None,
                    format!("GCP Cloud SQL instance '{}' authorizes 0.0.0.0/0", res.name),
                );
            }
        }
        if get_prop(ip_cfg, "ipv4_enabled").and_then(PropVal::as_bool) == Some(true)
            && !saw_open_net
        {
            push_finding(
                findings,
                "MAPLE-IAC-004",
                None,
                res,
                None,
                format!(
                    "GCP Cloud SQL instance '{}' enables public IPv4 (ipv4_enabled = true)",
                    res.name
                ),
            );
        }
    }

    // --- MAPLE-IAC-005: Wildcard IAM & AWS resource policies ---
    if matches!(
        kind,
        "aws_iam_policy"
            | "aws_iam_role_policy"
            | "aws_iam_user_policy"
            | "aws_iam_group_policy"
            | "aws_s3_bucket_policy"
            | "aws_iam_role"
            | "aws_sns_topic"
            | "aws_sns_topic_policy"
            | "aws_sqs_queue"
            | "aws_sqs_queue_policy"
            | "aws_ecr_repository_policy"
            | "aws_kms_key"
            | "aws_secretsmanager_secret_policy"
            | "aws_elasticsearch_domain_policy"
            | "aws_elasticsearch_domain"
            | "aws_opensearch_domain"
            | "aws_opensearch_domain_policy"
    ) {
        for key in ["policy", "assume_role_policy", "access_policies"] {
            if let Some(pol) = get_prop(&res.properties, key) {
                check_iam_policy_doc_propval(res, pol, findings);
            }
        }
    }
    if kind == "aws_iam_role" {
        for inline in get_all_props(&res.properties, "inline_policy") {
            if let Some(imap) = inline.as_map()
                && let Some(pol) = get_prop(imap, "policy")
            {
                check_iam_policy_doc_propval(res, pol, findings);
            }
        }
    }
    if kind == "aws_iam_policy_document" {
        for stmt in get_all_props(&res.properties, "statement") {
            if let Some(smap) = stmt.as_map() {
                check_iam_statement_map(res, smap, findings);
            }
        }
    }

    // --- MAPLE-IAC-007: Hardcoded database passwords in Terraform ---
    if matches!(
        kind,
        "aws_db_instance"
            | "aws_rds_cluster"
            | "aws_redshift_cluster"
            | "azurerm_mssql_server"
            | "azurerm_sql_server"
            | "azurerm_postgresql_server"
            | "azurerm_postgresql_flexible_server"
            | "azurerm_mysql_server"
            | "azurerm_mysql_flexible_server"
    ) {
        for key in [
            "password",
            "master_password",
            "administrator_login_password",
            "administrator_password",
        ] {
            if let Some(pw) = get_prop(&res.properties, key)
                && is_plaintext_secret_literal(pw)
            {
                push_finding(
                    findings,
                    "MAPLE-IAC-007",
                    None,
                    res,
                    None,
                    format!(
                        "Terraform database '{}.{}' embeds a hardcoded plaintext `{key}`",
                        kind, res.name
                    ),
                );
            }
        }
    }

    // --- MAPLE-IAC-006: Cleartext HTTP / weak TLS / HTTPS disabled ---
    if matches!(kind, "aws_lb_listener" | "aws_alb_listener") {
        let proto = get_prop(&res.properties, "protocol")
            .and_then(PropVal::as_str)
            .map(|s| s.to_ascii_uppercase());
        let is_redirect_https = get_all_props(&res.properties, "default_action")
            .iter()
            .any(|a| {
                let s = a.to_summary_string().to_ascii_uppercase();
                s.contains("REDIRECT") && s.contains("HTTPS")
            });
        if proto.as_deref() == Some("HTTP") && !is_redirect_https {
            push_finding(
                findings,
                "MAPLE-IAC-006",
                None,
                res,
                None,
                format!("Load balancer listener '{}' uses cleartext HTTP", res.name),
            );
        }
    }
    if let Some(bad) = find_deprecated_tls_in_props(&res.properties) {
        push_finding(
            findings,
            "MAPLE-IAC-006",
            None,
            res,
            None,
            format!(
                "Terraform resource '{}.{}' uses weak TLS/HTTP policy ({bad})",
                kind, res.name
            ),
        );
    }

    // --- MAPLE-IAC-008: KMS key rotation explicitly disabled ---
    if kind == "aws_kms_key"
        && get_prop(&res.properties, "enable_key_rotation").and_then(PropVal::as_bool)
            == Some(false)
    {
        push_finding(
            findings,
            "MAPLE-IAC-008",
            None,
            res,
            None,
            format!(
                "Terraform KMS key '{}' explicitly disables automatic key rotation",
                res.name
            ),
        );
    }

    // --- MAPLE-IAC-010: CloudTrail & audit logging explicitly disabled ---
    check_audit_logging_disabled(res, findings);

    // --- MAPLE-IAC-012: EC2 IMDSv1 enabled (http_tokens = "optional") ---
    if matches!(
        kind,
        "aws_instance" | "aws_launch_template" | "aws_launch_configuration"
    ) {
        check_ec2_imdsv1(res, &res.properties, findings);
    }

    // --- MAPLE-IAC-012: Auth, GCP GKE/Compute, ALB, Azure Network, RDS Hardening ---
    if has_disable_password_auth_false(&res.properties) {
        push_finding(
            findings,
            "MAPLE-IAC-012",
            None,
            res,
            None,
            format!(
                "Azure Linux VM '{}.{}' enables password authentication (disable_password_authentication = false)",
                kind, res.name
            ),
        );
    }
    if matches!(kind, "aws_lb" | "aws_alb")
        && get_prop(&res.properties, "drop_invalid_header_fields").and_then(PropVal::as_bool)
            == Some(false)
    {
        push_finding(
            findings,
            "MAPLE-IAC-012",
            Some("CWE-284"),
            res,
            None,
            format!("AWS ALB '{}' disables drop_invalid_header_fields", res.name),
        );
    }
    if kind == "azurerm_storage_account_network_rules"
        && get_prop(&res.properties, "default_action")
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
                "Azure storage network rules '{}' sets default_action = Allow",
                res.name
            ),
        );
    }
    if matches!(
        kind,
        "azurerm_storage_account"
            | "azurerm_key_vault"
            | "azurerm_container_registry"
            | "azurerm_eventhub_namespace"
            | "azurerm_servicebus_namespace"
    ) {
        for key in ["network_rules", "network_acls"] {
            for blk in get_all_props(&res.properties, key) {
                if let Some(map) = blk.as_map()
                    && get_prop(map, "default_action")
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
                            "Azure resource '{}.{}' sets {key}.default_action = Allow",
                            kind, res.name
                        ),
                    );
                }
            }
        }
    }
    if matches!(kind, "aws_db_instance" | "aws_rds_cluster_instance")
        && get_prop(&res.properties, "auto_minor_version_upgrade").and_then(PropVal::as_bool)
            == Some(false)
    {
        push_finding(
            findings,
            "MAPLE-IAC-012",
            Some("CWE-284"),
            res,
            None,
            format!(
                "RDS instance '{}' explicitly disables auto_minor_version_upgrade",
                res.name
            ),
        );
    }
    if kind == "aws_db_instance"
        && get_prop(&res.properties, "multi_az").and_then(PropVal::as_bool) == Some(false)
    {
        push_finding(
            findings,
            "MAPLE-IAC-012",
            Some("CWE-284"),
            res,
            None,
            format!(
                "RDS instance '{}' explicitly disables Multi-AZ deployment (multi_az = false)",
                res.name
            ),
        );
    }

    // GCP GKE & Compute Engine hardening
    if kind == "google_container_cluster" {
        check_gcp_gke_cluster(res, findings);
    }
    if matches!(
        kind,
        "google_compute_instance"
            | "google_compute_instance_template"
            | "google_compute_project_metadata"
            | "google_compute_project_metadata_item"
    ) {
        check_gcp_compute_hardening(res, findings);
    }
}

fn check_gcp_firewall_rule(res: &ResourceNode, findings: &mut Vec<IacFinding>) {
    if get_prop(&res.properties, "disabled").and_then(PropVal::as_bool) == Some(true) {
        return;
    }
    if get_prop(&res.properties, "direction")
        .and_then(PropVal::as_str)
        .is_some_and(|d| d.eq_ignore_ascii_case("EGRESS"))
    {
        return;
    }
    let has_open_src = get_prop(&res.properties, "source_ranges").is_some_and(|v| {
        let s = v.to_summary_string();
        s.contains("0.0.0.0/0") || s.contains("::/0")
    });
    if !has_open_src {
        return;
    }

    let allow_blocks = get_all_props(&res.properties, "allow");
    for allow in allow_blocks {
        let Some(amap) = allow.as_map() else {
            continue;
        };
        let proto = get_prop(amap, "protocol")
            .and_then(PropVal::as_str)
            .unwrap_or("");
        if proto.eq_ignore_ascii_case("all") {
            push_finding(
                findings,
                "MAPLE-IAC-001",
                None,
                res,
                None,
                format!(
                    "GCP firewall '{}' allows all protocols from 0.0.0.0/0",
                    res.name
                ),
            );
            continue;
        }
        let ports_opt = get_prop(amap, "ports").and_then(PropVal::as_list);
        let exposes_non_web = match ports_opt {
            None | Some([]) => true,
            Some(list) => list.iter().any(|p| {
                let s = p.as_str().unwrap_or("").trim();
                if let Some((a, b)) = s.split_once('-')
                    && let (Ok(f), Ok(t)) = (a.trim().parse::<i64>(), b.trim().parse::<i64>())
                {
                    return !(f == 80 && t == 80) && !(f == 443 && t == 443);
                }
                if let Ok(n) = s.parse::<i64>() {
                    return n != 80 && n != 443;
                }
                if let Some(n) = p.as_i64() {
                    return n != 80 && n != 443;
                }
                !s.is_empty()
            }),
        };
        if exposes_non_web {
            push_finding(
                findings,
                "MAPLE-IAC-001",
                None,
                res,
                None,
                format!(
                    "GCP firewall '{}' allows 0.0.0.0/0 ingress on non-80/443 ports",
                    res.name
                ),
            );
        }
    }
}

fn check_gcp_gke_cluster(res: &ResourceNode, findings: &mut Vec<IacFinding>) {
    if get_prop(&res.properties, "enable_legacy_abac").and_then(PropVal::as_bool) == Some(true) {
        push_finding(
            findings,
            "MAPLE-IAC-005",
            Some("CWE-284"),
            res,
            None,
            format!(
                "GCP GKE cluster '{}' enables legacy ABAC (enable_legacy_abac = true)",
                res.name
            ),
        );
    }
    if get_prop(&res.properties, "enable_kubernetes_alpha").and_then(PropVal::as_bool) == Some(true)
    {
        push_finding(
            findings,
            "MAPLE-IAC-012",
            Some("CWE-284"),
            res,
            None,
            format!(
                "GCP GKE cluster '{}' enables alpha Kubernetes features (enable_kubernetes_alpha = true)",
                res.name
            ),
        );
    }
    if get_prop(&res.properties, "enable_shielded_nodes").and_then(PropVal::as_bool) == Some(false)
    {
        push_finding(
            findings,
            "MAPLE-IAC-012",
            Some("CWE-284"),
            res,
            None,
            format!(
                "GCP GKE cluster '{}' disables Shielded GKE Nodes (enable_shielded_nodes = false)",
                res.name
            ),
        );
    }
    let issue_client_cert = get_prop(&res.properties, "issue_client_certificate")
        .and_then(PropVal::as_bool)
        == Some(true)
        || get_prop(&res.properties, "master_auth")
            .and_then(PropVal::as_map)
            .and_then(|ma| {
                get_prop(ma, "client_certificate_config")
                    .and_then(PropVal::as_map)
                    .and_then(|cc| get_prop(cc, "issue_client_certificate"))
                    .or_else(|| get_prop(ma, "issue_client_certificate"))
            })
            .and_then(PropVal::as_bool)
            == Some(true);
    if issue_client_cert {
        push_finding(
            findings,
            "MAPLE-IAC-012",
            Some("CWE-284"),
            res,
            None,
            format!(
                "GCP GKE cluster '{}' enables client certificate authentication (issue_client_certificate = true)",
                res.name
            ),
        );
    }
}

fn check_gcp_compute_hardening(res: &ResourceNode, findings: &mut Vec<IacFinding>) {
    let mut check_kv = |k: &str, v: &PropVal| {
        let kc = canon_key(k);
        if kc == "serialportenable" && is_truthy_str_or_bool(v) {
            push_finding(
                findings,
                "MAPLE-IAC-012",
                Some("CWE-284"),
                res,
                None,
                format!(
                    "GCP Compute resource '{}' enables serial port access (serial-port-enable)",
                    res.name
                ),
            );
        } else if kc == "blockprojectsshkeys" && is_falsy_or_off_val(v) {
            push_finding(
                findings,
                "MAPLE-IAC-012",
                Some("CWE-284"),
                res,
                None,
                format!(
                    "GCP Compute resource '{}' disables block-project-ssh-keys",
                    res.name
                ),
            );
        } else if kc == "enableoslogin" && is_falsy_or_off_val(v) {
            push_finding(
                findings,
                "MAPLE-IAC-012",
                Some("CWE-284"),
                res,
                None,
                format!(
                    "GCP Compute resource '{}' explicitly disables OS Login (enable-oslogin = false)",
                    res.name
                ),
            );
        }
    };

    for (k, v) in &res.properties {
        check_kv(k, v);
    }
    if let Some(meta) = get_prop(&res.properties, "metadata").and_then(PropVal::as_map) {
        for (k, v) in meta {
            check_kv(k, v);
        }
    }
    if res.kind == "google_compute_project_metadata_item"
        && let Some(k) = get_prop(&res.properties, "key").and_then(PropVal::as_str)
        && let Some(v) = get_prop(&res.properties, "value")
    {
        check_kv(k, v);
    }
}
