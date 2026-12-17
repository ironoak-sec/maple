//! AWS CloudFormation YAML/JSON rule evaluator.

use super::cdk_eval_helpers::find_deprecated_tls_in_props;
use super::helpers::{get_prop, is_plaintext_secret_literal, push_finding};
use super::iac_checks::{
    check_audit_logging_disabled, check_ec2_imdsv1, check_iac_ingress_rule,
    check_iam_policy_doc_propval, check_nacl_ingress_rule, check_privileged_in_propval,
    find_explicit_encryption_disabled,
};
use super::{IacFinding, PropVal, ResourceNode};

pub(super) fn eval_cfn_resource(res: &ResourceNode, findings: &mut Vec<IacFinding>) {
    let kind = res.kind.as_str();

    // --- MAPLE-IAC-001: Security Group & Network ACL open CIDR ingress ---
    if kind == "AWS::EC2::SecurityGroup" {
        if let Some(rules) =
            get_prop(&res.properties, "SecurityGroupIngress").and_then(PropVal::as_list)
        {
            for rule in rules {
                if let Some(map) = rule.as_map() {
                    check_iac_ingress_rule(res, map, findings);
                }
            }
        }
    } else if kind == "AWS::EC2::SecurityGroupIngress" {
        check_iac_ingress_rule(res, &res.properties, findings);
    } else if kind == "AWS::EC2::NetworkAclEntry" {
        check_nacl_ingress_rule(res, &res.properties, false, findings);
    }

    // --- MAPLE-IAC-002: Privileged ECS container ---
    if kind == "AWS::ECS::TaskDefinition"
        && let Some(defs) = get_prop(&res.properties, "ContainerDefinitions")
    {
        check_privileged_in_propval(res, defs, findings);
    }

    // --- MAPLE-IAC-003: Explicit encryption disabled across ANY CFN resource ---
    let mut emitted_enc = false;
    if let Some(reason) = find_explicit_encryption_disabled(&res.properties, false) {
        emitted_enc = true;
        push_finding(
            findings,
            "MAPLE-IAC-003",
            None,
            res,
            None,
            format!(
                "CloudFormation resource '{}' ({kind}) explicitly disables encryption ({reason})",
                res.name
            ),
        );
    }

    // --- MAPLE-IAC-003 / 007 / 012: RDS DBInstance / DBCluster ---
    if matches!(kind, "AWS::RDS::DBInstance" | "AWS::RDS::DBCluster") {
        let storage_enc = get_prop(&res.properties, "StorageEncrypted").and_then(PropVal::as_bool);
        let has_key = get_prop(&res.properties, "KmsKeyId").is_some();
        let is_aurora_member = kind == "AWS::RDS::DBInstance"
            && (get_prop(&res.properties, "DBClusterIdentifier").is_some()
                || get_prop(&res.properties, "Engine")
                    .and_then(PropVal::as_str)
                    .is_some_and(|e| e.to_ascii_lowercase().contains("aurora")));
        if !emitted_enc && !is_aurora_member && storage_enc.is_none() && !has_key {
            push_finding(
                findings,
                "MAPLE-IAC-003",
                None,
                res,
                None,
                format!(
                    "CloudFormation database '{}' ({kind}) omits StorageEncrypted",
                    res.name
                ),
            );
        }
        if let Some(pw) = get_prop(&res.properties, "MasterUserPassword")
            && is_plaintext_secret_literal(pw)
        {
            push_finding(
                findings,
                "MAPLE-IAC-007",
                None,
                res,
                None,
                format!(
                    "CloudFormation database '{}' embeds plaintext MasterUserPassword",
                    res.name
                ),
            );
        }
        if kind == "AWS::RDS::DBInstance" {
            if get_prop(&res.properties, "AutoMinorVersionUpgrade").and_then(PropVal::as_bool)
                == Some(false)
            {
                push_finding(
                    findings,
                    "MAPLE-IAC-012",
                    Some("CWE-284"),
                    res,
                    None,
                    format!(
                        "CloudFormation RDS instance '{}' explicitly disables AutoMinorVersionUpgrade",
                        res.name
                    ),
                );
            }
            if get_prop(&res.properties, "MultiAZ").and_then(PropVal::as_bool) == Some(false) {
                push_finding(
                    findings,
                    "MAPLE-IAC-012",
                    Some("CWE-284"),
                    res,
                    None,
                    format!(
                        "CloudFormation RDS instance '{}' explicitly disables MultiAZ",
                        res.name
                    ),
                );
            }
        }
    }

    if !emitted_enc && kind == "AWS::SQS::Queue" {
        let has_kms = get_prop(&res.properties, "KmsMasterKeyId").is_some();
        let sqs_sse = get_prop(&res.properties, "SqsManagedSseEnabled").and_then(PropVal::as_bool)
            == Some(true);
        if !has_kms && !sqs_sse {
            push_finding(
                findings,
                "MAPLE-IAC-003",
                None,
                res,
                None,
                format!(
                    "CloudFormation SQS Queue '{}' is missing KmsMasterKeyId encryption",
                    res.name
                ),
            );
        }
    }

    // --- MAPLE-IAC-008: KMS Key rotation explicitly disabled ---
    if kind == "AWS::KMS::Key"
        && get_prop(&res.properties, "EnableKeyRotation").and_then(PropVal::as_bool) == Some(false)
    {
        push_finding(
            findings,
            "MAPLE-IAC-008",
            None,
            res,
            None,
            format!(
                "CloudFormation KMS Key '{}' explicitly disables automatic key rotation",
                res.name
            ),
        );
    }

    // --- MAPLE-IAC-004 & 012: S3 Bucket public access / versioning ---
    if kind == "AWS::S3::Bucket" {
        let pab_blocks_acls = get_prop(&res.properties, "PublicAccessBlockConfiguration")
            .and_then(PropVal::as_map)
            .is_some_and(|pab| {
                get_prop(pab, "BlockPublicAcls").and_then(PropVal::as_bool) == Some(true)
                    && get_prop(pab, "IgnorePublicAcls").and_then(PropVal::as_bool) == Some(true)
            });
        if !pab_blocks_acls
            && let Some(acl) = get_prop(&res.properties, "AccessControl").and_then(PropVal::as_str)
            && matches!(
                acl.to_ascii_lowercase().as_str(),
                "publicread"
                    | "publicreadwrite"
                    | "authenticatedread"
                    | "public-read"
                    | "public-read-write"
            )
        {
            push_finding(
                findings,
                "MAPLE-IAC-004",
                None,
                res,
                None,
                format!(
                    "CloudFormation S3 bucket '{}' has public AccessControl '{acl}'",
                    res.name
                ),
            );
        }
        if let Some(pab) =
            get_prop(&res.properties, "PublicAccessBlockConfiguration").and_then(PropVal::as_map)
        {
            let any_false = [
                "BlockPublicAcls",
                "BlockPublicPolicy",
                "RestrictPublicBuckets",
            ]
            .iter()
            .any(|k| get_prop(pab, k).and_then(PropVal::as_bool) == Some(false));
            if any_false {
                push_finding(
                    findings,
                    "MAPLE-IAC-004",
                    None,
                    res,
                    None,
                    format!(
                        "CloudFormation S3 bucket '{}' disables public access block settings",
                        res.name
                    ),
                );
            }
        }
        if let Some(vc) =
            get_prop(&res.properties, "VersioningConfiguration").and_then(PropVal::as_map)
            && get_prop(vc, "Status")
                .and_then(PropVal::as_str)
                .is_some_and(|s| {
                    matches!(
                        s.trim().to_ascii_lowercase().as_str(),
                        "suspended" | "disabled"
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
                    "CloudFormation S3 bucket '{}' explicitly disables or suspends versioning",
                    res.name
                ),
            );
        }
    }
    if matches!(
        kind,
        "AWS::RDS::DBInstance"
            | "AWS::RDS::DBCluster"
            | "AWS::Redshift::Cluster"
            | "AWS::DMS::ReplicationInstance"
    ) && get_prop(&res.properties, "PubliclyAccessible").and_then(PropVal::as_bool) == Some(true)
    {
        push_finding(
            findings,
            "MAPLE-IAC-004",
            None,
            res,
            None,
            format!(
                "CloudFormation database '{}' is publicly accessible",
                res.name
            ),
        );
    }

    if kind == "AWS::Redshift::Cluster"
        && let Some(pw) = get_prop(&res.properties, "MasterUserPassword")
        && is_plaintext_secret_literal(pw)
    {
        push_finding(
            findings,
            "MAPLE-IAC-007",
            None,
            res,
            None,
            format!(
                "CloudFormation Redshift cluster '{}' embeds plaintext MasterUserPassword",
                res.name
            ),
        );
    }

    // --- MAPLE-IAC-012: EC2 IMDSv1 enabled (MetadataOptions.HttpTokens == "optional") ---
    if matches!(
        kind,
        "AWS::EC2::Instance" | "AWS::EC2::LaunchTemplate" | "AWS::AutoScaling::LaunchConfiguration"
    ) {
        check_ec2_imdsv1(res, &res.properties, findings);
        if kind == "AWS::EC2::LaunchTemplate"
            && let Some(ltd) =
                get_prop(&res.properties, "LaunchTemplateData").and_then(PropVal::as_map)
        {
            check_ec2_imdsv1(res, ltd, findings);
        }
    }

    // --- MAPLE-IAC-005: Wildcard IAM & AWS resource policies ---
    for key in [
        "PolicyDocument",
        "AssumeRolePolicyDocument",
        "KeyPolicy",
        "RepositoryPolicyText",
        "ResourcePolicy",
        "AccessPolicies",
    ] {
        if let Some(pol) = get_prop(&res.properties, key) {
            check_iam_policy_doc_propval(res, pol, findings);
        }
    }
    if let Some(policies) = get_prop(&res.properties, "Policies").and_then(PropVal::as_list) {
        for p in policies {
            if let Some(pmap) = p.as_map()
                && let Some(doc) = get_prop(pmap, "PolicyDocument")
            {
                check_iam_policy_doc_propval(res, doc, findings);
            }
        }
    }

    // --- MAPLE-IAC-006: Cleartext HTTP / weak TLS ---
    if kind == "AWS::ElasticLoadBalancingV2::Listener" {
        let proto = get_prop(&res.properties, "Protocol")
            .and_then(PropVal::as_str)
            .map(|s| s.to_ascii_uppercase());
        let is_redirect_https = get_prop(&res.properties, "DefaultActions")
            .map(PropVal::to_summary_string)
            .is_some_and(|s| {
                let u = s.to_ascii_uppercase();
                u.contains("REDIRECT") && u.contains("HTTPS")
            });
        if proto.as_deref() == Some("HTTP") && !is_redirect_https {
            push_finding(
                findings,
                "MAPLE-IAC-006",
                None,
                res,
                None,
                format!(
                    "CloudFormation listener '{}' serves cleartext HTTP",
                    res.name
                ),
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
                "CloudFormation resource '{}' ({kind}) uses weak TLS/HTTP policy ({bad})",
                res.name
            ),
        );
    }

    // --- MAPLE-IAC-012: ALB drop_invalid_header_fields disabled ---
    if kind == "AWS::ElasticLoadBalancingV2::LoadBalancer"
        && let Some(attrs) =
            get_prop(&res.properties, "LoadBalancerAttributes").and_then(PropVal::as_list)
    {
        for attr in attrs {
            if let Some(amap) = attr.as_map() {
                let k = get_prop(amap, "Key")
                    .and_then(PropVal::as_str)
                    .unwrap_or("");
                let v = get_prop(amap, "Value");
                if k.eq_ignore_ascii_case("routing.http.drop_invalid_header_fields.enabled")
                    && v.and_then(PropVal::as_bool) == Some(false)
                {
                    push_finding(
                        findings,
                        "MAPLE-IAC-012",
                        Some("CWE-284"),
                        res,
                        None,
                        format!(
                            "CloudFormation ALB '{}' disables routing.http.drop_invalid_header_fields.enabled",
                            res.name
                        ),
                    );
                }
                if k.eq_ignore_ascii_case("access_logs.s3.enabled")
                    && v.and_then(PropVal::as_bool) == Some(false)
                {
                    push_finding(
                        findings,
                        "MAPLE-IAC-010",
                        None,
                        res,
                        None,
                        format!(
                            "CloudFormation ALB '{}' explicitly disables access_logs.s3.enabled",
                            res.name
                        ),
                    );
                }
            }
        }
    }

    // --- MAPLE-IAC-010: CloudTrail & audit logging explicitly disabled ---
    check_audit_logging_disabled(res, findings);
}
