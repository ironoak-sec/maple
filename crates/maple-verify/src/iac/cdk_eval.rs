//! Rule Evaluator 1: AWS CDK v2 (MAPLE-CDK-001 .. MAPLE-CDK-015).

use super::cdk_eval_helpers::{
    block_devices_has_unencrypted_ebs, check_cdk_env_secrets, eval_cdk_009_encryption,
    eval_cdk_012_tls, is_auth_type_none, is_cdk_block_public_access_all,
    is_only_web_port_80_or_443, is_open_internet_peer, is_overly_permissive_managed_policy,
    prop_contains_any_principal, prop_contains_wildcard,
};
use super::helpers::{
    canon_key, get_prop, is_plaintext_secret_literal, is_secret_key_name, push_finding,
};
use super::iac_checks::check_iac_ingress_rule;
use super::{IacFinding, PropVal, ResourceNode};

// =============================================================================
// Rule Evaluator 1: AWS CDK v2 (MAPLE-CDK-001 .. MAPLE-CDK-015)
// =============================================================================

pub(super) fn eval_cdk_resource(res: &ResourceNode, findings: &mut Vec<IacFinding>) {
    let short_kind = res.kind.rsplit('.').next().unwrap_or(res.kind.as_str());
    let full_lower = res.kind.to_ascii_lowercase();

    // --- MAPLE-CDK-001, 002, 003: S3 Bucket ---
    if short_kind == "Bucket" || short_kind == "CfnBucket" {
        // MAPLE-CDK-001: Public access / missing BlockPublicAccess.BLOCK_ALL
        let public_read = get_prop(&res.properties, "publicReadAccess")
            .and_then(PropVal::as_bool)
            .unwrap_or(false);
        let grant_public_call = res
            .mutation_calls
            .iter()
            .find(|m| canon_key(&m.method) == "grantpublicaccess");
        let acl_public = get_prop(&res.properties, "accessControl")
            .and_then(PropVal::as_str)
            .is_some_and(|s| {
                let u = s.to_ascii_uppercase();
                u.contains("PUBLIC_READ") || u.contains("PUBLIC_READ_WRITE")
            });
        let has_block_all =
            is_cdk_block_public_access_all(get_prop(&res.properties, "blockPublicAccess"));

        if let Some(m) = grant_public_call {
            push_finding(
                findings,
                "MAPLE-CDK-001",
                None,
                res,
                Some((m.byte_span, m.line)),
                format!(
                    "S3 bucket '{}' grants public access via {}()",
                    res.name, m.method
                ),
            );
        } else if public_read || acl_public {
            push_finding(
                findings,
                "MAPLE-CDK-001",
                None,
                res,
                None,
                format!("S3 bucket '{}' explicitly allows public access", res.name),
            );
        } else if !has_block_all && (!res.properties.is_empty() || res.mutation_calls.is_empty()) {
            push_finding(
                findings,
                "MAPLE-CDK-001",
                None,
                res,
                None,
                format!(
                    "S3 bucket '{}' is missing BlockPublicAccess.BLOCK_ALL",
                    res.name
                ),
            );
        }

        // MAPLE-CDK-002: S3 unencrypted
        // Skip synthetic bucket nodes created only from a mutator call with no constructor props.
        if !(res.properties.is_empty() && !res.mutation_calls.is_empty()) {
            let enc_prop = get_prop(&res.properties, "encryption");
            let enc_key = get_prop(&res.properties, "encryptionKey");
            let explicitly_unencrypted = enc_prop
                .and_then(PropVal::as_str)
                .is_some_and(|s| s.to_ascii_uppercase().contains("UNENCRYPTED"));
            if explicitly_unencrypted || (enc_prop.is_none() && enc_key.is_none()) {
                push_finding(
                    findings,
                    "MAPLE-CDK-002",
                    None,
                    res,
                    None,
                    format!(
                        "S3 bucket '{}' does not enable encryption at rest",
                        res.name
                    ),
                );
            }

            // MAPLE-CDK-003: S3 missing enforceSSL: true
            let enforce_ssl = get_prop(&res.properties, "enforceSSL").and_then(PropVal::as_bool);
            if enforce_ssl != Some(true) {
                push_finding(
                    findings,
                    "MAPLE-CDK-003",
                    None,
                    res,
                    None,
                    format!(
                        "S3 bucket '{}' does not enforce SSL/TLS (enforceSSL: true missing or false)",
                        res.name
                    ),
                );
            }
        }
    }

    // --- MAPLE-CDK-004: EC2 Security Group open ingress on non-80/443 ports ---
    if matches!(
        short_kind,
        "SecurityGroup" | "CfnSecurityGroup" | "CfnSecurityGroupIngress"
    ) {
        if short_kind == "CfnSecurityGroup"
            && let Some(rules) =
                get_prop(&res.properties, "securityGroupIngress").and_then(PropVal::as_list)
        {
            for rule in rules {
                if let Some(map) = rule.as_map() {
                    check_iac_ingress_rule(res, map, findings);
                }
            }
        }
        if short_kind == "CfnSecurityGroupIngress" {
            check_iac_ingress_rule(res, &res.properties, findings);
        }
        for m in &res.mutation_calls {
            if canon_key(&m.method) == "addingressrule" {
                let peer_str = m
                    .args
                    .first()
                    .or_else(|| get_prop(&m.kwargs, "peer"))
                    .map(PropVal::to_summary_string)
                    .unwrap_or_default();
                let port_str = m
                    .args
                    .get(1)
                    .or_else(|| get_prop(&m.kwargs, "connection"))
                    .map(PropVal::to_summary_string)
                    .unwrap_or_default();

                if is_open_internet_peer(&peer_str) && !is_only_web_port_80_or_443(&port_str) {
                    push_finding(
                        findings,
                        "MAPLE-CDK-004",
                        None,
                        res,
                        Some((m.byte_span, m.line)),
                        format!(
                            "Security group '{}' allows internet ingress ({peer_str}) on non-80/443 port ({port_str})",
                            res.name
                        ),
                    );
                }
            }
        }
    }

    // --- MAPLE-CDK-005: IAM wildcard actions/resources, AnyPrincipal, AdministratorAccess ---
    if short_kind == "PolicyStatement" {
        let is_deny = get_prop(&res.properties, "effect")
            .and_then(PropVal::as_str)
            .is_some_and(|s| s.to_ascii_uppercase().contains("DENY"));
        if !is_deny {
            let has_wild_action = prop_contains_wildcard(get_prop(&res.properties, "actions"));
            let has_wild_resource = prop_contains_wildcard(get_prop(&res.properties, "resources"));
            let has_any_principal =
                get_prop(&res.properties, "principals").is_some_and(prop_contains_any_principal);

            if has_any_principal {
                push_finding(
                    findings,
                    "MAPLE-CDK-005",
                    None,
                    res,
                    None,
                    "IAM PolicyStatement grants access to AnyPrincipal / wildcard principal"
                        .to_string(),
                );
            } else if has_wild_action
                && (has_wild_resource || get_prop(&res.properties, "resources").is_none())
            {
                push_finding(
                    findings,
                    "MAPLE-CDK-005",
                    None,
                    res,
                    None,
                    "IAM PolicyStatement allows wildcard actions and resources ('*')".to_string(),
                );
            } else if has_wild_action {
                push_finding(
                    findings,
                    "MAPLE-CDK-005",
                    None,
                    res,
                    None,
                    "IAM PolicyStatement allows wildcard actions ('*')".to_string(),
                );
            }
        }
    }

    if short_kind == "ManagedPolicy"
        && let Some(name) = get_prop(&res.properties, "managedPolicyName").and_then(PropVal::as_str)
        && is_overly_permissive_managed_policy(name)
    {
        push_finding(
            findings,
            "MAPLE-CDK-005",
            None,
            res,
            None,
            format!("IAM uses overly permissive AWS managed policy '{name}'"),
        );
    }

    if short_kind == "Role" {
        if let Some(assumed_by) = get_prop(&res.properties, "assumedBy")
            && prop_contains_any_principal(assumed_by)
        {
            push_finding(
                findings,
                "MAPLE-CDK-005",
                None,
                res,
                None,
                format!("IAM Role '{}' can be assumed by AnyPrincipal", res.name),
            );
        }
        if let Some(mp) = get_prop(&res.properties, "managedPolicies")
            && is_overly_permissive_managed_policy(&mp.to_summary_string())
        {
            push_finding(
                findings,
                "MAPLE-CDK-005",
                None,
                res,
                None,
                format!(
                    "IAM Role '{}' attaches AdministratorAccess managed policy",
                    res.name
                ),
            );
        }
    }

    // --- MAPLE-CDK-006 & 007: RDS / Redshift CfnCluster ---
    if matches!(
        short_kind,
        "DatabaseInstance"
            | "DatabaseCluster"
            | "DatabaseInstanceFromSnapshot"
            | "ServerlessCluster"
            | "CfnDBInstance"
            | "CfnDBCluster"
    ) {
        if get_prop(&res.properties, "publiclyAccessible").and_then(PropVal::as_bool) == Some(true)
        {
            push_finding(
                findings,
                "MAPLE-CDK-006",
                None,
                res,
                None,
                format!("RDS database '{}' is publicly accessible", res.name),
            );
        }
        let encrypted = get_prop(&res.properties, "storageEncrypted").and_then(PropVal::as_bool);
        let has_key = get_prop(&res.properties, "storageEncryptionKey").is_some()
            || get_prop(&res.properties, "kmsKeyId").is_some();
        if encrypted == Some(false) || (encrypted.is_none() && !has_key) {
            push_finding(
                findings,
                "MAPLE-CDK-007",
                None,
                res,
                None,
                format!(
                    "RDS database '{}' has storageEncrypted disabled or omitted",
                    res.name
                ),
            );
        }
        if let Some(pw) = get_prop(&res.properties, "masterUserPassword")
            && is_plaintext_secret_literal(pw)
        {
            push_finding(
                findings,
                "MAPLE-CDK-008",
                None,
                res,
                None,
                format!(
                    "Database '{}' specifies a hardcoded plaintext masterUserPassword",
                    res.name
                ),
            );
        }
    }

    if short_kind == "CfnCluster" {
        if get_prop(&res.properties, "publiclyAccessible").and_then(PropVal::as_bool) == Some(true)
        {
            push_finding(
                findings,
                "MAPLE-CDK-006",
                None,
                res,
                None,
                format!("Redshift CfnCluster '{}' is publicly accessible", res.name),
            );
        }
        if let Some(pw) = get_prop(&res.properties, "masterUserPassword")
            && is_plaintext_secret_literal(pw)
        {
            push_finding(
                findings,
                "MAPLE-CDK-008",
                None,
                res,
                None,
                format!(
                    "Redshift CfnCluster '{}' specifies a hardcoded plaintext masterUserPassword",
                    res.name
                ),
            );
        }
    }

    // --- MAPLE-CDK-008: Hardcoded secret ---
    if res.kind == "cdk.SecretValue.unsafePlainText" {
        push_finding(
            findings,
            "MAPLE-CDK-008",
            None,
            res,
            None,
            "Hardcoded plaintext secret passed to SecretValue.unsafePlainText()".to_string(),
        );
    }

    if matches!(
        short_kind,
        "Function"
            | "NodejsFunction"
            | "PythonFunction"
            | "DockerImageFunction"
            | "ContainerDefinition"
            | "TaskDefinition"
            | "FargateTaskDefinition"
            | "Ec2TaskDefinition"
    ) {
        if let Some(env_map) = get_prop(&res.properties, "environment").and_then(PropVal::as_map) {
            check_cdk_env_secrets(res, env_map, None, findings);
        }
        for m in &res.mutation_calls {
            let mc = canon_key(&m.method);
            if mc == "addenvironment" {
                if let (Some(k), Some(v)) = (
                    m.args.first().and_then(PropVal::as_str),
                    m.args.get(1).and_then(PropVal::is_literal_str),
                ) && is_secret_key_name(k)
                    && !v.trim().is_empty()
                {
                    push_finding(
                        findings,
                        "MAPLE-CDK-008",
                        None,
                        res,
                        Some((m.byte_span, m.line)),
                        format!("Hardcoded secret in environment variable '{k}'"),
                    );
                }
            } else if mc == "addcontainer" {
                // `task.addContainer('app', { environment: { API_KEY: 'sk-...' }, privileged: true })`
                if let Some(opts) = m.args.get(1).and_then(PropVal::as_map) {
                    if let Some(env_map) = get_prop(opts, "environment").and_then(PropVal::as_map) {
                        check_cdk_env_secrets(res, env_map, Some((m.byte_span, m.line)), findings);
                    }
                    if get_prop(opts, "privileged").and_then(PropVal::as_bool) == Some(true) {
                        push_finding(
                            findings,
                            "MAPLE-CDK-013",
                            None,
                            res,
                            Some((m.byte_span, m.line)),
                            format!(
                                "ECS container added to '{}' runs in privileged mode",
                                res.name
                            ),
                        );
                    }
                }
                if let Some(env_map) = get_prop(&m.kwargs, "environment").and_then(PropVal::as_map)
                {
                    check_cdk_env_secrets(res, env_map, Some((m.byte_span, m.line)), findings);
                }
                if get_prop(&m.kwargs, "privileged").and_then(PropVal::as_bool) == Some(true) {
                    push_finding(
                        findings,
                        "MAPLE-CDK-013",
                        None,
                        res,
                        Some((m.byte_span, m.line)),
                        format!(
                            "ECS container added to '{}' runs in privileged mode",
                            res.name
                        ),
                    );
                }
            }
        }
    }

    // --- MAPLE-CDK-009: Unencrypted EBS / EFS / SQS / SNS / Kinesis / DynamoDB / OpenSearch / Redshift / ElastiCache ---
    eval_cdk_009_encryption(res, short_kind, &full_lower, findings);

    // --- MAPLE-CDK-010: KMS key rotation disabled ---
    if (short_kind == "Key" || short_kind == "CfnKey")
        && get_prop(&res.properties, "enableKeyRotation").and_then(PropVal::as_bool) != Some(true)
    {
        push_finding(
            findings,
            "MAPLE-CDK-010",
            None,
            res,
            None,
            format!(
                "KMS key '{}' does not enable automatic key rotation",
                res.name
            ),
        );
    }

    // --- MAPLE-CDK-011: Unauthenticated Lambda Function URL / API Gateway method ---
    if short_kind == "FunctionUrl" {
        let auth = get_prop(&res.properties, "authType").map(PropVal::to_summary_string);
        if auth.as_deref().is_some_and(is_auth_type_none) {
            push_finding(
                findings,
                "MAPLE-CDK-011",
                None,
                res,
                None,
                format!(
                    "Lambda FunctionUrl '{}' allows unauthenticated access (NONE)",
                    res.name
                ),
            );
        }
    }

    if matches!(
        short_kind,
        "Function" | "NodejsFunction" | "PythonFunction" | "DockerImageFunction"
    ) {
        for m in &res.mutation_calls {
            if canon_key(&m.method) == "addfunctionurl" {
                let auth_opt = m
                    .args
                    .first()
                    .and_then(PropVal::as_map)
                    .and_then(|map| get_prop(map, "authType"))
                    .or_else(|| get_prop(&m.kwargs, "authType"));
                if auth_opt.is_some_and(|v| is_auth_type_none(&v.to_summary_string())) {
                    push_finding(
                        findings,
                        "MAPLE-CDK-011",
                        None,
                        res,
                        Some((m.byte_span, m.line)),
                        format!(
                            "Lambda '{}' Function URL configured with authType NONE",
                            res.name
                        ),
                    );
                }
            }
        }
    }

    if short_kind == "Method" {
        let auth = get_prop(&res.properties, "authorizationType").map(PropVal::to_summary_string);
        let has_authorizer = get_prop(&res.properties, "authorizer").is_some();
        let api_key = get_prop(&res.properties, "apiKeyRequired")
            .and_then(PropVal::as_bool)
            .unwrap_or(false);
        if !has_authorizer
            && !api_key
            && (auth.is_none() || auth.as_deref().is_some_and(is_auth_type_none))
        {
            push_finding(
                findings,
                "MAPLE-CDK-011",
                None,
                res,
                None,
                format!("API Gateway Method '{}' lacks authorization", res.name),
            );
        }
    }

    for m in &res.mutation_calls {
        if canon_key(&m.method) == "addmethod" {
            let http_verb = m
                .args
                .first()
                .and_then(PropVal::as_str)
                .or_else(|| get_prop(&m.kwargs, "httpMethod").and_then(PropVal::as_str))
                .unwrap_or("");
            if http_verb.eq_ignore_ascii_case("OPTIONS") {
                continue;
            }
            // Method options can be 3rd positional arg (TS) or kwargs (Python)
            let opts_map = m.args.get(2).and_then(PropVal::as_map);
            let auth = opts_map
                .and_then(|o| get_prop(o, "authorizationType"))
                .or_else(|| get_prop(&m.kwargs, "authorizationType"))
                .map(PropVal::to_summary_string);
            let has_authorizer = opts_map
                .and_then(|o| get_prop(o, "authorizer"))
                .or_else(|| get_prop(&m.kwargs, "authorizer"))
                .is_some();
            let api_key = opts_map
                .and_then(|o| get_prop(o, "apiKeyRequired"))
                .or_else(|| get_prop(&m.kwargs, "apiKeyRequired"))
                .and_then(PropVal::as_bool)
                .unwrap_or(false);

            if !has_authorizer
                && !api_key
                && (auth.is_none() || auth.as_deref().is_some_and(is_auth_type_none))
            {
                push_finding(
                    findings,
                    "MAPLE-CDK-011",
                    None,
                    res,
                    Some((m.byte_span, m.line)),
                    format!(
                        "API Gateway method '{http_verb}' on '{}' has no authorization configured",
                        res.name
                    ),
                );
            }
        }
    }

    // --- MAPLE-CDK-012: Plaintext HTTP / deprecated TLS ---
    eval_cdk_012_tls(res, short_kind, findings);

    // --- MAPLE-CDK-013: Privileged ECS/CodeBuild or EC2 IMDSv1 ---
    if short_kind == "ContainerDefinition"
        && get_prop(&res.properties, "privileged").and_then(PropVal::as_bool) == Some(true)
    {
        push_finding(
            findings,
            "MAPLE-CDK-013",
            None,
            res,
            None,
            format!(
                "ECS ContainerDefinition '{}' runs in privileged mode",
                res.name
            ),
        );
    }

    if matches!(short_kind, "Project" | "PipelineProject") {
        let direct_priv = get_prop(&res.properties, "privileged").and_then(PropVal::as_bool);
        let env_priv = get_prop(&res.properties, "environment")
            .and_then(PropVal::as_map)
            .and_then(|e| get_prop(e, "privileged"))
            .and_then(PropVal::as_bool);
        if direct_priv == Some(true) || env_priv == Some(true) {
            push_finding(
                findings,
                "MAPLE-CDK-013",
                None,
                res,
                None,
                format!(
                    "CodeBuild project '{}' enables privileged container mode",
                    res.name
                ),
            );
        }
    }

    if matches!(
        short_kind,
        "Instance" | "LaunchTemplate" | "AutoScalingGroup"
    ) {
        let imdsv2 = get_prop(&res.properties, "requireImdsv2").and_then(PropVal::as_bool);
        let http_tokens_opt = get_prop(&res.properties, "httpTokens")
            .and_then(PropVal::as_str)
            .is_some_and(|s| s.to_ascii_uppercase().contains("OPTIONAL"));
        if imdsv2 == Some(false) || http_tokens_opt {
            push_finding(
                findings,
                "MAPLE-CDK-013",
                None,
                res,
                None,
                format!(
                    "EC2 resource '{}' allows IMDSv1 (requireImdsv2 is false)",
                    res.name
                ),
            );
        }
        if let Some(devices) = get_prop(&res.properties, "blockDevices")
            && block_devices_has_unencrypted_ebs(devices)
        {
            push_finding(
                findings,
                "MAPLE-CDK-009",
                None,
                res,
                None,
                format!(
                    "EC2 resource '{}' configures an unencrypted EBS block device",
                    res.name
                ),
            );
        }
    }

    // --- MAPLE-CDK-014: Public EKS endpoint or ECR mutable tags / scan-on-push disabled ---
    if (short_kind == "Cluster" || short_kind == "FargateCluster")
        && full_lower.contains("eks")
        && let Some(ep) = get_prop(&res.properties, "endpointAccess").and_then(PropVal::as_str)
    {
        let u = ep.to_ascii_uppercase();
        if u.contains("PUBLIC") && !u.ends_with(".PRIVATE") {
            push_finding(
                findings,
                "MAPLE-CDK-014",
                None,
                res,
                None,
                format!(
                    "EKS cluster '{}' exposes a public API endpoint ({ep})",
                    res.name
                ),
            );
        }
    }

    if short_kind == "Repository" {
        let mutability_bad = get_prop(&res.properties, "imageTagMutability")
            .and_then(PropVal::as_str)
            .is_some_and(|s| {
                let u = s.to_ascii_uppercase();
                u.ends_with("MUTABLE") && !u.contains("IMMUTABLE")
            });
        let scan_disabled =
            get_prop(&res.properties, "imageScanOnPush").and_then(PropVal::as_bool) == Some(false);
        if mutability_bad || scan_disabled {
            push_finding(
                findings,
                "MAPLE-CDK-014",
                None,
                res,
                None,
                format!(
                    "ECR repository '{}' allows mutable tags or disables imageScanOnPush",
                    res.name
                ),
            );
        }
    }

    // --- MAPLE-CDK-015: Weak Cognito policy / MFA off, or CloudTrail log validation disabled ---
    if short_kind == "UserPool" {
        let mfa_off = get_prop(&res.properties, "mfa")
            .and_then(PropVal::as_str)
            .is_some_and(|s| {
                let u = s.to_ascii_uppercase();
                u == "OFF" || u.ends_with(".OFF")
            });
        let weak_pw = get_prop(&res.properties, "passwordPolicy")
            .and_then(PropVal::as_map)
            .is_some_and(|pw| {
                let min_len_weak = get_prop(pw, "minLength")
                    .and_then(PropVal::as_i64)
                    .is_some_and(|n| n < 8);
                let disabled_reqs = [
                    "requireLowercase",
                    "requireUppercase",
                    "requireDigits",
                    "requireSymbols",
                ]
                .iter()
                .filter(|k| get_prop(pw, k).and_then(PropVal::as_bool) == Some(false))
                .count();
                min_len_weak || disabled_reqs >= 1
            });
        if mfa_off || weak_pw {
            push_finding(
                findings,
                "MAPLE-CDK-015",
                Some("CWE-521"),
                res,
                None,
                format!(
                    "Cognito UserPool '{}' has MFA disabled or weak password policy",
                    res.name
                ),
            );
        }
    }

    if short_kind == "Trail"
        && get_prop(&res.properties, "enableFileValidation").and_then(PropVal::as_bool)
            == Some(false)
    {
        push_finding(
            findings,
            "MAPLE-CDK-015",
            Some("CWE-778"),
            res,
            None,
            format!(
                "CloudTrail trail '{}' disables log file validation",
                res.name
            ),
        );
    }
}
