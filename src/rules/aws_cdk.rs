//! Static AWS CDK v2 security analyzer for TypeScript (`aws-cdk-lib`) and Python (`aws_cdk`).
//!
//! Operates directly on Ironoak's parsed CST/IR without requiring `cdk synth`,
//! catching cloud misconfigurations before deployment.

use crate::rules::{FileContext, RulePack};
use crate::{Confidence, Finding, Location, RuleMeta, Severity};

pub fn rules() -> Vec<RuleMeta> {
    vec![
        RuleMeta {
            id: "MAPLE-CDK-001".into(),
            name: "cdk-s3-public-access".into(),
            short_description: "S3 bucket allows public access or omits BlockPublicAccess.BLOCK_ALL".into(),
            help: "Configure `blockPublicAccess: s3.BlockPublicAccess.BLOCK_ALL` (Python: `block_public_access=s3.BlockPublicAccess.BLOCK_ALL`) and avoid `publicReadAccess: true`.".into(),
            severity: Severity::High,
            confidence: Confidence::High,
            cwes: vec!["CWE-284".into()],
            languages: vec!["typescript".into(), "python".into()],
            pack: RulePack::AwsCdk,
        },
        RuleMeta {
            id: "MAPLE-CDK-002".into(),
            name: "cdk-s3-unencrypted".into(),
            short_description: "S3 bucket is unencrypted or does not configure server-side encryption".into(),
            help: "Configure `encryption: s3.BucketEncryption.KMS_MANAGED` or `S3_MANAGED` on S3 buckets.".into(),
            severity: Severity::Medium,
            confidence: Confidence::High,
            cwes: vec!["CWE-311".into()],
            languages: vec!["typescript".into(), "python".into()],
            pack: RulePack::AwsCdk,
        },
        RuleMeta {
            id: "MAPLE-CDK-003".into(),
            name: "cdk-s3-no-ssl".into(),
            short_description: "S3 bucket does not enforce TLS/SSL transport (`enforceSSL`)".into(),
            help: "Set `enforceSSL: true` (Python: `enforce_ssl=True`) to deny non-HTTPS requests.".into(),
            severity: Severity::Medium,
            confidence: Confidence::High,
            cwes: vec!["CWE-319".into()],
            languages: vec!["typescript".into(), "python".into()],
            pack: RulePack::AwsCdk,
        },
        RuleMeta {
            id: "MAPLE-CDK-004".into(),
            name: "cdk-ec2-sg-open-ingress".into(),
            short_description: "EC2 Security Group allows unrestricted ingress from 0.0.0.0/0 or ::/0".into(),
            help: "Restrict `addIngressRule` / `add_ingress_rule` to specific CIDR blocks or security group peers instead of `Peer.anyIpv4()` / `Peer.anyIpv6()`.".into(),
            severity: Severity::High,
            confidence: Confidence::High,
            cwes: vec!["CWE-284".into()],
            languages: vec!["typescript".into(), "python".into()],
            pack: RulePack::AwsCdk,
        },
        RuleMeta {
            id: "MAPLE-CDK-005".into(),
            name: "cdk-iam-wildcard-policy".into(),
            short_description: "IAM policy or role grants wildcard actions, wildcard resources, AnyPrincipal, or AdministratorAccess".into(),
            help: "Scope IAM actions, resources, and principals to least privilege.".into(),
            severity: Severity::High,
            confidence: Confidence::High,
            cwes: vec!["CWE-269".into()],
            languages: vec!["typescript".into(), "python".into()],
            pack: RulePack::AwsCdk,
        },
        RuleMeta {
            id: "MAPLE-CDK-006".into(),
            name: "cdk-rds-publicly-accessible".into(),
            short_description: "RDS database is configured as publicly accessible".into(),
            help: "Set `publiclyAccessible: false` (Python: `publicly_accessible=False`) and deploy databases in private subnets.".into(),
            severity: Severity::High,
            confidence: Confidence::High,
            cwes: vec!["CWE-284".into()],
            languages: vec!["typescript".into(), "python".into()],
            pack: RulePack::AwsCdk,
        },
        RuleMeta {
            id: "MAPLE-CDK-007".into(),
            name: "cdk-rds-unencrypted".into(),
            short_description: "RDS database disables storage encryption".into(),
            help: "Enable `storageEncrypted: true` (Python: `storage_encrypted=True`) on RDS instances and clusters.".into(),
            severity: Severity::High,
            confidence: Confidence::High,
            cwes: vec!["CWE-311".into()],
            languages: vec!["typescript".into(), "python".into()],
            pack: RulePack::AwsCdk,
        },
        RuleMeta {
            id: "MAPLE-CDK-008".into(),
            name: "cdk-hardcoded-secret".into(),
            short_description: "Hardcoded plaintext secret or credential in AWS CDK construct".into(),
            help: "Avoid `SecretValue.unsafePlainText` and plaintext secrets in Lambda/ECS environment variables; fetch secrets from AWS Secrets Manager or SSM Parameter Store.".into(),
            severity: Severity::Critical,
            confidence: Confidence::High,
            cwes: vec!["CWE-798".into()],
            languages: vec!["typescript".into(), "python".into()],
            pack: RulePack::AwsCdk,
        },
        RuleMeta {
            id: "MAPLE-CDK-009".into(),
            name: "cdk-storage-unencrypted".into(),
            short_description: "AWS data store, queue, topic, stream, or volume disables encryption at rest".into(),
            help: "Enable KMS or AWS-managed encryption at rest for EBS, EFS, SQS, SNS, Kinesis, DynamoDB, OpenSearch, and Redshift constructs.".into(),
            severity: Severity::Medium,
            confidence: Confidence::High,
            cwes: vec!["CWE-311".into()],
            languages: vec!["typescript".into(), "python".into()],
            pack: RulePack::AwsCdk,
        },
        RuleMeta {
            id: "MAPLE-CDK-010".into(),
            name: "cdk-kms-no-rotation".into(),
            short_description: "KMS key disables automatic key rotation".into(),
            help: "Set `enableKeyRotation: true` (Python: `enable_key_rotation=True`) on KMS keys.".into(),
            severity: Severity::Medium,
            confidence: Confidence::High,
            cwes: vec!["CWE-326".into()],
            languages: vec!["typescript".into(), "python".into()],
            pack: RulePack::AwsCdk,
        },
        RuleMeta {
            id: "MAPLE-CDK-011".into(),
            name: "cdk-unauthenticated-endpoint".into(),
            short_description: "Lambda Function URL or API Gateway endpoint allows unauthenticated access".into(),
            help: "Use `AWS_IAM` or Cognito/Lambda authorizers instead of `FunctionUrlAuthType.NONE` / `AuthorizationType.NONE`.".into(),
            severity: Severity::High,
            confidence: Confidence::High,
            cwes: vec!["CWE-306".into()],
            languages: vec!["typescript".into(), "python".into()],
            pack: RulePack::AwsCdk,
        },
        RuleMeta {
            id: "MAPLE-CDK-012".into(),
            name: "cdk-plaintext-or-weak-tls".into(),
            short_description: "CloudFront, ALB, or OpenSearch allows plaintext HTTP or deprecated TLS 1.0/1.1".into(),
            help: "Enforce HTTPS redirect and TLS 1.2+ (`TLS_V1_2_2021` or newer).".into(),
            severity: Severity::High,
            confidence: Confidence::High,
            cwes: vec!["CWE-319".into()],
            languages: vec!["typescript".into(), "python".into()],
            pack: RulePack::AwsCdk,
        },
        RuleMeta {
            id: "MAPLE-CDK-013".into(),
            name: "cdk-privileged-compute-or-imdsv1".into(),
            short_description: "Compute workload runs in privileged mode or allows EC2 IMDSv1".into(),
            help: "Disable `privileged: true` in ECS/CodeBuild and require IMDSv2 (`requireImdsv2: true`) on EC2 instances and launch templates.".into(),
            severity: Severity::High,
            confidence: Confidence::High,
            cwes: vec!["CWE-250".into()],
            languages: vec!["typescript".into(), "python".into()],
            pack: RulePack::AwsCdk,
        },
        RuleMeta {
            id: "MAPLE-CDK-014".into(),
            name: "cdk-eks-public-or-ecr-insecure".into(),
            short_description: "EKS cluster endpoint is public or ECR repository permits mutable tags / skips image scanning".into(),
            help: "Use `EndpointAccess.PRIVATE` for EKS and set `imageTagMutability: IMMUTABLE` with `imageScanOnPush: true` for ECR.".into(),
            severity: Severity::Medium,
            confidence: Confidence::High,
            cwes: vec!["CWE-284".into()],
            languages: vec!["typescript".into(), "python".into()],
            pack: RulePack::AwsCdk,
        },
        RuleMeta {
            id: "MAPLE-CDK-015".into(),
            name: "cdk-auth-or-audit-weakened".into(),
            short_description: "Cognito authentication policy weakened or CloudTrail log validation / logging disabled".into(),
            help: "Require MFA and strong password policies in Cognito and enable CloudTrail file validation and multi-region logging.".into(),
            severity: Severity::Medium,
            confidence: Confidence::High,
            cwes: vec!["CWE-521".into(), "CWE-778".into()],
            languages: vec!["typescript".into(), "python".into()],
            pack: RulePack::AwsCdk,
        },
    ]
}

fn is_cdk_file(ctx: &FileContext<'_>) -> bool {
    if ctx.ir.imports.iter().any(|imp| {
        imp.module.contains("aws-cdk-lib")
            || imp.module.contains("aws_cdk")
            || imp.module.contains("@aws-cdk/")
    }) {
        return true;
    }
    ctx.source.contains("aws-cdk-lib") || ctx.source.contains("aws_cdk")
}

/// Represents one CDK construct or method call expression slice with its 1-based start line.
struct CdkCall<'a> {
    name: &'a str,
    full_callee: &'a str,
    line: u32,
    block: &'a str,
}

fn collect_cdk_calls<'a>(ctx: &'a FileContext<'a>) -> Vec<CdkCall<'a>> {
    let mut out = Vec::new();
    let src = ctx.source;

    // Primary path: leverage Ironoak IR CallSites with exact byte spans.
    for call in &ctx.ir.calls {
        let start = call.span.start_byte as usize;
        let end = (call.span.end_byte as usize).min(src.len());
        if start < end {
            let block = &src[start..end];
            out.push(CdkCall {
                name: call.callee_name.as_str(),
                full_callee: call.callee.as_str(),
                line: call.span.start_line.max(1),
                block,
            });
        }
    }

    // Secondary path for `new mod.Construct(...)` and chained `obj.method(...)` calls
    // (such as Python attribute-call chains `sg.add_ingress_rule(...)` and TS `new` calls).
    let bytes = src.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'(' {
            let mut end_callee = i;
            while end_callee > 0 && bytes[end_callee - 1].is_ascii_whitespace() {
                end_callee -= 1;
            }
            let mut start_callee = end_callee;
            while start_callee > 0 {
                let c = bytes[start_callee - 1];
                if c.is_ascii_alphanumeric() || c == b'_' || c == b'.' {
                    start_callee -= 1;
                } else {
                    break;
                }
            }
            if start_callee < end_callee {
                let callee = &src[start_callee..end_callee];
                let leaf = callee.rsplit('.').next().unwrap_or(callee);
                if !leaf.is_empty()
                    && !matches!(
                        leaf,
                        "if" | "for" | "while" | "switch" | "catch" | "return" | "def" | "super"
                    )
                {
                    let close_abs = find_matching_paren(bytes, i).unwrap_or(src.len());
                    let block = &src[start_callee..close_abs];
                    let line = line_at_byte(src, start_callee);
                    if !out.iter().any(|c| c.line == line && c.name == leaf) {
                        out.push(CdkCall {
                            name: leaf,
                            full_callee: callee,
                            line,
                            block,
                        });
                    }
                }
            }
        }
        i += 1;
    }

    out
}

fn find_matching_paren(bytes: &[u8], open: usize) -> Option<usize> {
    let mut depth = 0usize;
    let mut in_single = false;
    let mut in_double = false;
    let mut in_backtick = false;
    let mut i = open;
    while i < bytes.len() {
        let b = bytes[i];
        if (in_single || in_double || in_backtick) && b == b'\\' {
            i += 2;
            continue;
        }
        if !in_double && !in_backtick && b == b'\'' {
            in_single = !in_single;
        } else if !in_single && !in_backtick && b == b'"' {
            in_double = !in_double;
        } else if !in_single && !in_double && b == b'`' {
            in_backtick = !in_backtick;
        } else if !in_single && !in_double && !in_backtick {
            if b == b'(' {
                depth += 1;
            } else if b == b')' {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    return Some(i + 1);
                }
            }
        }
        i += 1;
    }
    None
}

fn line_at_byte(src: &str, byte_offset: usize) -> u32 {
    let end = byte_offset.min(src.len());
    src[..end].bytes().filter(|&b| b == b'\n').count() as u32 + 1
}

#[allow(clippy::too_many_arguments)]
fn emit(
    out: &mut Vec<Finding>,
    ctx: &FileContext<'_>,
    rule_id: &str,
    rule_name: &str,
    severity: Severity,
    cwes: &[&str],
    line: u32,
    message: impl Into<String>,
) {
    out.push(Finding {
        rule_id: rule_id.into(),
        rule_name: rule_name.into(),
        message: message.into(),
        severity,
        confidence: Confidence::High,
        cwes: cwes.iter().map(|s| (*s).to_string()).collect(),
        language: ctx.language.to_string(),
        location: Location::from_line(ctx.rel_path, line),
        snippet: ctx.line_snippet(line),
        trace: Vec::new(),
    });
}

fn has_prop_bool(block: &str, keys: &[&str], val: bool) -> bool {
    let expected = if val {
        ["true", "True"]
    } else {
        ["false", "False"]
    };
    for key in keys {
        let mut search_from = 0;
        while let Some(pos) = block[search_from..].find(key) {
            let abs = search_from + pos + key.len();
            search_from = abs;
            let rest = block[abs..].trim_start();
            let after_sep = if let Some(r) = rest.strip_prefix(':') {
                r.trim_start()
            } else if let Some(r) = rest.strip_prefix('=') {
                if r.starts_with('=') {
                    continue;
                }
                r.trim_start()
            } else {
                continue;
            };
            for exp in expected {
                if let Some(tail) = after_sep.strip_prefix(exp) {
                    let boundary = tail
                        .chars()
                        .next()
                        .is_none_or(|c| !c.is_ascii_alphanumeric() && c != '_');
                    if boundary {
                        return true;
                    }
                }
            }
        }
    }
    false
}

fn has_any(block: &str, needles: &[&str]) -> bool {
    needles.iter().any(|n| block.contains(n))
}

pub fn analyze(ctx: &FileContext<'_>) -> Vec<Finding> {
    if !is_cdk_file(ctx) {
        return Vec::new();
    }

    let mut out = Vec::new();
    let calls = collect_cdk_calls(ctx);

    for call in &calls {
        let b = call.block;

        // 1. S3 Bucket checks
        if call.name == "Bucket" && !call.full_callee.contains("fromBucket") {
            let public_read = has_prop_bool(b, &["publicReadAccess", "public_read_access"], true)
                || b.contains("BLOCK_ACLS")
                || b.contains("blockPublicAcls: false")
                || b.contains("block_public_acls=False")
                || b.contains("ignorePublicAcls: false")
                || b.contains("restrictPublicBuckets: false")
                || b.contains("blockPublicPolicy: false");
            let has_block_all = b.contains("BLOCK_ALL");
            let missing_block_public =
                !has_any(b, &["blockPublicAccess", "block_public_access"]) && !has_block_all;

            if public_read || missing_block_public {
                emit(
                    &mut out,
                    ctx,
                    "MAPLE-CDK-001",
                    "cdk-s3-public-access",
                    Severity::High,
                    &["CWE-284"],
                    call.line,
                    "S3 Bucket permits public access or does not set BlockPublicAccess.BLOCK_ALL",
                );
            }

            if b.contains("UNENCRYPTED") || !b.contains("encryption") {
                emit(
                    &mut out,
                    ctx,
                    "MAPLE-CDK-002",
                    "cdk-s3-unencrypted",
                    Severity::Medium,
                    &["CWE-311"],
                    call.line,
                    "S3 Bucket does not enable server-side encryption (S3_MANAGED or KMS)",
                );
            }

            if has_prop_bool(b, &["enforceSSL", "enforce_ssl"], false)
                || !has_any(b, &["enforceSSL", "enforce_ssl"])
            {
                emit(
                    &mut out,
                    ctx,
                    "MAPLE-CDK-003",
                    "cdk-s3-no-ssl",
                    Severity::Medium,
                    &["CWE-319"],
                    call.line,
                    "S3 Bucket does not enforce SSL/TLS (`enforceSSL: true`)",
                );
            }
        }

        // 2. EC2 Security Group open ingress
        if matches!(call.name, "addIngressRule" | "add_ingress_rule")
            && has_any(
                b,
                &[
                    "anyIpv4",
                    "any_ipv4",
                    "anyIpv6",
                    "any_ipv6",
                    "0.0.0.0/0",
                    "::/0",
                ],
            )
            && !has_any(b, &["tcp(443)", "tcp(80)"])
        {
            emit(
                &mut out,
                ctx,
                "MAPLE-CDK-004",
                "cdk-ec2-sg-open-ingress",
                Severity::High,
                &["CWE-284"],
                call.line,
                "Security Group allows unrestricted ingress from 0.0.0.0/0 or ::/0 on sensitive ports",
            );
        }

        // 3. IAM PolicyStatement / Role wildcards
        if matches!(
            call.name,
            "PolicyStatement" | "fromAwsManagedPolicyName" | "from_aws_managed_policy_name"
        ) {
            let wildcard_action = has_any(b, &["'*'", "\"*\"", "':*'"])
                && has_any(
                    b,
                    &[
                        "actions",
                        "resources",
                        "AdministratorAccess",
                        "PowerUserAccess",
                    ],
                );
            let any_principal = b.contains("AnyPrincipal");
            let admin_policy = b.contains("AdministratorAccess");
            if wildcard_action || any_principal || admin_policy {
                emit(
                    &mut out,
                    ctx,
                    "MAPLE-CDK-005",
                    "cdk-iam-wildcard-policy",
                    Severity::High,
                    &["CWE-269"],
                    call.line,
                    "IAM policy grants wildcard permissions, AnyPrincipal, or AdministratorAccess",
                );
            }
        }

        if call.name == "AnyPrincipal" {
            emit(
                &mut out,
                ctx,
                "MAPLE-CDK-005",
                "cdk-iam-wildcard-policy",
                Severity::High,
                &["CWE-269"],
                call.line,
                "IAM policy uses `AnyPrincipal()`, granting access to any AWS principal",
            );
        }

        // 4. RDS DatabaseInstance / DatabaseCluster / ServerlessCluster
        if matches!(
            call.name,
            "DatabaseInstance" | "DatabaseCluster" | "ServerlessCluster"
        ) {
            if has_prop_bool(b, &["publiclyAccessible", "publicly_accessible"], true) {
                emit(
                    &mut out,
                    ctx,
                    "MAPLE-CDK-006",
                    "cdk-rds-publicly-accessible",
                    Severity::High,
                    &["CWE-284"],
                    call.line,
                    "RDS database is configured with `publiclyAccessible: true`",
                );
            }
            if has_prop_bool(b, &["storageEncrypted", "storage_encrypted"], false) {
                emit(
                    &mut out,
                    ctx,
                    "MAPLE-CDK-007",
                    "cdk-rds-unencrypted",
                    Severity::High,
                    &["CWE-311"],
                    call.line,
                    "RDS database disables storage encryption (`storageEncrypted: false`)",
                );
            }
        }

        // 5. Hardcoded secrets in CDK
        if matches!(call.name, "unsafePlainText" | "unsafe_plain_text") {
            emit(
                &mut out,
                ctx,
                "MAPLE-CDK-008",
                "cdk-hardcoded-secret",
                Severity::Critical,
                &["CWE-798"],
                call.line,
                "Plaintext secret passed via `SecretValue.unsafePlainText`",
            );
        }

        if matches!(
            call.name,
            "Function" | "NodejsFunction" | "PythonFunction" | "DockerImageFunction"
        ) && b.contains("environment")
            && contains_plaintext_env_secret(b)
        {
            emit(
                &mut out,
                ctx,
                "MAPLE-CDK-008",
                "cdk-hardcoded-secret",
                Severity::Critical,
                &["CWE-798"],
                call.line,
                "Hardcoded secret literal in Lambda function environment variables",
            );
        }

        // 6. Storage/Queue/Topic/Stream/Volume encryption disabled
        if matches!(
            call.name,
            "Volume"
                | "FileSystem"
                | "Queue"
                | "Topic"
                | "Stream"
                | "Table"
                | "Domain"
                | "Cluster"
                | "CfnReplicationGroup"
                | "LogGroup"
        ) {
            let explicitly_unencrypted = has_prop_bool(
                b,
                &[
                    "encrypted",
                    "encryptionAtRest",
                    "encryption_at_rest",
                    "atRestEncryptionEnabled",
                    "at_rest_encryption_enabled",
                ],
                false,
            ) || b.contains("QueueEncryption.UNENCRYPTED")
                || b.contains("StreamEncryption.UNENCRYPTED")
                || b.contains("TableEncryption.DEFAULT");

            let sqs_sns_missing_key = matches!(call.name, "Queue" | "Topic")
                && !has_any(
                    b,
                    &[
                        "encryption",
                        "masterKey",
                        "master_key",
                        "encryptionMasterKey",
                        "encryption_master_key",
                    ],
                );

            if explicitly_unencrypted || sqs_sns_missing_key {
                emit(
                    &mut out,
                    ctx,
                    "MAPLE-CDK-009",
                    "cdk-storage-unencrypted",
                    Severity::Medium,
                    &["CWE-311"],
                    call.line,
                    format!(
                        "AWS CDK `{}` construct disables or omits encryption at rest",
                        call.name
                    ),
                );
            }
        }

        // 7. KMS key rotation disabled
        if call.name == "Key"
            && (has_prop_bool(b, &["enableKeyRotation", "enable_key_rotation"], false)
                || !has_any(b, &["enableKeyRotation", "enable_key_rotation"]))
        {
            emit(
                &mut out,
                ctx,
                "MAPLE-CDK-010",
                "cdk-kms-no-rotation",
                Severity::Medium,
                &["CWE-326"],
                call.line,
                "KMS Key does not enable automatic annual key rotation (`enableKeyRotation: true`)",
            );
        }

        // 8. Unauthenticated Lambda Function URL / API Gateway
        if (matches!(
            call.name,
            "addFunctionUrl" | "add_function_url" | "FunctionUrl"
        ) && b.contains("FunctionUrlAuthType.NONE"))
            || (matches!(call.name, "addMethod" | "add_method")
                && b.contains("AuthorizationType.NONE"))
        {
            emit(
                &mut out,
                ctx,
                "MAPLE-CDK-011",
                "cdk-unauthenticated-endpoint",
                Severity::High,
                &["CWE-306"],
                call.line,
                "Serverless endpoint allows unauthenticated public invocation (`AuthType.NONE`)",
            );
        }

        // 9. Plaintext HTTP / weak TLS
        if (matches!(call.name, "Distribution" | "CloudFrontWebDistribution")
            && has_any(
                b,
                &[
                    "ViewerProtocolPolicy.ALLOW_ALL",
                    "SSL_V3",
                    "TLS_V1_2016",
                    "TLS_V1_1_2016",
                    "TLS_V1_0",
                ],
            ))
            || (matches!(call.name, "addListener" | "add_listener")
                && has_any(b, &["ApplicationProtocol.HTTP", "port: 80", "port=80"])
                && !b.contains("HTTPS")
                && !b.contains("redirect"))
            || (call.name == "Domain"
                && has_prop_bool(b, &["enforceHttps", "enforce_https"], false))
        {
            emit(
                &mut out,
                ctx,
                "MAPLE-CDK-012",
                "cdk-plaintext-or-weak-tls",
                Severity::High,
                &["CWE-319"],
                call.line,
                "Endpoint permits plaintext HTTP traffic or deprecated TLS 1.0/1.1 protocol",
            );
        }

        // 10. Privileged containers / EC2 IMDSv1
        if (matches!(
            call.name,
            "addContainer" | "add_container" | "Project" | "PipelineProject"
        ) && has_prop_bool(b, &["privileged"], true))
            || (matches!(call.name, "Instance" | "LaunchTemplate")
                && has_prop_bool(b, &["requireImdsv2", "require_imdsv2"], false))
        {
            emit(
                &mut out,
                ctx,
                "MAPLE-CDK-013",
                "cdk-privileged-compute-or-imdsv1",
                Severity::High,
                &["CWE-250"],
                call.line,
                "Compute resource runs in privileged mode or permits insecure EC2 IMDSv1",
            );
        }

        // 11. EKS public endpoint / ECR mutable tags or no scan
        if (call.name == "Cluster"
            && b.contains("EndpointAccess.PUBLIC")
            && !b.contains("PUBLIC_AND_PRIVATE"))
            || (call.name == "Repository"
                && (b.contains("TagMutability.MUTABLE")
                    || has_prop_bool(b, &["imageScanOnPush", "image_scan_on_push"], false)))
        {
            emit(
                &mut out,
                ctx,
                "MAPLE-CDK-014",
                "cdk-eks-public-or-ecr-insecure",
                Severity::Medium,
                &["CWE-284"],
                call.line,
                "EKS cluster exposes a public-only API endpoint or ECR repository disables immutability / image scanning",
            );
        }

        // 12. Cognito weak auth / CloudTrail validation disabled
        if (call.name == "UserPool"
            && (b.contains("Mfa.OFF")
                || has_prop_bool(b, &["requireSymbols", "require_symbols"], false)
                || has_prop_bool(b, &["requireDigits", "require_digits"], false)))
            || (call.name == "Trail"
                && has_prop_bool(
                    b,
                    &["enableFileValidation", "enable_file_validation"],
                    false,
                ))
        {
            emit(
                &mut out,
                ctx,
                "MAPLE-CDK-015",
                "cdk-auth-or-audit-weakened",
                Severity::Medium,
                &["CWE-521", "CWE-778"],
                call.line,
                "Cognito authentication policy is weakened or CloudTrail log file validation is disabled",
            );
        }
    }

    out
}

fn contains_plaintext_env_secret(block: &str) -> bool {
    let secret_keys = [
        "DB_PASSWORD",
        "DATABASE_PASSWORD",
        "API_KEY",
        "API_SECRET",
        "SECRET_KEY",
        "JWT_SECRET",
        "PRIVATE_KEY",
        "ACCESS_TOKEN",
        "AUTH_TOKEN",
        "PASSWORD",
    ];
    for key in secret_keys {
        if let Some(pos) = block.find(key) {
            let rest = &block[pos + key.len()..];
            let trimmed = rest.trim_start_matches(['"', '\'', ' ', ':', '=']);
            // Ignore references to Secrets Manager, SSM, or env lookups
            if trimmed.starts_with("secret")
                || trimmed.starts_with("ssm.")
                || trimmed.starts_with("process.env")
                || trimmed.starts_with("os.environ")
            {
                continue;
            }
            if (trimmed.starts_with('"') || trimmed.starts_with('\'')) && trimmed.len() > 8 {
                return true;
            }
            // Key itself was quoted e.g. `"DB_PASSWORD": "SuperSecret123!"`
            if rest.contains(':') {
                let after_colon = rest.split(':').nth(1).unwrap_or("").trim_start();
                if (after_colon.starts_with('"') || after_colon.starts_with('\''))
                    && !after_colon.starts_with("\"\"")
                    && !after_colon.starts_with("''")
                    && !after_colon.contains("arn:aws:secretsmanager")
                    && !after_colon.contains("{{resolve:")
                {
                    return true;
                }
            }
        }
    }
    false
}
