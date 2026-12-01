//! Unified Imperative + Declarative Infrastructure-as-Code (IaC) Abstract Property Graph.
//!
//! Lowers imperative cloud infrastructure code (AWS CDK v2 in TypeScript,
//! JavaScript, and Python — including local variable resolution and
//! post-construction mutator calls) and declarative IaC (Dockerfile, Terraform
//! HCL, Kubernetes YAML, and CloudFormation YAML/JSON) from Ironoak CSTs into a
//! single unified [`ResourceGraph`], then evaluates high-precision security
//! rules over that graph.

use std::collections::{HashMap, HashSet};

use ironoak::{Language, NodeRef, Parser, Tree};

// =============================================================================
// Public Model & Rule Metadata
// =============================================================================

/// Severity classification for IaC findings.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Severity {
    Critical,
    High,
    Medium,
    Low,
    Info,
}

impl Severity {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Critical => "CRITICAL",
            Self::High => "HIGH",
            Self::Medium => "MEDIUM",
            Self::Low => "LOW",
            Self::Info => "INFO",
        }
    }

    pub const fn sarif_level(self) -> &'static str {
        match self {
            Self::Critical | Self::High => "error",
            Self::Medium => "warning",
            Self::Low | Self::Info => "note",
        }
    }
}

/// Metadata describing one built-in IaC security rule.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct IacRuleMeta {
    pub id: &'static str,
    pub cwe: &'static str,
    pub severity: Severity,
    pub title: &'static str,
    pub description: &'static str,
    pub remediation: &'static str,
}

/// Concrete security finding emitted from evaluating a [`ResourceGraph`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IacFinding {
    pub rule_id: &'static str,
    pub cwe: &'static str,
    pub severity: Severity,
    pub message: String,
    pub resource_kind: String,
    pub resource_name: String,
    pub provider: String,
    pub byte_span: (usize, usize),
    pub line: usize,
}

/// Typed property value inside a [`ResourceNode`].
#[derive(Debug, Clone, PartialEq)]
pub enum PropVal {
    Bool(bool),
    Int(i64),
    Str(String),
    Ident(String),
    List(Vec<PropVal>),
    Map(Vec<(String, PropVal)>),
    Null,
}

impl PropVal {
    pub fn as_bool(&self) -> Option<bool> {
        match self {
            Self::Bool(b) => Some(*b),
            Self::Str(s) | Self::Ident(s) => match s.trim().to_ascii_lowercase().as_str() {
                "true" => Some(true),
                "false" => Some(false),
                _ => None,
            },
            _ => None,
        }
    }

    pub fn as_i64(&self) -> Option<i64> {
        match self {
            Self::Int(n) => Some(*n),
            Self::Str(s) | Self::Ident(s) => s.trim().parse::<i64>().ok(),
            _ => None,
        }
    }

    pub fn as_str(&self) -> Option<&str> {
        match self {
            Self::Str(s) | Self::Ident(s) => Some(s.as_str()),
            _ => None,
        }
    }

    pub fn is_literal_str(&self) -> Option<&str> {
        match self {
            Self::Str(s) => Some(s.as_str()),
            _ => None,
        }
    }

    pub fn as_list(&self) -> Option<&[PropVal]> {
        match self {
            Self::List(v) => Some(v.as_slice()),
            _ => None,
        }
    }

    pub fn as_map(&self) -> Option<&[(String, PropVal)]> {
        match self {
            Self::Map(entries) => Some(entries.as_slice()),
            _ => None,
        }
    }

    /// Canonical string representation for pattern inspection.
    pub fn to_summary_string(&self) -> String {
        match self {
            Self::Bool(b) => b.to_string(),
            Self::Int(n) => n.to_string(),
            Self::Str(s) => format!("\"{s}\""),
            Self::Ident(s) => s.clone(),
            Self::Null => "null".to_string(),
            Self::List(items) => {
                let parts: Vec<String> = items.iter().map(Self::to_summary_string).collect();
                format!("[{}]", parts.join(", "))
            }
            Self::Map(entries) => {
                let parts: Vec<String> = entries
                    .iter()
                    .map(|(k, v)| format!("{k}: {}", v.to_summary_string()))
                    .collect();
                format!("{{{}}}", parts.join(", "))
            }
        }
    }
}

/// Structured record of a post-construction mutator method invoked on a construct.
#[derive(Debug, Clone, PartialEq)]
pub struct MutationCall {
    pub method: String,
    pub args: Vec<PropVal>,
    pub kwargs: Vec<(String, PropVal)>,
    pub raw_text: String,
    pub byte_span: (usize, usize),
    pub line: usize,
}

/// One lowered cloud/container/orchestration resource in [`ResourceGraph`].
#[derive(Debug, Clone, PartialEq)]
pub struct ResourceNode {
    pub provider: String,
    pub kind: String,
    pub name: String,
    pub properties: Vec<(String, PropVal)>,
    pub mutations: Vec<String>,
    pub mutation_calls: Vec<MutationCall>,
    pub byte_span: (usize, usize),
    pub line: usize,
}

/// Unified abstract property graph representing all infrastructure resources in a file.
#[derive(Debug, Clone, Default)]
pub struct ResourceGraph {
    pub language: String,
    pub resources: Vec<ResourceNode>,
}

// =============================================================================
// Rule Catalog (38 Rules: 15 CDK + 11 Dockerfile + 12 Declarative IaC)
// =============================================================================

pub static IAC_RULES: &[IacRuleMeta] = &[
    // --- AWS CDK v2 (15 rules) ---
    IacRuleMeta {
        id: "MAPLE-CDK-001",
        cwe: "CWE-284",
        severity: Severity::High,
        title: "S3 bucket allows public access or lacks BlockPublicAccess.BLOCK_ALL",
        description: "An S3 bucket permits public access or does not enforce BlockPublicAccess.BLOCK_ALL.",
        remediation: "Set blockPublicAccess to s3.BlockPublicAccess.BLOCK_ALL and avoid publicReadAccess or grantPublicAccess().",
    },
    IacRuleMeta {
        id: "MAPLE-CDK-002",
        cwe: "CWE-311",
        severity: Severity::High,
        title: "S3 bucket encryption is disabled or omitted",
        description: "An S3 bucket is configured without server-side encryption.",
        remediation: "Configure encryption (e.g., s3.BucketEncryption.KMS or S3_MANAGED).",
    },
    IacRuleMeta {
        id: "MAPLE-CDK-003",
        cwe: "CWE-319",
        severity: Severity::Medium,
        title: "S3 bucket does not enforce SSL/TLS transport",
        description: "An S3 bucket is missing enforceSSL: true, allowing plaintext HTTP access.",
        remediation: "Set enforceSSL: true (enforce_ssl=True in Python) on the s3.Bucket construct.",
    },
    IacRuleMeta {
        id: "MAPLE-CDK-004",
        cwe: "CWE-284",
        severity: Severity::High,
        title: "EC2 Security Group allows unrestricted internet ingress on sensitive port",
        description: "An EC2 Security Group grants 0.0.0.0/0 or ::/0 ingress on a non-HTTP/HTTPS port.",
        remediation: "Restrict ingress CIDR ranges to trusted networks or limit internet ingress to ports 80/443.",
    },
    IacRuleMeta {
        id: "MAPLE-CDK-005",
        cwe: "CWE-269",
        severity: Severity::Critical,
        title: "Overly permissive IAM wildcard policy or AdministratorAccess",
        description: "An IAM statement or role uses wildcard actions/resources, AnyPrincipal, or AdministratorAccess.",
        remediation: "Apply least-privilege IAM actions, explicit resource ARNs, and scoped principals.",
    },
    IacRuleMeta {
        id: "MAPLE-CDK-006",
        cwe: "CWE-284",
        severity: Severity::Critical,
        title: "RDS database is publicly accessible",
        description: "An RDS instance or cluster sets publiclyAccessible: true.",
        remediation: "Set publiclyAccessible: false and place the database in private subnets.",
    },
    IacRuleMeta {
        id: "MAPLE-CDK-007",
        cwe: "CWE-311",
        severity: Severity::High,
        title: "RDS database storage encryption is disabled",
        description: "An RDS instance or cluster has storageEncrypted disabled or omitted.",
        remediation: "Set storageEncrypted: true and optionally supply a KMS encryption key.",
    },
    IacRuleMeta {
        id: "MAPLE-CDK-008",
        cwe: "CWE-798",
        severity: Severity::Critical,
        title: "Hardcoded secret in CDK construct",
        description: "A secret is embedded via SecretValue.unsafePlainText or plaintext Lambda/ECS environment variables.",
        remediation: "Retrieve secrets from AWS Secrets Manager or SSM Parameter Store SecureString.",
    },
    IacRuleMeta {
        id: "MAPLE-CDK-009",
        cwe: "CWE-311",
        severity: Severity::High,
        title: "Cloud data store or messaging resource lacks encryption",
        description: "An EBS, EFS, SQS, SNS, Kinesis, DynamoDB, OpenSearch, Redshift, or ElastiCache construct lacks encryption.",
        remediation: "Enable encryption at rest (and in transit where supported) with KMS or service-managed keys.",
    },
    IacRuleMeta {
        id: "MAPLE-CDK-010",
        cwe: "CWE-326",
        severity: Severity::Medium,
        title: "KMS key automatic rotation is disabled",
        description: "A KMS key does not enable automatic key rotation.",
        remediation: "Set enableKeyRotation: true (enable_key_rotation=True) on kms.Key.",
    },
    IacRuleMeta {
        id: "MAPLE-CDK-011",
        cwe: "CWE-306",
        severity: Severity::High,
        title: "Unauthenticated Lambda Function URL or API Gateway method",
        description: "A Lambda Function URL uses FunctionUrlAuthType.NONE or an API Gateway method lacks authorization.",
        remediation: "Configure AWS_IAM, Cognito, or custom authorizer authentication.",
    },
    IacRuleMeta {
        id: "MAPLE-CDK-012",
        cwe: "CWE-319",
        severity: Severity::High,
        title: "Plaintext HTTP or deprecated TLS protocol policy",
        description: "A listener, CloudFront distribution, or domain permits plaintext HTTP or a deprecated SSL/TLS version.",
        remediation: "Enforce HTTPS redirection and TLS 1.2+ (e.g., TLS_V1_2_2021).",
    },
    IacRuleMeta {
        id: "MAPLE-CDK-013",
        cwe: "CWE-250",
        severity: Severity::High,
        title: "Privileged container execution or EC2 IMDSv1 enabled",
        description: "An ECS/CodeBuild container runs in privileged mode or an EC2 instance/launch template allows IMDSv1.",
        remediation: "Disable privileged mode and set requireImdsv2: true / httpTokens: REQUIRED.",
    },
    IacRuleMeta {
        id: "MAPLE-CDK-014",
        cwe: "CWE-284",
        severity: Severity::High,
        title: "Public EKS cluster endpoint or insecure ECR repository settings",
        description: "An EKS cluster exposes a public API endpoint or an ECR repository uses mutable tags / disables image scanning.",
        remediation: "Use EndpointAccess.PRIVATE for EKS and IMMUTABLE tags with imageScanOnPush: true for ECR.",
    },
    IacRuleMeta {
        id: "MAPLE-CDK-015",
        cwe: "CWE-521",
        severity: Severity::Medium,
        title: "Weak Cognito authentication policy or CloudTrail log validation disabled",
        description: "A Cognito UserPool disables MFA or weakens password policy, or a CloudTrail trail disables log file validation.",
        remediation: "Require MFA with strong password policy on Cognito UserPools and enableFileValidation: true on CloudTrail.",
    },
    // --- Dockerfile (11 rules) ---
    IacRuleMeta {
        id: "MAPLE-DOCKER-001",
        cwe: "CWE-798",
        severity: Severity::Critical,
        title: "Secret embedded in Dockerfile ENV, ARG, COPY, or RUN",
        description: "Sensitive credentials, tokens, or private key files are baked into the container image layer.",
        remediation: "Use BuildKit secret mounts (--mount=type=secret) or runtime secret injection.",
    },
    IacRuleMeta {
        id: "MAPLE-DOCKER-002",
        cwe: "CWE-829",
        severity: Severity::High,
        title: "Remote script downloaded and piped directly to a shell",
        description: "A RUN instruction pipes curl or wget output directly into sh/bash without integrity verification.",
        remediation: "Download artifacts, verify SHA-256 checksums, and execute only verified scripts.",
    },
    IacRuleMeta {
        id: "MAPLE-DOCKER-003",
        cwe: "CWE-295",
        severity: Severity::High,
        title: "TLS certificate verification disabled in Dockerfile",
        description: "A Dockerfile instruction disables TLS verification (e.g., curl -k, --insecure, --no-check-certificate, GIT_SSL_NO_VERIFY).",
        remediation: "Remove TLS bypass flags and install required CA certificates properly.",
    },
    IacRuleMeta {
        id: "MAPLE-DOCKER-004",
        cwe: "CWE-250",
        severity: Severity::High,
        title: "Container runs as root in final stage, omits USER, or uses sudo",
        description: "The final Dockerfile stage sets USER root/0, omits a non-root USER instruction, or invokes sudo/NOPASSWD.",
        remediation: "Create and switch to a non-root USER in the final image stage and avoid sudo in container builds.",
    },
    IacRuleMeta {
        id: "MAPLE-DOCKER-005",
        cwe: "CWE-732",
        severity: Severity::High,
        title: "Overly permissive file permissions or SUID/SGID bit set in Dockerfile",
        description: "A RUN instruction executes chmod 777, 4755, or sets SUID/SGID permissions.",
        remediation: "Use least-privilege file modes (e.g., 0644/0755) and avoid setuid/setgid bits.",
    },
    IacRuleMeta {
        id: "MAPLE-DOCKER-006",
        cwe: "CWE-829",
        severity: Severity::Medium,
        title: "Unsafe Dockerfile ADD instruction",
        description: "ADD fetches a remote HTTP/HTTPS URL without checksum verification or is used for local files where COPY is preferred.",
        remediation: "Use COPY for local files or RUN curl/ADD --checksum with SHA-256 verification.",
    },
    IacRuleMeta {
        id: "MAPLE-DOCKER-007",
        cwe: "CWE-1357",
        severity: Severity::Medium,
        title: "Unpinned base image tag (:latest or missing tag)",
        description: "A FROM instruction uses the mutable :latest tag or omits a version tag/digest.",
        remediation: "Pin base images to an explicit version tag or immutable @sha256 digest.",
    },
    IacRuleMeta {
        id: "MAPLE-DOCKER-008",
        cwe: "CWE-284",
        severity: Severity::Medium,
        title: "SSH port 22 exposed in Dockerfile",
        description: "An EXPOSE instruction exposes SSH port 22 from the container image.",
        remediation: "Remove EXPOSE 22 and manage containers via orchestrator exec rather than embedded SSH daemons.",
    },
    IacRuleMeta {
        id: "MAPLE-DOCKER-009",
        cwe: "CWE-706",
        severity: Severity::Low,
        title: "WORKDIR uses a relative path",
        description: "A WORKDIR instruction specifies a relative path instead of an explicit absolute path.",
        remediation: "Use an absolute path (e.g., WORKDIR /app) for predictable working directory resolution.",
    },
    IacRuleMeta {
        id: "MAPLE-DOCKER-010",
        cwe: "CWE-477",
        severity: Severity::Low,
        title: "Deprecated MAINTAINER instruction used",
        description: "The Dockerfile uses the deprecated MAINTAINER instruction.",
        remediation: "Replace MAINTAINER with OCI standard LABEL org.opencontainers.image.authors metadata.",
    },
    IacRuleMeta {
        id: "MAPLE-DOCKER-011",
        cwe: "CWE-459",
        severity: Severity::Low,
        title: "Package manager cache not cleaned after installation",
        description: "A RUN instruction installs packages via apt-get, apk, or pip without cleaning package caches or passing no-cache flags.",
        remediation: "Use --no-cache (apk), --no-cache-dir (pip), or remove /var/lib/apt/lists/* in the same RUN layer.",
    },
    // --- Declarative IaC: Terraform HCL, Kubernetes YAML, CloudFormation, Azure ARM, Docker Compose, Ansible, GitHub Actions (12 rules) ---
    IacRuleMeta {
        id: "MAPLE-IAC-001",
        cwe: "CWE-668",
        severity: Severity::High,
        title: "Open CIDR 0.0.0.0/0 or ::/0 ingress on sensitive port",
        description: "A security group, NSG, NACL, or firewall allows unrestricted internet ingress on SSH, RDP, database, or all ports.",
        remediation: "Restrict source CIDR blocks to trusted internal subnets or bastion hosts.",
    },
    IacRuleMeta {
        id: "MAPLE-IAC-002",
        cwe: "CWE-250",
        severity: Severity::Critical,
        title: "Privileged container, host namespace sharing, dangerous mount/capability, or root execution",
        description: "A container workload enables privileged mode, host namespaces, dangerous capabilities/hostPath mounts, or root execution.",
        remediation: "Set privileged: false, allowPrivilegeEscalation: false, runAsNonRoot: true, drop ALL capabilities, and avoid host namespaces/mounts.",
    },
    IacRuleMeta {
        id: "MAPLE-IAC-003",
        cwe: "CWE-311",
        severity: Severity::High,
        title: "Unencrypted storage or logging resource",
        description: "A cloud database, volume, bucket, queue, topic, log group, or cache disables or omits encryption at rest.",
        remediation: "Enable encryption at rest (encrypted = true / StorageEncrypted: true / KMS key).",
    },
    IacRuleMeta {
        id: "MAPLE-IAC-004",
        cwe: "CWE-668",
        severity: Severity::Critical,
        title: "Publicly accessible storage bucket or database",
        description: "A storage bucket, container, or database is exposed to public internet access.",
        remediation: "Set bucket ACL to private, enable public access blocks, and disable public database accessibility.",
    },
    IacRuleMeta {
        id: "MAPLE-IAC-005",
        cwe: "CWE-269",
        severity: Severity::Critical,
        title: "Wildcard IAM policy, RBAC permissions, or anonymous control plane access",
        description: "An IAM policy, Kubernetes RBAC role, or control plane grants wildcard permissions or anonymous authentication.",
        remediation: "Scope policy actions, resources, and principals to minimum required permissions and disable anonymous auth.",
    },
    IacRuleMeta {
        id: "MAPLE-IAC-006",
        cwe: "CWE-319",
        severity: Severity::High,
        title: "Cleartext HTTP or deprecated TLS protocol in IaC resource",
        description: "A load balancer, CDN distribution, storage account, or service endpoint permits cleartext HTTP or weak TLS versions.",
        remediation: "Require HTTPS or redirect HTTP to HTTPS and enforce TLS 1.2 or TLS 1.3.",
    },
    IacRuleMeta {
        id: "MAPLE-IAC-007",
        cwe: "CWE-798",
        severity: Severity::Critical,
        title: "Hardcoded secret in IaC resource",
        description: "A plaintext password or secret literal is embedded in an IaC manifest or container environment.",
        remediation: "Reference secrets dynamically from Secrets Manager, Key Vault, or Kubernetes Secret valueFrom.",
    },
    IacRuleMeta {
        id: "MAPLE-IAC-008",
        cwe: "CWE-326",
        severity: Severity::Medium,
        title: "KMS key automatic rotation is disabled",
        description: "A cloud KMS key explicitly disables automatic key rotation.",
        remediation: "Set EnableKeyRotation: true / enable_key_rotation = true on symmetric KMS key resources.",
    },
    IacRuleMeta {
        id: "MAPLE-IAC-009",
        cwe: "CWE-295",
        severity: Severity::High,
        title: "TLS certificate verification disabled in IaC automation task",
        description: "An automation task explicitly disables TLS certificate validation (e.g., validate_certs: false).",
        remediation: "Enable certificate validation (validate_certs: true) and configure trusted CA certificates.",
    },
    IacRuleMeta {
        id: "MAPLE-IAC-010",
        cwe: "CWE-778",
        severity: Severity::Medium,
        title: "Cloud audit logging or monitoring explicitly disabled",
        description: "A CloudTrail trail, access log, audit policy, threat detection policy, or profiling control is explicitly disabled or misconfigured.",
        remediation: "Enable audit logging, log file validation, multi-region trail capture, and security alerting policies.",
    },
    IacRuleMeta {
        id: "MAPLE-IAC-011",
        cwe: "CWE-78",
        severity: Severity::High,
        title: "GitHub Actions workflow expression injection in shell or script step",
        description: "A GitHub Actions run or github-script step directly interpolates untrusted event metadata via ${{ ... }}.",
        remediation: "Pass untrusted GitHub event fields through environment variables (env:) instead of inline ${{ ... }} interpolation.",
    },
    IacRuleMeta {
        id: "MAPLE-IAC-012",
        cwe: "CWE-287",
        severity: Severity::High,
        title: "Weak authentication or insecure cloud/container hardening setting",
        description: "A cloud VM, Kubernetes cluster/workload, storage resource, or database weakens authentication or security hardening controls.",
        remediation: "Disable password authentication on Linux VMs, enforce shielded nodes and RBAC, and harden workload/network defaults.",
    },
];

/// Returns metadata for all built-in IaC security rules.
pub fn all_iac_rules() -> &'static [IacRuleMeta] {
    IAC_RULES
}

fn rule_meta(id: &'static str) -> &'static IacRuleMeta {
    IAC_RULES
        .iter()
        .find(|r| r.id == id)
        .expect("unknown IaC rule id")
}

// =============================================================================
// Public Entry Points
// =============================================================================

/// Lowers an Ironoak CST into a unified [`ResourceGraph`] and evaluates all
/// applicable IaC / AWS CDK / Dockerfile security rules.
pub fn analyze_iac_file(lang_name: &str, tree: &Tree<'_>, source: &str) -> Vec<IacFinding> {
    let graph = lower_to_resource_graph(lang_name, tree, source);
    evaluate_resource_graph(&graph)
}

/// Lowers an Ironoak CST for any supported imperative or declarative IaC
/// language into a unified [`ResourceGraph`].
pub fn lower_to_resource_graph(lang_name: &str, tree: &Tree<'_>, source: &str) -> ResourceGraph {
    let mut graph = ResourceGraph {
        language: lang_name.to_string(),
        resources: Vec::new(),
    };
    match lang_name {
        "typescript" | "javascript" => lower_cdk_ts(tree, source, &mut graph),
        "python" => lower_cdk_py(tree, source, &mut graph),
        "dockerfile" => lower_dockerfile(tree, source, &mut graph),
        "hcl" => lower_hcl(tree, source, &mut graph),
        "yaml" => lower_yaml(tree, source, &mut graph),
        "json" => lower_json(tree, source, &mut graph),
        _ => {}
    }
    graph
}

/// Evaluates all built-in declarative security rules over a unified [`ResourceGraph`].
pub fn evaluate_resource_graph(graph: &ResourceGraph) -> Vec<IacFinding> {
    let mut findings = Vec::new();

    // Collect Terraform S3 bucket identifiers protected by a companion
    // `aws_s3_bucket_public_access_block` with both `block_public_acls = true`
    // and `ignore_public_acls = true`.
    let mut tf_s3_acl_blocked_buckets: HashSet<String> = HashSet::new();
    for res in &graph.resources {
        if res.provider == "terraform"
            && res.kind == "aws_s3_bucket_public_access_block"
            && get_prop(&res.properties, "block_public_acls").and_then(PropVal::as_bool)
                == Some(true)
            && get_prop(&res.properties, "ignore_public_acls").and_then(PropVal::as_bool)
                == Some(true)
            && let Some(bucket_ref) = get_prop(&res.properties, "bucket").and_then(PropVal::as_str)
        {
            let trimmed = bucket_ref.trim();
            if !trimmed.is_empty() {
                tf_s3_acl_blocked_buckets.insert(trimmed.to_string());
            }
            if let Some(res_name) = extract_tf_s3_bucket_ref(trimmed) {
                tf_s3_acl_blocked_buckets.insert(res_name);
            }
        }
    }

    // Track Dockerfile stages where ENV PIP_NO_CACHE_DIR is explicitly enabled.
    let mut pip_no_cache_stages: HashSet<i64> = HashSet::new();
    for res in &graph.resources {
        if res.provider == "dockerfile" && res.kind == "dockerfile.ENV" {
            let stage = get_prop(&res.properties, "__stage__")
                .and_then(PropVal::as_i64)
                .unwrap_or(0);
            for (k, v) in &res.properties {
                if k.eq_ignore_ascii_case("PIP_NO_CACHE_DIR")
                    && v.as_str().is_some_and(|val| {
                        matches!(
                            val.trim().to_ascii_lowercase().as_str(),
                            "1" | "true" | "on" | "yes"
                        )
                    })
                {
                    pip_no_cache_stages.insert(stage);
                }
            }
        }
    }

    for res in &graph.resources {
        match res.provider.as_str() {
            "aws-cdk" => eval_cdk_resource(res, &mut findings),
            "dockerfile" => eval_dockerfile_resource(res, &pip_no_cache_stages, &mut findings),
            "terraform" => {
                eval_terraform_resource(res, &tf_s3_acl_blocked_buckets, &mut findings);
            }
            "kubernetes" | "cloudformation" | "azure-arm" | "docker-compose" | "ansible"
            | "github-actions" => {
                eval_declarative_iac_resource(res, &mut findings);
            }
            _ => {}
        }
    }

    // Cross-resource Dockerfile check: final-stage USER root / USER 0 / missing USER.
    eval_dockerfile_final_stage_user(graph, &mut findings);

    // Deterministic order by line, byte offset, rule id.
    findings.sort_by(|a, b| {
        a.line
            .cmp(&b.line)
            .then(a.byte_span.0.cmp(&b.byte_span.0))
            .then(a.rule_id.cmp(b.rule_id))
    });
    findings.dedup_by(|a, b| {
        a.rule_id == b.rule_id
            && a.line == b.line
            && a.resource_name == b.resource_name
            && a.message == b.message
    });
    findings
}

// =============================================================================
// Shared Helpers
// =============================================================================

fn node_text<'a>(node: NodeRef<'a, '_>) -> &'a str {
    std::str::from_utf8(node.text()).unwrap_or("")
}

fn node_span(node: NodeRef<'_, '_>) -> (usize, usize) {
    let r = node.byte_range();
    (r.start, r.end)
}

fn node_line(node: NodeRef<'_, '_>) -> usize {
    node.start_position().row + 1
}

fn line_for_byte(source: &str, byte_offset: usize) -> usize {
    let clamped = byte_offset.min(source.len());
    source[..clamped].bytes().filter(|&b| b == b'\n').count() + 1
}

fn unquote(s: &str) -> String {
    let t = s.trim();
    if t.len() >= 2
        && ((t.starts_with('"') && t.ends_with('"'))
            || (t.starts_with('\'') && t.ends_with('\''))
            || (t.starts_with('`') && t.ends_with('`')))
    {
        t[1..t.len() - 1].to_string()
    } else {
        t.to_string()
    }
}

/// Normalizes a property/method name by lowercasing and stripping `_` and `-`
/// so camelCase (`enforceSSL`) and snake_case (`enforce_ssl`) match seamlessly.
fn canon_key(k: &str) -> String {
    k.chars()
        .filter(|&c| c != '_' && c != '-')
        .map(|c| c.to_ascii_lowercase())
        .collect()
}

fn get_prop<'a>(props: &'a [(String, PropVal)], name: &str) -> Option<&'a PropVal> {
    let target = canon_key(name);
    props
        .iter()
        .find(|(k, _)| canon_key(k) == target)
        .map(|(_, v)| v)
}

fn get_all_props<'a>(props: &'a [(String, PropVal)], name: &str) -> Vec<&'a PropVal> {
    let target = canon_key(name);
    props
        .iter()
        .filter(|(k, _)| canon_key(k) == target)
        .map(|(_, v)| v)
        .collect()
}

fn push_finding(
    findings: &mut Vec<IacFinding>,
    rule_id: &'static str,
    cwe_override: Option<&'static str>,
    res: &ResourceNode,
    span_override: Option<((usize, usize), usize)>,
    message: String,
) {
    let meta = rule_meta(rule_id);
    let (byte_span, line) = span_override.unwrap_or((res.byte_span, res.line));
    findings.push(IacFinding {
        rule_id: meta.id,
        cwe: cwe_override.unwrap_or(meta.cwe),
        severity: meta.severity,
        message,
        resource_kind: res.kind.clone(),
        resource_name: res.name.clone(),
        provider: res.provider.clone(),
        byte_span,
        line,
    });
}

fn is_secret_key_name(key: &str) -> bool {
    let u = key.to_ascii_uppercase();
    // Avoid false positives on public / non-secret identifiers.
    if u.contains("PUBLIC")
        || u.contains("ARN")
        || u.ends_with("_URL")
        || u.ends_with("_URI")
        || u.ends_with("_HOST")
        || u.ends_with("_PORT")
        || u.ends_with("_NAME")
        || u.ends_with("_ID")
        || u.ends_with("_PATH")
        || u.ends_with("_FILE")
        || u.ends_with("_DIR")
        || u.ends_with("_REGION")
        || u.ends_with("_ENV")
        || u.ends_with("_ENABLED")
    {
        return false;
    }
    const PATTERNS: &[&str] = &[
        "SECRET",
        "PASSWORD",
        "PASSWD",
        "DB_PASS",
        "API_KEY",
        "APIKEY",
        "PRIVATE_KEY",
        "ACCESS_KEY",
        "AUTH_TOKEN",
        "ACCESS_TOKEN",
        "REFRESH_TOKEN",
        "BEARER_TOKEN",
        "JWT_SECRET",
        "SIGNING_KEY",
        "CLIENT_SECRET",
        "MASTER_KEY",
        "ENCRYPTION_KEY",
        "TOKEN",
    ];
    PATTERNS.iter().any(|p| u.contains(p))
}

fn is_deprecated_tls_token(raw: &str) -> bool {
    let upper = raw.to_ascii_uppercase();
    // Strip quotes and check exact/delimited tokens so TLS_V1_2_2021 never triggers!
    let cleaned = upper.trim().trim_matches(|c| c == '"' || c == '\'');

    // Explicit safe TLS 1.2 / 1.3 identifiers must NEVER match.
    if cleaned.contains("TLS_V1_2")
        || cleaned.contains("TLS_V1_3")
        || cleaned.contains("TLSV1.2")
        || cleaned.contains("TLSV1.3")
        || cleaned.contains("TLSV1_2")
        || cleaned.contains("TLSV1_3")
        || cleaned.contains("TLS_1_2")
        || cleaned.contains("TLS_1_3")
        || cleaned.contains("TLS1_2")
        || cleaned.contains("TLS1_3")
        || cleaned.contains("TLS-1-2")
        || cleaned.contains("TLS-1-3")
        || cleaned.contains("TLS13")
        || cleaned.contains("TLS12")
        || cleaned == "1.2"
        || cleaned == "1.3"
    {
        return false;
    }

    if matches!(cleaned, "1.0" | "1.1" | "TLSENFORCEMENTDISABLED") {
        return true;
    }

    // Check individual dotted/delimited segments for deprecated protocol markers.
    for seg in cleaned.split(['.', '/', ' ', ',', '(', ')', ':']) {
        let s = seg.trim();
        if matches!(
            s,
            "ALLOW_ALL"
                | "ALLOW-ALL"
                | "SSL_V3"
                | "SSLV3"
                | "SSL3"
                | "TLS_V1_2016"
                | "TLS_V1_1_2016"
                | "TLS_V1_0"
                | "TLS_V1_1"
                | "TLS_1_0"
                | "TLS_1_1"
                | "TLS1_0"
                | "TLS1_1"
                | "TLS10"
                | "TLS11"
                | "TLSV1"
                | "TLSV1_2016"
                | "TLSV1_0"
                | "TLSV1_1"
                | "TLSV1.0"
                | "TLSV1.1"
                | "TLSV1.1_2016"
                | "TLSENFORCEMENTDISABLED"
                | "ELBSECURITYPOLICY-2016-08"
                | "ELBSECURITYPOLICY-TLS-1-0-2015-04"
                | "ELBSECURITYPOLICY-TLS-1-1-2017-01"
                | "POLICY-MIN-TLS-1-0-2019-07"
                | "TLS_V1"
        ) {
            return true;
        }
    }
    false
}

/// Returns `true` when `val` is a hardcoded plaintext string secret (not a
/// Secrets Manager / SSM dynamic reference, CloudFormation intrinsic, Terraform
/// reference, or placeholder).
fn is_plaintext_secret_literal(val: &PropVal) -> bool {
    let Some(raw) = val.is_literal_str() else {
        return false;
    };
    let t = raw.trim();
    if t.len() < 6 {
        return false;
    }
    if (t.starts_with('<') && t.ends_with('>'))
        || (t.starts_with('[') && t.ends_with(']'))
        || (t.starts_with('{') && t.ends_with('}'))
    {
        return false;
    }
    if let Some(first) = t.chars().next()
        && t.chars().all(|c| c == first)
    {
        return false;
    }
    let lower = t.to_ascii_lowercase();
    if lower.contains("resolve:secretsmanager")
        || lower.contains("resolve:ssm")
        || lower.contains("aws_secretsmanager")
        || lower.contains("secretsmanager")
        || lower.contains("random_password")
        || t.contains("${")
        || t.contains("{{")
        || t.starts_with('$')
        || t.starts_with("!Ref")
        || t.starts_with("!Sub")
        || t.starts_with("!GetAtt")
        || t.starts_with("!FindInMap")
        || t.starts_with("!ImportValue")
        || t == "Ref"
        || lower.starts_with("fn::")
        || lower.starts_with("var.")
        || lower.starts_with("local.")
        || lower.starts_with("data.")
        || lower.starts_with("module.")
        || lower.starts_with("env:")
        || lower.starts_with("vault:")
        || lower.starts_with("arn:")
        || lower.starts_with("ssm:")
        || lower.starts_with("kms:")
        || lower.starts_with("keyvault:")
    {
        return false;
    }
    const PLACEHOLDERS: &[&str] = &[
        "changeme",
        "change_me",
        "change-me",
        "placeholder",
        "example",
        "your_",
        "your-",
        "replace_me",
        "replace-me",
        "dummy",
        "redacted",
        "todo",
        "xxxx",
        "****",
    ];
    if PLACEHOLDERS.iter().any(|p| lower.contains(p)) {
        return false;
    }
    true
}

fn is_dangerous_host_path(path: &str) -> bool {
    let trimmed = path.trim();
    if trimmed == "/" {
        return true;
    }
    let norm = trimmed.trim_end_matches('/');
    matches!(
        norm,
        "/var/run/docker.sock"
            | "/run/docker.sock"
            | "/var/run/crio/crio.sock"
            | "/run/containerd/containerd.sock"
            | "/etc"
            | "/proc"
            | "/sys"
            | "/dev"
            | "/root"
            | "/var/lib/kubelet"
    ) || norm.starts_with("/etc/")
        || norm.starts_with("/proc/")
        || norm.starts_with("/sys/")
}

fn is_dangerous_linux_cap(cap: &str) -> bool {
    let upper = cap.trim().to_ascii_uppercase();
    let stripped = upper.strip_prefix("CAP_").unwrap_or(&upper);
    matches!(
        stripped,
        "ALL"
            | "SYS_ADMIN"
            | "NET_ADMIN"
            | "SYS_PTRACE"
            | "NET_RAW"
            | "DAC_OVERRIDE"
            | "SYS_MODULE"
            | "SYS_RAWIO"
            | "MKNOD"
            | "SETUID"
            | "SETGID"
    )
}

// =============================================================================
// Lowerer 1: Imperative AWS CDK v2 (TypeScript / JavaScript)
// =============================================================================

fn is_cdk_ts_source(source: &str) -> bool {
    source.contains("aws-cdk-lib") || source.contains("@aws-cdk/") || source.contains("aws-cdk/")
}

struct CdkLowerCtx {
    env: HashMap<String, PropVal>,
    var_to_resource: HashMap<String, usize>,
    alias_to_module: HashMap<String, String>,
}

impl CdkLowerCtx {
    fn new() -> Self {
        Self {
            env: HashMap::new(),
            var_to_resource: HashMap::new(),
            alias_to_module: HashMap::new(),
        }
    }

    fn normalize_construct_kind(&self, raw: &str) -> String {
        let trimmed = raw.trim();
        if let Some((prefix, rest)) = trimmed.split_once('.') {
            if let Some(module) = self.alias_to_module.get(prefix) {
                return format!("{module}.{rest}");
            }
            return format!("{prefix}.{rest}");
        }
        if let Some(module) = self.alias_to_module.get(trimmed) {
            return format!("{module}.{trimmed}");
        }
        trimmed.to_string()
    }
}

fn lower_cdk_ts(tree: &Tree<'_>, source: &str, graph: &mut ResourceGraph) {
    if !is_cdk_ts_source(source) {
        return;
    }
    let mut ctx = CdkLowerCtx::new();
    collect_ts_imports(tree.root(), &mut ctx);
    walk_ts_node(tree.root(), &mut ctx, graph, None);
}

fn collect_ts_imports(node: NodeRef<'_, '_>, ctx: &mut CdkLowerCtx) {
    let mut stack = vec![node];
    while let Some(cur) = stack.pop() {
        if cur.kind() == "variable_declarator" {
            let txt = node_text(cur);
            if txt.contains("require(")
                && let Some(module) = extract_cdk_module_from_import_text(txt)
                && let Some((lhs, _)) = txt.split_once('=')
            {
                let lhs_trim = lhs.trim();
                if is_simple_ident(lhs_trim) {
                    ctx.alias_to_module.insert(lhs_trim.to_string(), module);
                } else if lhs_trim.starts_with('{') && lhs_trim.ends_with('}') {
                    let inner = &lhs_trim[1..lhs_trim.len() - 1];
                    for part in inner.split(',') {
                        let p = part.trim();
                        if let Some((orig, alias)) = p.split_once(':') {
                            ctx.alias_to_module.insert(
                                alias.trim().to_string(),
                                format!("{module}.{}", orig.trim()),
                            );
                        } else if !p.is_empty() {
                            ctx.alias_to_module.insert(p.to_string(), module.clone());
                        }
                    }
                }
            }
        }
        if cur.kind() == "import_declaration" {
            let txt = node_text(cur);
            if let Some(module) = extract_cdk_module_from_import_text(txt) {
                // `import * as s3 from 'aws-cdk-lib/aws-s3'`
                if let Some(after_as) = txt.split(" as ").nth(1) {
                    let alias = after_as
                        .split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
                        .next()
                        .unwrap_or("");
                    if !alias.is_empty() {
                        ctx.alias_to_module
                            .insert(alias.to_string(), module.clone());
                    }
                }
                // `import { Bucket, BlockPublicAccess } from 'aws-cdk-lib/aws-s3'`
                if let Some(brace_start) = txt.find('{')
                    && let Some(brace_end) = txt[brace_start + 1..].find('}')
                {
                    let inner = &txt[brace_start + 1..brace_start + 1 + brace_end];
                    for part in inner.split(',') {
                        let p = part.trim();
                        if p.is_empty() {
                            continue;
                        }
                        if let Some((orig, alias)) = p.split_once(" as ") {
                            ctx.alias_to_module.insert(
                                alias.trim().to_string(),
                                format!("{module}.{}", orig.trim()),
                            );
                        } else if module == "cdk" {
                            // `import { aws_s3 as s3, SecretValue } from 'aws-cdk-lib'`
                            ctx.alias_to_module.insert(p.to_string(), module.clone());
                        } else {
                            ctx.alias_to_module.insert(p.to_string(), module.clone());
                        }
                    }
                }
            }
            continue;
        }
        let mut kids: Vec<_> = cur.children().collect();
        kids.reverse();
        stack.extend(kids);
    }
}

fn extract_cdk_module_from_import_text(txt: &str) -> Option<String> {
    // Find quoted module specifier
    for quote in ['\'', '"'] {
        if let Some(idx) = txt.rfind(quote)
            && let Some(start) = txt[..idx].rfind(quote)
        {
            let spec = &txt[start + 1..idx];
            if let Some(rest) = spec.strip_prefix("aws-cdk-lib/aws-") {
                return Some(rest.split('/').next().unwrap_or(rest).to_string());
            }
            if let Some(rest) = spec.strip_prefix("@aws-cdk/aws-") {
                return Some(rest.split('/').next().unwrap_or(rest).to_string());
            }
            if spec == "aws-cdk-lib" || spec == "@aws-cdk/core" {
                return Some("cdk".to_string());
            }
        }
    }
    None
}

fn walk_ts_node(
    node: NodeRef<'_, '_>,
    ctx: &mut CdkLowerCtx,
    graph: &mut ResourceGraph,
    binding_var: Option<&str>,
) {
    let kind = node.kind();

    // 1. Variable declaration: `const x = <expr>`
    if kind == "variable_declarator" {
        let mut var_name: Option<String> = None;
        let mut init_node: Option<NodeRef<'_, '_>> = None;
        let mut saw_eq = false;
        for child in node.children() {
            let ck = child.kind();
            if var_name.is_none()
                && matches!(
                    ck,
                    "identifier_token" | "identifier_name" | "binding_pattern" | "identifier"
                )
            {
                let t = node_text(child).trim();
                if is_simple_ident(t) {
                    var_name = Some(t.to_string());
                }
            } else if ck == "=" {
                saw_eq = true;
            } else if saw_eq {
                init_node = Some(child);
                break;
            } else if ck == "optional_initializer" {
                for ic in child.children() {
                    if ic.kind() != "=" {
                        init_node = Some(ic);
                        break;
                    }
                }
            }
        }
        if let (Some(vname), Some(rhs)) = (var_name, init_node) {
            let val = eval_ts_expr(rhs, ctx);
            ctx.env.insert(vname.clone(), val);
            walk_ts_node(rhs, ctx, graph, Some(&vname));
            return;
        }
    }

    // 2. Assignment expression: `this.sg = new ...` or `x = false`
    if kind == "assignment_expression" || kind == "statement_assignment" {
        let kids: Vec<_> = node.children().collect();
        if let Some(eq_pos) = kids.iter().position(|c| c.kind() == "=")
            && eq_pos > 0
            && eq_pos + 1 < kids.len()
        {
            let lhs = node_text(kids[0]).trim();
            let vname = lhs.strip_prefix("this.").unwrap_or(lhs).to_string();
            let rhs = kids[eq_pos + 1];
            let val = eval_ts_expr(rhs, ctx);
            ctx.env.insert(vname.clone(), val);
            walk_ts_node(rhs, ctx, graph, Some(&vname));
            return;
        }
    }

    // 3. `new Construct(scope, id, props)` expression
    if let Some((ctor_name, args_node)) = ts_as_new_expression(node) {
        let normalized_kind = ctx.normalize_construct_kind(&ctor_name);
        let arg_nodes = collect_ts_args(args_node);
        let evaluated_args: Vec<PropVal> =
            arg_nodes.iter().map(|&a| eval_ts_expr(a, ctx)).collect();

        // Also walk inside arguments to capture nested constructs (e.g., `new iam.PolicyStatement`
        // or `SecretValue.unsafePlainText` inside construct properties).
        for &a in &arg_nodes {
            walk_ts_node(a, ctx, graph, None);
        }

        if is_tracked_cdk_construct(&normalized_kind) {
            let (name, props) = extract_cdk_construct_name_and_props(
                &normalized_kind,
                &evaluated_args,
                binding_var,
            );
            let idx = graph.resources.len();
            graph.resources.push(ResourceNode {
                provider: "aws-cdk".to_string(),
                kind: normalized_kind,
                name,
                properties: props,
                mutations: Vec::new(),
                mutation_calls: Vec::new(),
                byte_span: node_span(node),
                line: node_line(node),
            });
            if let Some(v) = binding_var {
                ctx.var_to_resource.insert(v.to_string(), idx);
            }
        }
        return;
    }

    // 4. Call expressions: mutators (`sg.addIngressRule(...)`) & static factories (`SecretValue.unsafePlainText(...)`, `ManagedPolicy.fromAwsManagedPolicyName(...)`)
    if (kind == "call_expression" || kind == "statement_call_expression")
        && handle_ts_call(node, ctx, graph, binding_var)
    {
        return;
    }

    for child in node.children() {
        walk_ts_node(child, ctx, graph, binding_var);
    }
}

fn ts_as_new_expression<'t, 'g>(node: NodeRef<'t, 'g>) -> Option<(String, NodeRef<'t, 'g>)> {
    let kids: Vec<_> = node.children().collect();
    if kids.len() >= 3 && kids[0].kind() == "new" {
        let ctor_text = node_text(kids[1]).trim().to_string();
        let args_node = kids
            .iter()
            .rev()
            .find(|c| c.kind() == "arguments" || node_text(**c).trim_start().starts_with('('))?;
        return Some((ctor_text, *args_node));
    }
    None
}

fn handle_ts_call(
    node: NodeRef<'_, '_>,
    ctx: &mut CdkLowerCtx,
    graph: &mut ResourceGraph,
    binding_var: Option<&str>,
) -> bool {
    let kids: Vec<_> = node.children().collect();
    if kids.len() < 2 {
        return false;
    }
    let callee_node = kids[0];
    let args_node = *kids.last().expect("kids.len() >= 2");
    let callee_text = node_text(callee_node).trim();
    let arg_nodes = collect_ts_args(args_node);
    let evaluated_args: Vec<PropVal> = arg_nodes.iter().map(|&a| eval_ts_expr(a, ctx)).collect();

    // First walk receiver and arguments so nested constructs / chained calls are captured.
    walk_ts_node(callee_node, ctx, graph, None);
    for &a in &arg_nodes {
        walk_ts_node(a, ctx, graph, None);
    }

    // Check static CDK factories: SecretValue.unsafePlainText / ManagedPolicy.fromAwsManagedPolicyName
    let callee_canon = canon_key(callee_text);
    if callee_canon.ends_with("unsafeplaintext")
        || (callee_canon.contains("secretvalue") && callee_canon.ends_with("plaintext"))
    {
        let mut props = Vec::new();
        if let Some(first) = evaluated_args.first() {
            props.push(("value".to_string(), first.clone()));
        }
        graph.resources.push(ResourceNode {
            provider: "aws-cdk".to_string(),
            kind: "cdk.SecretValue.unsafePlainText".to_string(),
            name: binding_var.unwrap_or("SecretValue").to_string(),
            properties: props,
            mutations: Vec::new(),
            mutation_calls: Vec::new(),
            byte_span: node_span(node),
            line: node_line(node),
        });
        return true;
    }

    if callee_canon.ends_with("fromawsmanagedpolicyname") {
        let mut props = Vec::new();
        if let Some(first) = evaluated_args.first() {
            props.push(("managedPolicyName".to_string(), first.clone()));
        }
        graph.resources.push(ResourceNode {
            provider: "aws-cdk".to_string(),
            kind: "iam.ManagedPolicy".to_string(),
            name: binding_var.unwrap_or("ManagedPolicy").to_string(),
            properties: props,
            mutations: Vec::new(),
            mutation_calls: Vec::new(),
            byte_span: node_span(node),
            line: node_line(node),
        });
        return true;
    }

    // Check method call: `<recv>.<method>(...)`
    if let Some((raw_recv, method)) = split_method_call(callee_text) {
        let recv_key = raw_recv
            .trim()
            .strip_prefix("this.")
            .unwrap_or(raw_recv.trim());
        let summary = format!(
            "{method}({})",
            evaluated_args
                .iter()
                .map(PropVal::to_summary_string)
                .collect::<Vec<_>>()
                .join(", ")
        );
        let mcall = MutationCall {
            method: method.to_string(),
            args: evaluated_args,
            kwargs: Vec::new(),
            raw_text: node_text(node).trim().to_string(),
            byte_span: node_span(node),
            line: node_line(node),
        };

        if let Some(&res_idx) = ctx.var_to_resource.get(recv_key) {
            graph.resources[res_idx].mutations.push(summary);
            graph.resources[res_idx].mutation_calls.push(mcall);
            return true;
        }

        // Also handle direct mutators called on chained receivers (e.g., `api.root.addMethod('GET')`).
        if is_known_cdk_mutator(method) {
            let synthetic_kind = infer_kind_from_mutator(method);
            let idx = graph.resources.len();
            graph.resources.push(ResourceNode {
                provider: "aws-cdk".to_string(),
                kind: synthetic_kind.to_string(),
                name: recv_key.to_string(),
                properties: Vec::new(),
                mutations: vec![summary],
                mutation_calls: vec![mcall],
                byte_span: node_span(node),
                line: node_line(node),
            });
            if let Some(v) = binding_var {
                ctx.var_to_resource.insert(v.to_string(), idx);
            }
            return true;
        }
    }

    true
}

fn split_method_call(callee: &str) -> Option<(&str, &str)> {
    // Find the last `.` that is outside parentheses/brackets.
    let mut depth = 0i32;
    let bytes = callee.as_bytes();
    for i in (0..bytes.len()).rev() {
        match bytes[i] {
            b')' | b']' | b'}' => depth += 1,
            b'(' | b'[' | b'{' => depth -= 1,
            b'.' if depth == 0 => {
                let recv = &callee[..i];
                let method = callee[i + 1..].trim();
                if !recv.is_empty() && !method.is_empty() {
                    return Some((recv, method));
                }
            }
            _ => {}
        }
    }
    None
}

fn collect_ts_args<'t, 'g>(args_node: NodeRef<'t, 'g>) -> Vec<NodeRef<'t, 'g>> {
    let mut out = Vec::new();
    let mut stack = vec![args_node];
    while let Some(cur) = stack.pop() {
        if cur.kind() == "argument" {
            out.push(cur);
            continue;
        }
        // Don't descend into nested calls/objects/arrays when collecting top-level arguments.
        if cur.id() != args_node.id()
            && matches!(
                cur.kind(),
                "call_expression"
                    | "statement_call_expression"
                    | "object_literal"
                    | "candidate_object"
                    | "noncandidate_object"
                    | "candidate_array"
                    | "noncandidate_array"
            )
        {
            continue;
        }
        let mut kids: Vec<_> = cur.children().collect();
        kids.reverse();
        stack.extend(kids);
    }
    out
}

fn eval_ts_expr(node: NodeRef<'_, '_>, ctx: &CdkLowerCtx) -> PropVal {
    // Unwrap single-child wrappers like `argument`, `expression`, `parenthesized`, etc.
    let mut cur = node;
    loop {
        let kind = cur.kind();
        if matches!(
            kind,
            "object_literal"
                | "candidate_object"
                | "noncandidate_object"
                | "candidate_array"
                | "noncandidate_array"
                | "string"
                | "template_string"
                | "number"
                | "true"
                | "false"
                | "null"
                | "identifier_token"
        ) {
            break;
        }
        let kids: Vec<_> = cur.children().collect();
        if kids.len() == 1 {
            cur = kids[0];
        } else if kids.len() == 3 && kids[0].kind() == "(" && kids[2].kind() == ")" {
            cur = kids[1];
        } else {
            break;
        }
    }

    let kind = cur.kind();
    let text = node_text(cur).trim();

    match kind {
        "true" => return PropVal::Bool(true),
        "false" => return PropVal::Bool(false),
        "null" => return PropVal::Null,
        "number" => {
            if let Ok(n) = text.parse::<i64>() {
                return PropVal::Int(n);
            }
            return PropVal::Ident(text.to_string());
        }
        "string" | "template_string" => return PropVal::Str(unquote(text)),
        "object_literal" | "candidate_object" | "noncandidate_object" => {
            return PropVal::Map(eval_ts_object(cur, ctx));
        }
        "candidate_array" | "noncandidate_array" => {
            return PropVal::List(eval_ts_array(cur, ctx));
        }
        _ => {}
    }

    // Fallback literals / identifiers by text
    match text {
        "true" => return PropVal::Bool(true),
        "false" => return PropVal::Bool(false),
        "null" | "undefined" => return PropVal::Null,
        _ => {}
    }
    if let Ok(n) = text.parse::<i64>() {
        return PropVal::Int(n);
    }
    if (text.starts_with('"') && text.ends_with('"') && text.len() >= 2)
        || (text.starts_with('\'') && text.ends_with('\'') && text.len() >= 2)
        || (text.starts_with('`') && text.ends_with('`') && text.len() >= 2)
    {
        return PropVal::Str(unquote(text));
    }
    // Check local variable binding resolution!
    if is_simple_ident(text)
        && let Some(resolved) = ctx.env.get(text)
    {
        return resolved.clone();
    }
    // Check if it's a `new Helper({ ... })` expression (e.g., `new s3.BlockPublicAccess({ ... })`)
    if let Some((ctor_name, args_node)) = ts_as_new_expression(cur) {
        let arg_nodes = collect_ts_args(args_node);
        let eval_args: Vec<PropVal> = arg_nodes.iter().map(|&a| eval_ts_expr(a, ctx)).collect();
        if eval_args.iter().any(|a| matches!(a, PropVal::Map(_))) {
            let mut entries = vec![("__callee__".to_string(), PropVal::Ident(ctor_name))];
            for arg in eval_args {
                if let PropVal::Map(m) = arg {
                    entries.extend(m);
                }
            }
            return PropVal::Map(entries);
        }
    }

    // Check if it's a call expression with arguments (e.g., `ec2.Port.tcp(portVar)` or
    // `ec2.BlockDeviceVolume.ebs(20, { encrypted: false })`).
    if (kind == "call_expression" || kind == "statement_call_expression")
        && let Some(first) = cur.children().next()
        && let Some(last) = cur.children().last()
    {
        let callee = node_text(first).trim();
        let arg_nodes = collect_ts_args(last);
        if !arg_nodes.is_empty() {
            let eval_args: Vec<PropVal> = arg_nodes.iter().map(|&a| eval_ts_expr(a, ctx)).collect();
            if eval_args.iter().any(|a| matches!(a, PropVal::Map(_))) {
                let mut entries =
                    vec![("__callee__".to_string(), PropVal::Ident(callee.to_string()))];
                let mut positional = Vec::new();
                for arg in eval_args {
                    if let PropVal::Map(m) = arg {
                        entries.extend(m);
                    } else {
                        positional.push(arg);
                    }
                }
                if !positional.is_empty() {
                    entries.push(("__args__".to_string(), PropVal::List(positional)));
                }
                return PropVal::Map(entries);
            }
            let resolved_args: Vec<String> =
                eval_args.iter().map(PropVal::to_summary_string).collect();
            return PropVal::Ident(format!("{callee}({})", resolved_args.join(", ")));
        }
    }

    PropVal::Ident(text.to_string())
}

fn eval_ts_object(obj_node: NodeRef<'_, '_>, ctx: &CdkLowerCtx) -> Vec<(String, PropVal)> {
    // Unwrap `object_literal` -> `noncandidate_object` / `candidate_object`
    let mut root_obj = obj_node;
    if root_obj.kind() == "object_literal" {
        let kids: Vec<_> = root_obj.children().collect();
        if kids.len() == 1 && matches!(kids[0].kind(), "candidate_object" | "noncandidate_object") {
            root_obj = kids[0];
        }
    }

    let mut entries = Vec::new();
    let mut stack = vec![root_obj];
    while let Some(cur) = stack.pop() {
        match cur.kind() {
            "nonshorthand_property" => {
                let kids: Vec<_> = cur.children().collect();
                if let Some(colon) = kids.iter().position(|c| c.kind() == ":")
                    && colon > 0
                    && colon + 1 < kids.len()
                {
                    let key = unquote(node_text(kids[0]).trim());
                    let val = eval_ts_expr(kids[colon + 1], ctx);
                    entries.push((key, val));
                    continue;
                }
            }
            "shorthand_property" => {
                let key = node_text(cur).trim().to_string();
                let val = ctx
                    .env
                    .get(&key)
                    .cloned()
                    .unwrap_or_else(|| PropVal::Ident(key.clone()));
                entries.push((key, val));
                continue;
            }
            // Don't descend into nested object literals (evaluated recursively via `eval_ts_expr`).
            "object_literal" | "candidate_object" | "noncandidate_object"
                if cur.id() != root_obj.id() =>
            {
                continue;
            }
            _ => {}
        }
        let mut kids: Vec<_> = cur.children().collect();
        kids.reverse();
        stack.extend(kids);
    }
    entries
}

fn eval_ts_array(arr_node: NodeRef<'_, '_>, ctx: &CdkLowerCtx) -> Vec<PropVal> {
    let mut items = Vec::new();
    let mut stack = vec![arr_node];
    while let Some(cur) = stack.pop() {
        if cur.id() != arr_node.id() {
            match cur.kind() {
                "array_value_expression"
                | "array_identifier_expression"
                | "object_candidate_expression"
                | "spread_element" => {
                    items.push(eval_ts_expr(cur, ctx));
                    continue;
                }
                "candidate_array" | "noncandidate_array" => {
                    items.push(PropVal::List(eval_ts_array(cur, ctx)));
                    continue;
                }
                "object_literal" | "candidate_object" | "noncandidate_object" => {
                    items.push(PropVal::Map(eval_ts_object(cur, ctx)));
                    continue;
                }
                "string" | "template_string" | "number" | "true" | "false" | "null" => {
                    items.push(eval_ts_expr(cur, ctx));
                    continue;
                }
                _ => {}
            }
        }
        let mut kids: Vec<_> = cur.children().collect();
        kids.reverse();
        stack.extend(kids);
    }
    items
}

fn is_simple_ident(s: &str) -> bool {
    let mut chars = s.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    (first.is_ascii_alphabetic() || first == '_' || first == '$')
        && chars.all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '$')
}

// =============================================================================
// Lowerer 2: Imperative AWS CDK v2 (Python)
// =============================================================================

fn is_cdk_py_source(source: &str) -> bool {
    source.contains("aws_cdk")
}

fn lower_cdk_py(tree: &Tree<'_>, source: &str, graph: &mut ResourceGraph) {
    if !is_cdk_py_source(source) {
        return;
    }
    let mut ctx = CdkLowerCtx::new();
    collect_py_imports(tree.root(), &mut ctx);
    walk_py_node(tree.root(), &mut ctx, graph, None);
}

fn collect_py_imports(node: NodeRef<'_, '_>, ctx: &mut CdkLowerCtx) {
    let mut stack = vec![node];
    while let Some(cur) = stack.pop() {
        if cur.kind() == "simple_statement" {
            let txt = node_text(cur).trim();
            if let Some(rest) = txt.strip_prefix("from ")
                && let Some((module_part, names_part)) = rest.split_once(" import ")
            {
                let mod_name = module_part.trim();
                let inner = names_part
                    .trim()
                    .trim_start_matches('(')
                    .trim_end_matches(')');
                if mod_name == "aws_cdk" {
                    // `from aws_cdk import aws_s3 as s3, aws_ec2 as ec2, SecretValue`
                    for item in inner.split(',') {
                        let p = item.trim();
                        if let Some((orig, alias)) = p.split_once(" as ") {
                            let clean_mod = orig.trim().strip_prefix("aws_").unwrap_or(orig.trim());
                            ctx.alias_to_module
                                .insert(alias.trim().to_string(), clean_mod.to_string());
                        } else if !p.is_empty() {
                            let clean_mod = p.strip_prefix("aws_").unwrap_or(p);
                            if p.starts_with("aws_") {
                                ctx.alias_to_module
                                    .insert(p.to_string(), clean_mod.to_string());
                            } else {
                                ctx.alias_to_module.insert(p.to_string(), "cdk".to_string());
                            }
                        }
                    }
                } else if let Some(sub) = mod_name.strip_prefix("aws_cdk.aws_") {
                    let short = sub.split('.').next().unwrap_or(sub);
                    for item in inner.split(',') {
                        let p = item.trim();
                        if let Some((orig, alias)) = p.split_once(" as ") {
                            ctx.alias_to_module.insert(
                                alias.trim().to_string(),
                                format!("{short}.{}", orig.trim()),
                            );
                        } else if !p.is_empty() {
                            ctx.alias_to_module.insert(p.to_string(), short.to_string());
                        }
                    }
                }
            } else if let Some(rest) = txt.strip_prefix("import ") {
                for item in rest.split(',') {
                    let p = item.trim();
                    if let Some((orig, alias)) = p.split_once(" as ")
                        && let Some(sub) = orig.trim().strip_prefix("aws_cdk.aws_")
                    {
                        ctx.alias_to_module
                            .insert(alias.trim().to_string(), sub.to_string());
                    }
                }
            }
            continue;
        }
        let mut kids: Vec<_> = cur.children().collect();
        kids.reverse();
        stack.extend(kids);
    }
}

fn walk_py_node(
    node: NodeRef<'_, '_>,
    ctx: &mut CdkLowerCtx,
    graph: &mut ResourceGraph,
    binding_var: Option<&str>,
) {
    let kind = node.kind();

    // 1. Python assignment: `ssl = False` or `sg = ec2.SecurityGroup(...)`
    if kind == "assignment" || kind == "annotated_assignment" {
        let kids: Vec<_> = node.children().collect();
        if let Some(eq_pos) = kids.iter().position(|c| c.kind() == "=")
            && eq_pos > 0
            && eq_pos + 1 < kids.len()
        {
            let lhs = node_text(kids[0]).trim();
            let vname = lhs.strip_prefix("self.").unwrap_or(lhs).to_string();
            let rhs = kids[eq_pos + 1];
            let val = eval_py_expr(rhs, ctx);
            ctx.env.insert(vname.clone(), val);
            walk_py_node(rhs, ctx, graph, Some(&vname));
            return;
        }
    }

    // 2. Python call expression (`postfix` / `stmt_postfix` ending with `(` ... `)`)
    if matches!(kind, "postfix" | "stmt_postfix" | "call_postfix")
        && let Some((callee_node, args_opt)) = py_as_call(node)
    {
        handle_py_call(node, callee_node, args_opt, ctx, graph, binding_var);
        return;
    }

    for child in node.children() {
        walk_py_node(child, ctx, graph, binding_var);
    }
}

fn py_as_call<'t, 'g>(node: NodeRef<'t, 'g>) -> Option<(NodeRef<'t, 'g>, Option<NodeRef<'t, 'g>>)> {
    let kids: Vec<_> = node.children().collect();
    if kids.len() >= 3 && kids.last().is_some_and(|c| c.kind() == ")") {
        let lp_idx = kids.iter().rposition(|c| c.kind() == "(")?;
        if lp_idx >= 1 {
            let callee = kids[0];
            let args_opt = if lp_idx + 1 < kids.len() - 1 {
                Some(kids[lp_idx + 1])
            } else {
                None
            };
            return Some((callee, args_opt));
        }
    }
    None
}

fn collect_py_args<'t, 'g>(
    args_opt: Option<NodeRef<'t, 'g>>,
) -> (Vec<NodeRef<'t, 'g>>, Vec<(String, NodeRef<'t, 'g>)>) {
    let mut positional = Vec::new();
    let mut keyword = Vec::new();
    let Some(args_node) = args_opt else {
        return (positional, keyword);
    };
    let mut stack = vec![args_node];
    while let Some(cur) = stack.pop() {
        if cur.kind() == "argument" {
            let kids: Vec<_> = cur.children().collect();
            if let Some(eq_idx) = kids.iter().position(|c| c.kind() == "=")
                && eq_idx > 0
                && eq_idx + 1 < kids.len()
            {
                let k = node_text(kids[0]).trim().to_string();
                keyword.push((k, kids[eq_idx + 1]));
            } else {
                positional.push(cur);
            }
            continue;
        }
        if cur.id() != args_node.id()
            && matches!(cur.kind(), "postfix" | "stmt_postfix" | "call_postfix")
        {
            continue;
        }
        let mut kids: Vec<_> = cur.children().collect();
        kids.reverse();
        stack.extend(kids);
    }
    (positional, keyword)
}

fn handle_py_call(
    node: NodeRef<'_, '_>,
    callee_node: NodeRef<'_, '_>,
    args_opt: Option<NodeRef<'_, '_>>,
    ctx: &mut CdkLowerCtx,
    graph: &mut ResourceGraph,
    binding_var: Option<&str>,
) {
    let callee_text = node_text(callee_node).trim();
    let (pos_nodes, kw_nodes) = collect_py_args(args_opt);

    let pos_vals: Vec<PropVal> = pos_nodes.iter().map(|&n| eval_py_expr(n, ctx)).collect();
    let kw_vals: Vec<(String, PropVal)> = kw_nodes
        .iter()
        .map(|(k, n)| (k.clone(), eval_py_expr(*n, ctx)))
        .collect();

    // Walk nested calls inside arguments (e.g., `SecretValue.unsafe_plain_text(...)`, `iam.PolicyStatement(...)`)
    walk_py_node(callee_node, ctx, graph, None);
    for &p in &pos_nodes {
        walk_py_node(p, ctx, graph, None);
    }
    for (_, v) in &kw_nodes {
        walk_py_node(*v, ctx, graph, None);
    }

    let callee_canon = canon_key(callee_text);

    // Static secret / managed policy factories
    if callee_canon.ends_with("unsafeplaintext")
        || (callee_canon.contains("secretvalue") && callee_canon.ends_with("plaintext"))
    {
        let mut props = Vec::new();
        if let Some(first) = pos_vals.first() {
            props.push(("value".to_string(), first.clone()));
        }
        graph.resources.push(ResourceNode {
            provider: "aws-cdk".to_string(),
            kind: "cdk.SecretValue.unsafePlainText".to_string(),
            name: binding_var.unwrap_or("SecretValue").to_string(),
            properties: props,
            mutations: Vec::new(),
            mutation_calls: Vec::new(),
            byte_span: node_span(node),
            line: node_line(node),
        });
        return;
    }

    if callee_canon.ends_with("fromawsmanagedpolicyname") {
        let mut props = Vec::new();
        if let Some(first) = pos_vals.first() {
            props.push(("managedPolicyName".to_string(), first.clone()));
        }
        graph.resources.push(ResourceNode {
            provider: "aws-cdk".to_string(),
            kind: "iam.ManagedPolicy".to_string(),
            name: binding_var.unwrap_or("ManagedPolicy").to_string(),
            properties: props,
            mutations: Vec::new(),
            mutation_calls: Vec::new(),
            byte_span: node_span(node),
            line: node_line(node),
        });
        return;
    }

    // Check if it is a CDK construct instantiation
    let normalized_kind = ctx.normalize_construct_kind(callee_text);
    if is_tracked_cdk_construct(&normalized_kind) {
        let construct_id = pos_vals
            .get(1)
            .and_then(PropVal::as_str)
            .map(str::to_string)
            .or_else(|| binding_var.map(str::to_string))
            .unwrap_or_else(|| normalized_kind.clone());
        let idx = graph.resources.len();
        graph.resources.push(ResourceNode {
            provider: "aws-cdk".to_string(),
            kind: normalized_kind,
            name: construct_id,
            properties: kw_vals,
            mutations: Vec::new(),
            mutation_calls: Vec::new(),
            byte_span: node_span(node),
            line: node_line(node),
        });
        if let Some(v) = binding_var {
            ctx.var_to_resource.insert(v.to_string(), idx);
        }
        return;
    }

    // Check if it is a mutator call on a tracked construct variable
    if let Some((raw_recv, method)) = split_method_call(callee_text) {
        let recv_key = raw_recv
            .trim()
            .strip_prefix("self.")
            .unwrap_or(raw_recv.trim());
        let mut arg_summaries: Vec<String> =
            pos_vals.iter().map(PropVal::to_summary_string).collect();
        for (k, v) in &kw_vals {
            arg_summaries.push(format!("{k}={}", v.to_summary_string()));
        }
        let summary = format!("{method}({})", arg_summaries.join(", "));
        let mcall = MutationCall {
            method: method.to_string(),
            args: pos_vals,
            kwargs: kw_vals,
            raw_text: node_text(node).trim().to_string(),
            byte_span: node_span(node),
            line: node_line(node),
        };

        if let Some(&res_idx) = ctx.var_to_resource.get(recv_key) {
            graph.resources[res_idx].mutations.push(summary);
            graph.resources[res_idx].mutation_calls.push(mcall);
            return;
        }

        if is_known_cdk_mutator(method) {
            let synthetic_kind = infer_kind_from_mutator(method);
            let idx = graph.resources.len();
            graph.resources.push(ResourceNode {
                provider: "aws-cdk".to_string(),
                kind: synthetic_kind.to_string(),
                name: recv_key.to_string(),
                properties: Vec::new(),
                mutations: vec![summary],
                mutation_calls: vec![mcall],
                byte_span: node_span(node),
                line: node_line(node),
            });
            if let Some(v) = binding_var {
                ctx.var_to_resource.insert(v.to_string(), idx);
            }
        }
    }
}

fn eval_py_expr(node: NodeRef<'_, '_>, ctx: &CdkLowerCtx) -> PropVal {
    let mut cur = node;
    loop {
        let kids: Vec<_> = cur.children().collect();
        if kids.len() == 1 {
            cur = kids[0];
        } else if kids.len() == 3 && kids[0].kind() == "(" && kids[2].kind() == ")" {
            cur = kids[1];
        } else {
            break;
        }
    }

    let text = node_text(cur).trim();
    match text {
        "True" => return PropVal::Bool(true),
        "False" => return PropVal::Bool(false),
        "None" => return PropVal::Null,
        _ => {}
    }
    if let Ok(n) = text.parse::<i64>() {
        return PropVal::Int(n);
    }
    if (text.starts_with('"') && text.ends_with('"') && text.len() >= 2)
        || (text.starts_with('\'') && text.ends_with('\'') && text.len() >= 2)
    {
        return PropVal::Str(unquote(text));
    }

    // Python dict literal `{ "K": "V" }`
    if text.starts_with('{') && text.ends_with('}') {
        let mut map = Vec::new();
        let mut stack = vec![cur];
        while let Some(n) = stack.pop() {
            if n.kind() == "dict_entry" {
                let kids: Vec<_> = n.children().collect();
                if let Some(colon) = kids.iter().position(|c| c.kind() == ":")
                    && colon > 0
                    && colon + 1 < kids.len()
                {
                    let k = unquote(node_text(kids[0]).trim());
                    let v = eval_py_expr(kids[colon + 1], ctx);
                    map.push((k, v));
                }
                continue;
            }
            let mut kids: Vec<_> = n.children().collect();
            kids.reverse();
            stack.extend(kids);
        }
        return PropVal::Map(map);
    }

    // Python list literal `[ ... ]`
    if text.starts_with('[') && text.ends_with(']') {
        let mut items = Vec::new();
        let mut stack = vec![cur];
        while let Some(n) = stack.pop() {
            if n.kind() == "list_item" {
                items.push(eval_py_expr(n, ctx));
                continue;
            }
            if n.id() != cur.id() {
                let nt = node_text(n).trim();
                if (nt.starts_with('[') && nt.ends_with(']'))
                    || (nt.starts_with('{') && nt.ends_with('}'))
                    || py_as_call(n).is_some()
                {
                    continue;
                }
            }
            let mut kids: Vec<_> = n.children().collect();
            kids.reverse();
            stack.extend(kids);
        }
        if !items.is_empty() {
            return PropVal::List(items);
        }
        let inner = text[1..text.len() - 1].trim();
        if !inner.is_empty() {
            for elem in split_top_level(inner, ',') {
                let e = elem.trim();
                if e.is_empty() {
                    continue;
                }
                if (e.starts_with('"') && e.ends_with('"'))
                    || (e.starts_with('\'') && e.ends_with('\''))
                {
                    items.push(PropVal::Str(unquote(e)));
                } else if is_simple_ident(e)
                    && let Some(resolved) = ctx.env.get(e)
                {
                    items.push(resolved.clone());
                } else {
                    items.push(PropVal::Ident(e.to_string()));
                }
            }
        }
        return PropVal::List(items);
    }

    // Local variable resolution
    if is_simple_ident(text)
        && let Some(resolved) = ctx.env.get(text)
    {
        return resolved.clone();
    }

    // Resolve nested helper calls in Python expressions:
    // - Keyword-arg helper calls like `codebuild.BuildEnvironment(privileged=True)`,
    //   `cognito.PasswordPolicy(require_symbols=False)`, `s3.BlockPublicAccess(...)`,
    //   `opensearch.EncryptionAtRestOptions(enabled=False)`, and
    //   `ec2.BlockDeviceVolume.ebs(20, encrypted=False)` lower into a structured
    //   `PropVal::Map` (with `"__callee__"` preserved) matching TypeScript object literals.
    // - Pure positional calls like `ec2.Port.tcp(port_var)` lower to `PropVal::Ident`.
    if let Some((callee, args_opt)) = py_as_call(cur) {
        let callee_str = node_text(callee).trim();
        let (pos, kw) = collect_py_args(args_opt);
        if !kw.is_empty() {
            let mut entries = vec![(
                "__callee__".to_string(),
                PropVal::Ident(callee_str.to_string()),
            )];
            if !pos.is_empty() {
                let pos_vals: Vec<PropVal> = pos.iter().map(|&n| eval_py_expr(n, ctx)).collect();
                entries.push(("__args__".to_string(), PropVal::List(pos_vals)));
            }
            for (k, v) in &kw {
                entries.push((k.clone(), eval_py_expr(*v, ctx)));
            }
            return PropVal::Map(entries);
        }
        if !pos.is_empty() {
            let parts: Vec<String> = pos
                .iter()
                .map(|&n| eval_py_expr(n, ctx).to_summary_string())
                .collect();
            return PropVal::Ident(format!("{callee_str}({})", parts.join(", ")));
        }
    }

    PropVal::Ident(text.to_string())
}

fn split_top_level(s: &str, delim: char) -> Vec<&str> {
    let mut parts = Vec::new();
    let mut depth = 0i32;
    let mut in_single = false;
    let mut in_double = false;
    let mut start = 0;
    let chars: Vec<(usize, char)> = s.char_indices().collect();
    let mut idx = 0;
    while idx < chars.len() {
        let (byte_i, ch) = chars[idx];
        if in_single {
            if ch == '\\' {
                idx += 2;
                continue;
            }
            if ch == '\'' {
                in_single = false;
            }
        } else if in_double {
            if ch == '\\' {
                idx += 2;
                continue;
            }
            if ch == '"' {
                in_double = false;
            }
        } else {
            match ch {
                '\'' => in_single = true,
                '"' => in_double = true,
                '(' | '[' | '{' => depth += 1,
                ')' | ']' | '}' => depth -= 1,
                c if c == delim && depth == 0 => {
                    parts.push(&s[start..byte_i]);
                    start = byte_i + c.len_utf8();
                }
                _ => {}
            }
        }
        idx += 1;
    }
    if start <= s.len() {
        parts.push(&s[start..]);
    }
    parts
}

fn is_tracked_cdk_construct(kind: &str) -> bool {
    let short = kind.rsplit('.').next().unwrap_or(kind);
    matches!(
        short,
        "Bucket"
            | "CfnBucket"
            | "SecurityGroup"
            | "CfnSecurityGroup"
            | "CfnSecurityGroupIngress"
            | "PolicyStatement"
            | "Policy"
            | "PolicyDocument"
            | "ManagedPolicy"
            | "Role"
            | "User"
            | "Group"
            | "DatabaseInstance"
            | "DatabaseCluster"
            | "DatabaseInstanceFromSnapshot"
            | "ServerlessCluster"
            | "CfnDBInstance"
            | "CfnDBCluster"
            | "Function"
            | "NodejsFunction"
            | "PythonFunction"
            | "DockerImageFunction"
            | "FunctionUrl"
            | "Volume"
            | "CfnVolume"
            | "FileSystem"
            | "Queue"
            | "Topic"
            | "Stream"
            | "Table"
            | "TableV2"
            | "Domain"
            | "Cluster"
            | "CfnCluster"
            | "FargateCluster"
            | "CfnReplicationGroup"
            | "CfnCacheCluster"
            | "LogGroup"
            | "CfnLogGroup"
            | "Key"
            | "CfnKey"
            | "RestApi"
            | "HttpApi"
            | "Method"
            | "Distribution"
            | "CloudFrontWebDistribution"
            | "ApplicationLoadBalancer"
            | "ApplicationListener"
            | "NetworkLoadBalancer"
            | "DomainName"
            | "ContainerDefinition"
            | "TaskDefinition"
            | "FargateTaskDefinition"
            | "Ec2TaskDefinition"
            | "Project"
            | "PipelineProject"
            | "Instance"
            | "LaunchTemplate"
            | "AutoScalingGroup"
            | "Repository"
            | "UserPool"
            | "Trail"
    )
}

fn is_known_cdk_mutator(method: &str) -> bool {
    matches!(
        canon_key(method).as_str(),
        "addingressrule"
            | "grantpublicaccess"
            | "addfunctionurl"
            | "addmethod"
            | "addlistener"
            | "addcontainer"
            | "addtopolicy"
            | "addtorolepolicy"
            | "addtoresourcepolicy"
            | "addmanagedpolicy"
            | "addenvironment"
    )
}

fn infer_kind_from_mutator(method: &str) -> &'static str {
    match canon_key(method).as_str() {
        "addingressrule" => "ec2.SecurityGroup",
        "grantpublicaccess" => "s3.Bucket",
        "addfunctionurl" | "addenvironment" => "lambda.Function",
        "addmethod" => "apigateway.Resource",
        "addlistener" => "elbv2.ApplicationLoadBalancer",
        "addcontainer" => "ecs.TaskDefinition",
        _ => "iam.Role",
    }
}

fn extract_cdk_construct_name_and_props(
    kind: &str,
    args: &[PropVal],
    binding_var: Option<&str>,
) -> (String, Vec<(String, PropVal)>) {
    // 1-arg config constructs like `new iam.PolicyStatement({ ... })`
    if args.len() == 1
        && let Some(entries) = args[0].as_map()
    {
        return (binding_var.unwrap_or(kind).to_string(), entries.to_vec());
    }

    // Standard CDK Construct(scope, id, props)
    let name = args
        .get(1)
        .and_then(PropVal::as_str)
        .map(str::to_string)
        .or_else(|| binding_var.map(str::to_string))
        .unwrap_or_else(|| kind.to_string());

    let props = args
        .get(2)
        .and_then(PropVal::as_map)
        .map(|m| m.to_vec())
        .or_else(|| args.get(1).and_then(PropVal::as_map).map(|m| m.to_vec()))
        .unwrap_or_default();

    (name, props)
}

// =============================================================================
// Lowerer 3: Dockerfile
// =============================================================================

fn lower_dockerfile(tree: &Tree<'_>, _source: &str, graph: &mut ResourceGraph) {
    let mut stage_idx: usize = 0;
    let mut stage_aliases: HashSet<String> = HashSet::new();

    let mut stack = vec![tree.root()];
    let mut instructions: Vec<NodeRef<'_, '_>> = Vec::new();
    while let Some(cur) = stack.pop() {
        let k = cur.kind();
        if !k.starts_with('_') && k.ends_with("_instruction") {
            instructions.push(cur);
            continue;
        }
        let mut kids: Vec<_> = cur.children().collect();
        kids.reverse();
        stack.extend(kids);
    }

    for inst in instructions {
        let raw = node_text(inst).trim();
        let span = node_span(inst);
        let line = node_line(inst);

        match inst.kind() {
            "from_instruction" => {
                stage_idx += 1;
                let (image, alias) = parse_dockerfile_from(raw);
                let mut props = vec![
                    ("image".to_string(), PropVal::Str(image.clone())),
                    ("stage".to_string(), PropVal::Int(stage_idx as i64)),
                    (
                        "is_stage_ref".to_string(),
                        PropVal::Bool(stage_aliases.contains(&image.to_ascii_lowercase())),
                    ),
                ];
                if let Some(a) = alias {
                    stage_aliases.insert(a.to_ascii_lowercase());
                    props.push(("alias".to_string(), PropVal::Str(a)));
                }
                graph.resources.push(ResourceNode {
                    provider: "dockerfile".to_string(),
                    kind: "dockerfile.FROM".to_string(),
                    name: image,
                    properties: props,
                    mutations: Vec::new(),
                    mutation_calls: Vec::new(),
                    byte_span: span,
                    line,
                });
            }
            "run_instruction" => {
                let cmd = strip_leading_keyword(raw, "RUN");
                graph.resources.push(ResourceNode {
                    provider: "dockerfile".to_string(),
                    kind: "dockerfile.RUN".to_string(),
                    name: format!("stage-{stage_idx}-run"),
                    properties: vec![
                        ("command".to_string(), PropVal::Str(cmd)),
                        ("stage".to_string(), PropVal::Int(stage_idx as i64)),
                    ],
                    mutations: Vec::new(),
                    mutation_calls: Vec::new(),
                    byte_span: span,
                    line,
                });
            }
            "env_instruction" | "arg_instruction" => {
                let is_env = inst.kind() == "env_instruction";
                let kw = if is_env { "ENV" } else { "ARG" };
                let body = strip_leading_keyword(raw, kw);
                let pairs = parse_dockerfile_kv_pairs(&body);
                let mut props: Vec<(String, PropVal)> = pairs
                    .into_iter()
                    .map(|(k, v)| (k, PropVal::Str(v)))
                    .collect();
                props.push(("__stage__".to_string(), PropVal::Int(stage_idx as i64)));
                graph.resources.push(ResourceNode {
                    provider: "dockerfile".to_string(),
                    kind: if is_env {
                        "dockerfile.ENV".to_string()
                    } else {
                        "dockerfile.ARG".to_string()
                    },
                    name: format!("stage-{stage_idx}-{kw}"),
                    properties: props,
                    mutations: Vec::new(),
                    mutation_calls: Vec::new(),
                    byte_span: span,
                    line,
                });
            }
            "copy_instruction" | "add_instruction" => {
                let is_add = inst.kind() == "add_instruction";
                let kw = if is_add { "ADD" } else { "COPY" };
                let body = strip_leading_keyword(raw, kw);
                let paths = parse_dockerfile_copy_sources(&body);
                let sources: Vec<PropVal> = paths.into_iter().map(PropVal::Str).collect();
                graph.resources.push(ResourceNode {
                    provider: "dockerfile".to_string(),
                    kind: if is_add {
                        "dockerfile.ADD".to_string()
                    } else {
                        "dockerfile.COPY".to_string()
                    },
                    name: format!("stage-{stage_idx}-{kw}"),
                    properties: vec![
                        ("sources".to_string(), PropVal::List(sources)),
                        ("raw".to_string(), PropVal::Str(body)),
                    ],
                    mutations: Vec::new(),
                    mutation_calls: Vec::new(),
                    byte_span: span,
                    line,
                });
            }
            "user_instruction" => {
                let user = strip_leading_keyword(raw, "USER").trim().to_string();
                graph.resources.push(ResourceNode {
                    provider: "dockerfile".to_string(),
                    kind: "dockerfile.USER".to_string(),
                    name: user.clone(),
                    properties: vec![
                        ("user".to_string(), PropVal::Str(user)),
                        ("stage".to_string(), PropVal::Int(stage_idx as i64)),
                    ],
                    mutations: Vec::new(),
                    mutation_calls: Vec::new(),
                    byte_span: span,
                    line,
                });
            }
            "expose_instruction" => {
                let body = strip_leading_keyword(raw, "EXPOSE");
                let ports: Vec<PropVal> = body
                    .split_whitespace()
                    .map(|p| PropVal::Str(p.to_string()))
                    .collect();
                graph.resources.push(ResourceNode {
                    provider: "dockerfile".to_string(),
                    kind: "dockerfile.EXPOSE".to_string(),
                    name: body.clone(),
                    properties: vec![
                        ("ports".to_string(), PropVal::List(ports)),
                        ("stage".to_string(), PropVal::Int(stage_idx as i64)),
                    ],
                    mutations: Vec::new(),
                    mutation_calls: Vec::new(),
                    byte_span: span,
                    line,
                });
            }
            "workdir_instruction" => {
                let path = strip_leading_keyword(raw, "WORKDIR").trim().to_string();
                graph.resources.push(ResourceNode {
                    provider: "dockerfile".to_string(),
                    kind: "dockerfile.WORKDIR".to_string(),
                    name: path.clone(),
                    properties: vec![
                        ("path".to_string(), PropVal::Str(path)),
                        ("stage".to_string(), PropVal::Int(stage_idx as i64)),
                    ],
                    mutations: Vec::new(),
                    mutation_calls: Vec::new(),
                    byte_span: span,
                    line,
                });
            }
            "maintainer_instruction" => {
                let maint = strip_leading_keyword(raw, "MAINTAINER").trim().to_string();
                graph.resources.push(ResourceNode {
                    provider: "dockerfile".to_string(),
                    kind: "dockerfile.MAINTAINER".to_string(),
                    name: maint.clone(),
                    properties: vec![
                        ("maintainer".to_string(), PropVal::Str(maint)),
                        ("stage".to_string(), PropVal::Int(stage_idx as i64)),
                    ],
                    mutations: Vec::new(),
                    mutation_calls: Vec::new(),
                    byte_span: span,
                    line,
                });
            }
            _ => {}
        }
    }
}

fn strip_leading_keyword(raw: &str, kw: &str) -> String {
    let trimmed = raw.trim();
    if trimmed.len() >= kw.len() && trimmed[..kw.len()].eq_ignore_ascii_case(kw) {
        trimmed[kw.len()..].trim().to_string()
    } else {
        trimmed.to_string()
    }
}

fn parse_dockerfile_from(raw: &str) -> (String, Option<String>) {
    let body = strip_leading_keyword(raw, "FROM");
    let tokens: Vec<&str> = body.split_whitespace().collect();
    let mut i = 0;
    while i < tokens.len() && tokens[i].starts_with("--") {
        i += 1;
    }
    let image = tokens.get(i).copied().unwrap_or("").to_string();
    let alias = if i + 2 < tokens.len() && tokens[i + 1].eq_ignore_ascii_case("AS") {
        Some(tokens[i + 2].to_string())
    } else {
        None
    };
    (image, alias)
}

fn parse_dockerfile_kv_pairs(body: &str) -> Vec<(String, String)> {
    let mut pairs = Vec::new();
    let cleaned = body.replace("\\\r\n", " ").replace("\\\n", " ");
    let trimmed = cleaned.trim();
    if trimmed.is_empty() {
        return pairs;
    }
    if trimmed.contains('=') {
        // Key=value pairs (possibly space-separated)
        for token in split_shell_words(trimmed) {
            if let Some((k, v)) = token.split_once('=') {
                pairs.push((k.trim().to_string(), unquote(v)));
            } else if !token.is_empty() {
                pairs.push((token, String::new()));
            }
        }
    } else {
        // Legacy `ENV KEY value with spaces` or `ARG KEY`
        let mut parts = trimmed.splitn(2, char::is_whitespace);
        if let Some(k) = parts.next() {
            let v = parts.next().map(unquote).unwrap_or_default();
            pairs.push((k.trim().to_string(), v));
        }
    }
    pairs
}

fn split_shell_words(s: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut cur = String::new();
    let mut in_single = false;
    let mut in_double = false;
    let mut chars = s.chars().peekable();
    while let Some(c) = chars.next() {
        if in_single {
            if c == '\'' {
                in_single = false;
            } else {
                cur.push(c);
            }
        } else if in_double {
            if c == '\\'
                && let Some(next) = chars.next()
            {
                cur.push(next);
            } else if c == '"' {
                in_double = false;
            } else {
                cur.push(c);
            }
        } else {
            match c {
                '\'' => in_single = true,
                '"' => in_double = true,
                w if w.is_whitespace() => {
                    if !cur.is_empty() {
                        out.push(std::mem::take(&mut cur));
                    }
                }
                _ => cur.push(c),
            }
        }
    }
    if !cur.is_empty() {
        out.push(cur);
    }
    out
}

fn parse_dockerfile_copy_sources(body: &str) -> Vec<String> {
    let cleaned = body.replace("\\\r\n", " ").replace("\\\n", " ");
    let trimmed = cleaned.trim();
    // Handle JSON exec form `["src1", "dst"]`
    if trimmed.starts_with('[') && trimmed.ends_with(']') {
        let inner = &trimmed[1..trimmed.len() - 1];
        let mut elems: Vec<String> = split_top_level(inner, ',')
            .into_iter()
            .map(unquote)
            .filter(|s| !s.is_empty())
            .collect();
        if elems.len() >= 2 {
            elems.pop(); // drop destination
        }
        return elems;
    }
    let mut args: Vec<String> = split_shell_words(trimmed)
        .into_iter()
        .filter(|tok| !tok.starts_with("--"))
        .collect();
    if args.len() >= 2 {
        args.pop(); // drop destination
    }
    args
}

// =============================================================================
// Lowerer 4: Terraform HCL
// =============================================================================

fn lower_hcl(tree: &Tree<'_>, _source: &str, graph: &mut ResourceGraph) {
    let mut stack = vec![tree.root()];
    while let Some(cur) = stack.pop() {
        if cur.kind() == "block" {
            let mut block_type = String::new();
            let mut labels = Vec::new();
            let mut body_node = None;

            for child in cur.children() {
                match child.kind() {
                    "attr_name" | "identifier" if block_type.is_empty() => {
                        block_type = node_text(child).trim().to_string();
                    }
                    "block_label" => {
                        labels.push(unquote(node_text(child)));
                    }
                    "block_labels" => {
                        collect_hcl_labels(child, &mut labels);
                    }
                    "body" => {
                        body_node = Some(child);
                    }
                    _ => {}
                }
            }

            if (block_type == "resource" || block_type == "data") && labels.len() >= 2 {
                let res_kind = labels[0].clone();
                let res_name = labels[1].clone();
                let props = body_node.map(lower_hcl_body).unwrap_or_default();
                graph.resources.push(ResourceNode {
                    provider: "terraform".to_string(),
                    kind: res_kind,
                    name: res_name,
                    properties: props,
                    mutations: Vec::new(),
                    mutation_calls: Vec::new(),
                    byte_span: node_span(cur),
                    line: node_line(cur),
                });
                continue;
            }
            if block_type == "module" && !labels.is_empty() {
                let mod_name = labels[0].clone();
                let props = body_node.map(lower_hcl_body).unwrap_or_default();
                graph.resources.push(ResourceNode {
                    provider: "terraform".to_string(),
                    kind: "module".to_string(),
                    name: mod_name,
                    properties: props,
                    mutations: Vec::new(),
                    mutation_calls: Vec::new(),
                    byte_span: node_span(cur),
                    line: node_line(cur),
                });
                continue;
            }
        }
        let mut kids: Vec<_> = cur.children().collect();
        kids.reverse();
        stack.extend(kids);
    }
}

fn collect_hcl_labels(node: NodeRef<'_, '_>, out: &mut Vec<String>) {
    let mut stack = vec![node];
    while let Some(cur) = stack.pop() {
        if cur.kind() == "block_label" {
            out.push(unquote(node_text(cur)));
            continue;
        }
        let mut kids: Vec<_> = cur.children().collect();
        kids.reverse();
        stack.extend(kids);
    }
}

fn lower_hcl_body(body: NodeRef<'_, '_>) -> Vec<(String, PropVal)> {
    let mut props = Vec::new();
    let mut stack = vec![body];
    while let Some(cur) = stack.pop() {
        match cur.kind() {
            "attribute" => {
                let kids: Vec<_> = cur.children().collect();
                if let Some(eq_idx) = kids.iter().position(|c| c.kind() == "=")
                    && eq_idx > 0
                    && eq_idx + 1 < kids.len()
                {
                    let key = node_text(kids[0]).trim().to_string();
                    let val = eval_hcl_expr(kids[eq_idx + 1]);
                    props.push((key, val));
                }
                continue;
            }
            "block" if cur.id() != body.id() => {
                let mut sub_type = String::new();
                let mut sub_body = None;
                for child in cur.children() {
                    if (child.kind() == "attr_name" || child.kind() == "identifier")
                        && sub_type.is_empty()
                    {
                        sub_type = node_text(child).trim().to_string();
                    } else if child.kind() == "body" {
                        sub_body = Some(child);
                    }
                }
                if !sub_type.is_empty() {
                    let sub_props = sub_body.map(lower_hcl_body).unwrap_or_default();
                    props.push((sub_type, PropVal::Map(sub_props)));
                }
                continue;
            }
            _ => {}
        }
        let mut kids: Vec<_> = cur.children().collect();
        kids.reverse();
        stack.extend(kids);
    }
    props
}

fn eval_hcl_expr(node: NodeRef<'_, '_>) -> PropVal {
    let raw = node_text(node).trim();
    match raw {
        "true" => return PropVal::Bool(true),
        "false" => return PropVal::Bool(false),
        "null" => return PropVal::Null,
        _ => {}
    }
    if let Ok(n) = raw.parse::<i64>() {
        return PropVal::Int(n);
    }
    if raw.starts_with('"')
        && raw.ends_with('"')
        && raw.len() >= 2
        && !raw[1..raw.len() - 1].contains('"')
    {
        return PropVal::Str(unquote(raw));
    }

    // Heredoc JSON policy: `<<EOF\n{ ... }\nEOF`
    if raw.starts_with("<<")
        && let Some(nl) = raw.find('\n')
    {
        let rest = &raw[nl + 1..];
        if let Some(last_nl) = rest.rfind('\n') {
            let inner = rest[..last_nl].trim();
            if inner.starts_with('{')
                && let Some(parsed) = parse_embedded_json(inner)
            {
                return parsed;
            }
            return PropVal::Str(inner.to_string());
        }
    }

    // `jsonencode({ ... })`
    if let Some(inner) = raw
        .strip_prefix("jsonencode(")
        .and_then(|s| s.strip_suffix(')'))
    {
        let t = inner.trim();
        if let Some(parsed) = parse_hcl_or_json_value(t) {
            return parsed;
        }
    }

    // HCL list `[...]`
    if raw.starts_with('[') && raw.ends_with(']') {
        let inner = raw[1..raw.len() - 1].trim();
        if inner.is_empty() {
            return PropVal::List(Vec::new());
        }
        let items = split_top_level(inner, ',')
            .into_iter()
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .map(|s| parse_hcl_or_json_value(s).unwrap_or_else(|| PropVal::Str(unquote(s))))
            .collect();
        return PropVal::List(items);
    }

    // HCL object `{ ... }`
    if raw.starts_with('{')
        && raw.ends_with('}')
        && let Some(parsed) = parse_hcl_or_json_value(raw)
    {
        return parsed;
    }

    if raw.starts_with('"') && raw.ends_with('"') && raw.len() >= 2 {
        return PropVal::Str(unquote(raw));
    }

    PropVal::Ident(raw.to_string())
}

fn parse_hcl_or_json_value(raw: &str) -> Option<PropVal> {
    let t = raw.trim();
    if t.is_empty() {
        return None;
    }
    if t == "true" {
        return Some(PropVal::Bool(true));
    }
    if t == "false" {
        return Some(PropVal::Bool(false));
    }
    if t == "null" {
        return Some(PropVal::Null);
    }
    if let Ok(n) = t.parse::<i64>() {
        return Some(PropVal::Int(n));
    }
    if (t.starts_with('"') && t.ends_with('"') && t.len() >= 2) && !t[1..t.len() - 1].contains('"')
    {
        return Some(PropVal::Str(unquote(t)));
    }
    if (t.starts_with('{') && t.ends_with('}')) || (t.starts_with('[') && t.ends_with(']')) {
        // First try Ironoak's real JSON parser (fast & exact for valid JSON!).
        if let Some(v) = parse_embedded_json(t) {
            return Some(v);
        }
        // Fallback for HCL object syntax (`Key = Value` separated by newlines/commas).
        if t.starts_with('{') && t.ends_with('}') {
            let inner = &t[1..t.len() - 1];
            let mut entries = Vec::new();
            for chunk in split_hcl_object_entries(inner) {
                let c = chunk.trim();
                if c.is_empty() {
                    continue;
                }
                if let Some((k, v)) = split_key_value_outside_nested(c) {
                    let key = unquote(k);
                    let val =
                        parse_hcl_or_json_value(v).unwrap_or_else(|| PropVal::Str(unquote(v)));
                    entries.push((key, val));
                }
            }
            return Some(PropVal::Map(entries));
        }
        if t.starts_with('[') && t.ends_with(']') {
            let inner = &t[1..t.len() - 1];
            let items = split_top_level(inner, ',')
                .into_iter()
                .map(str::trim)
                .filter(|s| !s.is_empty())
                .map(|s| parse_hcl_or_json_value(s).unwrap_or_else(|| PropVal::Str(unquote(s))))
                .collect();
            return Some(PropVal::List(items));
        }
    }
    None
}

fn split_hcl_object_entries(s: &str) -> Vec<&str> {
    let mut parts = Vec::new();
    let mut depth = 0i32;
    let mut in_double = false;
    let mut start = 0;
    let bytes = s.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        let b = bytes[i];
        if in_double {
            if b == b'\\' {
                i += 2;
                continue;
            }
            if b == b'"' {
                in_double = false;
            }
        } else {
            match b {
                b'"' => in_double = true,
                b'{' | b'[' | b'(' => depth += 1,
                b'}' | b']' | b')' => depth -= 1,
                b',' | b'\n' if depth == 0 => {
                    parts.push(&s[start..i]);
                    start = i + 1;
                }
                _ => {}
            }
        }
        i += 1;
    }
    if start < s.len() {
        parts.push(&s[start..]);
    }
    parts
}

fn split_key_value_outside_nested(s: &str) -> Option<(&str, &str)> {
    let mut in_double = false;
    let bytes = s.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        let b = bytes[i];
        if in_double {
            if b == b'\\' {
                i += 2;
                continue;
            }
            if b == b'"' {
                in_double = false;
            }
        } else if b == b'"' {
            in_double = true;
        } else if b == b'=' || b == b':' {
            return Some((s[..i].trim(), s[i + 1..].trim()));
        }
        i += 1;
    }
    None
}

fn parse_embedded_json(raw: &str) -> Option<PropVal> {
    let mut parser = Parser::new(Language::json());
    let tree = parser.parse(raw).ok()?;
    if tree.root().has_error() {
        return None;
    }
    Some(json_node_to_propval(tree.root()))
}

// =============================================================================
// Lowerer 5: JSON (CloudFormation JSON) & YAML (Kubernetes + CloudFormation YAML)
// =============================================================================

fn lower_json(tree: &Tree<'_>, source: &str, graph: &mut ResourceGraph) {
    let root_val = json_node_to_propval(tree.root());
    lower_structured_document(&root_val, source, tree.root(), graph);
}

fn json_node_to_propval(node: NodeRef<'_, '_>) -> PropVal {
    match node.kind() {
        "document" | "value" => {
            for child in node.children() {
                if child.is_named() {
                    return json_node_to_propval(child);
                }
            }
            PropVal::Null
        }
        "object" => {
            let mut entries = Vec::new();
            collect_json_pairs(node, &mut entries);
            PropVal::Map(entries)
        }
        "array" => {
            let mut items = Vec::new();
            collect_json_elements(node, &mut items);
            PropVal::List(items)
        }
        "string" => PropVal::Str(unquote(node_text(node))),
        "number" => {
            let t = node_text(node).trim();
            if let Ok(n) = t.parse::<i64>() {
                PropVal::Int(n)
            } else {
                PropVal::Str(t.to_string())
            }
        }
        "true" => PropVal::Bool(true),
        "false" => PropVal::Bool(false),
        "null" => PropVal::Null,
        _ => {
            for child in node.children() {
                if child.is_named() {
                    return json_node_to_propval(child);
                }
            }
            PropVal::Null
        }
    }
}

fn collect_json_pairs(obj_node: NodeRef<'_, '_>, out: &mut Vec<(String, PropVal)>) {
    let mut stack = vec![obj_node];
    while let Some(cur) = stack.pop() {
        if cur.kind() == "pair" {
            let mut key = None;
            let mut val = None;
            for c in cur.children() {
                if c.kind() == "string" && key.is_none() {
                    key = Some(unquote(node_text(c)));
                } else if c.kind() == "value" {
                    val = Some(json_node_to_propval(c));
                }
            }
            if let (Some(k), Some(v)) = (key, val) {
                out.push((k, v));
            }
            continue;
        }
        if cur.id() != obj_node.id() && cur.kind() == "object" {
            continue;
        }
        let mut kids: Vec<_> = cur.children().collect();
        kids.reverse();
        stack.extend(kids);
    }
}

fn collect_json_elements(arr_node: NodeRef<'_, '_>, out: &mut Vec<PropVal>) {
    let mut stack = vec![arr_node];
    while let Some(cur) = stack.pop() {
        if cur.kind() == "value" {
            out.push(json_node_to_propval(cur));
            continue;
        }
        if cur.id() != arr_node.id() && cur.kind() == "array" {
            continue;
        }
        let mut kids: Vec<_> = cur.children().collect();
        kids.reverse();
        stack.extend(kids);
    }
}

/// Line-oriented YAML CST record extracted from Ironoak's YAML tree.
#[derive(Debug, Clone)]
enum YamlLine {
    DocSep,
    Mapping {
        indent: usize,
        from_seq: bool,
        seq_indent: usize,
        key: String,
        val: Option<String>,
        is_block_scalar: bool,
    },
    SeqScalar {
        indent: usize,
        val: String,
    },
}

fn lower_yaml(tree: &Tree<'_>, source: &str, graph: &mut ResourceGraph) {
    let lines = collect_yaml_lines(tree.root(), source);
    // Split into multi-document chunks on `---`
    let mut docs: Vec<Vec<YamlLine>> = vec![Vec::new()];
    for item in lines {
        if matches!(item, YamlLine::DocSep) {
            if !docs.last().is_some_and(Vec::is_empty) {
                docs.push(Vec::new());
            }
        } else {
            docs.last_mut().expect("non-empty docs").push(item);
        }
    }

    for doc_lines in docs {
        if doc_lines.is_empty() {
            continue;
        }
        let mut idx = 0;
        let doc_val = match &doc_lines[0] {
            YamlLine::Mapping {
                from_seq: true,
                seq_indent,
                ..
            } => parse_yaml_sequence(&doc_lines, &mut idx, *seq_indent),
            YamlLine::SeqScalar { indent, .. } => {
                parse_yaml_sequence(&doc_lines, &mut idx, *indent)
            }
            _ => parse_yaml_mapping(&doc_lines, &mut idx, 0),
        };
        lower_structured_document(&doc_val, source, tree.root(), graph);
    }
}

fn is_yaml_block_scalar_header(s: &str) -> bool {
    let t = s.trim();
    let Some(first) = t.as_bytes().first().copied() else {
        return false;
    };
    if first != b'|' && first != b'>' {
        return false;
    }
    t[1..]
        .bytes()
        .all(|b| matches!(b, b'-' | b'+' | b'0'..=b'9'))
}

fn extract_yaml_block_scalar(
    source_lines: &[&str],
    header_row: usize,
    parent_indent: usize,
) -> (String, usize) {
    let mut collected: Vec<&str> = Vec::new();
    let mut r = header_row + 1;
    while r < source_lines.len() {
        let line = source_lines[r];
        if line.trim().is_empty() {
            collected.push("");
            r += 1;
            continue;
        }
        let indent = line
            .bytes()
            .take_while(|&b| b == b' ' || b == b'\t')
            .count();
        if indent > parent_indent {
            collected.push(line);
            r += 1;
        } else {
            break;
        }
    }
    while collected.last().is_some_and(|l| l.is_empty()) {
        collected.pop();
    }
    let min_indent = collected
        .iter()
        .filter(|l| !l.is_empty())
        .map(|l| l.bytes().take_while(|&b| b == b' ' || b == b'\t').count())
        .min()
        .unwrap_or(0);
    let body = collected
        .into_iter()
        .map(|l| {
            if l.len() >= min_indent {
                &l[min_indent..]
            } else {
                l
            }
        })
        .collect::<Vec<_>>()
        .join("\n");
    (body, r)
}

fn collect_yaml_lines(root: NodeRef<'_, '_>, source: &str) -> Vec<YamlLine> {
    let source_lines: Vec<&str> = source.lines().collect();
    let mut skip_until_row: usize = 0;
    let mut out = Vec::new();
    let mut stack = vec![root];
    while let Some(cur) = stack.pop() {
        match cur.kind() {
            "document_start" => {
                if cur.start_position().row < skip_until_row {
                    continue;
                }
                out.push(YamlLine::DocSep);
                continue;
            }
            "block_sequence_item" => {
                if cur.start_position().row < skip_until_row {
                    continue;
                }
                let seq_indent = cur.start_position().column;
                if let Some(pair) = find_first_descendant(cur, "block_mapping_pair") {
                    if let Some((key, val)) = extract_yaml_pair(pair) {
                        let (final_val, is_block_scalar) = match val {
                            Some(ref v) if is_yaml_block_scalar_header(v) => {
                                let (body, next_row) = extract_yaml_block_scalar(
                                    &source_lines,
                                    pair.start_position().row,
                                    seq_indent,
                                );
                                skip_until_row = skip_until_row.max(next_row);
                                (Some(body), true)
                            }
                            other => (other, false),
                        };
                        out.push(YamlLine::Mapping {
                            indent: pair.start_position().column,
                            from_seq: true,
                            seq_indent,
                            key,
                            val: final_val,
                            is_block_scalar,
                        });
                    }
                } else {
                    let raw = node_text(cur).trim();
                    let stripped = raw.strip_prefix('-').unwrap_or(raw).trim();
                    if !stripped.is_empty() {
                        out.push(YamlLine::SeqScalar {
                            indent: seq_indent,
                            val: stripped.to_string(),
                        });
                    }
                }
                continue;
            }
            "block_mapping_pair" => {
                if cur.start_position().row < skip_until_row {
                    continue;
                }
                if let Some((key, val)) = extract_yaml_pair(cur) {
                    let pair_indent = cur.start_position().column;
                    let (final_val, is_block_scalar) = match val {
                        Some(ref v) if is_yaml_block_scalar_header(v) => {
                            let (body, next_row) = extract_yaml_block_scalar(
                                &source_lines,
                                cur.start_position().row,
                                pair_indent,
                            );
                            skip_until_row = skip_until_row.max(next_row);
                            (Some(body), true)
                        }
                        other => (other, false),
                    };
                    out.push(YamlLine::Mapping {
                        indent: pair_indent,
                        from_seq: false,
                        seq_indent: pair_indent,
                        key,
                        val: final_val,
                        is_block_scalar,
                    });
                }
                continue;
            }
            _ => {}
        }
        let mut kids: Vec<_> = cur.children().collect();
        kids.reverse();
        stack.extend(kids);
    }
    out
}

fn find_first_descendant<'t, 'g>(node: NodeRef<'t, 'g>, kind: &str) -> Option<NodeRef<'t, 'g>> {
    let mut stack = vec![node];
    while let Some(cur) = stack.pop() {
        if cur.kind() == kind {
            return Some(cur);
        }
        let mut kids: Vec<_> = cur.children().collect();
        kids.reverse();
        stack.extend(kids);
    }
    None
}

fn extract_yaml_pair(pair: NodeRef<'_, '_>) -> Option<(String, Option<String>)> {
    let mut key = None;
    let mut val = None;
    for child in pair.children() {
        if child.kind() == "mapping_key" {
            key = Some(unquote(node_text(child).trim()));
        } else if child.kind() == "mapping_value" {
            let t = strip_yaml_inline_comment(node_text(child).trim());
            if !t.is_empty() {
                val = Some(t);
            }
        }
    }
    key.map(|k| (k, val))
}

fn strip_yaml_inline_comment(s: &str) -> String {
    let t = s.trim();
    if t.starts_with('"') || t.starts_with('\'') {
        return t.to_string();
    }
    if let Some(pos) = t.find(" #") {
        t[..pos].trim().to_string()
    } else {
        t.to_string()
    }
}

fn parse_yaml_scalar(raw: &str) -> PropVal {
    let t = raw.trim();
    if t.starts_with('[') && t.ends_with(']') {
        let inner = t[1..t.len() - 1].trim();
        if inner.is_empty() {
            return PropVal::List(Vec::new());
        }
        return PropVal::List(
            split_top_level(inner, ',')
                .into_iter()
                .map(parse_yaml_scalar)
                .collect(),
        );
    }
    if t.starts_with('{')
        && t.ends_with('}')
        && let Some(v) = parse_hcl_or_json_value(t)
    {
        return v;
    }
    match t {
        "true" | "True" | "TRUE" => PropVal::Bool(true),
        "false" | "False" | "FALSE" => PropVal::Bool(false),
        "null" | "Null" | "NULL" | "~" => PropVal::Null,
        _ => {
            if let Ok(n) = t.parse::<i64>() {
                PropVal::Int(n)
            } else {
                PropVal::Str(unquote(t))
            }
        }
    }
}

fn parse_yaml_block_scalar_val(raw: &str) -> PropVal {
    let t = raw.trim();
    if t.starts_with('{')
        && t.ends_with('}')
        && let Some(parsed) = parse_embedded_json(t)
    {
        return parsed;
    }
    PropVal::Str(raw.to_string())
}

fn parse_yaml_mapping(lines: &[YamlLine], idx: &mut usize, min_indent: usize) -> PropVal {
    let mut entries = Vec::new();
    while *idx < lines.len() {
        match &lines[*idx] {
            YamlLine::Mapping {
                indent,
                from_seq,
                key,
                val,
                is_block_scalar,
                ..
            } => {
                if *from_seq || *indent < min_indent {
                    break;
                }
                let my_indent = *indent;
                let k = key.clone();
                let v_opt = val.clone();
                let block_scalar = *is_block_scalar;
                *idx += 1;
                let value = match v_opt {
                    Some(v) if block_scalar => parse_yaml_block_scalar_val(&v),
                    Some(v) => parse_yaml_scalar(&v),
                    None => parse_yaml_nested(lines, idx, my_indent),
                };
                entries.push((k, value));
            }
            _ => break,
        }
    }
    PropVal::Map(entries)
}

fn parse_yaml_nested(lines: &[YamlLine], idx: &mut usize, parent_indent: usize) -> PropVal {
    let Some(next) = lines.get(*idx) else {
        return PropVal::Null;
    };
    match next {
        YamlLine::SeqScalar { indent, .. } if *indent >= parent_indent => {
            parse_yaml_sequence(lines, idx, *indent)
        }
        YamlLine::Mapping {
            from_seq: true,
            seq_indent,
            ..
        } if *seq_indent >= parent_indent => parse_yaml_sequence(lines, idx, *seq_indent),
        YamlLine::Mapping {
            from_seq: false,
            indent,
            ..
        } if *indent > parent_indent => parse_yaml_mapping(lines, idx, *indent),
        _ => PropVal::Null,
    }
}

fn parse_yaml_sequence(lines: &[YamlLine], idx: &mut usize, seq_col: usize) -> PropVal {
    let mut items = Vec::new();
    while *idx < lines.len() {
        match &lines[*idx] {
            YamlLine::SeqScalar { indent, val } => {
                if *indent != seq_col {
                    break;
                }
                let v = parse_yaml_scalar(val);
                *idx += 1;
                items.push(v);
            }
            YamlLine::Mapping {
                from_seq: true,
                seq_indent,
                indent,
                key,
                val,
                is_block_scalar,
                ..
            } => {
                if *seq_indent != seq_col {
                    break;
                }
                let item_map_indent = *indent;
                let k = key.clone();
                let v_opt = val.clone();
                let first_block_scalar = *is_block_scalar;
                *idx += 1;
                let first_val = match v_opt {
                    Some(v) if first_block_scalar => parse_yaml_block_scalar_val(&v),
                    Some(v) => parse_yaml_scalar(&v),
                    None => parse_yaml_nested(lines, idx, item_map_indent),
                };
                let mut map_entries = vec![(k, first_val)];
                // Collect remaining mapping pairs belonging to this sequence item object.
                while *idx < lines.len() {
                    if let YamlLine::Mapping {
                        from_seq: false,
                        indent: sub_indent,
                        key: sk,
                        val: sv,
                        is_block_scalar: sub_block_scalar,
                        ..
                    } = &lines[*idx]
                    {
                        if *sub_indent < item_map_indent {
                            break;
                        }
                        let cur_indent = *sub_indent;
                        let sk_owned = sk.clone();
                        let sv_owned = sv.clone();
                        let sub_is_block = *sub_block_scalar;
                        *idx += 1;
                        let v = match sv_owned {
                            Some(raw) if sub_is_block => parse_yaml_block_scalar_val(&raw),
                            Some(raw) => parse_yaml_scalar(&raw),
                            None => parse_yaml_nested(lines, idx, cur_indent),
                        };
                        map_entries.push((sk_owned, v));
                    } else {
                        break;
                    }
                }
                items.push(PropVal::Map(map_entries));
            }
            _ => break,
        }
    }
    PropVal::List(items)
}

/// Lowers a parsed YAML/JSON document (`PropVal::Map` or root `PropVal::List`) into
/// Kubernetes, CloudFormation, Azure ARM, Docker Compose, or Ansible [`ResourceNode`]s.
fn lower_structured_document(
    doc: &PropVal,
    source: &str,
    root: NodeRef<'_, '_>,
    graph: &mut ResourceGraph,
) {
    // 0. Root-level YAML sequence -> Ansible playbook or task list (`- name: ...`)
    if let Some(items) = doc.as_list() {
        lower_ansible_sequence(items, source, graph);
        return;
    }

    let Some(entries) = doc.as_map() else {
        return;
    };

    // 1. Kubernetes manifest detection (`apiVersion` + `kind`)
    if let (Some(_api_ver), Some(k8s_kind)) = (
        get_prop(entries, "apiVersion").and_then(PropVal::as_str),
        get_prop(entries, "kind").and_then(PropVal::as_str),
    ) {
        if k8s_kind == "List"
            && let Some(items) = get_prop(entries, "items").and_then(PropVal::as_list)
        {
            for item in items {
                lower_structured_document(item, source, root, graph);
            }
            return;
        }
        let name = get_prop(entries, "metadata")
            .and_then(PropVal::as_map)
            .and_then(|m| get_prop(m, "name"))
            .and_then(PropVal::as_str)
            .unwrap_or(k8s_kind)
            .to_string();
        let line = find_token_line(source, &name).unwrap_or(1);
        graph.resources.push(ResourceNode {
            provider: "kubernetes".to_string(),
            kind: k8s_kind.to_string(),
            name,
            properties: entries.to_vec(),
            mutations: Vec::new(),
            mutation_calls: Vec::new(),
            byte_span: node_span(root),
            line,
        });
        return;
    }

    // 2. Azure ARM template detection (`$schema` containing `deploymentTemplate` or
    //    `resources: [ { "type": "Microsoft.*", "properties": {...} } ]`)
    let schema_is_arm = get_prop(entries, "$schema")
        .and_then(PropVal::as_str)
        .is_some_and(|s| s.to_ascii_lowercase().contains("deploymenttemplate"));
    if let Some(arm_list) = get_prop(entries, "resources").and_then(PropVal::as_list) {
        let looks_like_arm = schema_is_arm
            || arm_list.iter().any(|item| {
                item.as_map()
                    .and_then(|m| get_prop(m, "type"))
                    .and_then(PropVal::as_str)
                    .is_some_and(|t| t.to_ascii_lowercase().starts_with("microsoft."))
            });
        if looks_like_arm {
            lower_azure_arm_resources(arm_list, source, graph);
            return;
        }
    }

    // 3. CloudFormation template detection (`Resources` map containing entries with `Type`)
    if let Some(resources_map) = get_prop(entries, "Resources").and_then(PropVal::as_map) {
        for (logical_id, res_val) in resources_map {
            let Some(res_entries) = res_val.as_map() else {
                continue;
            };
            let Some(cfn_type) = get_prop(res_entries, "Type").and_then(PropVal::as_str) else {
                continue;
            };
            let props = get_prop(res_entries, "Properties")
                .and_then(PropVal::as_map)
                .map(|m| m.to_vec())
                .unwrap_or_default();
            let (byte_start, line) =
                find_token_offset_and_line(source, logical_id).unwrap_or((0, 1));
            graph.resources.push(ResourceNode {
                provider: "cloudformation".to_string(),
                kind: cfn_type.to_string(),
                name: logical_id.clone(),
                properties: props,
                mutations: Vec::new(),
                mutation_calls: Vec::new(),
                byte_span: (byte_start, byte_start + logical_id.len()),
                line,
            });
        }
        return;
    }

    // 4. Docker Compose YAML detection (`services: { <name>: { ... } }`)
    if let Some(services_map) = get_prop(entries, "services").and_then(PropVal::as_map)
        && services_map.iter().any(|(_, v)| v.as_map().is_some())
    {
        for (svc_name, svc_val) in services_map {
            let Some(svc_props) = svc_val.as_map() else {
                continue;
            };
            let (byte_start, line) = find_token_offset_and_line(source, svc_name).unwrap_or((0, 1));
            graph.resources.push(ResourceNode {
                provider: "docker-compose".to_string(),
                kind: "docker-compose.service".to_string(),
                name: svc_name.clone(),
                properties: svc_props.to_vec(),
                mutations: Vec::new(),
                mutation_calls: Vec::new(),
                byte_span: (byte_start, byte_start + svc_name.len()),
                line,
            });
        }
        return;
    }

    // 5. GitHub Actions workflow YAML detection (top-level `jobs:` + `on:` or job `steps:`)
    if let Some(jobs_map) = get_prop(entries, "jobs").and_then(PropVal::as_map) {
        let has_on = get_prop(entries, "on").is_some();
        let has_steps = jobs_map.iter().any(|(_, jv)| {
            jv.as_map()
                .and_then(|jm| get_prop(jm, "steps"))
                .and_then(PropVal::as_list)
                .is_some()
        });
        if has_on || has_steps {
            for (job_name, job_val) in jobs_map {
                let Some(job_props) = job_val.as_map() else {
                    continue;
                };
                let Some(steps) = get_prop(job_props, "steps").and_then(PropVal::as_list) else {
                    continue;
                };
                for (step_idx, step_val) in steps.iter().enumerate() {
                    let Some(step_props) = step_val.as_map() else {
                        continue;
                    };
                    let step_name = get_prop(step_props, "name")
                        .and_then(PropVal::as_str)
                        .map(str::to_string)
                        .unwrap_or_else(|| format!("{job_name}.step[{step_idx}]"));
                    let locate_tok = get_prop(step_props, "run")
                        .and_then(PropVal::as_str)
                        .and_then(|s| s.lines().find(|l| !l.trim().is_empty()))
                        .map(str::trim)
                        .or_else(|| get_prop(step_props, "name").and_then(PropVal::as_str))
                        .unwrap_or(job_name.as_str());
                    let (byte_start, line) = find_token_offset_and_line(source, locate_tok)
                        .or_else(|| find_token_offset_and_line(source, job_name))
                        .unwrap_or((0, 1));
                    graph.resources.push(ResourceNode {
                        provider: "github-actions".to_string(),
                        kind: "github-actions.step".to_string(),
                        name: step_name,
                        properties: step_props.to_vec(),
                        mutations: Vec::new(),
                        mutation_calls: Vec::new(),
                        byte_span: (byte_start, byte_start + locate_tok.len()),
                        line,
                    });
                }
            }
        }
    }
}

fn lower_azure_arm_resources(items: &[PropVal], source: &str, graph: &mut ResourceGraph) {
    for item in items {
        let Some(res_entries) = item.as_map() else {
            continue;
        };
        let Some(arm_type) = get_prop(res_entries, "type").and_then(PropVal::as_str) else {
            continue;
        };
        let arm_name = get_prop(res_entries, "name")
            .and_then(PropVal::as_str)
            .unwrap_or(arm_type);
        let props = get_prop(res_entries, "properties")
            .and_then(PropVal::as_map)
            .map(|m| m.to_vec())
            .unwrap_or_default();
        let (byte_start, line) = find_token_offset_and_line(source, arm_name)
            .or_else(|| find_token_offset_and_line(source, arm_type))
            .unwrap_or((0, 1));
        graph.resources.push(ResourceNode {
            provider: "azure-arm".to_string(),
            kind: arm_type.to_string(),
            name: arm_name.to_string(),
            properties: props,
            mutations: Vec::new(),
            mutation_calls: Vec::new(),
            byte_span: (byte_start, byte_start + arm_name.len()),
            line,
        });
        if let Some(children) = get_prop(res_entries, "resources").and_then(PropVal::as_list) {
            lower_azure_arm_resources(children, source, graph);
        }
    }
}

fn lower_ansible_sequence(items: &[PropVal], source: &str, graph: &mut ResourceGraph) {
    for item in items {
        let Some(map) = item.as_map() else {
            continue;
        };
        // Playbook play with `tasks` / `pre_tasks` / `post_tasks` / `handlers`
        let mut had_task_lists = false;
        for list_key in ["tasks", "pre_tasks", "post_tasks", "handlers"] {
            if let Some(sub_tasks) = get_prop(map, list_key).and_then(PropVal::as_list) {
                had_task_lists = true;
                lower_ansible_sequence(sub_tasks, source, graph);
            }
        }
        // Task block with `block` / `rescue` / `always`
        for list_key in ["block", "rescue", "always"] {
            if let Some(sub_tasks) = get_prop(map, list_key).and_then(PropVal::as_list) {
                had_task_lists = true;
                lower_ansible_sequence(sub_tasks, source, graph);
            }
        }
        if had_task_lists {
            continue;
        }

        // Direct Ansible task entry: `- name: ... \n  <module>: { ... }`
        let task_name = get_prop(map, "name")
            .and_then(PropVal::as_str)
            .unwrap_or("ansible-task");
        for (k, v) in map {
            if is_ansible_meta_key(k) {
                continue;
            }
            let props = match v {
                PropVal::Map(m) => m.clone(),
                other => vec![("_raw".to_string(), other.clone())],
            };
            let (byte_start, line) = find_token_offset_and_line(source, task_name)
                .or_else(|| find_token_offset_and_line(source, k))
                .unwrap_or((0, 1));
            graph.resources.push(ResourceNode {
                provider: "ansible".to_string(),
                kind: k.clone(),
                name: task_name.to_string(),
                properties: props,
                mutations: Vec::new(),
                mutation_calls: Vec::new(),
                byte_span: (byte_start, byte_start + task_name.len()),
                line,
            });
        }
    }
}

fn is_ansible_meta_key(key: &str) -> bool {
    matches!(
        canon_key(key).as_str(),
        "name"
            | "hosts"
            | "gatherfacts"
            | "roles"
            | "vars"
            | "varsfiles"
            | "when"
            | "register"
            | "tags"
            | "become"
            | "becomeuser"
            | "becomemethod"
            | "ignoreerrors"
            | "changedwhen"
            | "failedwhen"
            | "loop"
            | "loopcontrol"
            | "withitems"
            | "withdict"
            | "notify"
            | "delegateto"
            | "runonce"
            | "environment"
            | "nolog"
            | "retries"
            | "delay"
            | "until"
            | "checkmode"
            | "diff"
            | "connection"
            | "strategy"
            | "collections"
    )
}

fn find_token_line(source: &str, token: &str) -> Option<usize> {
    find_token_offset_and_line(source, token).map(|(_, line)| line)
}

fn find_token_offset_and_line(source: &str, token: &str) -> Option<(usize, usize)> {
    if token.is_empty() {
        return None;
    }
    let idx = source.find(token)?;
    Some((idx, line_for_byte(source, idx)))
}

// =============================================================================
// Rule Evaluator 1: AWS CDK v2 (MAPLE-CDK-001 .. MAPLE-CDK-015)
// =============================================================================

fn eval_cdk_resource(res: &ResourceNode, findings: &mut Vec<IacFinding>) {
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

fn eval_cdk_009_encryption(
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

fn eval_cdk_012_tls(res: &ResourceNode, short_kind: &str, findings: &mut Vec<IacFinding>) {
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

fn block_devices_has_unencrypted_ebs(val: &PropVal) -> bool {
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

fn find_deprecated_tls_in_props(props: &[(String, PropVal)]) -> Option<String> {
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

fn check_cdk_env_secrets(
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

fn is_cdk_block_public_access_all(val: Option<&PropVal>) -> bool {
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

fn is_open_internet_peer(peer: &str) -> bool {
    let c = canon_key(peer);
    c.contains("anyipv4")
        || c.contains("anyipv6")
        || peer.contains("0.0.0.0/0")
        || peer.contains("::/0")
}

fn is_only_web_port_80_or_443(port: &str) -> bool {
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

fn prop_contains_wildcard(val: Option<&PropVal>) -> bool {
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

fn prop_contains_any_principal(val: &PropVal) -> bool {
    let s = val.to_summary_string();
    let c = canon_key(&s);
    c.contains("anyprincipal")
        || c.contains("starprincipal")
        || s.trim() == "\"*\""
        || s.trim() == "*"
}

fn is_overly_permissive_managed_policy(name: &str) -> bool {
    let u = name.to_ascii_uppercase();
    u.contains("ADMINISTRATORACCESS")
        || u.contains("POWERUSERACCESS")
        || u.contains("IAMFULLACCESS")
}

fn is_auth_type_none(s: &str) -> bool {
    let u = s.trim().trim_matches('"').to_ascii_uppercase();
    u == "NONE" || u.ends_with(".NONE")
}

// =============================================================================
// Rule Evaluator 2: Dockerfile (MAPLE-DOCKER-001 .. MAPLE-DOCKER-011)
// =============================================================================

fn eval_dockerfile_resource(
    res: &ResourceNode,
    pip_no_cache_stages: &HashSet<i64>,
    findings: &mut Vec<IacFinding>,
) {
    match res.kind.as_str() {
        "dockerfile.ENV" | "dockerfile.ARG" => {
            for (k, v) in &res.properties {
                if k == "__stage__" {
                    continue;
                }
                let val_str = v.as_str().unwrap_or("");
                let u_key = k.to_ascii_uppercase();
                // MAPLE-DOCKER-003: GIT_SSL_NO_VERIFY / NODE_TLS_REJECT_UNAUTHORIZED / PYTHONHTTPSVERIFY
                if (u_key == "GIT_SSL_NO_VERIFY" && matches!(val_str, "1" | "true" | "TRUE"))
                    || (u_key == "NODE_TLS_REJECT_UNAUTHORIZED" && val_str == "0")
                    || (u_key == "PYTHONHTTPSVERIFY" && val_str == "0")
                {
                    push_finding(
                        findings,
                        "MAPLE-DOCKER-003",
                        None,
                        res,
                        None,
                        format!("TLS certificate verification disabled via {k}={val_str}"),
                    );
                }
                // MAPLE-DOCKER-001: Secret in ENV/ARG
                if is_secret_key_name(k) && !val_str.trim().is_empty() && !val_str.starts_with('$')
                {
                    push_finding(
                        findings,
                        "MAPLE-DOCKER-001",
                        None,
                        res,
                        None,
                        format!("Hardcoded secret '{k}' embedded in {}", res.kind),
                    );
                }
            }
        }
        "dockerfile.COPY" | "dockerfile.ADD" => {
            let raw_body = get_prop(&res.properties, "raw")
                .and_then(PropVal::as_str)
                .unwrap_or("");
            let has_checksum = raw_body.contains("--checksum");
            if let Some(sources) = get_prop(&res.properties, "sources").and_then(PropVal::as_list) {
                let mut emitted_local_add = false;
                for src in sources {
                    let s = src.as_str().unwrap_or("");
                    let is_remote = s.starts_with("http://")
                        || s.starts_with("https://")
                        || s.starts_with("ftp://");
                    // MAPLE-DOCKER-006: Remote ADD http(s):// (CWE-829) or local ADD instead of COPY (CWE-610)
                    if res.kind == "dockerfile.ADD" {
                        if is_remote && !has_checksum {
                            push_finding(
                                findings,
                                "MAPLE-DOCKER-006",
                                Some("CWE-829"),
                                res,
                                None,
                                format!(
                                    "Dockerfile ADD fetches remote URL '{s}' without checksum verification"
                                ),
                            );
                        } else if !is_remote && !s.trim().is_empty() && !emitted_local_add {
                            emitted_local_add = true;
                            push_finding(
                                findings,
                                "MAPLE-DOCKER-006",
                                Some("CWE-610"),
                                res,
                                None,
                                format!(
                                    "Dockerfile ADD used for local path '{s}'; prefer COPY to avoid implicit archive extraction"
                                ),
                            );
                        }
                    }
                    // MAPLE-DOCKER-001: Secret files copied into image
                    if is_sensitive_dockerfile_path(s) {
                        push_finding(
                            findings,
                            "MAPLE-DOCKER-001",
                            None,
                            res,
                            None,
                            format!("Sensitive secret/key file '{s}' copied into image layer"),
                        );
                    }
                }
            }
        }
        "dockerfile.RUN" => {
            let cmd = get_prop(&res.properties, "command")
                .and_then(PropVal::as_str)
                .unwrap_or("");
            let stage = get_prop(&res.properties, "stage")
                .and_then(PropVal::as_i64)
                .unwrap_or(0);

            // MAPLE-DOCKER-001: Embedded credentials / tokens in RUN
            if has_embedded_secret_in_run(cmd) {
                push_finding(
                    findings,
                    "MAPLE-DOCKER-001",
                    Some("CWE-798"),
                    res,
                    None,
                    "RUN embeds a hardcoded token, credential, or private key".to_string(),
                );
            }

            // MAPLE-DOCKER-002: curl/wget piped to shell
            if is_curl_or_wget_piped_to_shell(cmd) {
                push_finding(
                    findings,
                    "MAPLE-DOCKER-002",
                    None,
                    res,
                    None,
                    "RUN pipes remote curl/wget output directly into a shell".to_string(),
                );
            }

            // MAPLE-DOCKER-003: TLS verification disabled
            if has_tls_bypass_in_run(cmd) {
                push_finding(
                    findings,
                    "MAPLE-DOCKER-003",
                    None,
                    res,
                    None,
                    "RUN disables TLS certificate verification".to_string(),
                );
            }

            // MAPLE-DOCKER-004: sudo NOPASSWD or invoking sudo
            if cmd.contains("NOPASSWD") {
                push_finding(
                    findings,
                    "MAPLE-DOCKER-004",
                    None,
                    res,
                    None,
                    "RUN configures passwordless sudo (NOPASSWD)".to_string(),
                );
            } else if has_sudo_in_run(cmd) {
                push_finding(
                    findings,
                    "MAPLE-DOCKER-004",
                    None,
                    res,
                    None,
                    "RUN invokes sudo inside container build".to_string(),
                );
            }

            // MAPLE-DOCKER-005: chmod 777 / 4755 / u+s
            if has_insecure_chmod(cmd) {
                push_finding(
                    findings,
                    "MAPLE-DOCKER-005",
                    None,
                    res,
                    None,
                    "RUN sets overly permissive file permissions (chmod 777 / 4755 / u+s)"
                        .to_string(),
                );
            }

            // MAPLE-DOCKER-011: Package manager cache not cleaned
            let pip_no_cache_env = pip_no_cache_stages.contains(&stage);
            if let Some(pkg_mgr) = find_uncleaned_pkg_cache(cmd, pip_no_cache_env) {
                push_finding(
                    findings,
                    "MAPLE-DOCKER-011",
                    None,
                    res,
                    None,
                    format!(
                        "RUN installs packages with '{pkg_mgr}' without cleaning cache or passing no-cache flags"
                    ),
                );
            }
        }
        "dockerfile.FROM" => {
            let image = get_prop(&res.properties, "image")
                .and_then(PropVal::as_str)
                .unwrap_or("");
            let is_stage_ref = get_prop(&res.properties, "is_stage_ref")
                .and_then(PropVal::as_bool)
                .unwrap_or(false);
            if !is_stage_ref && is_unpinned_docker_image(image) {
                push_finding(
                    findings,
                    "MAPLE-DOCKER-007",
                    None,
                    res,
                    None,
                    format!("Base image '{image}' uses :latest or omits an explicit version tag"),
                );
            }
        }
        "dockerfile.EXPOSE" => {
            if let Some(ports) = get_prop(&res.properties, "ports").and_then(PropVal::as_list)
                && ports
                    .iter()
                    .filter_map(PropVal::as_str)
                    .any(docker_expose_includes_ssh)
            {
                push_finding(
                    findings,
                    "MAPLE-DOCKER-008",
                    None,
                    res,
                    None,
                    "Dockerfile EXPOSE exposes SSH port 22".to_string(),
                );
            }
        }
        "dockerfile.WORKDIR" => {
            let path = get_prop(&res.properties, "path")
                .and_then(PropVal::as_str)
                .unwrap_or("");
            if is_relative_docker_workdir(path) {
                push_finding(
                    findings,
                    "MAPLE-DOCKER-009",
                    None,
                    res,
                    None,
                    format!("Dockerfile WORKDIR uses relative path '{path}'"),
                );
            }
        }
        "dockerfile.MAINTAINER" => {
            push_finding(
                findings,
                "MAPLE-DOCKER-010",
                None,
                res,
                None,
                "Dockerfile uses deprecated MAINTAINER instruction (use LABEL instead)".to_string(),
            );
        }
        _ => {}
    }
}

fn eval_dockerfile_final_stage_user(graph: &ResourceGraph, findings: &mut Vec<IacFinding>) {
    let final_from = graph
        .resources
        .iter()
        .filter(|r| r.provider == "dockerfile" && r.kind == "dockerfile.FROM")
        .max_by_key(|r| get_prop(&r.properties, "stage").and_then(PropVal::as_i64));

    let Some(final_from) = final_from else {
        return;
    };
    let Some(final_stage) = get_prop(&final_from.properties, "stage").and_then(PropVal::as_i64)
    else {
        return;
    };

    let last_user_in_stage = |stage_num: i64| -> Option<&ResourceNode> {
        graph.resources.iter().rfind(|r| {
            r.provider == "dockerfile"
                && r.kind == "dockerfile.USER"
                && get_prop(&r.properties, "stage").and_then(PropVal::as_i64) == Some(stage_num)
        })
    };

    let is_root_user_spec = |user: &str| -> bool {
        let primary = user.split(':').next().unwrap_or(user).trim();
        primary.eq_ignore_ascii_case("root") || primary.parse::<u32>() == Ok(0)
    };

    if let Some(user_node) = last_user_in_stage(final_stage) {
        let user = get_prop(&user_node.properties, "user")
            .and_then(PropVal::as_str)
            .unwrap_or("")
            .trim();
        if is_root_user_spec(user) {
            push_finding(
                findings,
                "MAPLE-DOCKER-004",
                None,
                user_node,
                None,
                format!("Final stage sets privileged USER '{user}'"),
            );
        }
        return;
    }

    // Missing USER instruction in final stage: skip `FROM scratch`, distroless `:nonroot` images,
    // or a stage inheriting from an earlier named stage that already dropped to a non-root USER.
    let final_image = get_prop(&final_from.properties, "image")
        .and_then(PropVal::as_str)
        .unwrap_or("")
        .trim();
    if final_image.eq_ignore_ascii_case("scratch")
        || final_image.to_ascii_lowercase().contains("nonroot")
    {
        return;
    }

    let is_stage_ref = get_prop(&final_from.properties, "is_stage_ref")
        .and_then(PropVal::as_bool)
        .unwrap_or(false);
    if is_stage_ref {
        let parent_stage = graph
            .resources
            .iter()
            .find(|r| {
                r.provider == "dockerfile"
                    && r.kind == "dockerfile.FROM"
                    && get_prop(&r.properties, "alias")
                        .and_then(PropVal::as_str)
                        .is_some_and(|a| a.eq_ignore_ascii_case(final_image))
            })
            .and_then(|r| get_prop(&r.properties, "stage").and_then(PropVal::as_i64));
        if let Some(ps) = parent_stage
            && let Some(parent_user) = last_user_in_stage(ps)
        {
            let u = get_prop(&parent_user.properties, "user")
                .and_then(PropVal::as_str)
                .unwrap_or("")
                .trim();
            if !is_root_user_spec(u) {
                return;
            }
        }
    }

    push_finding(
        findings,
        "MAPLE-DOCKER-004",
        None,
        final_from,
        None,
        "Final stage omits a non-root USER instruction (container defaults to root)".to_string(),
    );
}

fn has_embedded_secret_in_run(cmd: &str) -> bool {
    // 1. PEM private keys
    if cmd.contains("-----BEGIN") && cmd.contains("PRIVATE KEY-----") {
        return true;
    }

    // 2. High-confidence token prefixes
    for (prefix, min_suffix) in [
        ("ghp_", 8usize),
        ("gho_", 8),
        ("glpat-", 8),
        ("xoxb-", 8),
        ("AKIA", 12),
    ] {
        let mut search_from = 0;
        while let Some(pos) = cmd[search_from..].find(prefix) {
            let abs = search_from + pos;
            let after = &cmd[abs + prefix.len()..];
            let token_len = after
                .bytes()
                .take_while(|b| b.is_ascii_alphanumeric() || *b == b'_' || *b == b'-')
                .count();
            let valid_chars = if prefix == "AKIA" {
                after
                    .bytes()
                    .take(token_len)
                    .all(|b| b.is_ascii_uppercase() || b.is_ascii_digit())
            } else {
                true
            };
            if token_len >= min_suffix && valid_chars {
                return true;
            }
            search_from = abs + prefix.len();
        }
    }

    // 3. Embedded credentials in URLs: `https://user:pass@host` or `http://token@host`
    let lower = cmd.to_ascii_lowercase();
    for scheme in ["https://", "http://"] {
        let mut offset = 0;
        while let Some(pos) = lower[offset..].find(scheme) {
            let start = offset + pos + scheme.len();
            let rest = &cmd[start..];
            let authority_end = rest
                .find(|c: char| {
                    c == '/'
                        || c.is_whitespace()
                        || matches!(c, '"' | '\'' | '`' | ';' | '|' | '&' | ')' | '>' | '<')
                })
                .unwrap_or(rest.len());
            let authority = &rest[..authority_end];
            if let Some((userinfo, host)) = authority.rsplit_once('@')
                && !host.is_empty()
            {
                let is_var = |s: &str| {
                    s.contains('$')
                        || s.contains('{')
                        || s.contains('}')
                        || s.contains('<')
                        || s.contains('>')
                };
                if let Some((user, pass)) = userinfo.split_once(':') {
                    if (!pass.is_empty() && pass.len() >= 8 && !is_var(pass))
                        || (pass.is_empty() && user.len() >= 8 && !is_var(user))
                    {
                        return true;
                    }
                } else if userinfo.len() >= 8 && !is_var(userinfo) {
                    return true;
                }
            }
            offset = start;
        }
    }

    false
}

fn has_sudo_in_run(cmd: &str) -> bool {
    let normalized = cmd.replace("\\\r\n", " ").replace("\\\n", " ");
    for segment in normalized.split([';', '\n', '|']) {
        for part in segment.split("&&") {
            let mut iter = part.split_whitespace();
            for tok in iter.by_ref() {
                if tok.contains('=') && !tok.starts_with('-') {
                    continue;
                }
                let base = tok.rsplit('/').next().unwrap_or(tok);
                if base == "sudo" {
                    return true;
                }
                break;
            }
        }
    }
    false
}

fn find_uncleaned_pkg_cache(cmd: &str, pip_no_cache_env: bool) -> Option<&'static str> {
    let normalized = cmd.replace("\\\r\n", " ").replace("\\\n", " ");
    let lower = normalized.to_ascii_lowercase();
    let has_cache_mount = lower.contains("--mount=type=cache");

    // 1. apt-get install / apt install
    let has_apt_install = has_subcommand(&normalized, &["apt-get", "apt"], "install");
    if has_apt_install
        && !has_cache_mount
        && !lower.contains("/var/lib/apt/lists")
        && !lower.contains("apt-get clean")
        && !lower.contains("apt clean")
    {
        return Some("apt-get install");
    }

    // 2. apk add
    let has_apk_add = has_subcommand(&normalized, &["apk"], "add");
    if has_apk_add
        && !has_cache_mount
        && !lower.contains("--no-cache")
        && !lower.contains("/var/cache/apk")
    {
        return Some("apk add");
    }

    // 3. pip install / pip3 install / python -m pip install
    let has_pip_install = has_subcommand(&normalized, &["pip", "pip3"], "install")
        || has_python_m_pip_install(&normalized);
    if has_pip_install
        && !has_cache_mount
        && !pip_no_cache_env
        && !lower.contains("--no-cache-dir")
        && !lower.contains("pip_no_cache_dir")
        && !lower.contains(".cache/pip")
        && !lower.contains("/root/.cache")
    {
        return Some("pip install");
    }

    None
}

fn has_subcommand(cmd: &str, tools: &[&str], subcmd: &str) -> bool {
    for segment in cmd.split([';', '\n', '|']) {
        for part in segment.split("&&") {
            for sub in part.split("||") {
                let tokens: Vec<&str> = sub.split_whitespace().collect();
                let mut i = 0;
                while i < tokens.len()
                    && (tokens[i].contains('=') && !tokens[i].starts_with('-')
                        || tokens[i] == "sudo"
                        || tokens[i] == "env")
                {
                    i += 1;
                }
                if i >= tokens.len() {
                    continue;
                }
                let base = tokens[i].rsplit('/').next().unwrap_or(tokens[i]);
                if tools.contains(&base) {
                    for arg in &tokens[i + 1..] {
                        if arg.starts_with('-') {
                            continue;
                        }
                        if *arg == subcmd {
                            return true;
                        }
                        break;
                    }
                }
            }
        }
    }
    false
}

fn has_python_m_pip_install(cmd: &str) -> bool {
    for segment in cmd.split([';', '\n', '|']) {
        for part in segment.split("&&") {
            for sub in part.split("||") {
                let tokens: Vec<&str> = sub.split_whitespace().collect();
                for win in tokens.windows(3) {
                    if win[0] == "-m"
                        && (win[1] == "pip" || win[1] == "pip3")
                        && win[2] == "install"
                    {
                        return true;
                    }
                }
            }
        }
    }
    false
}

fn docker_expose_includes_ssh(spec: &str) -> bool {
    let port_part = spec.trim().split('/').next().unwrap_or("").trim();
    if let Ok(p) = port_part.parse::<u16>() {
        return p == 22;
    }
    if let Some((a, b)) = port_part.split_once('-')
        && let (Ok(from), Ok(to)) = (a.trim().parse::<u16>(), b.trim().parse::<u16>())
    {
        return from <= 22 && 22 <= to;
    }
    false
}

fn is_relative_docker_workdir(path: &str) -> bool {
    let cleaned = unquote(path);
    let t = cleaned.trim();
    if t.is_empty() {
        return false;
    }
    if t.starts_with('/') || t.starts_with('$') || t.starts_with("\\\\") {
        return false;
    }
    let bytes = t.as_bytes();
    if bytes.len() >= 2 && bytes[0].is_ascii_alphabetic() && bytes[1] == b':' {
        return false;
    }
    true
}

fn is_sensitive_dockerfile_path(path: &str) -> bool {
    let lower = path.trim().to_ascii_lowercase();
    let basename = lower.rsplit('/').next().unwrap_or(&lower);
    if basename.contains("example") || basename.contains("sample") || basename.contains("template")
    {
        return false;
    }
    basename == ".env"
        || basename.starts_with(".env.")
        || basename == "id_rsa"
        || basename == "id_ed25519"
        || basename == "id_dsa"
        || basename.ends_with(".pem")
        || basename.ends_with(".key")
        || basename.ends_with(".p12")
        || basename.ends_with(".pfx")
        || basename == "credentials.json"
        || basename == "service-account.json"
        || basename == ".npmrc"
        || basename == ".netrc"
        || lower.ends_with(".aws/credentials")
}

fn is_curl_or_wget_piped_to_shell(cmd: &str) -> bool {
    // Collapse Dockerfile line continuations before splitting on `;`, `\n`, `&&`, and `||`.
    let normalized = cmd.replace("\\\r\n", " ").replace("\\\n", " ");
    for segment in normalized.split([';', '\n']) {
        for and_part in segment.split("&&") {
            for pipeline in and_part.split("||") {
                let stages: Vec<&str> = pipeline.split('|').collect();
                if stages.len() < 2 {
                    continue;
                }
                let mut saw_downloader = false;
                for stage in stages {
                    let lower = stage
                        .trim()
                        .trim_start_matches('&')
                        .trim()
                        .to_ascii_lowercase();
                    if saw_downloader && is_shell_interpreter_stage(&lower) {
                        return true;
                    }
                    if stage_has_downloader(&lower) {
                        saw_downloader = true;
                    }
                }
            }
        }
    }
    false
}

fn stage_has_downloader(stage_lower: &str) -> bool {
    stage_lower.split_whitespace().any(|tok| {
        tok == "curl" || tok == "wget" || tok.ends_with("/curl") || tok.ends_with("/wget")
    })
}

fn is_shell_interpreter_stage(stage_lower: &str) -> bool {
    let mut iter = stage_lower.split_whitespace().peekable();
    while let Some(&tok) = iter.peek() {
        if tok == "sudo" || tok == "env" || tok.contains('=') {
            iter.next();
            if tok == "sudo" || tok == "env" {
                while let Some(&flag) = iter.peek() {
                    if flag.starts_with('-') {
                        iter.next();
                    } else {
                        break;
                    }
                }
            }
        } else {
            break;
        }
    }
    let target_cmd = iter.next().unwrap_or("");
    matches!(
        target_cmd.rsplit('/').next().unwrap_or(target_cmd),
        "sh" | "bash" | "ash" | "dash" | "zsh" | "ksh" | "python" | "python3" | "perl" | "ruby"
    )
}

fn has_tls_bypass_in_run(cmd: &str) -> bool {
    if cmd.contains("--insecure")
        || cmd.contains("--no-check-certificate")
        || cmd.contains("--trusted-host")
        || cmd.contains("GIT_SSL_NO_VERIFY=1")
        || cmd.contains("GIT_SSL_NO_VERIFY=true")
        || cmd.contains("NODE_TLS_REJECT_UNAUTHORIZED=0")
        || cmd.contains("strict-ssl false")
    {
        return true;
    }
    // Check `curl` with `-k` or combined short flag containing `k` (e.g. `curl -fsSLk`)
    for segment in cmd.split([';', '\n', '|']) {
        for sub in segment.split("&&") {
            let tokens: Vec<&str> = sub.split_whitespace().collect();
            let mut in_curl = false;
            for tok in tokens {
                if tok == "curl" || tok.ends_with("/curl") {
                    in_curl = true;
                    continue;
                }
                if in_curl {
                    if tok == "-k" {
                        return true;
                    }
                    if tok.starts_with('-')
                        && !tok.starts_with("--")
                        && tok.len() > 1
                        && tok[1..].bytes().all(|b| b.is_ascii_alphabetic())
                        && tok[1..].contains('k')
                    {
                        return true;
                    }
                }
            }
        }
    }
    false
}

fn has_insecure_chmod(cmd: &str) -> bool {
    let tokens: Vec<&str> = cmd.split_whitespace().collect();
    for (i, tok) in tokens.iter().enumerate() {
        if *tok == "chmod" || tok.ends_with("/chmod") {
            for arg in tokens.iter().skip(i + 1) {
                if arg.starts_with('-') {
                    continue;
                }
                if matches!(
                    *arg,
                    "777"
                        | "0777"
                        | "4755"
                        | "4777"
                        | "2755"
                        | "6755"
                        | "a+rwx"
                        | "u+s"
                        | "g+s"
                        | "+s"
                ) || arg.contains("u+s")
                    || arg.contains("g+s")
                    || arg.contains("a+rwx")
                {
                    return true;
                }
                break;
            }
        }
    }
    false
}

fn is_unpinned_docker_image(image: &str) -> bool {
    let t = image.trim();
    if t.is_empty() || t.eq_ignore_ascii_case("scratch") {
        return false;
    }
    // Digest-pinned images (`@sha256:...`) are immutable and safe.
    if t.contains("@sha256:") {
        return false;
    }
    // Strip registry port (e.g. `localhost:5000/repo:1.0` -> inspect last `/` segment).
    let last_seg = t.rsplit('/').next().unwrap_or(t);
    if let Some((_, tag)) = last_seg.split_once(':') {
        tag.eq_ignore_ascii_case("latest")
    } else {
        // Missing tag altogether (unless it's a pure build-arg variable like `$BASE_IMAGE`).
        !last_seg.starts_with('$')
    }
}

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

fn sensitive_ports_for_protocol(proto: &str) -> Option<&'static [i64]> {
    let lower = proto.trim().to_ascii_lowercase();
    if matches!(lower.as_str(), "icmp" | "icmpv6" | "1" | "58") {
        return None;
    }
    if matches!(lower.as_str(), "udp" | "17") {
        return Some(SENSITIVE_UDP_PORTS);
    }
    Some(SENSITIVE_INGRESS_PORTS)
}

fn extract_tf_s3_bucket_ref(raw: &str) -> Option<String> {
    let idx = raw.find("aws_s3_bucket.")?;
    let after = &raw[idx + "aws_s3_bucket.".len()..];
    let name: String = after
        .chars()
        .take_while(|c| c.is_ascii_alphanumeric() || *c == '_' || *c == '-')
        .collect();
    if name.is_empty() { None } else { Some(name) }
}

fn eval_declarative_iac_resource(res: &ResourceNode, findings: &mut Vec<IacFinding>) {
    let empty_set = HashSet::new();
    match res.provider.as_str() {
        "terraform" => eval_terraform_resource(res, &empty_set, findings),
        "kubernetes" => eval_k8s_resource(res, findings),
        "cloudformation" => eval_cfn_resource(res, findings),
        "azure-arm" => eval_azure_arm_resource(res, findings),
        "docker-compose" => eval_docker_compose_resource(res, findings),
        "ansible" => eval_ansible_resource(res, findings),
        "github-actions" => eval_github_actions_resource(res, findings),
        _ => {}
    }
}

fn eval_terraform_resource(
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

fn eval_tf_k8s_resource(res: &ResourceNode, findings: &mut Vec<IacFinding>) {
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

fn check_azure_nsg_rule(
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

fn eval_k8s_resource(res: &ResourceNode, findings: &mut Vec<IacFinding>) {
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

fn eval_cfn_resource(res: &ResourceNode, findings: &mut Vec<IacFinding>) {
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

fn eval_azure_arm_resource(res: &ResourceNode, findings: &mut Vec<IacFinding>) {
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

fn find_explicit_encryption_disabled(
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

fn check_audit_logging_disabled(res: &ResourceNode, findings: &mut Vec<IacFinding>) {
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

fn is_falsy_or_off_val(v: &PropVal) -> bool {
    v.as_bool() == Some(false)
        || v.as_i64() == Some(0)
        || v.as_str().is_some_and(|s| {
            matches!(
                s.trim().to_ascii_lowercase().as_str(),
                "off" | "false" | "0" | "disabled" | "no"
            )
        })
}

fn is_truthy_str_or_bool(v: &PropVal) -> bool {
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

fn check_nacl_ingress_rule(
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

fn check_azure_db_firewall_open(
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

fn has_disable_password_auth_false(props: &[(String, PropVal)]) -> bool {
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

fn eval_github_actions_resource(res: &ResourceNode, findings: &mut Vec<IacFinding>) {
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

fn eval_docker_compose_resource(res: &ResourceNode, findings: &mut Vec<IacFinding>) {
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

fn eval_ansible_resource(res: &ResourceNode, findings: &mut Vec<IacFinding>) {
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

fn check_iac_ingress_rule(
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

fn check_privileged_in_propval(res: &ResourceNode, val: &PropVal, findings: &mut Vec<IacFinding>) {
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

fn check_iam_policy_doc_propval(res: &ResourceNode, val: &PropVal, findings: &mut Vec<IacFinding>) {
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

fn check_iam_statement_map(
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

fn check_ec2_imdsv1(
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
