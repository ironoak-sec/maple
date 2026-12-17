//! Unified Imperative + Declarative Infrastructure-as-Code (IaC) Abstract Property Graph.
//!
//! Lowers imperative cloud infrastructure code (AWS CDK v2 in TypeScript,
//! JavaScript, and Python — including local variable resolution and
//! post-construction mutator calls) and declarative IaC (Dockerfile, Terraform
//! HCL, Kubernetes YAML, and CloudFormation YAML/JSON) from Ironoak CSTs into a
//! single unified [`ResourceGraph`], then evaluates high-precision security
//! rules over that graph.

mod actions;
mod arm;
mod catalog;
mod cdk_common;
mod cdk_eval;
mod cdk_eval_helpers;
mod cdk_py;
mod cdk_ts;
mod cfn;
mod docker_eval;
mod docker_lower;
mod hcl_lower;
mod helpers;
mod iac_checks;
mod k8s;
mod structured_lower;
mod terraform;

use std::collections::HashSet;

use ironoak::Tree;

pub use catalog::{IAC_RULES, all_iac_rules};

use actions::{eval_ansible_resource, eval_docker_compose_resource, eval_github_actions_resource};
use arm::eval_azure_arm_resource;
use cdk_eval::eval_cdk_resource;
use cdk_py::lower_cdk_py;
use cdk_ts::lower_cdk_ts;
use cfn::eval_cfn_resource;
use docker_eval::{eval_dockerfile_final_stage_user, eval_dockerfile_resource};
use docker_lower::lower_dockerfile;
use hcl_lower::lower_hcl;
use helpers::get_prop;
use k8s::eval_k8s_resource;
use structured_lower::{lower_json, lower_yaml};
use terraform::{eval_terraform_resource, extract_tf_s3_bucket_ref};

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
