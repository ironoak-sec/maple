//! **Primitive 4 (Posture)** — Declarative & imperative configuration posture,
//! IaC world-state evaluation, and polyglot static security analysis:
//! - Declarative IaC World-State VM + Control-Polarity Lattice (`iac_vm`, `iac_polarity`)
//! - Imperative & Declarative IaC Property Graph (`iac`: Terraform, K8s, CFN, ARM, Actions, CDK, Docker)
//! - Polyglot Static Analyzers (`polyglot_static`: ASM, HTML, SQL, TOML, JSON, Config)

#![forbid(unsafe_code)]

pub mod iac;
mod iac_polarity;
pub mod iac_vm;
pub mod polyglot_static;

pub use iac::{
    IacFinding, IacRuleMeta, MutationCall, PropVal, ResourceGraph, ResourceNode, Severity,
    all_iac_rules, analyze_iac_file, evaluate_resource_graph, lower_to_resource_graph,
};
pub use iac_vm::{IacVmFinding, evaluate_declarative_world};
pub use polyglot_static::{all_polyglot_static_rules, analyze_polyglot_static_file};

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_declarative_world_vm() {
        let tf = r#"resource "aws_s3_bucket_public_access_block" "b" {
            block_public_acls = false
            ignore_public_acls = false
        }"#;
        assert!(!evaluate_declarative_world("hcl", tf).is_empty());
    }
}
