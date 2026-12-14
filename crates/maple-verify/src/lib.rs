//! Unified imperative + declarative IaC abstract property graph evaluator
//! and polyglot static security analyzer (ASM / HTML / SQL / TOML / JSON).

#![forbid(unsafe_code)]

pub mod iac;
pub mod polyglot_static;

pub use iac::{
    IacFinding, IacRuleMeta, MutationCall, PropVal, ResourceGraph, ResourceNode, Severity,
    all_iac_rules, analyze_iac_file, evaluate_resource_graph, lower_to_resource_graph,
};
pub use polyglot_static::{all_polyglot_static_rules, analyze_polyglot_static_file};
