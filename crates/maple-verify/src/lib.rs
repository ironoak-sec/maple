//! Secondary Ironoak assembly sink parser (SQL / HTML / Bash) and unified
//! imperative + declarative IaC abstract property graph evaluator.

#![forbid(unsafe_code)]

pub mod iac;
pub mod polyglot_static;
pub mod secondary;

pub use iac::{
    IacFinding, IacRuleMeta, MutationCall, PropVal, ResourceGraph, ResourceNode, Severity,
    all_iac_rules, analyze_iac_file, evaluate_resource_graph, lower_to_resource_graph,
};
pub use polyglot_static::{all_polyglot_static_rules, analyze_polyglot_static_file};
pub use secondary::{
    EmbeddedShapeKind, HoleConstraint, MAX_MULTI_HOLES, MultiHoleVerdict, SinkVerdict,
    TAINT_SENTINEL, default_required_charset_for_rule, detect_and_verify_erasure_shape,
    format_witness_chars, hole_sentinel, verify_bash_sink, verify_html_sink,
    verify_multi_hole_sink, verify_sql_sink,
};
