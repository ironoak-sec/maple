//! Secondary Ironoak assembly sink parser and two-compiler differential
//! AST-invariance prover (SQL / HTML / Bash / JavaScript / Python / PHP / Ruby),
//! formal Path containment & RFC 3986 URL origin-invariance provers, plus unified
//! imperative + declarative IaC abstract property graph evaluator.

#![forbid(unsafe_code)]

pub mod cegar;
pub mod iac;
pub mod polyglot_static;
pub mod secondary;

pub use cegar::{CegarFinding, prove_hir_cegar};

pub use iac::{
    IacFinding, IacRuleMeta, MutationCall, PropVal, ResourceGraph, ResourceNode, Severity,
    all_iac_rules, analyze_iac_file, evaluate_resource_graph, lower_to_resource_graph,
};
pub use polyglot_static::{all_polyglot_static_rules, analyze_polyglot_static_file};
pub use secondary::{
    DifferentialVerdict, EmbeddedLang, HoleConstraint, MAX_MULTI_HOLES, PathVerdict, SinkVerdict,
    TAINT_SENTINEL, TemplateSyntax, UrlVerdict, default_required_charset_for_rule,
    detect_and_prove_embedded_shape, format_witness_chars, prove_differential_ast,
    prove_path_containment, prove_url_origin_invariance, verify_bash_sink, verify_html_sink,
    verify_sql_sink, verify_template_xss,
};
