//! Unified Polyglot High-Level Intermediate Representation (HIR) frontend.
//!
//! Pure compiler frontend: lowers Ironoak CSTs (`ironoak::Tree`) into a
//! language-neutral [`HirFile`] without any domain-specific analysis logic.

#![forbid(unsafe_code)]

pub mod frontends;
pub mod ir;
pub mod unescape;

pub use ir::*;

/// Lowers an Ironoak CST [`ironoak::Tree`] for `language` into a unified [`HirFile`].
pub fn lower_to_hir(language: &'static str, tree: &ironoak::Tree<'_>, source: &str) -> HirFile {
    match language {
        "python" => frontends::python::lower(tree, source),
        "javascript" | "typescript" => frontends::js_ts::lower(language, tree, source),
        "java" | "csharp" => frontends::jvm_clr::lower(language, tree, source),
        "php" | "php_only" => frontends::php::lower(language, tree, source),
        "go" => frontends::go::lower(tree, source),
        "rust" => frontends::rust::lower(tree, source),
        "c" | "cpp" => frontends::c_cpp::lower(language, tree, source),
        "bash" => frontends::bash::lower(tree, source),
        "kotlin" | "swift" | "ruby" => frontends::flat::lower(language, tree, source),
        _ => frontends::fallback_lower(language, tree, source),
    }
}
