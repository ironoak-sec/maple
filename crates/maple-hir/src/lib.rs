//! Unified Polyglot High-Level Intermediate Representation (HIR) frontend.
//!
//! Pure compiler frontend: lowers Ironoak CSTs (`ironoak::Tree`) into a
//! language-neutral [`HirFile`] without any domain-specific analysis logic.

#![forbid(unsafe_code)]

pub mod flat;
pub mod ir;
pub mod roles;
pub mod unescape;
pub mod universal;

pub use ir::*;

/// Lowers an Ironoak CST [`ironoak::Tree`] for `language` into a unified [`HirFile`].
pub fn lower_to_hir(language: &'static str, tree: &ironoak::Tree<'_>, source: &str) -> HirFile {
    match language {
        "python" | "javascript" | "typescript" | "java" | "csharp" | "php" | "php_only" | "go"
        | "rust" | "c" | "cpp" | "bash" => universal::lower(language, tree, source),
        "kotlin" | "swift" | "ruby" => flat::lower(language, tree, source),
        _ => universal::fallback_lower(language, tree, source),
    }
}
