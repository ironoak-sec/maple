//! Minimal Irreducible Language & Hardware Core Axioms.
//!
//! Strictly audited by Hard Gate 2 (`maple/tests/alpha_equivalence_test.rs`)
//! with a **hard mechanical ceiling of <= 20 identifier string literals total**.
//!
//! ZERO framework names, ZERO third-party libraries, ZERO stdlib API shims.
//! Only irreducible syntax/runtime primitives that have no userland body:
//! - Language literal tokens (`NULL`/`nullptr`/`None`/`nil`/`true`/`false`)
//! - OOP receiver tokens (`self`/`cls`/`this`)
//! - ISO C heap/termination/entry primitives (`malloc`/`free`/`exit`/`main`)

/// Irreducible language literal tokens lowered as identifiers by some grammars.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LangLitToken {
    Null,
    Bool(bool),
}

pub fn parse_lang_literal_ident(name: &str) -> Option<LangLitToken> {
    match name {
        "NULL" | "nullptr" | "None" | "nil" => Some(LangLitToken::Null),
        "true" | "True" => Some(LangLitToken::Bool(true)),
        "false" | "False" => Some(LangLitToken::Bool(false)),
        _ => None,
    }
}

/// Standard OOP implicit receiver names (`self`, `cls`, `this`).
pub fn is_receiver_ident(name: &str) -> bool {
    matches!(name, "self" | "cls" | "this")
}

/// ISO C program entry (`main`).
pub fn is_std_program_entry(name: &str) -> bool {
    name == "main"
}

/// ISO C irreducible heap allocator (`malloc`), deallocator (`free`), and `noreturn` (`exit`).
pub fn is_c_malloc(leaf: &str) -> bool {
    leaf == "malloc"
}

pub fn is_c_free(leaf: &str) -> bool {
    leaf == "free"
}

pub fn is_c_exit(leaf: &str) -> bool {
    leaf == "exit"
}

/// RFC 9110 Section 10.2.2 HTTP `Location` header key.
pub fn is_rfc9110_location_header(key: &str) -> bool {
    key.eq_ignore_ascii_case("location")
}

/// Standard visibility qualifiers in C/OOP declaration headers.
pub fn is_c_static_header(header_line: &str) -> bool {
    header_line.starts_with("static ") || header_line.contains(" static ")
}

pub fn is_oop_private_header(header_line: &str) -> bool {
    header_line.starts_with("private ") || header_line.contains(" private ")
}

/// Languages where executable entries must live inside classes rather than top-level functions.
pub fn is_class_only_entry_lang(lang: &str) -> bool {
    matches!(lang, "java" | "csharp" | "kotlin" | "swift")
}
