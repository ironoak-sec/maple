//! Minimal Irreducible Language & Hardware Core Axioms.
//!
//! Strictly audited by Hard Gate 2 (`maple/tests/alpha_equivalence_test.rs`)
//! with a **hard mechanical ceiling of <= 20 identifier string literals total**.
//!
//! ZERO framework names, ZERO third-party libraries, ZERO stdlib API shims.
//! Only irreducible syntax/runtime primitives that have no userland body:
//! - Language null tokens (`NULL`/`nullptr`/`None`/`nil`) — 4 literals
//! - OOP receiver tokens (`self`/`cls`/`this`) — 3 literals
//! - ISO C program entry (`main`) — 1 literal
//! - ISO C heap allocator/deallocator (`malloc`/`calloc`/`realloc`/`free`) — 4 literals
//! - ISO C noreturn process termination (`exit`/`abort`/`_exit`) — 3 literals
//! - ISO C `<limits.h>` extreme bounds (`INT_MAX`/`INT_MIN`/`CHAR_MAX`/`SHRT_MAX`) — 4 literals
//! - RFC 9110 Section 10.2.2 `Location` header key (`location`) — 1 literal
//!
//! Total non-infra identifier literals: 20 / 20.

/// Returns `true` iff `name` is an irreducible language null token lowered as an identifier.
pub fn is_null_ident(name: &str) -> bool {
    matches!(name, "NULL" | "nullptr" | "None" | "nil")
}

/// Standard OOP implicit receiver names (`self`, `cls`, `this`).
pub fn is_receiver_ident(name: &str) -> bool {
    matches!(name, "self" | "cls" | "this")
}

/// ISO C program entry (`main`).
pub fn is_std_program_entry(name: &str) -> bool {
    name == "main"
}

/// ISO C irreducible heap allocator (`malloc`/`calloc`/`realloc`).
pub fn is_c_alloc(leaf: &str) -> bool {
    matches!(leaf, "malloc" | "calloc" | "realloc")
}

/// ISO C irreducible heap deallocator (`free`).
pub fn is_c_free(leaf: &str) -> bool {
    leaf == "free"
}

/// ISO C irreducible `noreturn` process termination (`exit`/`abort`/`_exit`).
pub fn is_c_noreturn(leaf: &str) -> bool {
    matches!(leaf, "exit" | "abort" | "_exit")
}

/// ISO C `<limits.h>` signed integer extreme constants (`(value, signed_bits)`).
pub fn parse_c_limit_const(name: &str) -> Option<(i128, u16)> {
    match name {
        "INT_MAX" => Some((i32::MAX as i128, 32)),
        "INT_MIN" => Some((i32::MIN as i128, 32)),
        "CHAR_MAX" => Some((i8::MAX as i128, 8)),
        "SHRT_MAX" => Some((i16::MAX as i128, 16)),
        _ => None,
    }
}

/// RFC 9110 Section 10.2.2 HTTP `Location` header key.
pub fn is_rfc9110_location_header(key: &str) -> bool {
    key.eq_ignore_ascii_case("location")
}

/// Languages where executable entries live inside classes rather than top-level functions.
pub fn is_class_only_entry_lang(lang: &str) -> bool {
    matches!(lang, "java" | "csharp" | "kotlin" | "swift")
}
