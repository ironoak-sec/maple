//! Security Protocol Typestate Automata & Bitmask Constants
//! (XML/XXE, CSRF, Cookie, TLS, Authentication, Character-Width Provenance).

pub use maple_lower::catalog::{
    TS_XML_HARDENED, TypestateAction, is_tls_disable_kv, lookup_typestate,
};

/// Typestate bit marking a pointer/string measured or populated as narrow (`char`, 1-byte) text.
pub const TS_CHAR_NARROW: u64 = 1u64 << 54;
/// Typestate bit marking a pointer/string measured or populated as wide (`wchar_t`, 4-byte) text.
pub const TS_CHAR_WIDE: u64 = 1u64 << 55;
