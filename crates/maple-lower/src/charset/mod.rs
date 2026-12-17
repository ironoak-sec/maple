//! Zero-dependency regex-to-`MapleCharSet128` compiler and sanitizer alphabet catalog.
//!
//! Compiles anchored whitelisting regular expressions, substring removals, character-strip
//! regexes, literal allowlists, and standard-library encoders/validators into exact 128-bit
//! ASCII character sets (`MapleCharSet128`) for Plane 1 of the Maple-3D abstract VM.
//!
//! All compilers are strictly **conservative (sound over-approximations)**: if a pattern
//! contains wildcards (`.`), unsupported Unicode properties, or syntax errors, compilation
//! returns `None` rather than falsely narrowing attacker-controllable characters.

mod encoders;
mod regex;
mod regex_parse;
mod transforms;

#[cfg(test)]
mod tests;

pub use encoders::{
    EncoderKind, StdlibEncoder, charset_for_php_filter_var, charset_for_php_html_escape,
    hazards_cleared_by_charset, lookup_stdlib_encoder,
};
pub use regex::{
    compile_anchored_regex_charset, compile_anchored_regex_charset_for_lang, compile_regex_charset,
    is_anchored_http_scheme_regex, is_anchored_http_scheme_regex_for_lang,
    is_finite_literal_enum_regex_for_lang, regex_newline_is_trailing_only_for_lang,
};
pub use transforms::{
    charset_excluding_bytes, charset_for_literal_allowlist, charset_for_regex_strip,
    charset_for_regex_strip_for_lang, charset_for_removed_substring, unescape_literal_bytes,
    unescape_string_literal,
};
