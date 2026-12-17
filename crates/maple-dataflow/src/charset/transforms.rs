//! String-literal unescaping, single-byte removal, regex character-stripping, and literal
//! allowlist `MapleCharSet128` transformers.

use maple_abi::MapleCharSet128;

use super::regex_parse::{is_escaped_at, parse_char_class, parse_regex_delimiters};

/// Unescapes a string literal's inner content for downstream regex or pattern compilation.
///
/// - When `is_raw_literal` is `true` (e.g., Python `r"..."`/`r'...'`, Rust `r#"..."#`,
///   Go backtick `` `...` ``, C# `@"..."`, JS/Ruby `/.../` regex literals), returns `raw`
///   unchanged.
/// - When `is_raw_literal` is `false` (normal double/single-quoted string literals across
///   Python, Java, Go, C/C++, JS/TS, Kotlin, Swift, PHP, Ruby), unescapes standard string
///   escapes (`\\` -> `\`, `\"` -> `"`, `\'` -> `'`, `\n` -> newline, `\r` -> CR, `\t` -> tab)
///   while preserving unknown `\X` escapes verbatim so regex escapes like `\.`, `\d`, `\w`,
///   `\-`, `\s`, `\A`, `\z`, and `\Z` survive intact.
pub fn unescape_string_literal(raw: &str, is_raw_literal: bool) -> String {
    if is_raw_literal {
        return raw.to_string();
    }
    let mut out = String::with_capacity(raw.len());
    let mut chars = raw.chars();
    while let Some(ch) = chars.next() {
        if ch == '\\' {
            if let Some(next) = chars.next() {
                match next {
                    '\\' => out.push('\\'),
                    '"' => out.push('"'),
                    '\'' => out.push('\''),
                    'n' => out.push('\n'),
                    'r' => out.push('\r'),
                    't' => out.push('\t'),
                    other => {
                        out.push('\\');
                        out.push(other);
                    }
                }
            } else {
                out.push('\\');
            }
        } else {
            out.push(ch);
        }
    }
    out
}

/// Unescapes standard string-literal escape sequences (`\r`, `\n`, `\t`, `\f`, `\v`, `\\`,
/// `\'`, `\"`, `\xHH`, `\uHHHH`, and octal `\0`..`\377`).
pub fn unescape_literal_bytes(s: &str) -> Vec<u8> {
    let bytes = s.as_bytes();
    let mut out = Vec::with_capacity(bytes.len());
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'\\' && i + 1 < bytes.len() {
            match bytes[i + 1] {
                b'r' => {
                    out.push(b'\r');
                    i += 2;
                    continue;
                }
                b'n' => {
                    out.push(b'\n');
                    i += 2;
                    continue;
                }
                b't' => {
                    out.push(b'\t');
                    i += 2;
                    continue;
                }
                b'f' => {
                    out.push(0x0c);
                    i += 2;
                    continue;
                }
                b'v' => {
                    out.push(0x0b);
                    i += 2;
                    continue;
                }
                b'\\' => {
                    out.push(b'\\');
                    i += 2;
                    continue;
                }
                b'\'' => {
                    out.push(b'\'');
                    i += 2;
                    continue;
                }
                b'"' => {
                    out.push(b'"');
                    i += 2;
                    continue;
                }
                b'x' => {
                    if i + 3 < bytes.len()
                        && let Ok(hex) = std::str::from_utf8(&bytes[i + 2..i + 4])
                        && let Ok(val) = u8::from_str_radix(hex, 16)
                    {
                        out.push(val);
                        i += 4;
                        continue;
                    }
                }
                b'u' => {
                    if i + 5 < bytes.len()
                        && let Ok(hex) = std::str::from_utf8(&bytes[i + 2..i + 6])
                        && let Ok(code) = u32::from_str_radix(hex, 16)
                        && let Some(ch) = char::from_u32(code)
                    {
                        let mut buf = [0u8; 4];
                        out.extend_from_slice(ch.encode_utf8(&mut buf).as_bytes());
                        i += 6;
                        continue;
                    }
                }
                b'0'..=b'7' => {
                    let mut val = u16::from(bytes[i + 1] - b'0');
                    let mut adv = 2usize;
                    while adv < 4 && i + adv < bytes.len() {
                        let d = bytes[i + adv];
                        if !(b'0'..=b'7').contains(&d) {
                            break;
                        }
                        let next = val * 8 + u16::from(d - b'0');
                        if next > 255 {
                            break;
                        }
                        val = next;
                        adv += 1;
                    }
                    out.push(val as u8);
                    i += adv;
                    continue;
                }
                _ => {}
            }
        }
        out.push(bytes[i]);
        i += 1;
    }
    out
}

/// Computes the surviving `MapleCharSet128` after removing a single-byte literal `needle`.
///
/// Examples:
/// - `".replace(\"'\", \"\")"` -> `ALL \ { '\'' }`
/// - `".replace(\"\\r\", \"\")"` -> `ALL \ { '\r' }`
/// - `".replace(\"\\n\", \"\")"` -> `ALL \ { '\n' }`
///
/// All multi-byte removals (such as `replace("..", "")`, `replace("../", "")`, and
/// `replace("\r\n", "")`) intentionally return `None`: single-pass multi-byte removal is
/// trivially bypassed by nested payloads (`"....//etc/passwd"`, `"foo\r\r\n\nSet-Cookie: a=1"`)
/// or bare single characters (`"\n"`), and never eliminates the constituent bytes from the
/// output alphabet.
pub fn charset_for_removed_substring(needle: &str) -> Option<MapleCharSet128> {
    if needle.is_empty() {
        return None;
    }
    let unesc = unescape_literal_bytes(needle);
    if unesc.len() == 1 && unesc[0] < 128 {
        return Some(MapleCharSet128::ALL.difference(MapleCharSet128::EMPTY.with_byte(unesc[0])));
    }
    None
}

/// Computes the surviving `MapleCharSet128` after stripping every match of a character-class
/// regex `pattern` (e.g., `re.sub(r"[^a-zA-Z0-9_-]", "", x)` -> `alnum | '_' | '-'`, or
/// `x.replaceAll("[\\r\\n]", "")` -> `ALL \ { '\r', '\n' }`).
///
/// For language-specific single-replacement APIs (such as JS/TS `s.replace(/.../, "")` which
/// requires the `/g` flag to strip all occurrences), use [`charset_for_regex_strip_for_lang`].
pub fn charset_for_regex_strip(pattern: &str) -> Option<MapleCharSet128> {
    charset_for_regex_strip_for_lang(pattern, "", false)
}

/// Language-aware variant of [`charset_for_regex_strip`].
///
/// When `require_global_slash` is `true` (e.g. JS/TS `.replace(regex, "")` or Ruby `.sub`,
/// as opposed to `.replaceAll` / `preg_replace` / `re.sub` / `.gsub`), regex literals without
/// the `/g` flag replace ONLY the first match (bypassed by `<<script>` or `'' OR '1'='1`) and
/// conservatively return `None`.
pub fn charset_for_regex_strip_for_lang(
    pattern: &str,
    lang: &str,
    require_global_slash: bool,
) -> Option<MapleCharSet128> {
    let parsed = parse_regex_delimiters(pattern)?;
    if parsed.extended || parsed.anchored_or_sticky {
        return None;
    }
    let is_js_ts = matches!(
        lang.to_ascii_lowercase().as_str(),
        "javascript" | "typescript" | "js" | "ts" | "jsx" | "tsx"
    );
    if require_global_slash && (is_js_ts || parsed.delim == Some(b'/')) && !parsed.global {
        return None;
    }
    // Strip ONLY unescaped trailing `+` / `*` quantifiers (so `/\+/` is NOT corrupted into `/\/`!).
    let mut body_bytes = parsed.body.as_bytes();
    while !body_bytes.is_empty()
        && matches!(body_bytes[body_bytes.len() - 1], b'+' | b'*')
        && !is_escaped_at(body_bytes, body_bytes.len() - 1)
    {
        body_bytes = &body_bytes[..body_bytes.len() - 1];
    }
    if body_bytes.is_empty() {
        return None;
    }

    let removed = if body_bytes.starts_with(b"[") && body_bytes.ends_with(b"]") {
        let (cls, next_i) = parse_char_class(body_bytes, 0, parsed.case_insensitive)?;
        (next_i == body_bytes.len()).then_some(cls)
    } else if body_bytes.len() == 2 && body_bytes[0] == b'\\' {
        // Bare shorthand character classes (`\W`, `\D`, `\S`, `\w`, `\d`, `\s`) and single
        // escaped ASCII literal bytes (`\'`, `\"`, `\/`, `\\`, `\.`, `\r`, `\n`, `\t`, `\0`, ...).
        match body_bytes[1] {
            b'W' => Some(MapleCharSet128::word().complement()),
            b'D' => Some(MapleCharSet128::digits().complement()),
            b'S' => Some(MapleCharSet128::whitespace().complement()),
            b'w' => Some(MapleCharSet128::word()),
            b'd' => Some(MapleCharSet128::digits()),
            b's' => Some(MapleCharSet128::whitespace()),
            b'n' => Some(MapleCharSet128::EMPTY.with_byte(b'\n')),
            b'r' => Some(MapleCharSet128::EMPTY.with_byte(b'\r')),
            b't' => Some(MapleCharSet128::EMPTY.with_byte(b'\t')),
            b'0' => Some(MapleCharSet128::EMPTY.with_byte(0)),
            b if b < 128 && !b.is_ascii_alphanumeric() => Some(MapleCharSet128::EMPTY.with_byte(b)),
            _ => None,
        }
    } else if body_bytes.len() == 1 && body_bytes[0] < 128 {
        // Bare single non-metacharacter ASCII byte (e.g., `/'/`, `/"/`, `/;/`).
        let b = body_bytes[0];
        if matches!(
            b,
            b'.' | b'^'
                | b'$'
                | b'|'
                | b'('
                | b')'
                | b'['
                | b']'
                | b'{'
                | b'}'
                | b'*'
                | b'+'
                | b'?'
                | b'\\'
        ) {
            None
        } else if parsed.case_insensitive && b.is_ascii_alphabetic() {
            Some(
                MapleCharSet128::EMPTY
                    .with_byte(b.to_ascii_lowercase())
                    .with_byte(b.to_ascii_uppercase()),
            )
        } else {
            Some(MapleCharSet128::EMPTY.with_byte(b))
        }
    } else {
        None
    }?;

    let remaining = MapleCharSet128::ALL.difference(removed);
    if !remaining.is_empty() && remaining != MapleCharSet128::ALL {
        return Some(remaining);
    }
    None
}

/// Returns `MapleCharSet128::ALL` minus every ASCII byte in `bytes`.
#[inline]
pub fn charset_excluding_bytes(bytes: &[u8]) -> MapleCharSet128 {
    MapleCharSet128::ALL.difference(MapleCharSet128::from_bytes(bytes))
}

/// Computes the exact union `MapleCharSet128` of all ASCII characters appearing in a finite
/// literal allowlist (e.g. `("status", "info", "list")`).
pub fn charset_for_literal_allowlist(literals: &[String]) -> Option<MapleCharSet128> {
    if literals.is_empty() {
        return None;
    }
    let mut cs = MapleCharSet128::EMPTY;
    for lit in literals {
        cs = cs.union(MapleCharSet128::from_bytes(lit.as_bytes()));
    }
    (!cs.is_empty()).then_some(cs)
}
