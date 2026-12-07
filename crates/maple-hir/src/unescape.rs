//! Language-exact string, raw-string, and regex literal unescaping.
//!
//! All scanning operates on UTF-8 `char` boundaries and validates the complete
//! literal span so concatenated expressions like `"/a" + u + "/"` are rejected.

use std::iter::Peekable;
use std::str::Chars;

/// Returns `true` iff `raw` is one complete quoted string literal for `language`.
pub fn is_valid_string_literal(language: &str, raw: &str) -> bool {
    unescape_string(language, raw).is_some()
}

/// Unescapes a single string or raw-string literal according to `language`.
///
/// Returns `None` if `raw` does not form one complete quoted literal.
pub fn unescape_string(language: &str, raw: &str) -> Option<String> {
    let s = raw.trim();
    if s.is_empty() {
        return None;
    }
    match language {
        "python" => unescape_python(s),
        "rust" => unescape_rust(s),
        "go" => unescape_go(s),
        "csharp" => unescape_csharp(s),
        "kotlin" => unescape_kotlin(s),
        "swift" => unescape_swift(s),
        "php" | "php_only" => unescape_php(s),
        _ => unescape_c_like(s),
    }
}

/// Parses a regex literal into `(pattern, flags)` according to `language`.
pub fn parse_regex_literal(language: &str, raw: &str) -> Option<(String, String)> {
    let s = raw.trim();
    if s.len() < 2 {
        return None;
    }
    match language {
        "php" | "php_only" => parse_php_pcre(s),
        "javascript" | "typescript" | "ruby" => parse_slash_regex(s),
        _ => None,
    }
}

fn parse_slash_regex(s: &str) -> Option<(String, String)> {
    let mut chars = s.char_indices();
    if chars.next()?.1 != '/' {
        return None;
    }
    let (mut in_class, mut escaped, mut close_idx) = (false, false, None);
    for (idx, ch) in chars {
        if escaped {
            escaped = false;
        } else if ch == '\\' {
            escaped = true;
        } else if ch == '[' && !in_class {
            in_class = true;
        } else if ch == ']' && in_class {
            in_class = false;
        } else if ch == '/' && !in_class {
            close_idx = Some(idx);
            break;
        } else if matches!(ch, '\n' | '\r') {
            return None;
        }
    }
    let close = close_idx?;
    let flags = s.get(close + 1..)?;
    flags
        .chars()
        .all(|c| c.is_ascii_alphabetic())
        .then(|| (s[1..close].to_string(), flags.to_string()))
}

fn parse_php_pcre(s: &str) -> Option<(String, String)> {
    let mut chars = s.char_indices();
    let open = chars.next()?.1;
    let close_delim = match open {
        '/' | '#' | '~' | '%' | '@' | '!' | '|' | ';' => open,
        '(' => ')',
        '[' => ']',
        '{' => '}',
        '<' => '>',
        _ => return None,
    };
    let paired = open != close_delim;
    let (mut depth, mut escaped, mut close_idx) = (1usize, false, None);
    for (idx, ch) in chars {
        if escaped {
            escaped = false;
        } else if ch == '\\' {
            escaped = true;
        } else if paired && ch == open {
            depth += 1;
        } else if ch == close_delim {
            depth -= 1;
            if depth == 0 {
                close_idx = Some(idx);
                break;
            }
        }
    }
    let close = close_idx?;
    let flags = s.get(close + close_delim.len_utf8()..)?;
    flags
        .chars()
        .all(|c| {
            matches!(
                c,
                'i' | 'm' | 's' | 'x' | 'A' | 'D' | 'S' | 'U' | 'X' | 'J' | 'u'
            )
        })
        .then(|| (s[open.len_utf8()..close].to_string(), flags.to_string()))
}

fn unescape_python(s: &str) -> Option<String> {
    let (mut prefix_end, mut is_raw) = (0usize, false);
    for (idx, ch) in s.char_indices() {
        match ch {
            'r' | 'R' => {
                is_raw = true;
                prefix_end = idx + 1;
            }
            'b' | 'B' | 'u' | 'U' | 'f' | 'F' => prefix_end = idx + 1,
            _ => break,
        }
    }
    if prefix_end > 2 {
        return None;
    }
    let body = s.get(prefix_end..)?;
    for delim in ["\"\"\"", "'''", "\"", "'"] {
        if let Some(rest) = body.strip_prefix(delim) {
            let inner = scan_single_delimited(rest, delim, true)?;
            return Some(if is_raw {
                inner.to_string()
            } else {
                unescape_escapes(inner, true, false)
            });
        }
    }
    None
}

fn unescape_rust(s: &str) -> Option<String> {
    if let Some(raw_rest) = s
        .strip_prefix("br")
        .or_else(|| s.strip_prefix("cr"))
        .or_else(|| s.strip_prefix('r'))
        && (raw_rest.starts_with('#') || raw_rest.starts_with('"'))
    {
        return scan_hash_delimited(raw_rest);
    }
    let body = s
        .strip_prefix('b')
        .or_else(|| s.strip_prefix('c'))
        .unwrap_or(s);
    for delim in ["\"", "'"] {
        if let Some(rest) = body.strip_prefix(delim) {
            return Some(unescape_escapes(
                scan_single_delimited(rest, delim, true)?,
                false,
                true,
            ));
        }
    }
    None
}

fn unescape_go(s: &str) -> Option<String> {
    if let Some(rest) = s.strip_prefix('`') {
        return Some(scan_single_delimited(rest, "`", false)?.replace('\r', ""));
    }
    for delim in ["\"", "'"] {
        if let Some(rest) = s.strip_prefix(delim) {
            return Some(unescape_escapes(
                scan_single_delimited(rest, delim, true)?,
                true,
                false,
            ));
        }
    }
    None
}

fn unescape_csharp(s: &str) -> Option<String> {
    if let Some(rest) = s
        .strip_prefix("$@")
        .or_else(|| s.strip_prefix("@$"))
        .or_else(|| s.strip_prefix('@'))
    {
        return scan_doubled_quote(rest.strip_prefix('"')?, '"');
    }
    let rest = s.strip_prefix('$').unwrap_or(s);
    let qn = rest.chars().take_while(|&c| c == '"').count();
    if qn >= 3 {
        return Some(scan_single_delimited(rest.get(qn..)?, rest.get(..qn)?, false)?.to_string());
    }
    unescape_c_like(rest)
}

fn unescape_kotlin(s: &str) -> Option<String> {
    if let Some(rest) = s.strip_prefix("\"\"\"") {
        return Some(scan_single_delimited(rest, "\"\"\"", false)?.to_string());
    }
    unescape_c_like(s)
}

fn unescape_swift(s: &str) -> Option<String> {
    if s.starts_with('#') {
        let hashes = s.chars().take_while(|&c| c == '#').count();
        if let Some(after) = s.get(hashes..)?.strip_prefix("\"\"\"") {
            let closing = format!("\"\"\"{}", "#".repeat(hashes));
            return Some(scan_single_delimited(after, &closing, false)?.to_string());
        }
        return scan_hash_delimited(s);
    }
    if let Some(rest) = s.strip_prefix("\"\"\"") {
        return Some(unescape_escapes(
            scan_single_delimited(rest, "\"\"\"", true)?,
            false,
            false,
        ));
    }
    unescape_c_like(s)
}

fn unescape_php(s: &str) -> Option<String> {
    let s = s
        .strip_prefix('b')
        .or_else(|| s.strip_prefix('B'))
        .unwrap_or(s);
    if let Some(rest) = s.strip_prefix('\'') {
        let inner = scan_single_delimited(rest, "'", true)?;
        let (mut out, mut chars) = (String::with_capacity(inner.len()), inner.chars().peekable());
        while let Some(c) = chars.next() {
            if c == '\\' && matches!(chars.peek(), Some('\\' | '\'')) {
                out.push(chars.next().unwrap());
            } else {
                out.push(c);
            }
        }
        return Some(out);
    }
    let rest = s.strip_prefix('"')?;
    Some(unescape_escapes(
        scan_single_delimited(rest, "\"", true)?,
        true,
        false,
    ))
}

fn unescape_c_like(s: &str) -> Option<String> {
    if let Some(r_body) = s.strip_prefix("R\"").or_else(|| s.strip_prefix("u8R\"")) {
        let paren = r_body.find('(')?;
        let closing = format!("){}\"", r_body.get(..paren)?);
        return Some(scan_single_delimited(r_body.get(paren + 1..)?, &closing, false)?.to_string());
    }
    let body = s
        .strip_prefix("u8")
        .or_else(|| s.strip_prefix(['L', 'u', 'U']))
        .unwrap_or(s);
    for delim in ["\"\"\"", "\"", "'", "`"] {
        if let Some(rest) = body.strip_prefix(delim) {
            return Some(unescape_escapes(
                scan_single_delimited(rest, delim, true)?,
                true,
                false,
            ));
        }
    }
    None
}

fn scan_single_delimited<'a>(
    after_open: &'a str,
    closing: &str,
    backslash: bool,
) -> Option<&'a str> {
    let mut iter = after_open.char_indices();
    while let Some((idx, ch)) = iter.next() {
        if backslash && ch == '\\' {
            let _ = iter.next();
            continue;
        }
        if let Some(rest) = after_open.get(idx..)
            && rest.starts_with(closing)
        {
            return (rest.len() == closing.len()).then(|| &after_open[..idx]);
        }
    }
    None
}

fn scan_hash_delimited(s: &str) -> Option<String> {
    let hashes = s.chars().take_while(|&c| c == '#').count();
    let after_open = s.get(hashes..)?.strip_prefix('"')?;
    let closing = format!("\"{}", "#".repeat(hashes));
    Some(scan_single_delimited(after_open, &closing, false)?.to_string())
}

fn scan_doubled_quote(after_open: &str, quote: char) -> Option<String> {
    let (mut out, mut chars) = (
        String::with_capacity(after_open.len()),
        after_open.char_indices().peekable(),
    );
    while let Some((idx, ch)) = chars.next() {
        if ch == quote {
            if chars.peek().is_some_and(|&(_, next)| next == quote) {
                chars.next();
                out.push(quote);
            } else {
                return (idx + ch.len_utf8() == after_open.len()).then_some(out);
            }
        } else {
            out.push(ch);
        }
    }
    None
}

fn unescape_escapes(inner: &str, allow_octal: bool, rust_line_cont: bool) -> String {
    let (mut out, mut chars) = (String::with_capacity(inner.len()), inner.chars().peekable());
    while let Some(ch) = chars.next() {
        if ch != '\\' {
            out.push(ch);
            continue;
        }
        match chars.next() {
            Some('n') => out.push('\n'),
            Some('r') => out.push('\r'),
            Some('t') => out.push('\t'),
            Some('b') => out.push('\u{0008}'),
            Some('f') => out.push('\u{000C}'),
            Some('v') => out.push('\u{000B}'),
            Some('a') => out.push('\u{0007}'),
            Some('e') => out.push('\u{001B}'),
            Some(c @ ('\\' | '\'' | '"' | '`' | '$')) => out.push(c),
            Some('x') => push_hex(&mut chars, 2, &mut out),
            Some('u') => push_unicode(&mut chars, &mut out),
            Some('U') => push_hex(&mut chars, 8, &mut out),
            Some('\n') if rust_line_cont => {
                while chars
                    .peek()
                    .is_some_and(|c| matches!(c, ' ' | '\t' | '\n' | '\r'))
                {
                    chars.next();
                }
            }
            Some('\n') => {}
            Some('\r') => {
                if chars.peek() == Some(&'\n') {
                    chars.next();
                }
            }
            Some(d @ '0'..='7') if allow_octal => {
                let mut val = (d as u32) - ('0' as u32);
                for _ in 0..2 {
                    if let Some(&nd @ '0'..='7') = chars.peek() {
                        chars.next();
                        val = val * 8 + ((nd as u32) - ('0' as u32));
                    } else {
                        break;
                    }
                }
                if let Some(decoded) = char::from_u32(val) {
                    out.push(decoded);
                }
            }
            Some('0') => out.push('\0'),
            Some(other) => {
                out.push('\\');
                out.push(other);
            }
            None => out.push('\\'),
        }
    }
    out
}

fn push_hex(chars: &mut Peekable<Chars<'_>>, count: usize, out: &mut String) {
    let mut hex = String::with_capacity(count);
    for _ in 0..count {
        if chars.peek().is_some_and(|c| c.is_ascii_hexdigit()) {
            hex.push(chars.next().unwrap());
        } else {
            break;
        }
    }
    if hex.len() == count
        && let Ok(code) = u32::from_str_radix(&hex, 16)
        && let Some(c) = char::from_u32(code)
    {
        out.push(c);
    }
}

fn push_unicode(chars: &mut Peekable<Chars<'_>>, out: &mut String) {
    if chars.peek() == Some(&'{') {
        chars.next();
        let mut hex = String::new();
        for c in chars.by_ref() {
            if c == '}' {
                break;
            }
            if c.is_ascii_hexdigit() {
                hex.push(c);
            }
        }
        if let Ok(code) = u32::from_str_radix(&hex, 16)
            && let Some(c) = char::from_u32(code)
        {
            out.push(c);
        }
    } else {
        push_hex(chars, 4, out);
    }
}
