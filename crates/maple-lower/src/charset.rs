//! Zero-dependency regex-to-`MapleCharSet128` compiler and sanitizer alphabet catalog.
//!
//! Compiles anchored whitelisting regular expressions, substring removals, character-strip
//! regexes, literal allowlists, and standard-library encoders/validators into exact 128-bit
//! ASCII character sets (`MapleCharSet128`) for Plane 1 of the Maple-3D abstract VM.
//!
//! All compilers are strictly **conservative (sound over-approximations)**: if a pattern
//! contains wildcards (`.`), unsupported Unicode properties, or syntax errors, compilation
//! returns `None` rather than falsely narrowing attacker-controllable characters.

use maple_abi::{
    HAZ_CMDI, HAZ_CODEI, HAZ_HEADER, HAZ_LDAPI, HAZ_LOGI, HAZ_PATH, HAZ_REDIRECT, HAZ_SQLI,
    HAZ_SSRF, HAZ_SSTI, HAZ_XPATHI, HAZ_XSS, MapleCharSet128,
};

/// Folds ASCII letters in `cs` so every lowercase letter also sets its uppercase bit and vice versa.
#[inline]
fn fold_ascii_case(mut cs: MapleCharSet128) -> MapleCharSet128 {
    let mut b = b'a';
    while b <= b'z' {
        let upper = b - 32;
        if cs.contains_byte(b) || cs.contains_byte(upper) {
            cs = cs.with_byte(b).with_byte(upper);
        }
        b += 1;
    }
    cs
}

/// Strips optional JS/Ruby `/pattern/flags` delimiters and extracts whether case-insensitive
/// mode (`i`) was specified in trailing flags.
fn strip_regex_delimiters(pattern: &str) -> (&str, bool) {
    let trimmed = pattern.trim();
    if let Some(rest) = trimmed.strip_prefix('/')
        && let Some(last_slash) = rest.rfind('/')
    {
        let body = &rest[..last_slash];
        let flags = &rest[last_slash + 1..];
        if !body.is_empty()
            && flags
                .bytes()
                .all(|b| matches!(b, b'i' | b'm' | b's' | b'u' | b'g' | b'x' | b'a' | b'd'))
        {
            let ci = flags.as_bytes().contains(&b'i');
            return (body, ci);
        }
    }
    (trimmed, false)
}

/// Parses an anchored/whitelisting regex pattern into the exact [`MapleCharSet128`] of ASCII
/// characters that any matching string can contain.
///
/// Handles optional `^`/`\A`, `$`/`\z`/`\Z`, inline `(?i)` flags, `/.../i` delimiters,
/// character classes `[a-zA-Z0-9_.#%\-]`, negated classes `[^'"<>]`, POSIX classes (`[:alnum:]`),
/// shorthand escapes (`\d`, `\w`, `\s`, `\D`, `\W`, `\S`), escaped literals (`\.`, `\-`, `\/`,
/// `\r`, `\n`, `\t`, `\xHH`), groups `(?:...)`/`(...)`, lookaround assertions, alternations
/// `(asc|desc|name|created)`, and quantifiers (`*`, `+`, `?`, `{m,n}`).
///
/// Returns `None` if the pattern contains an unescaped `.` wildcard, unsupported constructs,
/// syntax errors, or evaluates to an unconstrained (`ALL`) or empty charset.
pub fn compile_regex_charset(pattern: &str) -> Option<MapleCharSet128> {
    let (body, mut case_insensitive) = strip_regex_delimiters(pattern);
    let bytes = body.as_bytes();
    if bytes.is_empty() {
        return None;
    }

    let mut acc = MapleCharSet128::EMPTY;
    let mut i = 0usize;
    let mut paren_depth: usize = 0;
    let mut flag_stack: Vec<bool> = Vec::new();
    let mut saw_content = false;

    while i < bytes.len() {
        let b = bytes[i];
        match b {
            // Anchors & alternation separator consume no characters
            b'^' | b'$' | b'|' => {
                i += 1;
            }
            // Unescaped wildcard `.` matches virtually any byte -> conservative None
            b'.' => return None,
            // Quantifiers (*, +, ?, *?, +?, ??)
            b'*' | b'+' | b'?' => {
                i += 1;
                if i < bytes.len() && matches!(bytes[i], b'?' | b'+') {
                    i += 1;
                }
            }
            // Bounded quantifier `{m}`, `{m,}`, `{m,n}` (otherwise literal `{`)
            b'{' => {
                if let Some(next_i) = parse_quantifier_brace(bytes, i) {
                    i = next_i;
                    if i < bytes.len() && matches!(bytes[i], b'?' | b'+') {
                        i += 1;
                    }
                } else {
                    acc = acc.with_byte(b'{');
                    saw_content = true;
                    i += 1;
                }
            }
            // Grouping, inline flags, lookarounds
            b'(' => {
                if i + 1 < bytes.len() && bytes[i + 1] == b'?' {
                    // Check lookahead / lookbehind: `(?=`, `(?!`, `(?<=`, `(?<!`
                    let is_lookaround = (i + 2 < bytes.len()
                        && matches!(bytes[i + 2], b'=' | b'!'))
                        || (i + 3 < bytes.len()
                            && bytes[i + 2] == b'<'
                            && matches!(bytes[i + 3], b'=' | b'!'));
                    if is_lookaround {
                        i = skip_balanced_group(bytes, i)?;
                        continue;
                    }
                    // Non-capturing `(?:...)`
                    if i + 2 < bytes.len() && bytes[i + 2] == b':' {
                        flag_stack.push(case_insensitive);
                        paren_depth += 1;
                        i += 3;
                        continue;
                    }
                    // Named group `(?P<name>...)` or `(?<name>...)`
                    if i + 2 < bytes.len()
                        && (bytes[i + 2] == b'<'
                            || (bytes[i + 2] == b'P'
                                && i + 3 < bytes.len()
                                && bytes[i + 3] == b'<'))
                    {
                        let mut k = i + 2;
                        while k < bytes.len() && bytes[k] != b'>' {
                            k += 1;
                        }
                        if k >= bytes.len() {
                            return None;
                        }
                        flag_stack.push(case_insensitive);
                        paren_depth += 1;
                        i = k + 1;
                        continue;
                    }
                    // Inline flags `(?i)`, `(?ims)`, `(?i:...)`, `(?-i)`
                    let mut k = i + 2;
                    let mut neg_flag = false;
                    let mut new_ci = case_insensitive;
                    let mut valid_flags = false;
                    while k < bytes.len() {
                        match bytes[k] {
                            b'-' => {
                                neg_flag = true;
                                k += 1;
                            }
                            b'i' => {
                                new_ci = !neg_flag;
                                valid_flags = true;
                                k += 1;
                            }
                            b'm' | b's' | b'u' | b'a' | b'x' | b'L' => {
                                valid_flags = true;
                                k += 1;
                            }
                            b')' => {
                                if !valid_flags {
                                    return None;
                                }
                                case_insensitive = new_ci;
                                i = k + 1;
                                break;
                            }
                            b':' => {
                                if !valid_flags {
                                    return None;
                                }
                                flag_stack.push(case_insensitive);
                                case_insensitive = new_ci;
                                paren_depth += 1;
                                i = k + 1;
                                break;
                            }
                            _ => return None,
                        }
                    }
                    if k >= bytes.len() {
                        return None;
                    }
                    continue;
                }
                flag_stack.push(case_insensitive);
                paren_depth += 1;
                i += 1;
            }
            b')' => {
                if paren_depth == 0 {
                    return None;
                }
                paren_depth -= 1;
                if let Some(prev_ci) = flag_stack.pop() {
                    case_insensitive = prev_ci;
                }
                i += 1;
            }
            // Character class `[...]`
            b'[' => {
                let (cls, next_i) = parse_char_class(bytes, i, case_insensitive)?;
                acc = acc.union(cls);
                saw_content = true;
                i = next_i;
            }
            // Escape sequences `\d`, `\w`, `\s`, `\A`, `\z`, `\.`, `\xHH`, etc.
            b'\\' => {
                if i + 1 >= bytes.len() {
                    return None;
                }
                let esc = bytes[i + 1];
                match esc {
                    // Zero-width anchors & word boundaries
                    b'A' | b'Z' | b'z' | b'b' | b'B' => {
                        i += 2;
                    }
                    // Backreferences `\1`..`\9` only match a subset of earlier atoms
                    b'1'..=b'9' => {
                        i += 2;
                    }
                    // Unicode property escapes `\p{...}` (ASCII subset for MapleCharSet128)
                    b'p' => {
                        let (ucs, next_i) = parse_unicode_property_escape(bytes, i)?;
                        acc = acc.union(ucs);
                        saw_content = true;
                        i = next_i;
                    }
                    b'P' | b'u' | b'U' => return None,
                    b'd' => {
                        acc = acc.union(MapleCharSet128::digits());
                        saw_content = true;
                        i += 2;
                    }
                    b'D' => {
                        acc = acc.union(MapleCharSet128::ALL.difference(MapleCharSet128::digits()));
                        saw_content = true;
                        i += 2;
                    }
                    b'w' => {
                        acc = acc.union(MapleCharSet128::word());
                        saw_content = true;
                        i += 2;
                    }
                    b'W' => {
                        acc = acc.union(MapleCharSet128::ALL.difference(MapleCharSet128::word()));
                        saw_content = true;
                        i += 2;
                    }
                    b's' => {
                        acc = acc.union(MapleCharSet128::whitespace());
                        saw_content = true;
                        i += 2;
                    }
                    b'S' => {
                        acc = acc
                            .union(MapleCharSet128::ALL.difference(MapleCharSet128::whitespace()));
                        saw_content = true;
                        i += 2;
                    }
                    _ => {
                        let (lit, next_i) = parse_escaped_byte(bytes, i)?;
                        if let Some(ch) = lit {
                            let mut cset = MapleCharSet128::EMPTY.with_byte(ch);
                            if case_insensitive {
                                cset = fold_ascii_case(cset);
                            }
                            acc = acc.union(cset);
                            saw_content = true;
                        }
                        i = next_i;
                    }
                }
            }
            // Literal ASCII byte
            _ => {
                if b < 128 {
                    let mut cset = MapleCharSet128::EMPTY.with_byte(b);
                    if case_insensitive {
                        cset = fold_ascii_case(cset);
                    }
                    acc = acc.union(cset);
                    saw_content = true;
                }
                i += 1;
            }
        }
    }

    if paren_depth != 0 || !saw_content || acc.is_empty() || acc == MapleCharSet128::ALL {
        return None;
    }

    Some(acc)
}

/// Returns `true` if the byte at `idx` in `bytes` is preceded by an odd number of `\` bytes.
#[inline]
fn is_escaped_at(bytes: &[u8], idx: usize) -> bool {
    let mut bs = 0usize;
    let mut k = idx;
    while k > 0 && bytes[k - 1] == b'\\' {
        bs += 1;
        k -= 1;
    }
    (bs & 1) == 1
}

/// Compiles a regex pattern with explicit start/end anchoring requirements.
///
/// - For `re.fullmatch` / `String.matches`: `(false, false)` (implicitly full-string).
/// - For `re.match`: `(false, true)` (implicitly anchored at start; must be anchored at end).
/// - For `re.search` / `regexp.MatchString` / `RegExp.test` / `=~`: `(true, true)`.
pub fn compile_anchored_regex_charset(
    pattern: &str,
    require_start: bool,
    require_end: bool,
) -> Option<MapleCharSet128> {
    let (body, _) = strip_regex_delimiters(pattern);
    // Strip leading inline flags like `(?i)` when inspecting start anchor.
    let mut start_check = body;
    while start_check.starts_with("(?") {
        if let Some(close) = start_check.find(')') {
            let inner = &start_check[2..close];
            if !inner.is_empty()
                && inner
                    .bytes()
                    .all(|b| matches!(b, b'i' | b'm' | b's' | b'u' | b'a' | b'x' | b'-'))
            {
                start_check = &start_check[close + 1..];
                continue;
            }
        }
        break;
    }
    let has_start = start_check.starts_with('^') || start_check.starts_with("\\A");
    let b = body.as_bytes();
    let has_end = (!b.is_empty() && b[b.len() - 1] == b'$' && !is_escaped_at(b, b.len() - 1))
        || (b.len() >= 2 && matches!(b[b.len() - 1], b'z' | b'Z') && is_escaped_at(b, b.len() - 1));

    if (require_start && !has_start) || (require_end && !has_end) {
        return None;
    }
    compile_regex_charset(pattern)
}

/// Parses a bounded quantifier `{m}`, `{m,}`, `{m,n}` starting at `start` (`bytes[start] == b'{'`).
/// Returns the index immediately after `}` if valid, or `None` if this is a literal `{`.
fn parse_quantifier_brace(bytes: &[u8], start: usize) -> Option<usize> {
    let mut k = start + 1;
    let mut saw_first = false;
    while k < bytes.len() && bytes[k].is_ascii_digit() {
        saw_first = true;
        k += 1;
    }
    if !saw_first || k >= bytes.len() {
        return None;
    }
    if bytes[k] == b'}' {
        return Some(k + 1);
    }
    if bytes[k] == b',' {
        k += 1;
        while k < bytes.len() && bytes[k].is_ascii_digit() {
            k += 1;
        }
        if k < bytes.len() && bytes[k] == b'}' {
            return Some(k + 1);
        }
    }
    None
}

/// Skips a balanced `(...)` group starting at `start` (`bytes[start] == b'('`), respecting
/// escapes and `[...]` character classes.
fn skip_balanced_group(bytes: &[u8], start: usize) -> Option<usize> {
    let mut k = start + 1;
    let mut depth = 1usize;
    let mut in_class = false;
    while k < bytes.len() && depth > 0 {
        match bytes[k] {
            b'\\' => {
                k += 2;
            }
            b'[' if !in_class => {
                in_class = true;
                k += 1;
            }
            b']' if in_class => {
                in_class = false;
                k += 1;
            }
            b'(' if !in_class => {
                depth += 1;
                k += 1;
            }
            b')' if !in_class => {
                depth -= 1;
                k += 1;
            }
            _ => {
                k += 1;
            }
        }
    }
    if depth == 0 { Some(k) } else { None }
}

/// Parses a Unicode property escape `\p{...}` starting at `pos` (`bytes[pos] == b'\\'`),
/// returning its exact ASCII 0..127 projection (`MapleCharSet128`) and the next index.
///
/// Non-ASCII code points (>= 128) cannot match any ASCII breakout metacharacter, so mapping
/// `\p{L}` -> `[A-Za-z]` and `\p{N}` -> `[0-9]` is 100% sound for ASCII breakout analysis.
fn parse_unicode_property_escape(bytes: &[u8], pos: usize) -> Option<(MapleCharSet128, usize)> {
    if pos + 3 >= bytes.len()
        || bytes[pos] != b'\\'
        || bytes[pos + 1] != b'p'
        || bytes[pos + 2] != b'{'
    {
        return None;
    }
    let close = bytes[pos + 3..]
        .iter()
        .position(|&b| b == b'}')
        .map(|off| pos + 3 + off)?;
    let prop = std::str::from_utf8(&bytes[pos + 3..close]).ok()?.trim();
    let cs = match prop {
        "L" | "Letter" | "LC" | "Cased_Letter" => MapleCharSet128::alpha(),
        "Lu" | "Uppercase_Letter" => MapleCharSet128::from_range(b'A', b'Z'),
        "Ll" | "Lowercase_Letter" => MapleCharSet128::from_range(b'a', b'z'),
        "N" | "Number" | "Nd" | "Decimal_Number" => MapleCharSet128::digits(),
        "ASCII_Hex_Digit" | "Hex_Digit" => MapleCharSet128::digits()
            .union(MapleCharSet128::from_range(b'A', b'F'))
            .union(MapleCharSet128::from_range(b'a', b'f')),
        _ => return None,
    };
    Some((cs, close + 1))
}

/// Parses a single escape sequence starting at `pos` (`bytes[pos] == b'\\'`).
/// Returns `(Option<ascii_byte>, next_index)`.
fn parse_escaped_byte(bytes: &[u8], pos: usize) -> Option<(Option<u8>, usize)> {
    if pos + 1 >= bytes.len() {
        return None;
    }
    let esc = bytes[pos + 1];
    match esc {
        b'n' => Some((Some(b'\n'), pos + 2)),
        b'r' => Some((Some(b'\r'), pos + 2)),
        b't' => Some((Some(b'\t'), pos + 2)),
        b'f' => Some((Some(0x0c), pos + 2)),
        b'v' => Some((Some(0x0b), pos + 2)),
        b'0' => Some((Some(0), pos + 2)),
        b'x' => {
            if pos + 3 < bytes.len()
                && let Ok(s) = std::str::from_utf8(&bytes[pos + 2..pos + 4])
                && let Ok(val) = u8::from_str_radix(s, 16)
            {
                let ascii = (val < 128).then_some(val);
                return Some((ascii, pos + 4));
            }
            None
        }
        other => {
            let ascii = (other < 128).then_some(other);
            Some((ascii, pos + 2))
        }
    }
}

/// Parses a character class `[...]` or `[^...]` starting at `start` (`bytes[start] == b'['`).
fn parse_char_class(
    bytes: &[u8],
    start: usize,
    case_insensitive: bool,
) -> Option<(MapleCharSet128, usize)> {
    let mut k = start + 1;
    if k >= bytes.len() {
        return None;
    }
    let negated = if bytes[k] == b'^' {
        k += 1;
        true
    } else {
        false
    };

    let mut inner = MapleCharSet128::EMPTY;
    let mut first = true;
    let mut prev_single: Option<u8> = None;

    while k < bytes.len() {
        let b = bytes[k];
        if b == b']' && !first {
            if case_insensitive {
                inner = fold_ascii_case(inner);
            }
            let out = if negated {
                MapleCharSet128::ALL.difference(inner)
            } else {
                inner
            };
            return Some((out, k + 1));
        }
        first = false;

        // POSIX class `[:alnum:]`, `[:alpha:]`, etc.
        if b == b'['
            && k + 1 < bytes.len()
            && bytes[k + 1] == b':'
            && let Some((posix_cs, next_k)) = parse_posix_class(bytes, k)
        {
            inner = inner.union(posix_cs);
            prev_single = None;
            k = next_k;
            continue;
        }

        // Character range `a-z`
        if b == b'-'
            && let Some(range_start) = prev_single
            && k + 1 < bytes.len()
            && bytes[k + 1] != b']'
        {
            let (end_opt, next_k) = parse_class_atom(bytes, k + 1)?;
            if let Some(range_end) = end_opt {
                if range_start <= range_end {
                    inner = inner.union(MapleCharSet128::from_range(range_start, range_end));
                } else {
                    inner = inner.with_byte(b'-').with_byte(range_end);
                }
                prev_single = None;
                k = next_k;
                continue;
            }
            // Next atom was a shorthand like `\d`; treat `-` as literal.
            inner = inner.with_byte(b'-');
            prev_single = None;
            k += 1;
            continue;
        }

        // Escape inside `[...]`
        if b == b'\\' {
            if k + 1 >= bytes.len() {
                return None;
            }
            match bytes[k + 1] {
                b'p' => {
                    let (ucs, next_k) = parse_unicode_property_escape(bytes, k)?;
                    inner = inner.union(ucs);
                    prev_single = None;
                    k = next_k;
                }
                b'd' => {
                    inner = inner.union(MapleCharSet128::digits());
                    prev_single = None;
                    k += 2;
                }
                b'D' => {
                    inner = inner.union(MapleCharSet128::ALL.difference(MapleCharSet128::digits()));
                    prev_single = None;
                    k += 2;
                }
                b'w' => {
                    inner = inner.union(MapleCharSet128::word());
                    prev_single = None;
                    k += 2;
                }
                b'W' => {
                    inner = inner.union(MapleCharSet128::ALL.difference(MapleCharSet128::word()));
                    prev_single = None;
                    k += 2;
                }
                b's' => {
                    inner = inner.union(MapleCharSet128::whitespace());
                    prev_single = None;
                    k += 2;
                }
                b'S' => {
                    inner =
                        inner.union(MapleCharSet128::ALL.difference(MapleCharSet128::whitespace()));
                    prev_single = None;
                    k += 2;
                }
                b'P' | b'u' | b'U' => return None,
                _ => {
                    let (lit, next_k) = parse_escaped_byte(bytes, k)?;
                    if let Some(ch) = lit {
                        inner = inner.with_byte(ch);
                        prev_single = Some(ch);
                    } else {
                        prev_single = None;
                    }
                    k = next_k;
                }
            }
            continue;
        }

        if b < 128 {
            inner = inner.with_byte(b);
            prev_single = Some(b);
        } else {
            prev_single = None;
        }
        k += 1;
    }

    // Unclosed `[`
    None
}

fn parse_class_atom(bytes: &[u8], pos: usize) -> Option<(Option<u8>, usize)> {
    if pos >= bytes.len() {
        return None;
    }
    if bytes[pos] == b'\\' {
        if pos + 1 >= bytes.len() {
            return None;
        }
        if matches!(bytes[pos + 1], b'd' | b'D' | b'w' | b'W' | b's' | b'S') {
            return Some((None, pos));
        }
        return parse_escaped_byte(bytes, pos);
    }
    let b = bytes[pos];
    Some(((b < 128).then_some(b), pos + 1))
}

fn parse_posix_class(bytes: &[u8], pos: usize) -> Option<(MapleCharSet128, usize)> {
    let rest = std::str::from_utf8(&bytes[pos..]).ok()?;
    let end = rest.find(":]")?;
    let name = &rest[2..end];
    let cs = match name {
        "alnum" => MapleCharSet128::alnum(),
        "alpha" => MapleCharSet128::alpha(),
        "digit" => MapleCharSet128::digits(),
        "xdigit" => MapleCharSet128::hex(),
        "space" => MapleCharSet128::whitespace(),
        "blank" => MapleCharSet128::from_bytes(b" \t"),
        "lower" => MapleCharSet128::from_range(b'a', b'z'),
        "upper" => MapleCharSet128::from_range(b'A', b'Z'),
        "word" => MapleCharSet128::word(),
        "ascii" => MapleCharSet128::ALL,
        _ => return None,
    };
    Some((cs, pos + end + 2))
}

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

/// Unescapes standard string-literal escape sequences (`\r`, `\n`, `\t`, `\\`, `\'`, `\"`).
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
                b'0' => {
                    out.push(0);
                    i += 2;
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

/// Computes the surviving `MapleCharSet128` after removing or rejecting a literal substring `needle`.
///
/// Examples:
/// - `".replace(\"'\", \"\")"` -> `ALL \ { '\'' }`
/// - `".replace(\"\\r\", \"\")"` -> `ALL \ { '\r' }`
/// - `".replace(\"\\n\", \"\")"` -> `ALL \ { '\n' }`
/// - `"if '../' in x: return"` / `".replace(\"../\", \"\")"` -> `ALL \ { '/', '\\' }`
pub fn charset_for_removed_substring(needle: &str) -> Option<MapleCharSet128> {
    if needle.is_empty() {
        return None;
    }
    let unesc = unescape_literal_bytes(needle);
    if unesc.len() == 1 && unesc[0] < 128 {
        return Some(MapleCharSet128::ALL.difference(MapleCharSet128::EMPTY.with_byte(unesc[0])));
    }
    if needle.contains("..") {
        return Some(MapleCharSet128::ALL.difference(MapleCharSet128::from_bytes(b"/\\")));
    }
    if unesc == b"\r\n" {
        return Some(MapleCharSet128::ALL.difference(MapleCharSet128::from_bytes(b"\r\n")));
    }
    None
}

/// Computes the surviving `MapleCharSet128` after stripping every match of a character-class
/// regex `pattern` (e.g., `re.sub(r"[^a-zA-Z0-9_-]", "", x)` -> `alnum | '_' | '-'`, or
/// `x.replaceAll("[\\r\\n]", "")` -> `ALL \ { '\r', '\n' }`).
pub fn charset_for_regex_strip(pattern: &str) -> Option<MapleCharSet128> {
    let (body, ci) = strip_regex_delimiters(pattern);
    let trimmed = body.trim_end_matches(['+', '*']);
    if trimmed.starts_with('[') && trimmed.ends_with(']') {
        let bytes = trimmed.as_bytes();
        let (removed, next_i) = parse_char_class(bytes, 0, ci)?;
        if next_i == bytes.len() {
            let remaining = MapleCharSet128::ALL.difference(removed);
            if !remaining.is_empty() && remaining != MapleCharSet128::ALL {
                return Some(remaining);
            }
        }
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

/// Maps a standard-library sanitizer, encoder, or validator name (lowercased) to the exact
/// `MapleCharSet128` of ASCII bytes its output (or accepted input) can contain.
pub fn charset_for_builtin_sanitizer(callee_lower: &str) -> Option<MapleCharSet128> {
    let leaf = callee_lower
        .rsplit(['.', ':', '>'])
        .next()
        .unwrap_or(callee_lower);

    // HTML entity escaping & HTML framework sanitizers
    if matches!(
        callee_lower,
        "html.escape"
            | "html.escapestring"
            | "template.htmlescapestring"
            | "cgi.escapehtml"
            | "cgi.escape"
            | "htmlutils.htmlescape"
            | "stringescapeutils.escapehtml4"
            | "stringescapeutils.escapehtml"
            | "markupsafe.escape"
            | "erb::util.html_escape"
            | "bleach.clean"
            | "dompurify.sanitize"
            | "ammonia::clean"
            | "nh3::clean"
            | "strip_tags"
            | "xss_clean"
    ) || matches!(
        leaf,
        "escapehtml"
            | "escape_html"
            | "htmlescapestring"
            | "htmlspecialchars"
            | "htmlentities"
            | "htmlescape"
            | "escapehtml4"
            | "encodeforhtml"
            | "encodeforhtmlattribute"
            | "sanitizehtml"
            | "sanitize_html"
            | "conditional_escape"
    ) || (leaf == "escapestring" && callee_lower.contains("html"))
    {
        return Some(MapleCharSet128::after_html_escape());
    }

    // SQL quote/backslash escaping (strips `'`, `\`, `\0`, leaving whitespace/operators intact)
    if matches!(
        leaf,
        "mysqli_real_escape_string"
            | "mysql_real_escape_string"
            | "pg_escape_string"
            | "escape_sql"
            | "sql_escape"
            | "sqlescape"
            | "addslashes"
    ) || (matches!(leaf, "escape_string" | "escapestring")
        && (callee_lower.contains("sql")
            || callee_lower.contains("db")
            || callee_lower.contains("conn")
            || callee_lower.contains("pg")
            || callee_lower.contains("mysql")
            || callee_lower.contains("cursor")))
    {
        return Some(MapleCharSet128::after_sql_escape());
    }

    // External C/npm DB-driver SQL identifier-quoting primitives (`pg_escape_identifier`,
    // `quote_ident`, `mysql2` `escapeId`, `pg` `escapeIdentifier`)
    if matches!(
        leaf,
        "pg_escape_identifier" | "quote_ident" | "escapeid" | "escapeidentifier"
    ) {
        return Some(MapleCharSet128::alnum().with_byte(b'_'));
    }

    // Path / filename sanitizers
    if callee_lower == "secure_filename" || leaf == "secure_filename" {
        return Some(MapleCharSet128::alnum().union(MapleCharSet128::from_bytes(b"_-")));
    }
    // POSIX / Win32 `basename(path)`: strips directory separators `/` and `\` and NUL byte.
    if matches!(
        callee_lower,
        "basename" | "path.basename" | "os.path.basename" | "filepath.base" | "file.basename"
    ) || leaf == "basename"
    {
        return Some(MapleCharSet128::ALL.difference(MapleCharSet128::from_bytes(b"/\\\0")));
    }

    // RFC 3986 percent/URL encoding
    if matches!(
        callee_lower,
        "urllib.parse.quote"
            | "urllib.parse.quote_plus"
            | "urlencoder.encode"
            | "url.queryescape"
            | "url.pathescape"
    ) || matches!(
        leaf,
        "urlencode"
            | "rawurlencode"
            | "quote"
            | "quote_plus"
            | "encodeuricomponent"
            | "queryescape"
            | "pathescape"
    ) {
        // Avoid matching `shlex.quote` / `pipes.quote` (which keep single quotes)
        if leaf == "quote"
            && (callee_lower.contains("shlex")
                || callee_lower.contains("pipes")
                || callee_lower.contains("sql"))
        {
            return None;
        }
        return Some(MapleCharSet128::urlencoded_alphabet());
    }

    // Standard / URL-safe Base64 encoding
    if matches!(
        leaf,
        "b64encode" | "encodebase64" | "base64_encode" | "encodetostring" | "btoa"
    ) && (leaf != "encodetostring"
        || callee_lower.contains("base64")
        || callee_lower.contains("enc"))
    {
        return Some(MapleCharSet128::base64_alphabet());
    }

    // Numeric parsers and predicates
    if matches!(
        callee_lower,
        "int"
            | "float"
            | "integer.parseint"
            | "long.parselong"
            | "double.parsedouble"
            | "strconv.atoi"
            | "strconv.parseint"
            | "strconv.parseuint"
            | "strconv.parsefloat"
            | "int32.parse"
            | "int64.parse"
            | "int.parse"
    ) || matches!(
        leaf,
        "parseint"
            | "parsefloat"
            | "parselong"
            | "parsedouble"
            | "atoi"
            | "atol"
            | "strtol"
            | "strtod"
            | "strtoul"
            | "intval"
            | "floatval"
            | "to_i"
            | "to_f"
            | "toint"
            | "tolong"
            | "todouble"
            | "isdigit"
            | "isnumeric"
            | "isdecimal"
            | "is_numeric"
    ) {
        return Some(MapleCharSet128::digits().with_byte(b'-').with_byte(b'.'));
    }

    // Alphanumeric / alphabetic predicates
    if matches!(
        leaf,
        "isalnum" | "is_alphanumeric" | "is_ascii_alphanumeric"
    ) {
        return Some(MapleCharSet128::alnum());
    }
    if matches!(leaf, "isalpha" | "is_alphabetic") {
        return Some(MapleCharSet128::alpha());
    }

    // UUID / GUID parsers
    if matches!(callee_lower, "uuid.fromstring" | "uuid.uuid" | "guid.parse")
        || (leaf == "fromstring" && callee_lower.contains("uuid"))
    {
        return Some(MapleCharSet128::hex().with_byte(b'-'));
    }

    None
}

/// Computes the exact Plane-3 vulnerability hazard bits provably neutralized when a string's
/// ASCII alphabet is restricted to `cs`.
pub fn hazards_cleared_by_charset(cs: MapleCharSet128) -> u64 {
    let mut cleared = 0u64;

    // SQLi: requires quotes, semicolons, comments, parens, or operators
    if cs
        .intersect(MapleCharSet128::from_bytes(b"'\"\\;()=*<>"))
        .is_empty()
    {
        cleared |= HAZ_SQLI;
    }

    // CMDi: requires shell metacharacters
    if cs
        .intersect(MapleCharSet128::from_bytes(b";|&`$()<>\\'\n\r\"*?{}"))
        .is_empty()
    {
        cleared |= HAZ_CMDI;
    }

    // XSS: requires HTML tag / quote metacharacters
    if cs
        .intersect(MapleCharSet128::from_bytes(b"<>\"'"))
        .is_empty()
    {
        cleared |= HAZ_XSS;
    }

    // Path traversal: requires path separators `/` or `\`
    if cs.intersect(MapleCharSet128::from_bytes(b"/\\")).is_empty() {
        cleared |= HAZ_PATH;
    }

    // Header / Log CRLF injection: requires `\r` or `\n`
    if cs
        .intersect(MapleCharSet128::from_bytes(b"\r\n"))
        .is_empty()
    {
        cleared |= HAZ_HEADER | HAZ_LOGI;
    }

    // LDAP injection: requires filter/DN metacharacters
    if cs
        .intersect(MapleCharSet128::from_bytes(b"*()\\\0"))
        .is_empty()
    {
        cleared |= HAZ_LDAPI;
    }

    // XPath injection: requires quotes, slashes, brackets, parens
    if cs
        .intersect(MapleCharSet128::from_bytes(b"'\"/[]@()"))
        .is_empty()
    {
        cleared |= HAZ_XPATHI;
    }

    // Code injection / SSTI: requires evaluation delimiters
    if cs
        .intersect(MapleCharSet128::from_bytes(b"(){}[]$;'\"`<>"))
        .is_empty()
    {
        cleared |= HAZ_CODEI | HAZ_SSTI;
    }

    // SSRF / Open Redirect: requires URL scheme/authority/path separators
    if cs
        .intersect(MapleCharSet128::from_bytes(b"/:@\\?#."))
        .is_empty()
    {
        cleared |= HAZ_SSRF | HAZ_REDIRECT;
    }

    cleared
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn unescape_string_literal_preserves_raw_literals() {
        let raw_pat = r"^(api\.prod\.internal|cdn\.pycdn\.io)$";
        assert_eq!(unescape_string_literal(raw_pat, true), raw_pat);
        let raw_cls = r"^[a-zA-Z0-9 _.#%\-]+$";
        assert_eq!(unescape_string_literal(raw_cls, true), raw_cls);
        let ruby_pat = r"/\A[a-z0-9_]+\z/i";
        assert_eq!(unescape_string_literal(ruby_pat, true), ruby_pat);
    }

    #[test]
    fn unescape_string_literal_unescapes_standard_escapes_and_preserves_regex_escapes() {
        // Java/Go/C/JS double-quoted string with doubled backslashes for regex escapes
        assert_eq!(
            unescape_string_literal(r"^(api\\.prod\\.internal|cdn\\.pycdn\\.io)$", false),
            r"^(api\.prod\.internal|cdn\.pycdn\.io)$"
        );
        assert_eq!(
            unescape_string_literal(r"^[a-zA-Z0-9 _.#%\\-]+$", false),
            r"^[a-zA-Z0-9 _.#%\-]+$"
        );
        assert_eq!(
            unescape_string_literal(r"\\A\\d+\\w*\\s*\\z", false),
            r"\A\d+\w*\s*\z"
        );
        // Single-backslash unknown escapes survive untouched (e.g. Python non-raw "\d+\.txt")
        assert_eq!(
            unescape_string_literal(r"^\d+\.[a-z\-]+$", false),
            r"^\d+\.[a-z\-]+$"
        );
        // Standard string escapes are decoded
        assert_eq!(
            unescape_string_literal(r#"a\"b\'c\nd\re\tf\\"#, false),
            "a\"b'c\nd\re\tf\\"
        );
    }

    #[test]
    fn escaped_dot_host_allowlist_compiles_without_wildcard_abort() {
        let pat = unescape_string_literal(r"^(api\\.prod\\.internal|cdn\\.pycdn\\.io)$", false);
        let cs = compile_anchored_regex_charset(&pat, true, true)
            .expect("host allowlist with escaped dots must compile");
        assert!(cs.contains_byte(b'.'));
        assert!(cs.contains_byte(b'a'));
        assert!(cs.contains_byte(b'p'));
        assert!(!cs.contains_byte(b'\\'));
        assert!(!cs.contains_byte(b'/'));
        assert!(!cs.contains_byte(b':'));
        assert!(!cs.contains_byte(b'<'));
        assert!(!cs.contains_byte(b'\''));
        // Unescaped wildcard dot MUST still conservatively return None
        assert!(compile_anchored_regex_charset("^(api.prod.internal)$", true, true).is_none());
    }

    #[test]
    fn escaped_hyphen_in_char_class_does_not_add_backslash() {
        let raw_pat = r"^[a-zA-Z0-9 _.#%\-]+$";
        let cs_raw = compile_anchored_regex_charset(raw_pat, true, true)
            .expect("raw regex with escaped hyphen must compile");
        assert!(cs_raw.contains_byte(b'-'));
        assert!(cs_raw.contains_byte(b' '));
        assert!(cs_raw.contains_byte(b'.'));
        assert!(!cs_raw.contains_byte(b'\\'));
        assert!(!cs_raw.contains_byte(b'\''));
        assert!(!cs_raw.contains_byte(b';'));

        let java_pat = unescape_string_literal(r"^[a-zA-Z0-9 _.#%\\-]+$", false);
        let cs_java = compile_anchored_regex_charset(&java_pat, true, true)
            .expect("unescaped Java regex with escaped hyphen must compile");
        assert_eq!(cs_java, cs_raw);
        assert!(!cs_java.contains_byte(b'\\'));
        let cleared = hazards_cleared_by_charset(cs_java);
        assert_ne!(cleared & HAZ_SQLI, 0);
        assert_ne!(cleared & HAZ_CMDI, 0);
        assert_ne!(cleared & HAZ_XSS, 0);
        assert_ne!(cleared & HAZ_PATH, 0);
        assert_ne!(cleared & HAZ_LDAPI, 0);
    }

    #[test]
    fn ruby_python_java_start_end_anchors_az() {
        let pat_z = unescape_string_literal(r"\\A[a-z0-9_-]+\\z", false);
        let cs_z = compile_anchored_regex_charset(&pat_z, true, true)
            .expect("\\A...\\z must satisfy start and end anchoring");
        assert!(cs_z.contains_byte(b'a'));
        assert!(cs_z.contains_byte(b'0'));
        assert!(cs_z.contains_byte(b'_'));
        assert!(cs_z.contains_byte(b'-'));
        assert!(!cs_z.contains_byte(b'A'));
        assert!(!cs_z.contains_byte(b'\\'));

        let pat_upper_z = r"/\A[a-z0-9]+\Z/i";
        let cs_upper_z = compile_anchored_regex_charset(pat_upper_z, true, true)
            .expect("/\\A...\\Z/i must satisfy anchoring and case folding");
        assert!(cs_upper_z.contains_byte(b'A'));
        assert!(cs_upper_z.contains_byte(b'z'));
        assert!(!cs_upper_z.contains_byte(b'/'));

        // Unanchored must fail when require_start / require_end are true
        assert!(compile_anchored_regex_charset(r"[a-z]+", true, true).is_none());
        // Escaped `\$` is NOT an end anchor
        assert!(compile_anchored_regex_charset(r"^[a-z]+\$", true, true).is_none());
        // Escaped `\\` before `$` IS a valid end anchor
        assert!(compile_anchored_regex_charset(r"^[a-z]+\\$", true, true).is_some());
    }

    #[test]
    fn sql_identifier_quoting_sanitizers_yield_ident_charset() {
        let expected = MapleCharSet128::alnum().with_byte(b'_');
        for callee in [
            "pg_escape_identifier",
            "pg.quote_ident",
            "mysql.escapeid",
            "pg.escapeidentifier",
        ] {
            let cs = charset_for_builtin_sanitizer(callee)
                .unwrap_or_else(|| panic!("expected charset for {callee}"));
            assert_eq!(cs, expected, "unexpected charset for {callee}");
            assert_ne!(hazards_cleared_by_charset(cs) & HAZ_SQLI, 0);
            assert!(!cs.contains_byte(b'\''));
            assert!(!cs.contains_byte(b';'));
            assert!(!cs.contains_byte(b' '));
        }
        let base_cs = charset_for_builtin_sanitizer("basename").expect("basename charset");
        assert!(!base_cs.contains_byte(b'/'));
        assert!(!base_cs.contains_byte(b'\\'));
        assert!(!base_cs.contains_byte(0));
        assert!(base_cs.contains_byte(b'.'));
    }
}
