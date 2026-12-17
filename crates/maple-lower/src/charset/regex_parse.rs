//! Low-level regex delimiter, escape, POSIX class, and character-class parsers.

use std::borrow::Cow;

use maple_abi::MapleCharSet128;

/// Folds ASCII letters in `cs` so every lowercase letter also sets its uppercase bit and vice versa.
#[inline]
pub(super) fn fold_ascii_case(mut cs: MapleCharSet128) -> MapleCharSet128 {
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

/// Parsed outer regex delimiter metadata (JS `/.../flags`, Ruby `/.../flags`, and PHP PCRE
/// `#...#`, `~...~`, `%...%`, `@...@`, `!...!` delimiters with trailing flags).
#[derive(Debug)]
pub(super) struct ParsedRegexDelim<'a> {
    pub(super) body: Cow<'a, str>,
    pub(super) delim: Option<u8>,
    pub(super) case_insensitive: bool,
    pub(super) multiline: bool,
    pub(super) extended: bool,
    pub(super) dollar_endonly: bool,
    pub(super) global: bool,
    pub(super) anchored_or_sticky: bool,
}

/// Unescapes escaped occurrences of the active outer delimiter `\<delim>` -> `<delim>` while
/// preserving all other escape sequences (`\\`, `\-`, `\.`, `\d`, `\A`, `\z`, etc.) verbatim.
fn unescape_regex_delimiter(raw_body: &str, delim: u8) -> Cow<'_, str> {
    let bytes = raw_body.as_bytes();
    let mut needs_unescape = false;
    let mut i = 0usize;
    while i + 1 < bytes.len() {
        if bytes[i] == b'\\' {
            if bytes[i + 1] == delim {
                needs_unescape = true;
                break;
            }
            i += 2;
        } else {
            i += 1;
        }
    }
    if !needs_unescape {
        return Cow::Borrowed(raw_body);
    }

    let mut out = Vec::with_capacity(bytes.len());
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'\\' && i + 1 < bytes.len() {
            if bytes[i + 1] == delim {
                out.push(delim);
                i += 2;
                continue;
            }
            out.push(b'\\');
            out.push(bytes[i + 1]);
            i += 2;
            continue;
        }
        out.push(bytes[i]);
        i += 1;
    }
    // We only removed ASCII `\` immediately before ASCII `delim`, so UTF-8 validity is preserved.
    Cow::Owned(String::from_utf8(out).unwrap_or_else(|_| raw_body.to_string()))
}

/// Strips optional JS/Ruby/PHP PCRE outer regex delimiters (`/`, `#`, `~`, `%`, `@`, `!`) by
/// scanning left-to-right while tracking backslash escape parity (so `\\#` terminates at the
/// unescaped `#`, whereas `\#` is treated as an escaped literal delimiter and unescaped to `#`).
///
/// Returns `None` if the input is empty or is a malformed delimited regex (e.g. broken closing
/// delimiter `#^[a-z]+\\#$#` or unsupported trailing flags such as PHP `/e`).
pub(super) fn parse_regex_delimiters(pattern: &str) -> Option<ParsedRegexDelim<'_>> {
    let trimmed = pattern.trim();
    let bytes = trimmed.as_bytes();
    if bytes.is_empty() {
        return None;
    }

    let delim = bytes[0];
    if matches!(delim, b'/' | b'#' | b'~' | b'%' | b'@' | b'!') {
        let mut i = 1usize;
        let mut close_pos = None;
        while i < bytes.len() {
            if bytes[i] == b'\\' {
                // Advance past `\` and the escaped byte, handling even vs odd backslash runs.
                i += 2;
                continue;
            }
            if bytes[i] == delim {
                close_pos = Some(i);
                break;
            }
            i += 1;
        }

        if let Some(end) = close_pos {
            let raw_body = &trimmed[1..end];
            let flags = &trimmed[end + 1..];
            let all_known_flags = flags.bytes().all(|b| {
                matches!(
                    b,
                    b'i' | b'm'
                        | b's'
                        | b'u'
                        | b'g'
                        | b'x'
                        | b'a'
                        | b'd'
                        | b'D'
                        | b'S'
                        | b'U'
                        | b'A'
                        | b'J'
                        | b'y'
                )
            });

            if !raw_body.is_empty() && all_known_flags {
                let fb = flags.as_bytes();
                return Some(ParsedRegexDelim {
                    body: unescape_regex_delimiter(raw_body, delim),
                    delim: Some(delim),
                    case_insensitive: fb.contains(&b'i'),
                    multiline: fb.contains(&b'm'),
                    extended: fb.contains(&b'x'),
                    dollar_endonly: fb.contains(&b'D'),
                    global: fb.contains(&b'g'),
                    anchored_or_sticky: fb.contains(&b'y') || fb.contains(&b'A'),
                });
            }

            // Reject malformed delimited regexes (e.g. `#^[a-z]+\\#$#` where trailing text is
            // `$#`, empty `##`, or unknown trailing modifier letters like PHP `/e`).
            if raw_body.is_empty()
                || raw_body.starts_with('^')
                || raw_body.starts_with("\\A")
                || raw_body.starts_with("(?")
                || flags.bytes().all(|b| b.is_ascii_alphabetic())
            {
                return None;
            }
        }
    }

    Some(ParsedRegexDelim {
        body: Cow::Borrowed(trimmed),
        delim: None,
        case_insensitive: false,
        multiline: false,
        extended: false,
        dollar_endonly: false,
        global: false,
        anchored_or_sticky: false,
    })
}

/// Returns `true` if `bytes` contains an unescaped `|` alternation operator at parenthesis depth
/// `0` outside `[...]` character classes.
///
/// Such ungrouped top-level alternations break anchoring (e.g. `^admin|guest$` parses as
/// `(^admin)|(guest$)`, which matches `"admin' OR 1=1--"`).
pub(super) fn has_top_level_alternation(bytes: &[u8]) -> bool {
    let mut i = 0usize;
    let mut paren_depth = 0usize;
    let mut in_class = false;
    let mut class_first = false;
    let mut class_start = 0usize;

    while i < bytes.len() {
        let b = bytes[i];
        if b == b'\\' {
            i += 2;
            continue;
        }
        if in_class {
            if b == b']' && !class_first {
                in_class = false;
                i += 1;
                continue;
            }
            // In `[^]...]`, the `]` immediately after `^` is literal and does not close the class.
            if b == b'^' && class_first && i == class_start + 1 {
                i += 1;
                continue;
            }
            // Skip nested POSIX character classes `[:alnum:]` so their `]` does not close `[...]`.
            if b == b'['
                && i + 1 < bytes.len()
                && bytes[i + 1] == b':'
                && let Some((_, next_i)) = parse_posix_class(bytes, i)
            {
                class_first = false;
                i = next_i;
                continue;
            }
            class_first = false;
            i += 1;
            continue;
        }

        match b {
            b'[' => {
                in_class = true;
                class_first = true;
                class_start = i;
                i += 1;
            }
            b'(' => {
                paren_depth += 1;
                i += 1;
            }
            b')' => {
                paren_depth = paren_depth.saturating_sub(1);
                i += 1;
            }
            b'|' if paren_depth == 0 => return true,
            _ => {
                i += 1;
            }
        }
    }
    false
}

/// Returns `true` if the byte at `idx` in `bytes` is preceded by an odd number of `\` bytes.
#[inline]
pub(super) fn is_escaped_at(bytes: &[u8], idx: usize) -> bool {
    let mut bs = 0usize;
    let mut k = idx;
    while k > 0 && bytes[k - 1] == b'\\' {
        bs += 1;
        k -= 1;
    }
    (bs & 1) == 1
}

/// Parses a bounded quantifier `{m}`, `{m,}`, `{m,n}` starting at `start` (`bytes[start] == b'{'`).
/// Returns the index immediately after `}` if valid, or `None` if this is a literal `{`.
pub(super) fn parse_quantifier_brace(bytes: &[u8], start: usize) -> Option<usize> {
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
pub(super) fn skip_balanced_group(bytes: &[u8], start: usize) -> Option<usize> {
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
pub(super) fn parse_unicode_property_escape(
    bytes: &[u8],
    pos: usize,
) -> Option<(MapleCharSet128, usize)> {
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
pub(super) fn parse_escaped_byte(bytes: &[u8], pos: usize) -> Option<(Option<u8>, usize)> {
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

/// Previous single-atom endpoint inside a `[...]` character class (distinguishing ASCII bytes
/// `< 128` from non-ASCII bytes/scalars `>= 128` so ranges like `[\x20-\xff]` and `[^\x80-\xff]`
/// are handled soundly).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum PrevClassAtom {
    Ascii(u8),
    NonAscii,
}

/// Parsed endpoint immediately following `-` inside a `[...]` character class.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ClassAtom {
    Ascii(u8),
    NonAscii,
    Shorthand,
}

/// Parses a character class `[...]` or `[^...]` starting at `start` (`bytes[start] == b'['`).
pub(super) fn parse_char_class(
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
    let mut prev_single: Option<PrevClassAtom> = None;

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

        // Character range `a-z`, `\x20-\xff`, ` -ÿ`, `\x80-\xff`
        if b == b'-'
            && let Some(range_start_atom) = prev_single
            && k + 1 < bytes.len()
            && bytes[k + 1] != b']'
        {
            match (range_start_atom, parse_class_atom(bytes, k + 1)?) {
                (PrevClassAtom::Ascii(range_start), (ClassAtom::Ascii(range_end), next_k)) => {
                    if range_start <= range_end {
                        inner = inner.union(MapleCharSet128::from_range(range_start, range_end));
                    } else {
                        inner = inner.with_byte(b'-').with_byte(range_end);
                    }
                    prev_single = None;
                    k = next_k;
                    continue;
                }
                (PrevClassAtom::Ascii(range_start), (ClassAtom::NonAscii, next_k)) => {
                    // Range spans from ASCII `range_start` up into non-ASCII (>= 128), so EVERY
                    // ASCII byte in `range_start..=127` is included (e.g. `[\x20-\xff]` includes
                    // all printable ASCII `0x20..=0x7f`!).
                    inner = inner.union(MapleCharSet128::from_range(range_start, 127));
                    prev_single = None;
                    k = next_k;
                    continue;
                }
                (PrevClassAtom::NonAscii, (ClassAtom::NonAscii, next_k)) => {
                    // Pure non-ASCII range (e.g. `\x80-\xff`): consumes range without adding `-`
                    // as a literal (critical for negated classes like `[^\x80-\xff]`).
                    prev_single = None;
                    k = next_k;
                    continue;
                }
                (PrevClassAtom::NonAscii, (ClassAtom::Ascii(_), _)) => {
                    // Inverted/malformed non-ASCII-to-ASCII range -> conservative abort.
                    return None;
                }
                (_, (ClassAtom::Shorthand, _)) => {
                    // Next atom is a shorthand like `\d`; treat `-` as literal.
                    inner = inner.with_byte(b'-');
                    prev_single = None;
                    k += 1;
                    continue;
                }
            }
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
                        prev_single = Some(PrevClassAtom::Ascii(ch));
                    } else {
                        prev_single = Some(PrevClassAtom::NonAscii);
                    }
                    k = next_k;
                }
            }
            continue;
        }

        if b < 128 {
            inner = inner.with_byte(b);
            prev_single = Some(PrevClassAtom::Ascii(b));
            k += 1;
        } else {
            // Advance past the entire non-ASCII UTF-8 scalar so multi-byte ranges like `[ -ÿ]`
            // and `[é-ÿ]` do not split continuation bytes.
            let rest = std::str::from_utf8(&bytes[k..]).ok()?;
            let ch = rest.chars().next()?;
            prev_single = Some(PrevClassAtom::NonAscii);
            k += ch.len_utf8();
        }
    }

    // Unclosed `[`
    None
}

fn parse_class_atom(bytes: &[u8], pos: usize) -> Option<(ClassAtom, usize)> {
    if pos >= bytes.len() {
        return None;
    }
    if bytes[pos] == b'\\' {
        if pos + 1 >= bytes.len() {
            return None;
        }
        if matches!(bytes[pos + 1], b'd' | b'D' | b'w' | b'W' | b's' | b'S') {
            return Some((ClassAtom::Shorthand, pos));
        }
        if matches!(bytes[pos + 1], b'p' | b'P' | b'u' | b'U') {
            return None;
        }
        let (lit, next_k) = parse_escaped_byte(bytes, pos)?;
        return match lit {
            Some(ch) => Some((ClassAtom::Ascii(ch), next_k)),
            None => Some((ClassAtom::NonAscii, next_k)),
        };
    }
    let b = bytes[pos];
    if b < 128 {
        Some((ClassAtom::Ascii(b), pos + 1))
    } else {
        let rest = std::str::from_utf8(&bytes[pos..]).ok()?;
        let ch = rest.chars().next()?;
        Some((ClassAtom::NonAscii, pos + ch.len_utf8()))
    }
}

pub(super) fn parse_posix_class(bytes: &[u8], pos: usize) -> Option<(MapleCharSet128, usize)> {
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
