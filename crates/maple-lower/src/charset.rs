//! Zero-dependency regex-to-`MapleCharSet128` compiler and sanitizer alphabet catalog.
//!
//! Compiles anchored whitelisting regular expressions, substring removals, character-strip
//! regexes, literal allowlists, and standard-library encoders/validators into exact 128-bit
//! ASCII character sets (`MapleCharSet128`) for Plane 1 of the Maple-3D abstract VM.
//!
//! All compilers are strictly **conservative (sound over-approximations)**: if a pattern
//! contains wildcards (`.`), unsupported Unicode properties, or syntax errors, compilation
//! returns `None` rather than falsely narrowing attacker-controllable characters.

use std::borrow::Cow;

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

/// Parsed outer regex delimiter metadata (JS `/.../flags`, Ruby `/.../flags`, and PHP PCRE
/// `#...#`, `~...~`, `%...%`, `@...@`, `!...!` delimiters with trailing flags).
#[derive(Debug)]
struct ParsedRegexDelim<'a> {
    body: Cow<'a, str>,
    delim: Option<u8>,
    case_insensitive: bool,
    multiline: bool,
    extended: bool,
    dollar_endonly: bool,
    global: bool,
    anchored_or_sticky: bool,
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
fn parse_regex_delimiters(pattern: &str) -> Option<ParsedRegexDelim<'_>> {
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
fn has_top_level_alternation(bytes: &[u8]) -> bool {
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

/// Parses an anchored/whitelisting regex pattern into the exact [`MapleCharSet128`] of ASCII
/// characters that any matching string can contain.
///
/// Handles optional `^`/`\A`, `$`/`\z`/`\Z`, inline `(?i)` flags, JS/Ruby `/.../i` and PHP PCRE
/// `#...#` / `~...~` / `%...%` / `@...@` / `!...!` delimiters (including safe PCRE flags `i`, `D`,
/// `S`, `U`, `u`, `s`), character classes `[a-zA-Z0-9_.#%\-]`, negated classes `[^'"<>]`, POSIX
/// classes (`[:alnum:]`), shorthand escapes (`\d`, `\w`, `\s`, `\D`, `\W`, `\S`), escaped literals
/// (`\.`, `\-`, `\/`, `\#`, `\r`, `\n`, `\t`, `\xHH`), groups `(?:...)`/`(...)`, lookaround
/// assertions, grouped alternations `(asc|desc|name|created)`, and quantifiers (`*`, `+`, `?`,
/// `{m,n}`).
///
/// Returns `None` (conservative) if the pattern contains an unescaped `.` wildcard, extended mode
/// `/x` or `(?x)`, multiline `/m` or `(?m)` combined with `^`/`$` anchors, ungrouped top-level
/// alternation combined with anchors (e.g. `^admin|guest$`), unsupported constructs, syntax
/// errors, or evaluates to an unconstrained (`ALL`) or empty charset.
pub fn compile_regex_charset(pattern: &str) -> Option<MapleCharSet128> {
    let parsed = parse_regex_delimiters(pattern)?;
    compile_regex_charset_parsed(&parsed, false)
}

fn compile_regex_charset_parsed(
    parsed: &ParsedRegexDelim<'_>,
    force_multiline: bool,
) -> Option<MapleCharSet128> {
    // Reject extended whitespace/comment mode (`/x`): `#` comments and unescaped whitespace
    // alter pattern semantics and cannot be compiled soundly without full PCRE `/x` parsing.
    if parsed.extended {
        return None;
    }

    let bytes = parsed.body.as_bytes();
    if bytes.is_empty() {
        return None;
    }

    let mut acc = MapleCharSet128::EMPTY;
    let mut i = 0usize;
    let mut paren_depth: usize = 0;
    let mut case_insensitive = parsed.case_insensitive;
    let mut multiline = parsed.multiline || force_multiline;
    let mut flag_stack: Vec<(bool, bool)> = Vec::new();
    let mut saw_content = false;
    let mut saw_anchor = false;
    let mut saw_top_level_pipe = false;

    while i < bytes.len() {
        let b = bytes[i];
        match b {
            // Line/string anchors consume no characters, but `^`/`$` under multiline mode
            // match internal `\n` boundaries (allowing `"safe\n'; DROP TABLE--"`).
            b'^' | b'$' => {
                if multiline {
                    return None;
                }
                saw_anchor = true;
                i += 1;
            }
            // Alternation separator consumes no characters; track top-level `|` for anchor safety.
            b'|' => {
                if paren_depth == 0 {
                    saw_top_level_pipe = true;
                }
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
                        flag_stack.push((case_insensitive, multiline));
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
                        flag_stack.push((case_insensitive, multiline));
                        paren_depth += 1;
                        i = k + 1;
                        continue;
                    }
                    // Inline flags `(?i)`, `(?ims)`, `(?i:...)`, `(?-i)`
                    let mut k = i + 2;
                    let mut neg_flag = false;
                    let mut new_ci = case_insensitive;
                    let mut new_ml = multiline;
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
                            b'm' => {
                                // In languages where `^`/`$` are always multiline (Ruby),
                                // `(?-m)` cannot disable line-anchor matching.
                                new_ml = if force_multiline { true } else { !neg_flag };
                                valid_flags = true;
                                k += 1;
                            }
                            b'x' => {
                                // Reject inline extended whitespace/comment mode `(?x)`.
                                if !neg_flag {
                                    return None;
                                }
                                valid_flags = true;
                                k += 1;
                            }
                            b's' | b'u' | b'a' | b'L' | b'D' | b'U' | b'J' => {
                                valid_flags = true;
                                k += 1;
                            }
                            b')' => {
                                if !valid_flags {
                                    return None;
                                }
                                case_insensitive = new_ci;
                                multiline = new_ml;
                                i = k + 1;
                                break;
                            }
                            b':' => {
                                if !valid_flags {
                                    return None;
                                }
                                flag_stack.push((case_insensitive, multiline));
                                case_insensitive = new_ci;
                                multiline = new_ml;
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
                flag_stack.push((case_insensitive, multiline));
                paren_depth += 1;
                i += 1;
            }
            b')' => {
                if paren_depth == 0 {
                    return None;
                }
                paren_depth -= 1;
                if let Some((prev_ci, prev_ml)) = flag_stack.pop() {
                    case_insensitive = prev_ci;
                    multiline = prev_ml;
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
                    // Zero-width start/end anchors & word boundaries
                    b'A' | b'Z' | b'z' => {
                        saw_anchor = true;
                        i += 2;
                    }
                    b'b' | b'B' => {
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

    if paren_depth != 0
        || !saw_content
        || acc.is_empty()
        || acc == MapleCharSet128::ALL
        || (saw_anchor && saw_top_level_pipe)
    {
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
/// - For `re.search` / `regexp.MatchString` / `RegExp.test` / `preg_match` / `=~`: `(true, true)`.
///
/// Security invariants enforced:
/// - Rejects extended whitespace/comment mode (`/x` and inline `(?x)`).
/// - Rejects multiline mode (`/m` and inline `(?m)`) whenever `^`/`$` anchors are used; under
///   multiline mode, ONLY strict whole-string anchors `\A` and `\z` satisfy anchoring.
/// - Rejects ungrouped top-level alternation (`^admin|guest$`) when anchoring is required.
/// - Trailing-newline `$` / `\Z` semantics: `\Z` ALWAYS unions `b'\n'` into the resulting
///   `MapleCharSet128`. When using [`compile_anchored_regex_charset_for_lang`] with a specific
///   language, Python/Perl `$` and PHP PCRE `$` without `/D` (`PCRE_DOLLAR_ENDONLY`) also union
///   `b'\n'` (so SQLi/XSS/Path remain cleared while CMDi/Header/Log soundly catch trailing `\n`
///   unless `/D` or `\z` is used), and Ruby rejects `^`/`$` outright (requiring `\A` and `\z`).
///   This legacy language-agnostic entrypoint delegates with `lang = ""`.
pub fn compile_anchored_regex_charset(
    pattern: &str,
    require_start: bool,
    require_end: bool,
) -> Option<MapleCharSet128> {
    compile_anchored_regex_charset_for_lang(pattern, "", require_start, require_end)
}

/// Language-aware variant of [`compile_anchored_regex_charset`].
///
/// - Enforces Ruby's Onigmo multiline-anchor law: when `lang == "ruby"`, `^` and `$` are ALWAYS
///   line anchors (matching internal `\n` boundaries and allowing `"safe\n'; DROP TABLE--"`), so
///   `^`/`$` are rejected and ONLY `\A` and `\z` satisfy start/end anchoring.
/// - Enforces trailing-newline end-anchor soundness: unions `b'\n'` into the resulting charset
///   when the end anchor is `\Z`, OR `$` in Python/Perl, OR `$` in PHP PCRE without the `D`
///   (`PCRE_DOLLAR_ENDONLY`) modifier.
pub fn compile_anchored_regex_charset_for_lang(
    pattern: &str,
    lang: &str,
    require_start: bool,
    require_end: bool,
) -> Option<MapleCharSet128> {
    compile_anchored_regex_charset_with_nl_info(pattern, lang, require_start, require_end)
        .map(|(cs, _)| cs)
}

/// Returns `true` iff `pattern` compiles as an anchored regex whose ONLY permitted `\n` comes
/// strictly from a trailing-newline end anchor (`$` without `/D` in PHP, `$` in Python/Perl, or
/// `\Z`), meaning `\n` can NEVER appear in the interior of a matched string followed by another token.
pub fn regex_newline_is_trailing_only_for_lang(
    pattern: &str,
    lang: &str,
    require_start: bool,
    require_end: bool,
) -> bool {
    compile_anchored_regex_charset_with_nl_info(pattern, lang, require_start, require_end)
        .is_some_and(|(_, trailing_only_nl)| trailing_only_nl)
}

fn compile_anchored_regex_charset_with_nl_info(
    pattern: &str,
    lang: &str,
    require_start: bool,
    require_end: bool,
) -> Option<(MapleCharSet128, bool)> {
    let parsed = parse_regex_delimiters(pattern)?;
    if parsed.extended || parsed.anchored_or_sticky {
        return None;
    }

    let body = parsed.body.as_ref();
    // Strip leading standalone inline flags like `(?i)` when inspecting start anchor, while
    // tracking `(?m)` and rejecting `(?x)`.
    let mut start_check = body;
    let mut leading_ml = parsed.multiline;
    while start_check.starts_with("(?") {
        let Some(close) = start_check.find(')') else {
            break;
        };
        let inner = &start_check[2..close];
        if inner.is_empty() {
            break;
        }
        let mut neg = false;
        let mut next_ml = leading_ml;
        let mut pure_flags = true;
        for &fb in inner.as_bytes() {
            match fb {
                b'-' => neg = true,
                b'm' => next_ml = !neg,
                b'x' => {
                    if !neg {
                        return None;
                    }
                }
                b'i' | b's' | b'u' | b'a' | b'L' | b'D' | b'U' | b'J' => {}
                _ => {
                    pure_flags = false;
                    break;
                }
            }
        }
        if !pure_flags {
            break;
        }
        leading_ml = next_ml;
        start_check = &start_check[close + 1..];
    }

    let lang_lower = lang.to_ascii_lowercase();
    let ruby_always_multiline = lang_lower == "ruby";
    let strict_az_only = leading_ml || ruby_always_multiline;

    let has_strict_start = start_check.starts_with("\\A");
    let has_caret_start = start_check.starts_with('^');
    let has_start = has_strict_start || (!strict_az_only && has_caret_start);

    let b = body.as_bytes();
    let has_strict_end = b.len() >= 2 && b[b.len() - 1] == b'z' && is_escaped_at(b, b.len() - 1);
    let has_upper_z_end = b.len() >= 2 && b[b.len() - 1] == b'Z' && is_escaped_at(b, b.len() - 1);
    let has_dollar_end = !b.is_empty() && b[b.len() - 1] == b'$' && !is_escaped_at(b, b.len() - 1);
    let has_end = has_strict_end || (!strict_az_only && (has_dollar_end || has_upper_z_end));

    if (require_start && !has_start) || (require_end && !has_end) {
        return None;
    }

    // Reject ungrouped top-level alternation (`^admin|guest$`) whenever anchoring is required.
    if (require_start || require_end) && has_top_level_alternation(b) {
        return None;
    }

    let mut cs = compile_regex_charset_parsed(&parsed, ruby_always_multiline)?;

    // Sound trailing-newline modeling: `\Z`, Python/Perl `$` (when NOT implicit fullmatch), and
    // PHP PCRE `$` without `/D` (`PCRE_DOLLAR_ENDONLY`) match immediately before a trailing `\n`.
    // Note: in Python `re.fullmatch` (`require_end == false`), the entire string MUST be consumed,
    // so `re.fullmatch("^[a-z]+$", "abc\n")` returns `None` (no unconsumed trailing `\n` allowed!).
    // Union `b'\n'` for `re.match`/`re.search` and PHP `$` without `/D` so CMDi and CRLF
    // Header/Log sinks remain flagged unless `/D` or `\z` is used (while SQLi/XSS/Path remain unaffected).
    let allows_trailing_newline = (has_upper_z_end && require_end)
        || (has_dollar_end
            && ((require_end && matches!(lang_lower.as_str(), "python" | "perl"))
                || (matches!(lang_lower.as_str(), "php" | "php_only") && !parsed.dollar_endonly)));
    let trailing_only_nl = allows_trailing_newline && !cs.contains_byte(b'\n');
    if allows_trailing_newline {
        cs = cs.with_byte(b'\n');
    }

    Some((cs, trailing_only_nl))
}

/// Returns `true` iff `pattern` compiles as a strictly anchored regex (with NO trailing `\n`
/// allowance) whose accepted language `L(pattern)` is a **finite set of hardcoded constant
/// literal strings** (e.g. `^(asc|desc|name|created)$`, `^(?:read|write)$`, `\A(ok|err)\z`).
///
/// Rejects character classes `[...]`, quantifiers (`*`, `+`, `?`, `{m,n}`), shorthands
/// (`\d`, `\w`, `\s`, `\p{...}`), wildcards `.`, lookarounds, backreferences, multiline/extended
/// modes, ungrouped top-level alternations, and any regex permitting an unconsumed trailing `\n`
/// (such as PHP `$` without `/D` or Python `re.search`/`re.match` with `$`).
pub fn is_finite_literal_enum_regex_for_lang(
    pattern: &str,
    lang: &str,
    require_start: bool,
    require_end: bool,
) -> bool {
    if compile_anchored_regex_charset_for_lang(pattern, lang, require_start, require_end).is_none()
    {
        return false;
    }
    let Some(parsed) = parse_regex_delimiters(pattern) else {
        return false;
    };
    let body = parsed.body.as_ref();
    let b = body.as_bytes();
    let lang_lower = lang.to_ascii_lowercase();
    let has_upper_z_end = b.len() >= 2 && b[b.len() - 1] == b'Z' && is_escaped_at(b, b.len() - 1);
    let has_dollar_end = !b.is_empty() && b[b.len() - 1] == b'$' && !is_escaped_at(b, b.len() - 1);
    let allows_trailing_newline = (has_upper_z_end && require_end)
        || (has_dollar_end
            && ((require_end && matches!(lang_lower.as_str(), "python" | "perl"))
                || (matches!(lang_lower.as_str(), "php" | "php_only") && !parsed.dollar_endonly)));
    if allows_trailing_newline {
        return false;
    }

    let mut i = 0usize;
    let mut depth = 0usize;
    let mut saw_literal = false;
    while i < b.len() {
        match b[i] {
            b'^' | b'$' | b'|' => {
                i += 1;
            }
            b'.' | b'*' | b'+' | b'?' | b'[' | b']' | b'{' => return false,
            b'(' => {
                if i + 1 < b.len() && b[i + 1] == b'?' {
                    // Allow `(?:...)` and pure inline flag groups `(?i)` / `(?i:...)` (excluding `m`/`x`).
                    if i + 2 < b.len() && b[i + 2] == b':' {
                        depth += 1;
                        i += 3;
                        continue;
                    }
                    let mut k = i + 2;
                    let mut valid = false;
                    while k < b.len() {
                        match b[k] {
                            b'-' | b'i' | b's' | b'u' | b'a' | b'D' | b'U' | b'J' => {
                                valid = true;
                                k += 1;
                            }
                            b')' if valid => {
                                i = k + 1;
                                break;
                            }
                            b':' if valid => {
                                depth += 1;
                                i = k + 1;
                                break;
                            }
                            _ => return false,
                        }
                    }
                    if k >= b.len() {
                        return false;
                    }
                    continue;
                }
                depth += 1;
                i += 1;
            }
            b')' => {
                if depth == 0 {
                    return false;
                }
                depth -= 1;
                i += 1;
            }
            b'\\' => {
                if i + 1 >= b.len() {
                    return false;
                }
                match b[i + 1] {
                    b'A' | b'z' => {
                        i += 2;
                    }
                    b'Z'
                    | b'b'
                    | b'B'
                    | b'd'
                    | b'D'
                    | b'w'
                    | b'W'
                    | b's'
                    | b'S'
                    | b'p'
                    | b'P'
                    | b'u'
                    | b'U'
                    | b'1'..=b'9' => return false,
                    _ => {
                        let Some((Some(_), next_i)) = parse_escaped_byte(b, i) else {
                            return false;
                        };
                        saw_literal = true;
                        i = next_i;
                    }
                }
            }
            ch if ch < 128 => {
                saw_literal = true;
                i += 1;
            }
            _ => return false,
        }
    }
    depth == 0 && saw_literal
}

/// In POSIX ERE (Bash `[[ ... =~ ... ]]`), backslash `\` inside a bracket expression `[...]`
/// is a literal character per IEEE 1003.1 §9.3.5 (NOT an escape). Escapes each literal `\` inside
/// `[...]` (outside `[:...:]`) into `\\` so `parse_char_class` parses POSIX `[^[:space:]\]`
/// identically to Bash's ERE engine.
fn normalize_posix_ere_bracket_backslashes(body: &str) -> Cow<'_, str> {
    if !body.contains('[') || !body.contains('\\') {
        return Cow::Borrowed(body);
    }
    let bytes = body.as_bytes();
    let mut out = Vec::with_capacity(bytes.len() + 8);
    let mut i = 0usize;
    let mut in_class = false;
    let mut class_first = false;
    let mut class_start = 0usize;
    while i < bytes.len() {
        let b = bytes[i];
        if !in_class {
            if b == b'\\' && i + 1 < bytes.len() {
                out.push(b'\\');
                out.push(bytes[i + 1]);
                i += 2;
                continue;
            }
            if b == b'[' {
                in_class = true;
                class_first = true;
                class_start = i;
            }
            out.push(b);
            i += 1;
            continue;
        }
        // Inside POSIX bracket expression `[...]`
        if b == b'^' && class_first && i == class_start + 1 {
            out.push(b);
            i += 1;
            continue;
        }
        if b == b']' && !class_first {
            in_class = false;
            out.push(b);
            i += 1;
            continue;
        }
        if b == b'['
            && i + 1 < bytes.len()
            && bytes[i + 1] == b':'
            && let Some((_, next_i)) = parse_posix_class(bytes, i)
        {
            out.extend_from_slice(&bytes[i..next_i]);
            class_first = false;
            i = next_i;
            continue;
        }
        if b == b'\\' {
            // Literal `\` in POSIX bracket expression -> escaped `\\` for `parse_char_class`.
            out.push(b'\\');
            out.push(b'\\');
            class_first = false;
            i += 1;
            continue;
        }
        out.push(b);
        class_first = false;
        i += 1;
    }
    Cow::Owned(String::from_utf8(out).unwrap_or_else(|_| body.to_string()))
}

/// Returns `true` iff `pattern` is an anchored single-line regex that strictly requires an
/// `http://` or `https://` scheme prefix AND whose tail body between `://` and `$`/`\z`
/// provably excludes backslash `\` and ASCII whitespace/control (` `, `\t`, `\r`, `\n`, and `\0`
/// for non-NUL-terminated languages), with no `/m`, no `/x`, no top-level `|`, and no `.` wildcard.
pub fn is_anchored_http_scheme_regex(pattern: &str) -> bool {
    is_anchored_http_scheme_regex_for_lang(pattern, "bash")
}

/// Language-aware variant of [`is_anchored_http_scheme_regex`].
pub fn is_anchored_http_scheme_regex_for_lang(pattern: &str, lang: &str) -> bool {
    let Some(parsed) = parse_regex_delimiters(pattern) else {
        return false;
    };
    if parsed.multiline || parsed.extended {
        return false;
    }
    let body = parsed.body.as_ref();
    let b = body.as_bytes();
    if has_top_level_alternation(b) {
        return false;
    }
    let rest = if let Some(r) = body.strip_prefix('^') {
        r
    } else if let Some(r) = body.strip_prefix("\\A") {
        r
    } else {
        return false;
    };
    let tail_with_end = rest
        .strip_prefix("https?://")
        .or_else(|| rest.strip_prefix("https://"))
        .or_else(|| rest.strip_prefix("http://"))
        .or_else(|| rest.strip_prefix("(http|https)://"))
        .or_else(|| rest.strip_prefix("(https|http)://"))
        .or_else(|| rest.strip_prefix("(?:http|https)://"))
        .or_else(|| rest.strip_prefix("(?:https|http)://"));
    let Some(tail_with_end) = tail_with_end else {
        return false;
    };
    let tb = tail_with_end.as_bytes();
    let tail_body = if tb.len() >= 2 && tb[tb.len() - 1] == b'z' && is_escaped_at(tb, tb.len() - 1)
    {
        &tail_with_end[..tb.len() - 2]
    } else if !tb.is_empty() && tb[tb.len() - 1] == b'$' && !is_escaped_at(tb, tb.len() - 1) {
        &tail_with_end[..tb.len() - 1]
    } else {
        return false;
    };
    if tail_body.is_empty() {
        return false;
    }
    let is_bash = lang.eq_ignore_ascii_case("bash");
    let norm_tail = if is_bash {
        normalize_posix_ere_bracket_backslashes(tail_body)
    } else {
        Cow::Borrowed(tail_body)
    };
    let tail_parsed = ParsedRegexDelim {
        body: norm_tail,
        delim: None,
        case_insensitive: parsed.case_insensitive,
        multiline: false,
        extended: false,
        dollar_endonly: true,
        global: false,
        anchored_or_sticky: false,
    };
    let Some(tail_cs) = compile_regex_charset_parsed(&tail_parsed, false) else {
        return false;
    };
    // Backslash, whitespace, and newlines MUST be excluded (rejects `^https?://.*$` and `\\` WHATWG bypasses!).
    if !tail_cs
        .intersect(MapleCharSet128::from_bytes(b"\\ \t\r\n"))
        .is_empty()
    {
        return false;
    }
    // Bash shell variables are C strings and cannot contain NUL; non-Bash strings MUST also exclude NUL.
    if !is_bash && tail_cs.contains_byte(0) {
        return false;
    }
    true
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

/// Exact RFC / language-stdlib character-bijection effect on an ASCII string.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EncoderKind {
    /// Fixed output ASCII alphabet (HTML entity escape, RFC 3986 percent-encode, POSIX basename).
    Charset(MapleCharSet128),
    /// PHP `htmlspecialchars` / `htmlentities` (output alphabet depends on 2nd-arg quote flags).
    PhpHtmlEscape,
    /// SQL quote escape (`mysqli_real_escape_string`, `pg_escape_string`, `addslashes`):
    /// restricts to `after_sql_escape()` + sets `backslash_escaped_quotes = true`; NEVER clears `HAZ_SQLI` directly.
    SqlQuoteEscape,
    /// POSIX shell single-quote wrapper (`shlex.quote`, `escapeshellarg`, `escapeshellcmd`).
    ShellQuote,
    /// RFC 4515 LDAP filter/DN escape (`ldap_escape`).
    LdapEscape,
}

/// Result of [`lookup_stdlib_encoder`] for an exact RFC/language-stdlib character bijection.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StdlibEncoder {
    pub kind: EncoderKind,
    pub clear_mask: u64,
}

const BASENAME_CHARSET: MapleCharSet128 =
    MapleCharSet128::ALL.difference(MapleCharSet128::from_bytes(b"/\\\0"));
const URL_CLEAR_MASK: u64 =
    HAZ_XSS | HAZ_HEADER | HAZ_LOGI | HAZ_REDIRECT | HAZ_SQLI | HAZ_CMDI | HAZ_PATH;

/// Maps ONLY exact RFC / language-stdlib character-bijection functions (whose byte output
/// is specified by the language or RFC standard itself) to their exact [`StdlibEncoder`].
/// Everything else is proven by type narrowing, guard refinement, regex `CharSet128`,
/// and in-repo behavioral MIR execution.
pub fn lookup_stdlib_encoder(
    lang: &str,
    full_callee: &str,
    method_leaf: &str,
) -> Option<StdlibEncoder> {
    let full_owned = full_callee.to_ascii_lowercase().replace("::", ".");
    let full = full_owned.as_str();
    let leaf_owned = method_leaf.to_ascii_lowercase();
    let leaf = leaf_owned.as_str();

    // 1. HTML entity escaping (PHP quote-flag-aware & language stdlib)
    if matches!(lang, "php" | "php_only") && matches!(leaf, "htmlspecialchars" | "htmlentities") {
        return Some(StdlibEncoder {
            kind: EncoderKind::PhpHtmlEscape,
            clear_mask: HAZ_XSS,
        });
    }
    if matches!(full, "html.escape" | "html.escapestring")
        || full.ends_with(".html.escape")
        || matches!(leaf, "escapehtml" | "htmlspecialchars" | "htmlentities")
    {
        return Some(StdlibEncoder {
            kind: EncoderKind::Charset(MapleCharSet128::after_html_escape()),
            clear_mask: HAZ_XSS,
        });
    }

    // 2. RFC 3986 URL percent-encoding
    if matches!(
        leaf,
        "urlencode" | "rawurlencode" | "encodeuricomponent" | "quote_plus" | "http_build_query"
    ) || matches!(
        full,
        "urlencoder.encode"
            | "urllib.parse.quote"
            | "urllib.parse.quote_plus"
            | "url.queryescape"
            | "url.pathescape"
    ) || full.ends_with(".urlencoder.encode")
        || full.ends_with(".urllib.parse.quote")
        || full.ends_with(".urllib.parse.quote_plus")
        || (lang == "ruby" && full == "cgi.escape")
    {
        return Some(StdlibEncoder {
            kind: EncoderKind::Charset(MapleCharSet128::urlencoded_alphabet()),
            clear_mask: URL_CLEAR_MASK,
        });
    }

    // 3. POSIX shell single-quote wrapping
    if matches!(leaf, "escapeshellarg" | "escapeshellcmd")
        || full == "shlex.quote"
        || full.ends_with(".shlex.quote")
    {
        return Some(StdlibEncoder {
            kind: EncoderKind::ShellQuote,
            clear_mask: HAZ_CMDI,
        });
    }

    // 4. SQL backslash quote escaping (NEVER clears HAZ_SQLI or HAZ_XSS; verified by grammar oracles!)
    if matches!(
        leaf,
        "mysql_real_escape_string"
            | "mysql_escape_string"
            | "mysqli_real_escape_string"
            | "real_escape_string"
            | "pg_escape_string"
            | "pg_escape_literal"
            | "addslashes"
    ) {
        return Some(StdlibEncoder {
            kind: EncoderKind::SqlQuoteEscape,
            clear_mask: 0,
        });
    }

    // 5. POSIX / Win32 path leaf extraction (strips `/`, `\`, NUL)
    if leaf == "basename"
        || matches!(
            full,
            "path.basename" | "os.path.basename" | "path.getfilename"
        )
        || full.ends_with(".path.basename")
        || full.ends_with(".path.getfilename")
    {
        return Some(StdlibEncoder {
            kind: EncoderKind::Charset(BASENAME_CHARSET),
            clear_mask: HAZ_PATH,
        });
    }

    // 6. RFC 4515 LDAP filter/DN escape
    if leaf == "ldap_escape" {
        return Some(StdlibEncoder {
            kind: EncoderKind::LdapEscape,
            clear_mask: HAZ_LDAPI,
        });
    }

    None
}

/// Computes the exact surviving `MapleCharSet128` for PHP `htmlspecialchars` / `htmlentities`
/// respecting the 2nd-argument quote-escaping flags:
/// - `ENT_NOQUOTES` (without `ENT_QUOTES`): leaves BOTH `"` and `'` unescaped (`ALL \ {<, >, &}`).
/// - `ENT_COMPAT` (without `ENT_QUOTES`): leaves `'` unescaped (`ALL \ {<, >, &, "}`).
/// - `ENT_QUOTES` or default (PHP 8.1+ `ENT_QUOTES | ENT_SUBSTITUTE | ENT_HTML401`):
///   escapes `<`, `>`, `&`, `"`, `'` (`after_html_escape()`).
pub fn charset_for_php_html_escape(arg_texts: &[String]) -> MapleCharSet128 {
    if let Some(flags) = arg_texts.get(1) {
        let up = flags.to_ascii_uppercase();
        if !up.contains("ENT_QUOTES") {
            if up.contains("ENT_NOQUOTES") {
                return MapleCharSet128::ALL.difference(MapleCharSet128::from_bytes(b"<>&"));
            }
            if up.contains("ENT_COMPAT") {
                return MapleCharSet128::ALL.difference(MapleCharSet128::from_bytes(b"<>&\""));
            }
        }
    }
    MapleCharSet128::after_html_escape()
}

/// Pure RFC character-class abstract transformer for PHP `filter_var($val, FILTER_*)`.
///
/// Returns `(allowed_charset, clears_all_injection)`:
/// - `FILTER_SANITIZE_EMAIL` / `FILTER_VALIDATE_EMAIL`: exact RFC-5322 / PHP `ext/filter`
///   email alphabet `[A-Za-z0-9!#$%&'*+-=?^_`{|}~@.[]]` (`clears_all = false`, so `<`, `>`,
///   `"`, `\r`, `\n`, space, `(`, `)`, `;`, `:`, `\`, `,`, `/` are excluded while `'`, `` ` ``,
///   `$`, `|` survive for HTML5/JS, SQL, and Bash differential noninterference oracles).
/// - `FILTER_SANITIZE_URL` / `FILTER_VALIDATE_URL`: exact RFC-3986 / PHP `ext/filter` URL
///   alphabet (`clears_all = false`).
/// - `FILTER_SANITIZE_NUMBER_INT` / `FILTER_VALIDATE_INT`: `[0-9+-]` (`clears_all = true`).
/// - `FILTER_SANITIZE_NUMBER_FLOAT` / `FILTER_VALIDATE_FLOAT`: `[0-9+-.eE,]` (`clears_all = true`).
/// - `FILTER_VALIDATE_BOOLEAN` / `FILTER_VALIDATE_BOOL`: `[a-zA-Z01]` (`clears_all = true`).
/// - `FILTER_VALIDATE_IP`: `[0-9a-fA-F.:]` (`clears_all = true`).
/// - `FILTER_SANITIZE_SPECIAL_CHARS` / `FILTER_SANITIZE_FULL_SPECIAL_CHARS` /
///   `FILTER_SANITIZE_ENCODED`: `MapleCharSet128::after_html_escape()` (`clears_all = false`).
/// - `FILTER_SANITIZE_ADD_SLASHES` / `FILTER_SANITIZE_MAGIC_QUOTES`:
///   `MapleCharSet128::after_sql_escape()` (`clears_all = false`).
pub fn charset_for_php_filter_var(flag_name: &str) -> Option<(MapleCharSet128, bool)> {
    let norm = flag_name
        .trim()
        .trim_start_matches('\\')
        .to_ascii_uppercase();
    match norm.as_str() {
        "FILTER_SANITIZE_EMAIL" | "FILTER_VALIDATE_EMAIL" => Some((
            MapleCharSet128::alnum().union(MapleCharSet128::from_bytes(b"!#$%&'*+-=?^_`{|}~@.[]")),
            false,
        )),
        "FILTER_SANITIZE_URL" | "FILTER_VALIDATE_URL" => Some((
            MapleCharSet128::alnum().union(MapleCharSet128::from_bytes(
                b"$-_.+!*'(),{}|\\^~[]`<>#%\";/?:@&=",
            )),
            false,
        )),
        "FILTER_SANITIZE_NUMBER_INT" | "FILTER_VALIDATE_INT" => Some((
            MapleCharSet128::digits().union(MapleCharSet128::from_bytes(b"+-")),
            true,
        )),
        "FILTER_SANITIZE_NUMBER_FLOAT" | "FILTER_VALIDATE_FLOAT" => Some((
            MapleCharSet128::digits().union(MapleCharSet128::from_bytes(b"+-.eE,")),
            true,
        )),
        "FILTER_VALIDATE_BOOLEAN" | "FILTER_VALIDATE_BOOL" => Some((
            MapleCharSet128::alpha().union(MapleCharSet128::from_bytes(b"01")),
            true,
        )),
        "FILTER_VALIDATE_IP" => Some((
            MapleCharSet128::hex().union(MapleCharSet128::from_bytes(b".:")),
            true,
        )),
        "FILTER_SANITIZE_SPECIAL_CHARS"
        | "FILTER_SANITIZE_FULL_SPECIAL_CHARS"
        | "FILTER_SANITIZE_ENCODED" => Some((MapleCharSet128::after_html_escape(), false)),
        "FILTER_SANITIZE_ADD_SLASHES" | "FILTER_SANITIZE_MAGIC_QUOTES" => {
            Some((MapleCharSet128::after_sql_escape(), false))
        }
        _ => None,
    }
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
    fn sql_identifier_quoting_sanitizers_do_not_yield_narrow_charset() {
        // SQL identifier quoting wraps arbitrary strings in quotes (e.g. `"<script>"`, `"$(id)"`);
        // it does NOT restrict characters to `[A-Za-z0-9_]` and MUST NOT clear XSS or CMDi!
        for callee in [
            "pg_escape_identifier",
            "pg.quote_ident",
            "mysql.escapeid",
            "pg.escapeidentifier",
        ] {
            let leaf = callee.rsplit('.').next().unwrap_or(callee);
            assert_eq!(
                lookup_stdlib_encoder("php", callee, leaf),
                None,
                "{callee} must NOT return an alnum/_ charset that would falsely clear XSS/CMDi"
            );
        }
        let base_enc = lookup_stdlib_encoder("python", "os.path.basename", "basename")
            .expect("basename stdlib encoder");
        let EncoderKind::Charset(base_cs) = base_enc.kind else {
            panic!("expected Charset encoder for basename");
        };
        assert!(!base_cs.contains_byte(b'/'));
        assert!(!base_cs.contains_byte(b'\\'));
        assert!(!base_cs.contains_byte(0));
        assert!(base_cs.contains_byte(b'.'));
    }

    #[test]
    fn php_pcre_arbitrary_delimiters_and_escaped_delimiter_unescaping() {
        // Safe PHP PCRE `#...#` with escaped `\#` delimiter inside `[...]`:
        // MUST compile and MUST NOT leak `\` into the allowed charset!
        let cs_hash = compile_anchored_regex_charset(r"#^[a-z0-9 _.\#%\-]+$#", true, true)
            .expect("PHP PCRE #...# with escaped \\# must compile");
        assert!(cs_hash.contains_byte(b'a'));
        assert!(cs_hash.contains_byte(b'0'));
        assert!(cs_hash.contains_byte(b' '));
        assert!(cs_hash.contains_byte(b'_'));
        assert!(cs_hash.contains_byte(b'.'));
        assert!(cs_hash.contains_byte(b'#'));
        assert!(cs_hash.contains_byte(b'%'));
        assert!(cs_hash.contains_byte(b'-'));
        assert!(!cs_hash.contains_byte(b'\\'));
        assert!(!cs_hash.contains_byte(b'\''));
        assert!(!cs_hash.contains_byte(b';'));
        assert!(!cs_hash.contains_byte(b'<'));
        assert!(!cs_hash.contains_byte(b'/'));
        let cleared = hazards_cleared_by_charset(cs_hash);
        assert_ne!(cleared & HAZ_SQLI, 0);
        assert_ne!(cleared & HAZ_XSS, 0);
        assert_ne!(cleared & HAZ_PATH, 0);
        assert_ne!(cleared & HAZ_CMDI, 0);

        // All arbitrary PCRE delimiters (`~`, `%`, `@`, `!`) + safe PCRE flags (`i`, `D`, `S`, `U`, `u`, `s`)
        for (pat, expect_upper) in [
            (r"~^[a-z0-9_\~-]+$~iD", true),
            (r"%^[a-z0-9_\%]+$%uS", false),
            (r"@^[a-z0-9_\@.-]+$@UDs", false),
            (r"!^[a-z0-9_\!-]+$!i", true),
            (r"/^[a-z0-9_\/-]+$/i", true),
        ] {
            let cs = compile_anchored_regex_charset(pat, true, true)
                .unwrap_or_else(|| panic!("safe PCRE pattern {pat} must compile"));
            assert!(cs.contains_byte(b'a'), "{pat} must allow 'a'");
            assert_eq!(cs.contains_byte(b'A'), expect_upper, "{pat} case folding");
            assert!(
                !cs.contains_byte(b'\\'),
                "{pat} must NOT add backslash from escaped delimiter"
            );
            assert!(!cs.contains_byte(b'\''), "{pat} must exclude single quote");
        }

        // Backslash parity test:
        // - `#^[a-z]+\#$#`: odd (1) backslash escapes `#`, followed by `$` and closing `#` -> valid!
        let cs_odd = compile_anchored_regex_charset(r"#^[a-z]+\#$#", true, true)
            .expect("escaped delimiter before $ must compile");
        assert!(cs_odd.contains_byte(b'#'));
        assert!(!cs_odd.contains_byte(b'\\'));

        // - `#^[a-z]+\\#$#`: even (2) backslashes escape `\`, so the first `#` closes the regex
        //   early leaving invalid trailing `$#` -> MUST return None (not rfind)!
        assert!(compile_anchored_regex_charset(r"#^[a-z]+\\#$#", true, true).is_none());
        assert!(compile_regex_charset(r"#^[a-z]+\\#$#").is_none());

        // - `#^[a-z]+\\$#`: even (2) backslashes before `$`, closing `#` -> valid!
        let cs_even_bs = compile_anchored_regex_charset(r"#^[a-z]+\\$#", true, true)
            .expect("escaped literal backslash before $ must compile");
        assert!(cs_even_bs.contains_byte(b'\\'));
        assert!(cs_even_bs.contains_byte(b'a'));

        // - `#^[a-z]+\\\#$#`: 3 backslashes -> literal `\` + literal `#`, followed by `$` and `#` -> valid!
        let cs_three = compile_anchored_regex_charset(r"#^[a-z]+\\\#$#", true, true)
            .expect("escaped backslash + escaped delimiter must compile");
        assert!(cs_three.contains_byte(b'\\'));
        assert!(cs_three.contains_byte(b'#'));

        // Deprecated/unknown trailing flags (e.g. PHP `/e`) MUST be rejected.
        assert!(compile_anchored_regex_charset(r"#^[a-z]+$#e", true, true).is_none());
        assert!(compile_anchored_regex_charset(r"/^[a-z]+$/e", true, true).is_none());

        // Arbitrary PCRE delimiters in `charset_for_regex_strip` (e.g. `preg_replace('#[^a-z0-9]#', '', $x)`)
        let stripped = charset_for_regex_strip(r"#[^a-z0-9_\#]+#i")
            .expect("PCRE #...# char-class strip must compile");
        assert!(stripped.contains_byte(b'a'));
        assert!(stripped.contains_byte(b'A'));
        assert!(stripped.contains_byte(b'#'));
        assert!(!stripped.contains_byte(b'\\'));
        assert!(!stripped.contains_byte(b'\''));
    }

    #[test]
    fn rejects_multiline_extended_and_top_level_alternation_bypasses() {
        // 1. Multiline `/m` and inline `(?m)` with `^`/`$` are live newline-injection bypasses!
        for bypass in [
            r"/^[a-z]+$/m",
            r"/^[a-z]+$/im",
            r"#^[a-z]+$#m",
            r"~^[a-z0-9_]+$~mi",
            r"(?m)^[a-z]+$",
            r"(?im)^[a-z]+$",
            r"(?i)(?m)^[a-z]+$",
            r"^[a-z]+(?m)$",
            r"(?m)\A[a-z]+$",
            r"(?m)^[a-z]+\z",
        ] {
            assert!(
                compile_anchored_regex_charset(bypass, true, true).is_none(),
                "multiline bypass {bypass} MUST be rejected"
            );
            assert!(
                compile_regex_charset(bypass).is_none(),
                "multiline bypass {bypass} MUST also be rejected in compile_regex_charset"
            );
        }

        // Multiline `/m` or `(?m)` IS safe ONLY when strictly anchored with `\A` and `\z`!
        for safe_ml in [
            r"/\A[a-z0-9_]+\z/m",
            r"#\A[a-z0-9_]+\z#mi",
            r"(?m)\A[a-z]+\z",
        ] {
            let cs = compile_anchored_regex_charset(safe_ml, true, true)
                .unwrap_or_else(|| panic!("strict \\A...\\z under /m ({safe_ml}) must compile"));
            assert!(cs.contains_byte(b'a'));
            assert!(!cs.contains_byte(b'\n'));
            assert!(!cs.contains_byte(b'\''));
        }

        // 2. Extended whitespace/comment mode `/x` and inline `(?x)` MUST be rejected!
        for ext in [
            r"/^[a-z]+$/x",
            r"#^[a-z]+$#x",
            r"(?x)^[a-z]+$",
            r"(?ix)^[a-z]+$",
            r"^(?x:[a-z]+)$",
        ] {
            assert!(
                compile_anchored_regex_charset(ext, true, true).is_none(),
                "extended mode {ext} MUST be rejected"
            );
            assert!(
                compile_regex_charset(ext).is_none(),
                "extended mode {ext} MUST be rejected in compile_regex_charset"
            );
        }
        assert!(charset_for_regex_strip(r"/[^a-z]/x").is_none());

        // 3. Top-level ungrouped alternation (`^admin|guest$` matches `"admin' OR 1=1--"`) MUST fail!
        for alt_bypass in [
            r"^admin|guest$",
            r"/^admin|guest$/i",
            r"#^[a-z]+|[0-9]+$#",
            r"(?i)^admin|guest$",
            r"^(a|b)|c$",
        ] {
            assert!(
                compile_anchored_regex_charset(alt_bypass, true, true).is_none(),
                "top-level alternation bypass {alt_bypass} MUST be rejected"
            );
            assert!(
                compile_regex_charset(alt_bypass).is_none(),
                "anchored top-level alternation {alt_bypass} MUST be rejected in compile_regex_charset"
            );
        }
        // Also rejected when only end-anchored (`re.match(r"admin|guest$", x)` matches `"admin' OR 1=1"`!)
        assert!(compile_anchored_regex_charset(r"admin|guest$", false, true).is_none());

        // Properly grouped alternation, escaped `\|`, and `|` inside `[...]` / `[[:alnum:]|]` MUST compile!
        for safe_alt in [
            r"^(admin|guest)$",
            r"^(?:admin|guest)$",
            r"#^(admin|guest)$#i",
            r"^admin\|guest$",
            r"^[a-z|]+$",
            r"^[[:alnum:]|]+$",
            r"^[^]|a]+$",
        ] {
            assert!(
                compile_anchored_regex_charset(safe_alt, true, true).is_some(),
                "grouped/escaped/class alternation {safe_alt} must compile"
            );
        }
        // Implicit full-string match (`re.fullmatch("admin|guest", x)`) IS fully anchored
        assert!(compile_anchored_regex_charset(r"admin|guest", false, false).is_some());

        // 4. Ruby Onigmo law: `^` and `$` are ALWAYS multiline in Ruby; only `\A` and `\z` anchor!
        assert!(
            compile_anchored_regex_charset_for_lang(r"/^[a-z]+$/", "ruby", true, true).is_none()
        );
        assert!(compile_anchored_regex_charset_for_lang(r"^[a-z]+$", "ruby", true, true).is_none());
        assert!(
            compile_anchored_regex_charset_for_lang(r"/\A[a-z]+\Z/", "ruby", true, true).is_none()
        );
        let ruby_safe =
            compile_anchored_regex_charset_for_lang(r"/\A[a-z0-9_]+\z/i", "ruby", true, true)
                .expect("Ruby \\A...\\z must compile");
        assert!(ruby_safe.contains_byte(b'A'));
        assert!(!ruby_safe.contains_byte(b'\n'));
    }

    #[test]
    fn single_pass_multi_byte_removals_return_none() {
        // Single-pass `replace("..", "")` / `replace("../", "")` is bypassed by `"....//etc/passwd"`
        // and NEVER removes `/` or `\`. MUST return None!
        assert!(charset_for_removed_substring("..").is_none());
        assert!(charset_for_removed_substring("../").is_none());
        assert!(charset_for_removed_substring("..\\").is_none());

        // Single-pass `replace("\r\n", "")` is bypassed by `"foo\r\r\n\nSet-Cookie: admin=1"`
        // and by bare `"\n"`. MUST return None!
        assert!(charset_for_removed_substring("\\r\\n").is_none());
        assert!(charset_for_removed_substring("\r\n").is_none());

        // Single-character removals remain exact and sound.
        let no_slash = charset_for_removed_substring("/").expect("single '/' removal");
        assert!(!no_slash.contains_byte(b'/'));
        assert!(no_slash.contains_byte(b'\\'));
        let no_quote = charset_for_removed_substring("'").expect("single quote removal");
        assert!(!no_quote.contains_byte(b'\''));
        let no_cr = charset_for_removed_substring("\\r").expect("single '\\r' removal");
        assert!(!no_cr.contains_byte(b'\r'));
        let no_lf = charset_for_removed_substring("\\n").expect("single '\\n' removal");
        assert!(!no_lf.contains_byte(b'\n'));
    }

    #[test]
    fn non_ascii_char_class_upper_range_endpoint_does_not_drop_ascii_range() {
        // PoC 2: `^[\x20-\xff]+$` MUST include all printable ASCII `0x20..=0x7f` (quotes, `<`,
        // `>`, `;`, `|`, `/`, `\`, `$`, etc.) and clear ZERO injection hazards!
        let cs = compile_anchored_regex_charset(r"^[\x20-\xff]+$", true, true)
            .expect(r"^[\x20-\xff]+$ should produce printable ASCII charset");
        for &ch in b" '\"<>;|&`$()/\\" {
            assert!(
                cs.contains_byte(ch),
                r"^[\x20-\xff]+$ MUST include ASCII metacharacter {:?}",
                ch as char
            );
        }
        let cleared = hazards_cleared_by_charset(cs);
        assert_eq!(cleared & HAZ_SQLI, 0);
        assert_eq!(cleared & HAZ_XSS, 0);
        assert_eq!(cleared & HAZ_CMDI, 0);
        assert_eq!(cleared & HAZ_PATH, 0);
        assert_eq!(cleared & HAZ_CODEI, 0);
        assert_eq!(cleared & HAZ_SSRF, 0);

        // Full byte range `^[\x00-\xff]+$` equals `ALL` -> conservatively returns None.
        assert!(compile_anchored_regex_charset(r"^[\x00-\xff]+$", true, true).is_none());

        // UTF-8 literal non-ASCII upper range endpoint `^[ -ÿ]+$` also covers `0x20..=0x7f`.
        let cs_utf8 = compile_anchored_regex_charset("^[ -\u{00ff}]+$", true, true)
            .expect("UTF-8 range [ -ÿ] must include all printable ASCII");
        assert!(cs_utf8.contains_byte(b'\''));
        assert!(cs_utf8.contains_byte(b'<'));
        assert!(cs_utf8.contains_byte(b';'));
        assert!(cs_utf8.contains_byte(b'/'));

        // Negated pure non-ASCII range `^[^\x80-\xff]+$` allows ALL ASCII (including `-`) -> None.
        assert!(compile_anchored_regex_charset(r"^[^\x80-\xff]+$", true, true).is_none());

        // Unsupported `\u` escape inside range endpoint conservatively aborts -> None.
        assert!(compile_anchored_regex_charset(r"^[a-\u00ff]+$", true, true).is_none());
    }

    #[test]
    fn trailing_newline_modeled_for_upper_z_python_dollar_and_php_without_d() {
        // `\Z` ALWAYS unions `b'\n'`: clears SQLi/XSS/Path, does NOT clear CMDi or Header/Log!
        let cs_z = compile_anchored_regex_charset(r"/\A[a-z0-9]+\Z/i", true, true)
            .expect("\\A...\\Z must compile");
        assert!(cs_z.contains_byte(b'\n'));
        let cleared_z = hazards_cleared_by_charset(cs_z);
        assert_ne!(cleared_z & HAZ_SQLI, 0);
        assert_ne!(cleared_z & HAZ_XSS, 0);
        assert_ne!(cleared_z & HAZ_PATH, 0);
        assert_eq!(cleared_z & HAZ_CMDI, 0);
        assert_eq!(cleared_z & HAZ_HEADER, 0);
        assert_eq!(cleared_z & HAZ_LOGI, 0);

        // Python `$` matches before trailing `\n` -> unions `b'\n'`!
        let cs_py = compile_anchored_regex_charset_for_lang(r"^[a-z0-9]+$", "python", true, true)
            .expect("Python ^[a-z0-9]+$ must compile");
        assert!(cs_py.contains_byte(b'\n'));
        let cleared_py = hazards_cleared_by_charset(cs_py);
        assert_ne!(cleared_py & HAZ_SQLI, 0);
        assert_ne!(cleared_py & HAZ_XSS, 0);
        assert_ne!(cleared_py & HAZ_PATH, 0);
        assert_eq!(cleared_py & HAZ_CMDI, 0);
        assert_eq!(cleared_py & HAZ_HEADER, 0);

        // PHP PCRE `$` WITHOUT `/D` matches before trailing `\n` -> unions `b'\n'`!
        let cs_php_no_d =
            compile_anchored_regex_charset_for_lang(r"#^[a-z0-9]+$#", "php", true, true)
                .expect("PHP #^[a-z0-9]+$# must compile");
        assert!(cs_php_no_d.contains_byte(b'\n'));
        let cleared_php_no_d = hazards_cleared_by_charset(cs_php_no_d);
        assert_ne!(cleared_php_no_d & HAZ_SQLI, 0);
        assert_ne!(cleared_php_no_d & HAZ_XSS, 0);
        assert_ne!(cleared_php_no_d & HAZ_PATH, 0);
        assert_eq!(cleared_php_no_d & HAZ_CMDI, 0);
        assert_eq!(cleared_php_no_d & HAZ_HEADER, 0);

        // PHP PCRE `$` WITH `/D` (`PCRE_DOLLAR_ENDONLY`) does NOT allow trailing `\n`!
        let cs_php_d =
            compile_anchored_regex_charset_for_lang(r"#^[a-z0-9]+$#D", "php", true, true)
                .expect("PHP #^[a-z0-9]+$#D must compile");
        assert!(!cs_php_d.contains_byte(b'\n'));
        let cleared_php_d = hazards_cleared_by_charset(cs_php_d);
        assert_ne!(cleared_php_d & HAZ_CMDI, 0);
        assert_ne!(cleared_php_d & HAZ_HEADER, 0);

        // Strict `\z` in PHP / Python never allows trailing `\n`!
        let cs_php_z =
            compile_anchored_regex_charset_for_lang(r"#\A[a-z0-9]+\z#", "php", true, true)
                .expect("PHP \\A...\\z must compile");
        assert!(!cs_php_z.contains_byte(b'\n'));
        assert_ne!(hazards_cleared_by_charset(cs_php_z) & HAZ_CMDI, 0);
        assert_ne!(hazards_cleared_by_charset(cs_php_z) & HAZ_HEADER, 0);

        // JS `$` does NOT match trailing `\n`!
        let cs_js =
            compile_anchored_regex_charset_for_lang(r"/^[a-z0-9]+$/", "javascript", true, true)
                .expect("JS /^[a-z0-9]+$/ must compile");
        assert!(!cs_js.contains_byte(b'\n'));
        assert_ne!(hazards_cleared_by_charset(cs_js) & HAZ_CMDI, 0);
    }

    #[test]
    fn regex_strip_requires_global_flag_for_single_replace_apis() {
        // PoC 5: JS/TS `s.replace(/[^a-z0-9]/, "")` WITHOUT `/g` only strips the FIRST match
        // (bypassed by `<<script>` and `'' OR '1'='1`) -> MUST return None!
        assert!(charset_for_regex_strip_for_lang(r"/[^a-z0-9]/", "javascript", true).is_none());
        assert!(charset_for_regex_strip_for_lang(r"/[^a-z0-9]/i", "typescript", true).is_none());
        assert!(charset_for_regex_strip_for_lang(r"[^a-z0-9]", "javascript", true).is_none());

        // JS/TS WITH `/g` strips all matches -> MUST compile!
        let cs_js_g = charset_for_regex_strip_for_lang(r"/[^a-z0-9]/g", "javascript", true)
            .expect("JS /[^a-z0-9]/g must compile");
        assert!(cs_js_g.contains_byte(b'a'));
        assert!(!cs_js_g.contains_byte(b'<'));
        assert!(!cs_js_g.contains_byte(b'\''));

        // Global-by-default APIs (`replaceAll`, `preg_replace`, `re.sub`, `gsub`) pass
        // `require_global_slash = false` and remain accepted!
        assert!(charset_for_regex_strip_for_lang(r"/[^a-z0-9]/g", "javascript", false).is_some());
        assert!(charset_for_regex_strip_for_lang(r"#[^a-z0-9]#", "php", false).is_some());
        assert!(charset_for_regex_strip_for_lang(r"[^a-z0-9]", "python", false).is_some());
        assert!(charset_for_regex_strip_for_lang(r"/[^a-z0-9]/", "ruby", false).is_some());
    }

    #[test]
    fn unescape_literal_bytes_decodes_hex_octal_unicode_and_control() {
        assert_eq!(
            unescape_literal_bytes(r"\r\n\t\0"),
            vec![b'\r', b'\n', b'\t', 0]
        );
        assert_eq!(
            unescape_literal_bytes(r"\x3c\x0a\x3e"),
            vec![b'<', b'\n', b'>']
        );
        assert_eq!(unescape_literal_bytes(r"\074\012"), vec![b'<', b'\n']);
        assert_eq!(unescape_literal_bytes(r"\u003c\u000a"), vec![b'<', b'\n']);
    }

    #[test]
    fn wave10_python_fullmatch_vs_match_and_http_scheme_regex() {
        // Python `re.fullmatch` (`require_start = false, require_end = false`) consumes the ENTIRE
        // string, so `re.fullmatch("^[a-z0-9]+$", "abc\n")` returns None — NO trailing `\n`!
        let cs_py_full = compile_anchored_regex_charset_for_lang(
            "^(asc|desc|name|created)$",
            "python",
            false,
            false,
        )
        .expect("Python re.fullmatch must compile");
        assert!(!cs_py_full.contains_byte(b'\n'));
        assert_ne!(hazards_cleared_by_charset(cs_py_full) & HAZ_SQLI, 0);
        assert_ne!(hazards_cleared_by_charset(cs_py_full) & HAZ_CMDI, 0);
        assert_ne!(hazards_cleared_by_charset(cs_py_full) & HAZ_HEADER, 0);

        // Python `re.match` (`require_end = true`) STILL matches before trailing `\n` -> MUST keep `\n`!
        let cs_py_match =
            compile_anchored_regex_charset_for_lang("^[a-z0-9]+$", "python", false, true)
                .expect("Python re.match must compile");
        assert!(cs_py_match.contains_byte(b'\n'));
        assert_eq!(hazards_cleared_by_charset(cs_py_match) & HAZ_CMDI, 0);
        assert_eq!(hazards_cleared_by_charset(cs_py_match) & HAZ_HEADER, 0);

        // PHP PCRE `#...#`, `~...~`, `%...%`, `!...!` WITHOUT `/D` MUST still union `\n`!
        for pat in [
            r"#^[a-z0-9]+$#",
            r"~^[a-z0-9]+$~",
            r"%^[a-z0-9]+$%",
            r"!^[a-z0-9]+$!",
        ] {
            let cs = compile_anchored_regex_charset_for_lang(pat, "php", true, true)
                .unwrap_or_else(|| panic!("PHP pattern {pat} should compile"));
            assert!(cs.contains_byte(b'\n'), "{pat} without /D must include \\n");
            assert_eq!(hazards_cleared_by_charset(cs) & HAZ_CMDI, 0);
            assert_eq!(hazards_cleared_by_charset(cs) & HAZ_HEADER, 0);
        }
        // PHP PCRE WITH `/D` or `\A...\z` excludes `\n`!
        for pat in [
            r"#^[a-z0-9]+$#D",
            r"~^[a-z0-9]+$~D",
            r"#\A[a-z0-9]+\z#",
            r"~\A[a-z0-9]+\z~",
        ] {
            let cs = compile_anchored_regex_charset_for_lang(pat, "php", true, true)
                .unwrap_or_else(|| panic!("PHP strict pattern {pat} should compile"));
            assert!(!cs.contains_byte(b'\n'), "{pat} must exclude \\n");
            assert_ne!(hazards_cleared_by_charset(cs) & HAZ_CMDI, 0);
            assert_ne!(hazards_cleared_by_charset(cs) & HAZ_HEADER, 0);
        }

        // Anchored HTTP scheme regex helper: accepts anchored backslash-/whitespace-free http(s)://,
        // rejects wildcards (`^https?://.*$`), unanchored, top-level alt, multiline, or missing `\\` exclusion.
        assert!(is_anchored_http_scheme_regex(r"^https?://[^[:space:]\]+$"));
        assert!(is_anchored_http_scheme_regex(r"^https://[a-z0-9./-]+$"));
        assert!(!is_anchored_http_scheme_regex(r"^https?://.*$"));
        assert!(!is_anchored_http_scheme_regex(r"^https?://[^[:space:]]+$"));
        assert!(!is_anchored_http_scheme_regex(r"https?://[^[:space:]]+"));
        assert!(!is_anchored_http_scheme_regex(r"^https?://foo|file://bar$"));
        assert!(!is_anchored_http_scheme_regex(r"/^https?:\/\/foo$/m"));

        // Negative denylist strip MUST reject `/y` (JS sticky) and `/A` (PHP PCRE_ANCHORED)
        assert!(charset_for_regex_strip_for_lang(r"/[\r\n]/A", "php", false).is_none());
        assert!(charset_for_regex_strip_for_lang(r"/[\r\n]/y", "javascript", false).is_none());
        assert!(charset_for_regex_strip_for_lang(r"/[\r\n]/", "php", false).is_some());
    }

    #[test]
    fn wave13_finite_literal_enum_regex_theorem() {
        // Strictly anchored finite literal enums (zero trailing-\n allowance) -> TRUE
        assert!(is_finite_literal_enum_regex_for_lang(
            r"^(asc|desc|name|created)$",
            "python",
            false,
            false
        ));
        assert!(is_finite_literal_enum_regex_for_lang(
            r"^(asc|desc|name|created)$",
            "go",
            true,
            true
        ));
        assert!(is_finite_literal_enum_regex_for_lang(
            r"/^(?:read|write)$/i",
            "typescript",
            true,
            true
        ));
        assert!(is_finite_literal_enum_regex_for_lang(
            r"#^(asc|desc)$#D",
            "php",
            true,
            true
        ));
        assert!(is_finite_literal_enum_regex_for_lang(
            r"#\A(asc|desc)\z#",
            "php",
            true,
            true
        ));
        assert!(is_finite_literal_enum_regex_for_lang(
            r"/\A(asc|desc)\z/",
            "ruby",
            true,
            true
        ));

        // Soundness rejections -> MUST BE FALSE!
        // PHP `$` without `/D` allows trailing `\n` (`"asc\n"`)
        assert!(!is_finite_literal_enum_regex_for_lang(
            r"#^(asc|desc)$#",
            "php",
            true,
            true
        ));
        // Python `re.search` / `re.match` (`require_end=true`) with `$` allows trailing `\n`
        assert!(!is_finite_literal_enum_regex_for_lang(
            r"^(asc|desc)$",
            "python",
            true,
            true
        ));
        // Ruby `^...$` is multiline
        assert!(!is_finite_literal_enum_regex_for_lang(
            r"/^(asc|desc)$/",
            "ruby",
            true,
            true
        ));
        // Character classes, quantifiers, wildcards, shorthands, ungrouped alternation -> NOT finite literal enum
        for non_finite in [
            r"^[a-zA-Z0-9 _.\-]+$",
            r"^(asc|desc)+$",
            r"^(asc|desc)?$",
            r"^(asc|desc){1,2}$",
            r"^asc|desc$",
            r"^\d+$",
            r"^.*$",
            r"(?m)^(asc|desc)$",
        ] {
            assert!(
                !is_finite_literal_enum_regex_for_lang(non_finite, "go", true, true),
                "{non_finite} MUST NOT be classified as a finite literal enum"
            );
        }
    }

    #[test]
    fn wave14_bare_shorthand_and_single_atom_regex_strip_and_php_html_flags() {
        // Bare shorthand classes
        assert_eq!(
            charset_for_regex_strip_for_lang(r"/\W/si", "php", false),
            Some(MapleCharSet128::word())
        );
        assert_eq!(
            charset_for_regex_strip_for_lang(r"/\W+/g", "javascript", true),
            Some(MapleCharSet128::word())
        );
        assert_eq!(
            charset_for_regex_strip_for_lang(r"/\D/", "php", false),
            Some(MapleCharSet128::digits())
        );
        assert_eq!(
            charset_for_regex_strip_for_lang(r"/\s+/", "php", false),
            Some(MapleCharSet128::ALL.difference(MapleCharSet128::whitespace()))
        );
        // Bare single escaped/literal atom
        assert_eq!(
            charset_for_regex_strip_for_lang(r"/\'/", "php", false),
            Some(MapleCharSet128::ALL.difference(MapleCharSet128::from_bytes(b"'")))
        );
        assert_eq!(
            charset_for_regex_strip_for_lang(r"/\+/", "php", false),
            Some(MapleCharSet128::ALL.difference(MapleCharSet128::from_bytes(b"+")))
        );
        // Soundness rejections: /A (PHP anchored), /x (extended), /y (JS sticky), missing /g in JS,
        // regex metacharacters `.`, `^`, `$`, multi-char atoms
        assert_eq!(
            charset_for_regex_strip_for_lang(r"/\W/A", "php", false),
            None
        );
        assert_eq!(
            charset_for_regex_strip_for_lang(r"/\W/x", "php", false),
            None
        );
        assert_eq!(
            charset_for_regex_strip_for_lang(r"/\W/y", "javascript", true),
            None
        );
        assert_eq!(
            charset_for_regex_strip_for_lang(r"/\W/", "javascript", true),
            None
        );
        assert_eq!(charset_for_regex_strip_for_lang(r"/./", "php", false), None);
        assert_eq!(
            charset_for_regex_strip_for_lang(r"/\b/", "php", false),
            None
        );

        // PHP htmlspecialchars / htmlentities quote-escaping flags
        let s = |v: &str| v.to_string();
        let cs_default = charset_for_php_html_escape(&[s("$x")]);
        assert!(!cs_default.contains_byte(b'\''));
        assert!(!cs_default.contains_byte(b'"'));
        assert!(!cs_default.contains_byte(b'<'));

        let cs_quotes = charset_for_php_html_escape(&[s("$x"), s("ENT_QUOTES")]);
        assert!(!cs_quotes.contains_byte(b'\''));
        assert!(!cs_quotes.contains_byte(b'"'));

        let cs_compat = charset_for_php_html_escape(&[s("$x"), s("ENT_COMPAT")]);
        assert!(
            cs_compat.contains_byte(b'\''),
            "ENT_COMPAT leaves ' unescaped"
        );
        assert!(!cs_compat.contains_byte(b'"'));
        assert!(!cs_compat.contains_byte(b'<'));

        let cs_noquotes = charset_for_php_html_escape(&[s("$x"), s("ENT_NOQUOTES")]);
        assert!(
            cs_noquotes.contains_byte(b'\''),
            "ENT_NOQUOTES leaves ' unescaped"
        );
        assert!(
            cs_noquotes.contains_byte(b'"'),
            "ENT_NOQUOTES leaves \" unescaped"
        );
        assert!(!cs_noquotes.contains_byte(b'<'));
    }

    #[test]
    fn php_filter_var_rfc_character_class_transformers() {
        // RFC-5322 / PHP ext/filter email alphabet
        for flag in ["FILTER_SANITIZE_EMAIL", "FILTER_VALIDATE_EMAIL"] {
            let (cs, clears_all) =
                charset_for_php_filter_var(flag).expect("email filter charset must exist");
            assert!(!clears_all, "{flag} must not clear all hazards");
            for &blocked in b"<>\"() \t\r\n;:\\,/" {
                assert!(
                    !cs.contains_byte(blocked),
                    "{flag} must exclude {:?}",
                    blocked as char
                );
            }
            for &allowed in b"aZ09'`$|&=+-!?^_{}~@.[]" {
                assert!(
                    cs.contains_byte(allowed),
                    "{flag} must preserve {:?}",
                    allowed as char
                );
            }
            let cleared = hazards_cleared_by_charset(cs);
            assert_ne!(cleared & HAZ_PATH, 0);
            assert_ne!(cleared & HAZ_HEADER, 0);
            assert_eq!(cleared & HAZ_SQLI, 0, "single quote survives email filter");
            assert_eq!(
                cleared & HAZ_CMDI,
                0,
                "backtick/dollar/pipe survive email filter"
            );
            assert_eq!(
                cleared & HAZ_XSS,
                0,
                "single quote survives for script/attr contexts"
            );
        }

        // RFC-3986 / PHP ext/filter URL alphabet
        let (url_cs, url_all) =
            charset_for_php_filter_var("FILTER_SANITIZE_URL").expect("URL filter charset");
        assert!(!url_all);
        assert!(!url_cs.contains_byte(b' '));
        assert!(!url_cs.contains_byte(b'\r'));
        assert!(!url_cs.contains_byte(b'\n'));
        assert!(url_cs.contains_byte(b'<'));
        assert!(url_cs.contains_byte(b'\''));
        assert!(url_cs.contains_byte(b'/'));
        assert_ne!(hazards_cleared_by_charset(url_cs) & HAZ_HEADER, 0);

        // Strict numeric / bool / IP validators clear all injection hazards
        for flag in [
            "FILTER_SANITIZE_NUMBER_INT",
            "FILTER_VALIDATE_INT",
            "FILTER_SANITIZE_NUMBER_FLOAT",
            "FILTER_VALIDATE_FLOAT",
            "FILTER_VALIDATE_BOOLEAN",
            "FILTER_VALIDATE_BOOL",
            "FILTER_VALIDATE_IP",
        ] {
            let (cs, clears_all) =
                charset_for_php_filter_var(flag).expect("scalar/IP filter charset");
            assert!(clears_all, "{flag} must clear all injection hazards");
            assert!(!cs.contains_byte(b'\''));
            assert!(!cs.contains_byte(b'<'));
            assert!(!cs.contains_byte(b';'));
        }

        // Special-chars HTML escape clears HAZ_XSS
        for flag in [
            "FILTER_SANITIZE_SPECIAL_CHARS",
            "FILTER_SANITIZE_FULL_SPECIAL_CHARS",
            "FILTER_SANITIZE_ENCODED",
        ] {
            let (cs, clears_all) =
                charset_for_php_filter_var(flag).expect("special chars filter charset");
            assert!(!clears_all);
            assert_eq!(cs, MapleCharSet128::after_html_escape());
            assert_ne!(hazards_cleared_by_charset(cs) & HAZ_XSS, 0);
        }

        // Add-slashes / magic-quotes SQL quote escape
        for flag in [
            "FILTER_SANITIZE_ADD_SLASHES",
            "FILTER_SANITIZE_MAGIC_QUOTES",
        ] {
            let (cs, clears_all) =
                charset_for_php_filter_var(flag).expect("addslashes filter charset");
            assert!(!clears_all);
            assert_eq!(cs, MapleCharSet128::after_sql_escape());
        }

        // Unknown / raw flags return None
        assert!(charset_for_php_filter_var("FILTER_UNSAFE_RAW").is_none());
        assert!(charset_for_php_filter_var("FILTER_DEFAULT").is_none());
    }

    #[test]
    fn sql_backslash_escapers_never_clear_xss_and_preserve_rawtext_angle_brackets() {
        for fn_name in [
            "mysql_real_escape_string",
            "mysql_escape_string",
            "mysqli_real_escape_string",
            "real_escape_string",
            "addslashes",
        ] {
            let enc = lookup_stdlib_encoder("php", fn_name, fn_name)
                .unwrap_or_else(|| panic!("{fn_name} must classify as SqlQuoteEscape"));
            assert_eq!(enc.kind, EncoderKind::SqlQuoteEscape);
            assert_eq!(enc.clear_mask, 0, "{fn_name} must never clear HAZ_XSS");
        }
        let cs = MapleCharSet128::after_sql_escape();
        assert!(cs.contains_byte(b'<'));
        assert!(cs.contains_byte(b'>'));
        assert!(cs.contains_byte(b'/'));
        assert!(!cs.contains_byte(b'\''));
        assert_eq!(hazards_cleared_by_charset(cs) & HAZ_XSS, 0);
    }
}
