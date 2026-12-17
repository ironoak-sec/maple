//! Anchored regex-to-`MapleCharSet128` compiler, finite literal enum verifier, and
//! anchored HTTP scheme regex validator.

use std::borrow::Cow;

use maple_abi::MapleCharSet128;

use super::regex_parse::{
    ParsedRegexDelim, fold_ascii_case, has_top_level_alternation, is_escaped_at, parse_char_class,
    parse_escaped_byte, parse_posix_class, parse_quantifier_brace, parse_regex_delimiters,
    parse_unicode_property_escape, skip_balanced_group,
};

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
