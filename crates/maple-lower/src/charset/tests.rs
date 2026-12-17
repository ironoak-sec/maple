use maple_abi::{
    HAZ_CMDI, HAZ_CODEI, HAZ_HEADER, HAZ_LDAPI, HAZ_LOGI, HAZ_PATH, HAZ_SQLI, HAZ_SSRF, HAZ_XSS,
    MapleCharSet128,
};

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
    assert!(compile_anchored_regex_charset_for_lang(r"/^[a-z]+$/", "ruby", true, true).is_none());
    assert!(compile_anchored_regex_charset_for_lang(r"^[a-z]+$", "ruby", true, true).is_none());
    assert!(compile_anchored_regex_charset_for_lang(r"/\A[a-z]+\Z/", "ruby", true, true).is_none());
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
    let cs_php_no_d = compile_anchored_regex_charset_for_lang(r"#^[a-z0-9]+$#", "php", true, true)
        .expect("PHP #^[a-z0-9]+$# must compile");
    assert!(cs_php_no_d.contains_byte(b'\n'));
    let cleared_php_no_d = hazards_cleared_by_charset(cs_php_no_d);
    assert_ne!(cleared_php_no_d & HAZ_SQLI, 0);
    assert_ne!(cleared_php_no_d & HAZ_XSS, 0);
    assert_ne!(cleared_php_no_d & HAZ_PATH, 0);
    assert_eq!(cleared_php_no_d & HAZ_CMDI, 0);
    assert_eq!(cleared_php_no_d & HAZ_HEADER, 0);

    // PHP PCRE `$` WITH `/D` (`PCRE_DOLLAR_ENDONLY`) does NOT allow trailing `\n`!
    let cs_php_d = compile_anchored_regex_charset_for_lang(r"#^[a-z0-9]+$#D", "php", true, true)
        .expect("PHP #^[a-z0-9]+$#D must compile");
    assert!(!cs_php_d.contains_byte(b'\n'));
    let cleared_php_d = hazards_cleared_by_charset(cs_php_d);
    assert_ne!(cleared_php_d & HAZ_CMDI, 0);
    assert_ne!(cleared_php_d & HAZ_HEADER, 0);

    // Strict `\z` in PHP / Python never allows trailing `\n`!
    let cs_php_z = compile_anchored_regex_charset_for_lang(r"#\A[a-z0-9]+\z#", "php", true, true)
        .expect("PHP \\A...\\z must compile");
    assert!(!cs_php_z.contains_byte(b'\n'));
    assert_ne!(hazards_cleared_by_charset(cs_php_z) & HAZ_CMDI, 0);
    assert_ne!(hazards_cleared_by_charset(cs_php_z) & HAZ_HEADER, 0);

    // JS `$` does NOT match trailing `\n`!
    let cs_js = compile_anchored_regex_charset_for_lang(r"/^[a-z0-9]+$/", "javascript", true, true)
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
    let cs_py_match = compile_anchored_regex_charset_for_lang("^[a-z0-9]+$", "python", false, true)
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
        let (cs, clears_all) = charset_for_php_filter_var(flag).expect("scalar/IP filter charset");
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
        let (cs, clears_all) = charset_for_php_filter_var(flag).expect("addslashes filter charset");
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
