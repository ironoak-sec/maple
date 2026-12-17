//! Standard-library RFC character-bijection encoder catalog, PHP HTML/filter_var transformers,
//! and Plane-3 hazard-clearing projection.

use maple_abi::{
    HAZ_CMDI, HAZ_CODEI, HAZ_HEADER, HAZ_LDAPI, HAZ_LOGI, HAZ_PATH, HAZ_REDIRECT, HAZ_SQLI,
    HAZ_SSRF, HAZ_SSTI, HAZ_XPATHI, HAZ_XSS, MapleCharSet128,
};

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
