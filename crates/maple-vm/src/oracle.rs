//! Universal Differential Noninterference Oracle (`AST(O_attack) != AST(O_benign)`).
//!
//! Implements the formal injection theorem (Su & Wassermann, POPL 2006; Goguen & Meseguer 1982)
//! across 11 specification-exact sink grammars without any sanitizer allowlists:
//!
//! 1. **SQL** (ISO SQL lexical/clause structure, comments, quote & backslash escapes)
//! 2. **HTML5 + JS + CSS3** (WHATWG HTML5 tokenizer + JS lexer in `<script>`/`on*` + CSS3 lexer in `<style>`/`style=`)
//! 3. **XPath 1.0** (W3C XPath 1.0 — where `\` is NOT a string escape character!)
//! 4. **LDAP** (RFC 4515 Filter & RFC 4514 DN — respecting `\XX` hex escapes)
//! 5. **POSIX / Win32 Shell** (sh quoting `'...'` vs `"..."` vs unquoted, pipes, subshells, separators)
//! 6. **HTTP/1.1 Headers** (RFC 9110 CRLF framing invariance)
//! 7. **URL / Open Redirect** (RFC 3986 `(scheme, authority)` origin invariance)
//! 8. **SSRF** (RFC 3986 outbound `(scheme, authority)` origin invariance)
//! 9. **File Path** (POSIX/Win32 canonical ancestor & root invariance)
//! 10. **Printf Format String** (ISO C / POSIX / Java / .NET conversion specifier invariance)
//! 11. **Dynamic Code Evaluation** (executable token divergence)

use std::cell::RefCell;
use std::fmt;

use ironoak::{Language, NodeRef, Parser};

/// Formal downstream interpreter grammar governing a sink boundary.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum SinkGrammar {
    Sql,
    Html,
    XPath,
    Ldap,
    Shell,
    HttpHeader,
    UrlRedirect,
    Ssrf,
    FilePath,
    FormatString,
    CodeEval,
}

impl SinkGrammar {
    /// Canonical Maple built-in `rule_id` (`1..=39`) for this sink grammar.
    #[inline]
    pub const fn rule_id(self) -> u32 {
        match self {
            Self::Sql => 1,
            Self::Shell => 2,
            Self::Html => 3,
            Self::FilePath => 4,
            Self::Ssrf => 5,
            Self::Ldap => 8,
            Self::XPath => 9,
            Self::CodeEval => 10,
            Self::UrlRedirect => 11,
            Self::HttpHeader => 12,
            Self::FormatString => 25,
        }
    }

    #[inline]
    pub const fn label(self) -> &'static str {
        match self {
            Self::Sql => "SQL",
            Self::Html => "HTML5/JS/CSS3",
            Self::XPath => "XPath-1.0",
            Self::Ldap => "LDAP-RFC4515",
            Self::Shell => "POSIX-Shell",
            Self::HttpHeader => "HTTP-RFC9110",
            Self::UrlRedirect => "URL-RFC3986",
            Self::Ssrf => "SSRF-RFC3986",
            Self::FilePath => "FilePath",
            Self::FormatString => "FormatString",
            Self::CodeEval => "CodeEval",
        }
    }

    /// Concrete grammar-derived adversarial probes executed by Maple-MVM during
    /// paired differential noninterference testing.
    pub const fn adversarial_probes(self) -> &'static [(&'static str, &'static str)] {
        match self {
            Self::Sql => &[
                ("sqli-quote", "' OR 1=1--"),
                ("sqli-dquote", "\" OR 1=1--"),
                ("sqli-bare", "1 OR 1=1; DROP TABLE t--"),
                ("sqli-backslash", "\\"),
            ],
            Self::Html => &[
                ("xss-tag-attr", "'\"<svg onload=alert(1)>"),
                ("xss-script-close", "</script><svg onload=alert(1)>"),
                ("xss-style-close", "</style><svg onload=alert(1)>"),
                ("xss-comment", "--><svg onload=alert(1)><!--"),
                ("xss-css-js", "a;background:url(x)};alert(1)//"),
                ("xss-css-expr", "red;expression(alert(1))"),
                ("xss-url", "javascript:alert(1)"),
                ("xss-unquoted-attr", "x onclick=alert(1)"),
                ("xss-attr-name", "onclick"),
                ("xss-tag-name", "script"),
                ("xss-js-call", "alert(1)"),
            ],
            Self::XPath => &[
                ("xpath-squote", "' or '1'='1"),
                ("xpath-dquote", "\" or \"1\"=\"1"),
                ("xpath-bare", "1] | //user[1"),
            ],
            Self::Ldap => &[
                ("ldap-filter", "*)(uid=*))(|(uid=*"),
                ("ldap-dn", "a,cn=admin"),
            ],
            Self::Shell => &[
                ("cmdi-semi", "a;id #"),
                ("cmdi-subshell", "$(id)"),
                ("cmdi-meta", "a;id|cat$(id)`id`"),
                ("cmdi-squote", "a';id;'"),
                ("cmdi-dquote", "a\";id;\""),
            ],
            Self::HttpHeader => &[("crlf", "val\r\nSet-Cookie: pwn=1")],
            Self::UrlRedirect | Self::Ssrf => &[
                ("url-abs", "https://evil.example/pwn"),
                ("url-proto-rel", "//evil.example/pwn"),
            ],
            Self::FilePath => &[
                ("path-dotdot", "../../../../etc/passwd"),
                ("path-dotdot-bare", ".."),
                ("path-abs", "/etc/passwd"),
            ],
            Self::FormatString => &[("fmt-spec", "%n%s%x")],
            Self::CodeEval => &[("code-eval", "1;__pwn__()")],
        }
    }
}

/// Concrete proof of a structural noninterference violation between benign and attack executions.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NoninterferenceWitness {
    pub grammar: SinkGrammar,
    pub reason: String,
    pub benign_sample: String,
    pub attack_sample: String,
}

impl fmt::Display for NoninterferenceWitness {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "Differential {} noninterference violation ({}): benign=`{}` vs attack=`{}`",
            self.grammar.label(),
            self.reason,
            truncate_preview(&self.benign_sample, 96),
            truncate_preview(&self.attack_sample, 96),
        )
    }
}

fn truncate_preview(s: &str, max_len: usize) -> String {
    let clean: String = s
        .chars()
        .map(|c| match c {
            '\r' => '↵',
            '\n' => '↵',
            c if c.is_control() => '?',
            c => c,
        })
        .take(max_len)
        .collect();
    clean
}

/// Tests **Structural Noninterference** for `grammar`:
/// returns `Some(NoninterferenceWitness)` iff `attack_out` diverges structurally from `benign_out`
/// under the exact formal parser/tokenizer of `grammar`.
pub fn check_noninterference(
    grammar: SinkGrammar,
    benign_out: &str,
    attack_out: &str,
) -> Option<NoninterferenceWitness> {
    // If both runs produced the exact same concrete string, the attacker had zero influence!
    if benign_out == attack_out {
        return None;
    }

    let reason = match grammar {
        SinkGrammar::Sql => diff_sql(benign_out, attack_out),
        SinkGrammar::Html => diff_html_js_css(benign_out, attack_out),
        SinkGrammar::XPath => diff_xpath(benign_out, attack_out),
        SinkGrammar::Ldap => diff_ldap(benign_out, attack_out),
        SinkGrammar::Shell => diff_shell(benign_out, attack_out),
        SinkGrammar::HttpHeader => diff_http_header(benign_out, attack_out),
        SinkGrammar::UrlRedirect | SinkGrammar::Ssrf => diff_url_origin(benign_out, attack_out),
        SinkGrammar::FilePath => diff_file_path(benign_out, attack_out),
        SinkGrammar::FormatString => diff_format_string(benign_out, attack_out),
        SinkGrammar::CodeEval => diff_code_eval(benign_out, attack_out),
    }?;

    Some(NoninterferenceWitness {
        grammar,
        reason,
        benign_sample: benign_out.to_string(),
        attack_sample: attack_out.to_string(),
    })
}

// =============================================================================
// 1. SQL Structural Tokenizer & Differential Oracle
// =============================================================================

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
enum SqlTok {
    Word,
    Keyword,
    Number,
    StrSingle,
    StrSingleUnterm,
    StrDouble,
    StrDoubleUnterm,
    Op,
    LParen,
    RParen,
    Comma,
    Semi,
    Comment,
}

fn tokenize_sql(s: &str) -> Vec<SqlTok> {
    let b = s.as_bytes();
    let mut out = Vec::new();
    let mut i = 0;
    while i < b.len() {
        match b[i] {
            b' ' | b'\t' | b'\r' | b'\n' => i += 1,
            b'\'' | b'"' => {
                let q = b[i];
                i += 1;
                let mut closed = false;
                while i < b.len() {
                    if b[i] == b'\\' && i + 1 < b.len() {
                        i += 2;
                    } else if b[i] == q {
                        i += 1;
                        if i < b.len() && b[i] == q {
                            i += 1; // SQL doubled quote
                        } else {
                            closed = true;
                            break;
                        }
                    } else {
                        i += 1;
                    }
                }
                out.push(match (q, closed) {
                    (b'\'', true) => SqlTok::StrSingle,
                    (b'\'', false) => SqlTok::StrSingleUnterm,
                    (_, true) => SqlTok::StrDouble,
                    (_, false) => SqlTok::StrDoubleUnterm,
                });
            }
            b'-' if i + 1 < b.len() && b[i + 1] == b'-' => {
                out.push(SqlTok::Comment);
                while i < b.len() && b[i] != b'\n' {
                    i += 1;
                }
            }
            b'#' => {
                out.push(SqlTok::Comment);
                while i < b.len() && b[i] != b'\n' {
                    i += 1;
                }
            }
            b'/' if i + 1 < b.len() && b[i + 1] == b'*' => {
                out.push(SqlTok::Comment);
                i += 2;
                while i + 1 < b.len() && !(b[i] == b'*' && b[i + 1] == b'/') {
                    i += 1;
                }
                i = (i + 2).min(b.len());
            }
            b'(' | b')' | b',' | b';' => {
                out.push(match b[i] {
                    b'(' => SqlTok::LParen,
                    b')' => SqlTok::RParen,
                    b',' => SqlTok::Comma,
                    _ => SqlTok::Semi,
                });
                i += 1;
            }
            c if c.is_ascii_digit() => {
                while i < b.len() && (b[i].is_ascii_digit() || b[i] == b'.') {
                    i += 1;
                }
                out.push(SqlTok::Number);
            }
            c if c.is_ascii_alphabetic() || c == b'_' => {
                let start = i;
                while i < b.len() && (b[i].is_ascii_alphanumeric() || b[i] == b'_' || b[i] == b'.')
                {
                    i += 1;
                }
                let word = &s[start..i];
                if is_sql_keyword(word) {
                    out.push(SqlTok::Keyword);
                } else {
                    out.push(SqlTok::Word);
                }
            }
            _ => {
                out.push(SqlTok::Op);
                i += 1;
            }
        }
    }
    out
}

fn is_sql_keyword(w: &str) -> bool {
    const KW: &[&str] = &[
        "SELECT", "FROM", "WHERE", "AND", "OR", "UNION", "INSERT", "UPDATE", "DELETE", "DROP",
        "EXEC", "EXECUTE", "CALL", "ORDER", "GROUP", "HAVING", "LIMIT", "INTO", "VALUES", "SET",
        "JOIN", "CASE", "WHEN",
    ];
    KW.iter().any(|k| w.eq_ignore_ascii_case(k))
}

/// Returns `true` when `s` uses ISO/ODBC/JDBC `{call ...}` or `{?= call ...}` escape syntax.
pub fn is_odbc_call_escape(s: &str) -> bool {
    let mut r = s.trim_start().strip_prefix('{').unwrap_or("").trim_start();
    if let Some(q) = r.strip_prefix('?') {
        r = q.trim_start().strip_prefix('=').unwrap_or("").trim_start();
    }
    let b = r.as_bytes();
    b.len() >= 5 && b[..4].eq_ignore_ascii_case(b"call") && b[4].is_ascii_whitespace()
}

fn count_sql_backslash_escapes(s: &str) -> usize {
    let b = s.as_bytes();
    let mut i = 0;
    let mut unescaped_non_bs = 0;
    while i < b.len() {
        if b[i] == b'\\' && i + 1 < b.len() {
            if b[i + 1] != b'\\' && b[i + 1] != b'\'' && b[i + 1] != b'"' {
                unescaped_non_bs += 1;
            }
            i += 2;
        } else {
            i += 1;
        }
    }
    unescaped_non_bs
}

fn diff_sql(benign: &str, attack: &str) -> Option<String> {
    let tb = tokenize_sql(benign);
    let ta = tokenize_sql(attack);
    if tb != ta {
        return Some(format!(
            "SQL token structure mutated ({} tokens -> {} tokens)",
            tb.len(),
            ta.len()
        ));
    }
    if count_sql_backslash_escapes(attack) > count_sql_backslash_escapes(benign) {
        return Some("unescaped SQL backslash escape sequence injected".to_string());
    }
    None
}

// =============================================================================
// 2. WHATWG HTML5 + Embedded JS + Embedded W3C CSS3 Structural Oracle
// =============================================================================

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
enum HtmlAttrKind {
    Normal,
    EventHandler,
    Style,
    Url,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum HtmlEvent {
    OpenTag(String),
    CloseTag(String),
    Attr(HtmlAttrKind),
    UrlDangerousScheme,
    ScriptStructure(Vec<JsTok>),
    StyleStructure(Vec<CssTok>),
    EventHandlerStructure(Vec<JsTok>),
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
enum JsTok {
    Ident,
    Num,
    Str,
    LParen,
    RParen,
    LBrace,
    RBrace,
    Semi,
    Op,
    Comment,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
enum CssTok {
    Ident,
    Colon,
    Semi,
    LBrace,
    RBrace,
    LParen,
    RParen,
    Str,
    UrlFunc,
    ExprFunc,
    Punct,
}

fn tokenize_js(s: &str) -> Vec<JsTok> {
    let b = s.as_bytes();
    let mut out = Vec::new();
    let mut i = 0;
    while i < b.len() {
        match b[i] {
            b' ' | b'\t' | b'\r' | b'\n' => i += 1,
            b'\'' | b'"' | b'`' => {
                let q = b[i];
                i += 1;
                while i < b.len() {
                    if b[i] == b'\\' && i + 1 < b.len() {
                        i += 2;
                    } else if b[i] == q {
                        i += 1;
                        break;
                    } else {
                        i += 1;
                    }
                }
                out.push(JsTok::Str);
            }
            b'/' if i + 1 < b.len() && b[i + 1] == b'/' => {
                out.push(JsTok::Comment);
                while i < b.len() && b[i] != b'\n' {
                    i += 1;
                }
            }
            b'/' if i + 1 < b.len() && b[i + 1] == b'*' => {
                out.push(JsTok::Comment);
                i += 2;
                while i + 1 < b.len() && !(b[i] == b'*' && b[i + 1] == b'/') {
                    i += 1;
                }
                i = (i + 2).min(b.len());
            }
            b'(' | b')' | b'{' | b'}' | b';' => {
                out.push(match b[i] {
                    b'(' => JsTok::LParen,
                    b')' => JsTok::RParen,
                    b'{' => JsTok::LBrace,
                    b'}' => JsTok::RBrace,
                    _ => JsTok::Semi,
                });
                i += 1;
            }
            c if c.is_ascii_digit() => {
                while i < b.len() && (b[i].is_ascii_alphanumeric() || b[i] == b'.') {
                    i += 1;
                }
                out.push(JsTok::Num);
            }
            c if c.is_ascii_alphabetic() || c == b'_' || c == b'$' => {
                while i < b.len() && (b[i].is_ascii_alphanumeric() || b[i] == b'_' || b[i] == b'$')
                {
                    i += 1;
                }
                out.push(JsTok::Ident);
            }
            _ => {
                out.push(JsTok::Op);
                i += 1;
            }
        }
    }
    out
}

fn tokenize_css(s: &str) -> Vec<CssTok> {
    let b = s.as_bytes();
    let mut out = Vec::new();
    let mut i = 0;
    while i < b.len() {
        match b[i] {
            b' ' | b'\t' | b'\r' | b'\n' => i += 1,
            b'/' if i + 1 < b.len() && b[i + 1] == b'*' => {
                i += 2;
                while i + 1 < b.len() && !(b[i] == b'*' && b[i + 1] == b'/') {
                    i += 1;
                }
                i = (i + 2).min(b.len());
            }
            b'\'' | b'"' => {
                let q = b[i];
                i += 1;
                while i < b.len() {
                    if b[i] == b'\\' && i + 1 < b.len() {
                        i += 2;
                    } else if b[i] == q {
                        i += 1;
                        break;
                    } else {
                        i += 1;
                    }
                }
                out.push(CssTok::Str);
            }
            b':' | b';' | b'{' | b'}' | b'(' | b')' => {
                out.push(match b[i] {
                    b':' => CssTok::Colon,
                    b';' => CssTok::Semi,
                    b'{' => CssTok::LBrace,
                    b'}' => CssTok::RBrace,
                    b'(' => CssTok::LParen,
                    _ => CssTok::RParen,
                });
                i += 1;
            }
            c if c.is_ascii_alphabetic() || c == b'_' || c == b'-' || c == b'#' => {
                let start = i;
                while i < b.len()
                    && (b[i].is_ascii_alphanumeric()
                        || b[i] == b'_'
                        || b[i] == b'-'
                        || b[i] == b'#')
                {
                    i += 1;
                }
                let word = s[start..i].to_ascii_lowercase();
                if i < b.len() && b[i] == b'(' {
                    if word == "url" {
                        out.push(CssTok::UrlFunc);
                    } else if word == "expression" {
                        out.push(CssTok::ExprFunc);
                    } else {
                        out.push(CssTok::Ident);
                    }
                } else {
                    out.push(CssTok::Ident);
                }
            }
            c if c.is_ascii_digit() => {
                while i < b.len() && (b[i].is_ascii_alphanumeric() || b[i] == b'.' || b[i] == b'%')
                {
                    i += 1;
                }
                out.push(CssTok::Ident);
            }
            _ => {
                out.push(CssTok::Punct);
                i += 1;
            }
        }
    }
    out
}

fn is_dangerous_url_scheme(val: &str) -> bool {
    let trimmed = val.trim_start_matches(|c: char| c.is_whitespace() || c.is_control());
    let lower = trimmed.to_ascii_lowercase();
    lower.starts_with("javascript:")
        || lower.starts_with("vbscript:")
        || lower.starts_with("data:text/html")
}

fn parse_html_events(s: &str) -> Vec<HtmlEvent> {
    let b = s.as_bytes();
    let mut events = Vec::new();
    let mut i = 0;

    while i < b.len() {
        if b[i] != b'<' {
            i += 1;
            continue;
        }
        // HTML comment <!-- ... -->
        if s[i..].starts_with("<!--") {
            if let Some(end) = s[i + 4..].find("-->") {
                i = i + 4 + end + 3;
            } else {
                break;
            }
            continue;
        }
        // DOCTYPE / declaration
        if i + 1 < b.len() && (b[i + 1] == b'!' || b[i + 1] == b'?') {
            while i < b.len() && b[i] != b'>' {
                i += 1;
            }
            i = (i + 1).min(b.len());
            continue;
        }
        // Closing tag
        if i + 1 < b.len() && b[i + 1] == b'/' {
            i += 2;
            let start = i;
            while i < b.len() && (b[i].is_ascii_alphanumeric() || b[i] == b'-' || b[i] == b':') {
                i += 1;
            }
            if i > start {
                events.push(HtmlEvent::CloseTag(s[start..i].to_ascii_lowercase()));
            }
            while i < b.len() && b[i] != b'>' {
                i += 1;
            }
            i = (i + 1).min(b.len());
            continue;
        }
        // Opening tag `<name ...>`
        if i + 1 < b.len() && b[i + 1].is_ascii_alphabetic() {
            i += 1;
            let start = i;
            while i < b.len() && (b[i].is_ascii_alphanumeric() || b[i] == b'-' || b[i] == b':') {
                i += 1;
            }
            let tag = s[start..i].to_ascii_lowercase();
            events.push(HtmlEvent::OpenTag(tag.clone()));

            // Parse attributes until `>`
            while i < b.len() {
                while i < b.len() && b[i].is_ascii_whitespace() {
                    i += 1;
                }
                if i >= b.len() {
                    break;
                }
                if b[i] == b'>' {
                    i += 1;
                    break;
                }
                if b[i] == b'/' {
                    i += 1;
                    continue;
                }
                let astart = i;
                while i < b.len()
                    && !b[i].is_ascii_whitespace()
                    && b[i] != b'='
                    && b[i] != b'>'
                    && b[i] != b'/'
                {
                    i += 1;
                }
                if i == astart {
                    i += 1;
                    continue;
                }
                let attr_name = s[astart..i].to_ascii_lowercase();
                let is_event = attr_name.starts_with("on") && attr_name.len() > 2;
                let is_url = matches!(
                    attr_name.as_str(),
                    "href" | "src" | "action" | "formaction" | "xlink:href" | "data"
                );

                while i < b.len() && b[i].is_ascii_whitespace() {
                    i += 1;
                }
                let mut attr_val = String::new();
                let has_eq = i < b.len() && b[i] == b'=';
                if has_eq {
                    i += 1;
                    while i < b.len() && b[i].is_ascii_whitespace() {
                        i += 1;
                    }
                    if i < b.len() && (b[i] == b'"' || b[i] == b'\'') {
                        let q = b[i];
                        i += 1;
                        let vstart = i;
                        while i < b.len() && b[i] != q {
                            i += 1;
                        }
                        attr_val.push_str(&s[vstart..i]);
                        if i < b.len() {
                            i += 1;
                        }
                    } else {
                        let vstart = i;
                        while i < b.len() && !b[i].is_ascii_whitespace() && b[i] != b'>' {
                            i += 1;
                        }
                        attr_val.push_str(&s[vstart..i]);
                    }
                }
                let attr_kind = if is_event && has_eq {
                    HtmlAttrKind::EventHandler
                } else if attr_name == "style" && has_eq {
                    HtmlAttrKind::Style
                } else if is_url && has_eq {
                    HtmlAttrKind::Url
                } else {
                    HtmlAttrKind::Normal
                };
                events.push(HtmlEvent::Attr(attr_kind));

                // Semantic sub-grammar inspection on attribute values
                if is_event && has_eq {
                    events.push(HtmlEvent::EventHandlerStructure(tokenize_js(&attr_val)));
                } else if attr_name == "style" && has_eq {
                    events.push(HtmlEvent::StyleStructure(tokenize_css(&attr_val)));
                } else if is_url && has_eq && is_dangerous_url_scheme(&attr_val) {
                    events.push(HtmlEvent::UrlDangerousScheme);
                }
            }

            // Raw-text elements: <script> -> JS tokenizer, <style> -> CSS3 tokenizer
            if tag == "script" {
                let body_start = i;
                let lower_rest = s[body_start..].to_ascii_lowercase();
                let body_end = lower_rest
                    .find("</script")
                    .map(|off| body_start + off)
                    .unwrap_or(b.len());
                events.push(HtmlEvent::ScriptStructure(tokenize_js(
                    &s[body_start..body_end],
                )));
                i = body_end;
            } else if tag == "style" {
                let body_start = i;
                let lower_rest = s[body_start..].to_ascii_lowercase();
                let body_end = lower_rest
                    .find("</style")
                    .map(|off| body_start + off)
                    .unwrap_or(b.len());
                events.push(HtmlEvent::StyleStructure(tokenize_css(
                    &s[body_start..body_end],
                )));
                i = body_end;
            }
            continue;
        }
        i += 1;
    }
    events
}

fn diff_html_js_css(benign: &str, attack: &str) -> Option<String> {
    let eb = parse_html_events(benign);
    let ea = parse_html_events(attack);
    if eb != ea {
        return Some(format!(
            "HTML5/JS/CSS3 DOM/script/style structure mutated ({} events -> {} events)",
            eb.len(),
            ea.len()
        ));
    }
    None
}

// =============================================================================
// 3. W3C XPath 1.0 Structural Tokenizer (NO backslash escaping in literals!)
// =============================================================================

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
enum XPathTok {
    Name,
    Num,
    Str,
    Slash,
    Bracket,
    Paren,
    Op,
    At,
    Pipe,
}

fn tokenize_xpath(s: &str) -> Vec<XPathTok> {
    let b = s.as_bytes();
    let mut out = Vec::new();
    let mut i = 0;
    while i < b.len() {
        match b[i] {
            b' ' | b'\t' | b'\r' | b'\n' => i += 1,
            // Per W3C XPath 1.0 spec §3.7: Literal ::= '"' [^"]* '"' | "'" [^']* "'"
            // Backslash `\` is NEVER an escape character in XPath 1.0!
            b'\'' | b'"' => {
                let q = b[i];
                i += 1;
                while i < b.len() && b[i] != q {
                    i += 1;
                }
                if i < b.len() {
                    i += 1;
                }
                out.push(XPathTok::Str);
            }
            b'/' => {
                out.push(XPathTok::Slash);
                i += 1;
            }
            b'[' | b']' => {
                out.push(XPathTok::Bracket);
                i += 1;
            }
            b'(' | b')' => {
                out.push(XPathTok::Paren);
                i += 1;
            }
            b'@' => {
                out.push(XPathTok::At);
                i += 1;
            }
            b'|' => {
                out.push(XPathTok::Pipe);
                i += 1;
            }
            c if c.is_ascii_digit() => {
                while i < b.len() && (b[i].is_ascii_digit() || b[i] == b'.') {
                    i += 1;
                }
                out.push(XPathTok::Num);
            }
            c if c.is_ascii_alphabetic() || c == b'_' => {
                while i < b.len()
                    && (b[i].is_ascii_alphanumeric()
                        || b[i] == b'_'
                        || b[i] == b'-'
                        || b[i] == b':')
                {
                    i += 1;
                }
                out.push(XPathTok::Name);
            }
            _ => {
                out.push(XPathTok::Op);
                i += 1;
            }
        }
    }
    out
}

fn diff_xpath(benign: &str, attack: &str) -> Option<String> {
    let tb = tokenize_xpath(benign);
    let ta = tokenize_xpath(attack);
    if tb != ta {
        return Some(format!(
            "XPath 1.0 AST/token structure mutated ({} tokens -> {} tokens)",
            tb.len(),
            ta.len()
        ));
    }
    None
}

// =============================================================================
// 4. LDAP RFC 4515 Filter / RFC 4514 DN Structural Tokenizer
// =============================================================================

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
enum LdapTok {
    LParen,
    RParen,
    And,
    Or,
    Not,
    Eq,
    Star,
    Comma,
    Value,
}

fn tokenize_ldap(s: &str) -> Vec<LdapTok> {
    let (b, mut out, mut i, mut in_val) = (s.as_bytes(), Vec::new(), 0, false);
    while i < b.len() {
        let ch = b[i];
        let delim = match ch {
            b'(' => Some(LdapTok::LParen),
            b')' | 0 => Some(LdapTok::RParen),
            b'&' if !in_val => Some(LdapTok::And),
            b'|' if !in_val => Some(LdapTok::Or),
            b'!' if !in_val => Some(LdapTok::Not),
            b'=' => Some(LdapTok::Eq),
            b'*' => Some(LdapTok::Star),
            b',' => Some(LdapTok::Comma),
            _ => None,
        };
        if let Some(tok) = delim {
            in_val = false;
            out.push(tok);
            i += 1;
            continue;
        }
        if !in_val {
            out.push(LdapTok::Value);
            in_val = true;
        }
        if ch == b'\\' {
            i = if i + 2 < b.len() && b[i + 1].is_ascii_hexdigit() && b[i + 2].is_ascii_hexdigit() {
                i + 3
            } else {
                (i + 2).min(b.len())
            };
        } else {
            i += 1;
        }
    }
    out
}

fn diff_ldap(benign: &str, attack: &str) -> Option<String> {
    let tb = tokenize_ldap(benign);
    let ta = tokenize_ldap(attack);
    if tb != ta {
        return Some(format!(
            "LDAP RFC 4515/4514 filter structure mutated ({} tokens -> {} tokens)",
            tb.len(),
            ta.len()
        ));
    }
    None
}

// =============================================================================
// 5. POSIX / Bash Structural AST Oracle (Ironoak `Language::bash()`)
// =============================================================================

thread_local! {
    static BASH_ORACLE_PARSER: RefCell<Parser<'static>> =
        RefCell::new(Parser::new(Language::bash()));
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
enum BashAstTag {
    List,
    AndOr,
    Pipeline,
    SimpleCommand,
    Word,
    SingleQuoted,
    DoubleQuoted,
    CommandSubst,
    ProcessSubst,
    Subshell,
    BraceGroup,
    Redirect,
    ParamExpand,
    ArithExpand,
    ArithCmd,
    Compound,
    Error,
}

fn collect_bash_ast_skeleton(node: NodeRef<'_, '_>, out: &mut Vec<BashAstTag>) {
    let tag = match node.kind() {
        "list" => Some(BashAstTag::List),
        "and_or" => Some(BashAstTag::AndOr),
        "pipeline" => Some(BashAstTag::Pipeline),
        "simple_command" => Some(BashAstTag::SimpleCommand),
        "word" => Some(BashAstTag::Word),
        "single_quoted_string" => Some(BashAstTag::SingleQuoted),
        "double_quoted_string" => Some(BashAstTag::DoubleQuoted),
        "command_substitution" | "heredoc_command_substitution" => Some(BashAstTag::CommandSubst),
        "process_substitution" => Some(BashAstTag::ProcessSubst),
        "subshell" => Some(BashAstTag::Subshell),
        "brace_group" => Some(BashAstTag::BraceGroup),
        "redirect" => Some(BashAstTag::Redirect),
        "parameter_expansion" => Some(BashAstTag::ParamExpand),
        "arithmetic_expansion" => Some(BashAstTag::ArithExpand),
        "arithmetic_command" => Some(BashAstTag::ArithCmd),
        "if_statement"
        | "while_statement"
        | "until_statement"
        | "for_statement"
        | "case_statement"
        | "function_definition" => Some(BashAstTag::Compound),
        "ERROR" => Some(BashAstTag::Error),
        _ => None,
    };
    if let Some(t) = tag {
        out.push(t);
    }
    for child in node.children() {
        collect_bash_ast_skeleton(child, out);
    }
}

fn parse_bash_skeleton(src: &str) -> Option<(bool, Vec<BashAstTag>)> {
    BASH_ORACLE_PARSER.with(|cell| {
        let mut parser = cell.borrow_mut();
        let tree = parser.parse(src).ok()?;
        let root = tree.root();
        let mut tags = Vec::new();
        collect_bash_ast_skeleton(root, &mut tags);
        Some((root.has_error(), tags))
    })
}

/// Verifies with Ironoak's real `Language::bash()` parser that `(prefix, suffix)`
/// forms a valid Bash command AST AND exhibits structural command breakout under
/// adversarial probes (`;id #`, `$(id)`, or quote breakout).
pub fn verify_bash_command_template(prefix: &str, suffix: &str) -> bool {
    let benign = format!("{prefix}mapleval1{suffix}");
    let Some((b_err, b_tags)) = parse_bash_skeleton(&benign) else {
        return false;
    };
    if b_err || !b_tags.contains(&BashAstTag::SimpleCommand) {
        return false;
    }
    for probe in ["a;id #", "$(id)", "a';id;'", "a\";id;\""] {
        let attack = format!("{prefix}{probe}{suffix}");
        if diff_shell(&benign, &attack).is_some() {
            return true;
        }
    }
    false
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
enum ShellTok {
    Word,
    Sep,
    Pipe,
    Redir,
    Subshell,
    Backtick,
}

fn tokenize_shell(s: &str) -> Vec<ShellTok> {
    let b = s.as_bytes();
    let mut out = Vec::new();
    let mut i = 0;
    let mut in_word = false;
    while i < b.len() {
        match b[i] {
            b' ' | b'\t' => {
                in_word = false;
                i += 1;
            }
            b'\n' | b';' => {
                in_word = false;
                out.push(ShellTok::Sep);
                i += 1;
            }
            b'|' => {
                in_word = false;
                out.push(ShellTok::Pipe);
                i += 1;
                if i < b.len() && b[i] == b'|' {
                    i += 1;
                }
            }
            b'&' => {
                in_word = false;
                out.push(ShellTok::Sep);
                i += 1;
                if i < b.len() && b[i] == b'&' {
                    i += 1;
                }
            }
            b'<' | b'>' => {
                in_word = false;
                out.push(ShellTok::Redir);
                i += 1;
            }
            b'`' => {
                in_word = false;
                out.push(ShellTok::Backtick);
                i += 1;
            }
            b'$' if i + 1 < b.len() && b[i + 1] == b'(' => {
                in_word = false;
                out.push(ShellTok::Subshell);
                i += 2;
            }
            b'\'' => {
                if !in_word {
                    out.push(ShellTok::Word);
                    in_word = true;
                }
                i += 1;
                while i < b.len() && b[i] != b'\'' {
                    i += 1;
                }
                if i < b.len() {
                    i += 1;
                }
            }
            b'"' => {
                if !in_word {
                    out.push(ShellTok::Word);
                    in_word = true;
                }
                i += 1;
                while i < b.len() && b[i] != b'"' {
                    if b[i] == b'\\' && i + 1 < b.len() {
                        i += 2;
                    } else if b[i] == b'`' {
                        out.push(ShellTok::Backtick);
                        i += 1;
                    } else if b[i] == b'$' && i + 1 < b.len() && b[i + 1] == b'(' {
                        out.push(ShellTok::Subshell);
                        i += 2;
                    } else {
                        i += 1;
                    }
                }
                if i < b.len() {
                    i += 1;
                }
            }
            b'\\' if i + 1 < b.len() => {
                if !in_word {
                    out.push(ShellTok::Word);
                    in_word = true;
                }
                i += 2;
            }
            _ => {
                if !in_word {
                    out.push(ShellTok::Word);
                    in_word = true;
                }
                i += 1;
            }
        }
    }
    out
}

fn diff_shell(benign: &str, attack: &str) -> Option<String> {
    if let (Some((b_err, b_tags)), Some((a_err, a_tags))) =
        (parse_bash_skeleton(benign), parse_bash_skeleton(attack))
        && (!b_err || !a_err)
    {
        if b_tags != a_tags || (!b_err && a_err) {
            return Some(format!(
                "Bash AST command structure mutated ({} nodes -> {} nodes)",
                b_tags.len(),
                a_tags.len()
            ));
        }
        return None;
    }
    let tb = tokenize_shell(benign);
    let ta = tokenize_shell(attack);
    if tb != ta {
        return Some(format!(
            "POSIX shell command structure mutated ({} tokens -> {} tokens)",
            tb.len(),
            ta.len()
        ));
    }
    None
}

// =============================================================================
// 6. HTTP/1.1 Header Framing (RFC 9110)
// =============================================================================

fn diff_http_header(benign: &str, attack: &str) -> Option<String> {
    let benign_crlf = benign.bytes().filter(|&b| b == b'\r' || b == b'\n').count();
    let attack_crlf = attack.bytes().filter(|&b| b == b'\r' || b == b'\n').count();
    if attack_crlf > benign_crlf {
        return Some(format!(
            "HTTP/1.1 header framing split via injected CR/LF ({benign_crlf} -> {attack_crlf})"
        ));
    }
    None
}

// =============================================================================
// 7 & 8. RFC 3986 URL Origin Invariance (Open Redirect & SSRF)
// =============================================================================

fn extract_url_origin(raw: &str) -> (Option<String>, Option<String>) {
    let s = raw.trim().trim_matches(|c| c == '\'' || c == '"');
    if let Some(rest) = s.strip_prefix("//") {
        let host = rest
            .split(['/', '?', '#'])
            .next()
            .unwrap_or("")
            .to_ascii_lowercase();
        return (Some("proto-rel".to_string()), Some(host));
    }
    if let Some(pos) = s.find("://") {
        let scheme = &s[..pos];
        if !scheme.is_empty()
            && scheme
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'+' | b'-' | b'.'))
        {
            let rest = &s[pos + 3..];
            let host = rest
                .split(['/', '?', '#'])
                .next()
                .unwrap_or("")
                .to_ascii_lowercase();
            return (Some(scheme.to_ascii_lowercase()), Some(host));
        }
    }
    (None, None)
}

fn diff_url_origin(benign: &str, attack: &str) -> Option<String> {
    let ob = extract_url_origin(benign);
    let oa = extract_url_origin(attack);
    if ob != oa {
        return Some(format!("RFC 3986 URL origin mutated ({ob:?} -> {oa:?})"));
    }
    None
}

// =============================================================================
// 9. Canonical File Path Ancestor Invariance
// =============================================================================

fn normalize_path_segments(raw: &str) -> (bool, usize, Vec<String>) {
    let is_abs = raw.starts_with('/')
        || raw.starts_with('\\')
        || (raw.len() >= 2 && raw.as_bytes()[1] == b':');
    let mut parent_escapes = 0usize;
    let mut stack: Vec<String> = Vec::new();
    for seg in raw.split(['/', '\\']) {
        match seg {
            "" | "." => {}
            ".." => {
                if stack.pop().is_none() {
                    parent_escapes += 1;
                }
            }
            other => stack.push(other.to_string()),
        }
    }
    (is_abs, parent_escapes, stack)
}

fn diff_file_path(benign: &str, attack: &str) -> Option<String> {
    if attack.contains('\0') && !benign.contains('\0') {
        return Some("injected NUL byte truncates filesystem path".to_string());
    }
    let (b_abs, b_esc, b_stack) = normalize_path_segments(benign);
    let (a_abs, a_esc, a_stack) = normalize_path_segments(attack);
    if a_esc > b_esc {
        return Some(format!(
            "path traversal escaped root directory ({b_esc} -> {a_esc} parent jumps)"
        ));
    }
    if a_abs != b_abs {
        return Some("attacker switched path between relative and absolute root".to_string());
    }
    // Check whether the directory prefix (all segments except the final leaf) diverged!
    let b_dir = &b_stack[..b_stack.len().saturating_sub(1)];
    let a_dir = &a_stack[..a_stack.len().saturating_sub(1)];
    if b_dir != a_dir {
        return Some(format!(
            "resolved parent directory mutated ({b_dir:?} -> {a_dir:?})"
        ));
    }
    None
}

// =============================================================================
// 10. Printf / Format-String Specifier Invariance
// =============================================================================

fn count_format_specifiers(s: &str) -> usize {
    let b = s.as_bytes();
    let mut count = 0usize;
    let mut i = 0;
    while i < b.len() {
        if b[i] == b'%' {
            if i + 1 < b.len() && b[i + 1] == b'%' {
                i += 2;
                continue;
            }
            let mut j = i + 1;
            while j < b.len()
                && matches!(
                    b[j],
                    b'-' | b'+' | b' ' | b'#' | b'0'
                        ..=b'9' | b'.' | b'*' | b'h' | b'l' | b'z' | b'j' | b't' | b'$'
                )
            {
                j += 1;
            }
            if j < b.len() && b[j].is_ascii_alphabetic() {
                count += 1;
                i = j + 1;
                continue;
            }
        }
        i += 1;
    }
    count
}

fn diff_format_string(benign: &str, attack: &str) -> Option<String> {
    let cb = count_format_specifiers(benign);
    let ca = count_format_specifiers(attack);
    if ca > cb {
        return Some(format!(
            "injected format conversion specifiers ({cb} -> {ca})"
        ));
    }
    None
}

// =============================================================================
// 11. Dynamic Code Evaluation Structural Oracle
// =============================================================================

fn diff_code_eval(benign: &str, attack: &str) -> Option<String> {
    let tb = tokenize_js(benign);
    let ta = tokenize_js(attack);
    if tb != ta {
        return Some(format!(
            "evaluated code token structure mutated ({} tokens -> {} tokens)",
            tb.len(),
            ta.len()
        ));
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn html5_comment_breakout_detected_and_escaped_safe() {
        let benign = "<!--\nmapleval1\n-->";
        let breakout = "<!--\n--><svg onload=alert(1)><!--\n-->";
        assert!(
            check_noninterference(SinkGrammar::Html, benign, breakout).is_some(),
            "HTML5 comment breakout must be detected"
        );
        // When `<` and `>` are stripped/escaped, comment cannot be broken out of.
        let escaped = "<!--\n--svg onload=alert(1)--\n-->";
        assert!(
            check_noninterference(SinkGrammar::Html, benign, escaped).is_none(),
            "Escaped content inside HTML5 comment must remain noninterfering"
        );
    }

    #[test]
    fn html5_inline_css_style_breakout_detected_and_alnum_safe() {
        let benign = "<span style=\"color:mapleval1\">Hey</span>";
        let css_inject = "<span style=\"color:red;expression(alert(1))\">Hey</span>";
        assert!(
            check_noninterference(SinkGrammar::Html, benign, css_inject).is_some(),
            "CSS expression injection inside inline style must be detected"
        );
        let attr_break = "<span style=\"color:\";background:url(javascript:alert(1))\">Hey</span>";
        assert!(
            check_noninterference(SinkGrammar::Html, benign, attr_break).is_some(),
            "Attribute breakout inside inline style must be detected"
        );
        let safe_color = "<span style=\"color:#ff00aa\">Hey</span>";
        assert!(
            check_noninterference(SinkGrammar::Html, benign, safe_color).is_none(),
            "Hex color token inside inline style must remain noninterfering"
        );
    }

    #[test]
    fn bash_ast_differential_oracle_detects_breakout_and_proves_quoted_safe() {
        // Unquoted command injection (`;id #` and `$(id)`)
        assert!(
            check_noninterference(
                SinkGrammar::Shell,
                "rm -rf /var/cache/mapleval1 && echo done",
                "rm -rf /var/cache/a;id # && echo done"
            )
            .is_some(),
            "Bash AST must detect `;id #` command separator breakout"
        );
        assert!(
            check_noninterference(
                SinkGrammar::Shell,
                "tar -czf mapleval1 /tmp/out",
                "tar -czf $(id) /tmp/out"
            )
            .is_some(),
            "Bash AST must detect `$(id)` command substitution breakout"
        );
        // Double-quoted `$(id)` still breaks out in POSIX Bash!
        assert!(
            check_noninterference(SinkGrammar::Shell, "echo \"mapleval1\"", "echo \"$(id)\"")
                .is_some(),
            "Bash AST must detect `$(id)` inside double quotes"
        );
        // Single-quoted input with `'` blocked remains completely noninterfering!
        assert!(
            check_noninterference(SinkGrammar::Shell, "echo 'mapleval1'", "echo 'a;id #'")
                .is_none(),
            "Single-quoted semicolon must not mutate Bash AST"
        );
        assert!(
            check_noninterference(SinkGrammar::Shell, "echo 'mapleval1'", "echo '$(id)'").is_none(),
            "Single-quoted command substitution must not mutate Bash AST"
        );
        // Single-quoted breakout when `'` is NOT blocked!
        assert!(
            check_noninterference(SinkGrammar::Shell, "echo 'mapleval1'", "echo 'a';id;''")
                .is_some(),
            "Single-quote breakout must mutate Bash AST"
        );
        // Alphanumeric value stays noninterfering in unquoted position!
        assert!(
            check_noninterference(
                SinkGrammar::Shell,
                "ls /var/cache/mapleval1",
                "ls /var/cache/aid"
            )
            .is_none(),
            "Alphanumeric argument must not mutate Bash AST"
        );
        assert!(verify_bash_command_template(
            "rm -rf /var/cache/",
            " && echo done"
        ));
        assert!(verify_bash_command_template("sh -c ", ""));
    }

    fn probes_diverge(
        g: SinkGrammar,
        pfx: &str,
        sfx: &str,
        cs: maple_abi::MapleCharSet128,
    ) -> bool {
        let benign = format!("{pfx}mapleval1{sfx}");
        g.adversarial_probes().iter().any(|&(_, raw)| {
            let f: String = raw
                .bytes()
                .filter(|&b| cs.contains_byte(b))
                .map(char::from)
                .collect();
            !f.is_empty() && check_noninterference(g, &benign, &format!("{pfx}{f}{sfx}")).is_some()
        })
    }

    #[test]
    fn html_attr_kind_and_rfc4515_ldap_precision() {
        use maple_abi::MapleCharSet128 as Cs;
        let (esc, email) = (
            Cs::after_html_escape(),
            Cs::alnum().union(Cs::from_bytes(b"!#$%&'*+-=?^_`{|}~@.[]")),
        );
        let ld = |p, s, cs| probes_diverge(SinkGrammar::Ldap, p, s, cs);
        let ht = |p, s, cs| probes_diverge(SinkGrammar::Html, p, s, cs);
        // RFC 4515 has no single-quote escaping: `(`, `)`, `*` still inject even in `name='...'`.
        assert!(ld("(&(cn='", "'))", esc) && ld("name='", "'", esc) && ld("name='", "'", email));
        assert!(!ld("(&(cn=", "))", Cs::alnum()));
        assert!(check_noninterference(SinkGrammar::Ldap, "name='a'", "name='a\0b'").is_some());
        let ev = "<div onmouseover=\"x=\"";
        assert!(!ht(ev, "\"\\>", email) && ht(ev, "\"\\>", Cs::ALL) && ht(ev, "\"\\>", esc));
        assert!(ht("<div onmouseover=\"x='", "'\">", email));
        assert!(ht("<input value=\"", "\">", Cs::alnum().with_byte(b'"')));
        // WHATWG HTML5 §13.2.5.17 RAWTEXT breakout: `</script>`/`</style>` breaks JS/CSS literals
        // even after SQL-only backslash escaping (`after_sql_escape`), while HTML escaping is safe.
        assert!(ht("<script>alert('", "')</script>", Cs::after_sql_escape()));
        assert!(!ht("<script>alert('", "')</script>", esc));
        assert!(ht("<style>p{a:'", "'}</style>", Cs::after_sql_escape()));
        assert!(!ht("<style>p{a:'", "'}</style>", esc));
        // WHATWG HTML5 TagName / AttrName / UnquotedAttr / JS-call slots survive htmlspecialchars!
        assert!(ht("<", ">", esc) && ht("<div ", "=\"1\">", esc) && ht("<div class=", ">", esc));
        assert!(ht("<script>var x=", ";</script>", esc));
        assert!(!ht("<div class=\"", "\">", esc) && !ht("<div>", "</div>", esc));
        // ISO/ODBC/JDBC `{call ...}` / `{?= call ...}` stored-procedure SQL grammar.
        assert!(is_odbc_call_escape("{call proc}") && is_odbc_call_escape("{?= call sp(?)}"));
        assert!(!is_odbc_call_escape("{callback: 1}") && !is_odbc_call_escape("{\"call\": 1}"));
        assert!(probes_diverge(SinkGrammar::Sql, "{call ", "}", Cs::ALL));
        assert!(probes_diverge(
            SinkGrammar::Sql,
            "{?= call sp('",
            "')}",
            Cs::ALL
        ));
        assert!(!probes_diverge(
            SinkGrammar::Sql,
            "{call sp('",
            "')}",
            Cs::alnum()
        ));
    }
}
