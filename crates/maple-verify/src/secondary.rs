//! Secondary Ironoak assembly sink parser for SQL, HTML, and Bash templates.
//!
//! When Maple's dataflow engine traces a tainted string into a SQL, HTML, or
//! shell sink, `maple-lower` reconstructs a template string containing
//! [`TAINT_SENTINEL`]. This module parses that template with Ironoak's
//! assembly-powered grammars (`sql`, `html`, `bash`) and walks the resulting
//! concrete syntax tree to classify the exact syntactic injection context.

use std::cell::RefCell;
use std::fmt::Write as _;

use ironoak::{Language, NodeRef, Parser, Tree};
use maple_abi::{HAZ_CMDI, HAZ_LDAPI, HAZ_SQLI, HAZ_SSRF, HAZ_XPATHI, HAZ_XSS, MapleCharSet128};

/// Sentinel token substituted into reconstructed sink templates at tainted positions.
pub const TAINT_SENTINEL: &str = "__MAPLE_TAINT__";

/// Maximum number of distinct variable holes tracked in a single multi-hole template.
pub const MAX_MULTI_HOLES: usize = 8;

const HOLE_SENTINELS: [&str; MAX_MULTI_HOLES] = [
    "__MAPLE_H0__",
    "__MAPLE_H1__",
    "__MAPLE_H2__",
    "__MAPLE_H3__",
    "__MAPLE_H4__",
    "__MAPLE_H5__",
    "__MAPLE_H6__",
    "__MAPLE_H7__",
];

/// Same-length ASCII-alphabetic replacements used solely for HTML CST parsing so
/// tag names (`<__MAPLE_H0__>`) satisfy HTML's `[a-zA-Z]` tag-name start rule
/// without shifting any byte offsets.
const HTML_HOLE_PARSE_SENTINELS: [&str; MAX_MULTI_HOLES] = [
    "mapleHoleAaa",
    "mapleHoleBbb",
    "mapleHoleCcc",
    "mapleHoleDdd",
    "mapleHoleEee",
    "mapleHoleFff",
    "mapleHoleGgg",
    "mapleHoleHhh",
];

const _: () = {
    let mut i = 0;
    while i < MAX_MULTI_HOLES {
        assert!(HOLE_SENTINELS[i].len() == HTML_HOLE_PARSE_SENTINELS[i].len());
        i += 1;
    }
};

/// Returns the deterministic placeholder sentinel string `"__MAPLE_H0__"` .. `"__MAPLE_H7__"`
/// for multi-hole template slot `idx`.
#[inline]
pub fn hole_sentinel(idx: usize) -> &'static str {
    HOLE_SENTINELS
        .get(idx)
        .copied()
        .unwrap_or(HOLE_SENTINELS[MAX_MULTI_HOLES - 1])
}

/// Per-hole abstract taint and surviving 128-bit ASCII character set constraint
/// captured at a sink or unknown wrapper callsite.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HoleConstraint {
    pub hole_id: u8,
    pub var_id: u16,
    pub taint_mask: u64,
    pub charset: MapleCharSet128,
}

/// Verdict produced by multi-hole per-slot two-compiler verification.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MultiHoleVerdict {
    /// At least one tainted hole has surviving charset intersecting its exact AST slot's breakout chars.
    Confirmed {
        hole_id: u8,
        var_id: u16,
        rule_id: u32,
        slot_kind: String,
        required_charset: MapleCharSet128,
        witness_chars: MapleCharSet128,
    },
    /// Every tainted hole in the assembled string is mathematically proven disjoint from its AST slot's breakout chars.
    ProvenSafe {
        slots_checked: usize,
        summary: String,
    },
    /// Could not reliably classify / verify as a target embedded grammar.
    Inconclusive,
}

/// Embedded language shape identified by the zero-catalog two-compiler shape detector.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EmbeddedShapeKind {
    Sql,   // rule_id = 1, CWE-89
    Bash,  // rule_id = 2, CWE-78
    Html,  // rule_id = 3, CWE-79
    Url,   // rule_id = 5, CWE-918
    XPath, // rule_id = 9, CWE-643
    Ldap,  // rule_id = 8, CWE-90
}

impl EmbeddedShapeKind {
    /// Returns Maple's canonical rule ID for this embedded language shape.
    #[inline]
    pub const fn rule_id(self) -> u32 {
        match self {
            Self::Sql => 1,
            Self::Bash => 2,
            Self::Html => 3,
            Self::Url => 5,
            Self::Ldap => 8,
            Self::XPath => 9,
        }
    }

    /// Returns Maple's ABI hazard bit for this embedded language shape.
    #[inline]
    pub const fn hazard_bit(self) -> u64 {
        match self {
            Self::Sql => HAZ_SQLI,
            Self::Bash => HAZ_CMDI,
            Self::Html => HAZ_XSS,
            Self::Url => HAZ_SSRF,
            Self::Ldap => HAZ_LDAPI,
            Self::XPath => HAZ_XPATHI,
        }
    }

    /// Returns the canonical language key accepted by [`verify_multi_hole_sink`].
    #[inline]
    pub const fn lang_name(self) -> &'static str {
        match self {
            Self::Sql => "sql",
            Self::Bash => "bash",
            Self::Html => "html",
            Self::Url => "url",
            Self::Ldap => "ldap",
            Self::XPath => "xpath",
        }
    }
}

// Multi-hole exact per-slot breakout charsets
const SQL_MH_SINGLE_QUOTED_CHARSET: MapleCharSet128 = MapleCharSet128::from_bytes(b"'");
const SQL_MH_DOUBLE_QUOTED_CHARSET: MapleCharSet128 = MapleCharSet128::from_bytes(b"\"");
const SQL_MH_BACKTICK_CHARSET: MapleCharSet128 = MapleCharSet128::from_bytes(b"`");
const SQL_MH_LINE_COMMENT_CHARSET: MapleCharSet128 = MapleCharSet128::from_bytes(b"\n\r");
const SQL_MH_BLOCK_COMMENT_CHARSET: MapleCharSet128 = MapleCharSet128::from_bytes(b"*/");

const HTML_MH_UNQUOTED_ATTR_CHARSET: MapleCharSet128 = MapleCharSet128::from_bytes(b" \t\n\r>/\"'");
const HTML_MH_COMMENT_CHARSET: MapleCharSet128 = MapleCharSet128::from_bytes(b"<>");

const BASH_MH_COMMENT_CHARSET: MapleCharSet128 = MapleCharSet128::from_bytes(b"\n\r");

const XPATH_SINGLE_QUOTED_CHARSET: MapleCharSet128 = MapleCharSet128::from_bytes(b"'");
const XPATH_DOUBLE_QUOTED_CHARSET: MapleCharSet128 = MapleCharSet128::from_bytes(b"\"");
const XPATH_UNQUOTED_CHARSET: MapleCharSet128 = MapleCharSet128::from_bytes(b"'\"/[]()=");

const LDAP_FILTER_CHARSET: MapleCharSet128 = MapleCharSet128::from_bytes(b"()*\\\0");

const URL_AUTHORITY_CHARSET: MapleCharSet128 = MapleCharSet128::from_bytes(b"./:@?\\");

// Exact grammar-slot metacharacter masks derived from Ironoak CST contexts.
const SQL_SINGLE_QUOTED_CHARSET: MapleCharSet128 = MapleCharSet128::from_bytes(b"'\\");
const SQL_DOUBLE_QUOTED_CHARSET: MapleCharSet128 = MapleCharSet128::from_bytes(b"\"\\");
const SQL_UNQUOTED_CHARSET: MapleCharSet128 = MapleCharSet128::from_bytes(b" \t\n\r;'\"()-/*=");

const HTML_PLAIN_TEXT_CHARSET: MapleCharSet128 = MapleCharSet128::from_bytes(b"<");
const HTML_DOUBLE_QUOTED_ATTR_CHARSET: MapleCharSet128 = MapleCharSet128::from_bytes(b"\"");
const HTML_SINGLE_QUOTED_ATTR_CHARSET: MapleCharSet128 = MapleCharSet128::from_bytes(b"'");
const HTML_UNQUOTED_ATTR_CHARSET: MapleCharSet128 = MapleCharSet128::from_bytes(b" \t\n\r>/");
const HTML_TAG_HEADER_CHARSET: MapleCharSet128 =
    MapleCharSet128::alpha().union(MapleCharSet128::from_bytes(b" \t\n\r>/="));
const HTML_SCRIPT_STYLE_CHARSET: MapleCharSet128 = MapleCharSet128::from_bytes(b"'\"\\<\n\r;()=");
const HTML_EVENT_ATTR_CHARSET: MapleCharSet128 = MapleCharSet128::from_bytes(b"();='\"\\");
const HTML_URL_ATTR_CHARSET: MapleCharSet128 = MapleCharSet128::from_bytes(b":'\"<>");

const BASH_SINGLE_QUOTED_CHARSET: MapleCharSet128 = MapleCharSet128::from_bytes(b"'");
const BASH_DOUBLE_QUOTED_CHARSET: MapleCharSet128 = MapleCharSet128::from_bytes(b"\"$`\\");
const BASH_UNQUOTED_CHARSET: MapleCharSet128 =
    MapleCharSet128::from_bytes(b";|&$()`<> \t\n\r'\"\\");

/// Syntactic verdict returned by secondary sink verification.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SinkVerdict {
    /// Tainted data lands in an executable or breakout-capable syntactic slot.
    Injectable {
        /// Human-readable description of the syntactic context.
        context: String,
        /// `true` when standard HTML entity escaping (`<`, `>`, `&`, `"`, `'`)
        /// does NOT neutralize injection in this context (e.g., `<script>`/`<style>`
        /// bodies, `on*` event handlers, or `href`/`src`/`action` URL attributes).
        bypasses_html_escape: bool,
        /// Exact 128-bit ASCII metacharacter set required to break out of or
        /// inject into this syntactic grammar slot.
        required_charset: MapleCharSet128,
    },
    /// Tainted data is absent or confined to a syntactically inert position.
    Safe {
        /// Human-readable explanation of why the sink template is safe.
        reason: String,
    },
    /// The template could not be classified with confidence.
    Unknown,
}

impl SinkVerdict {
    /// Returns the required breakout/injection metacharacter set if the verdict is [`SinkVerdict::Injectable`].
    #[inline]
    pub const fn required_charset(&self) -> Option<MapleCharSet128> {
        match self {
            Self::Injectable {
                required_charset, ..
            } => Some(*required_charset),
            Self::Safe { .. } | Self::Unknown => None,
        }
    }
}

/// Formats up to 8 witness metacharacters from `cs` in deterministic ascending
/// ASCII order (e.g., `['\'', '\\']` or `[' ', '>']`), escaping control and
/// quote characters (`\0`, `\t`, `\n`, `\r`, `'`, `\`).
pub fn format_witness_chars(cs: MapleCharSet128) -> String {
    let mut out = String::from("[");
    let mut count = 0usize;
    for b in 0u8..128u8 {
        if !cs.contains_byte(b) {
            continue;
        }
        if count > 0 {
            out.push_str(", ");
        }
        match b {
            b'\0' => out.push_str(r"'\0'"),
            b'\t' => out.push_str(r"'\t'"),
            b'\n' => out.push_str(r"'\n'"),
            b'\r' => out.push_str(r"'\r'"),
            b'\'' => out.push_str(r"'\''"),
            b'\\' => out.push_str(r"'\\'"),
            0x20..=0x7E => {
                out.push('\'');
                out.push(b as char);
                out.push('\'');
            }
            _ => {
                let _ = write!(out, r"'\x{b:02x}'");
            }
        }
        count += 1;
        if count == 8 {
            break;
        }
    }
    out.push(']');
    out
}

/// Returns the default required metacharacter set for a built-in SAST `rule_id`
/// when no secondary sink template was captured for CST grammar-slot refinement.
///
/// Returns `None` for rules whose exploitability is not purely metacharacter-gated
/// (e.g., SSRF internal hostnames, binary deserialization, dynamic code eval,
/// trust-boundary violations, or direct cryptographic/configuration checks).
pub const fn default_required_charset_for_rule(rule_id: u32) -> Option<MapleCharSet128> {
    match rule_id {
        // 1: SQL Injection (covers quoted and unquoted slots)
        1 => Some(SQL_UNQUOTED_CHARSET.with_byte(b'\\')),
        // 2: OS Command Injection
        2 => Some(BASH_UNQUOTED_CHARSET),
        // 3: Cross-Site Scripting (default HTML text/attribute metacharacters)
        3 => Some(MapleCharSet128::from_bytes(b"<>\"'")),
        // 4: Path Traversal
        4 => Some(MapleCharSet128::from_bytes(b"/\\.")),
        // 7: XML External Entity (XXE) Injection
        7 => Some(MapleCharSet128::from_bytes(b"<>\"'&")),
        // 8: LDAP Injection
        8 => Some(MapleCharSet128::from_bytes(b"*()\\\0")),
        // 9: XPath Injection
        9 => Some(MapleCharSet128::from_bytes(b"'\"[]/")),
        // 11: Open Redirect
        11 => Some(MapleCharSet128::from_bytes(b":/\\@")),
        // 12: HTTP Header / CRLF Injection
        12 => Some(MapleCharSet128::from_bytes(b"\r\n")),
        // 13: Log Injection
        13 => Some(MapleCharSet128::from_bytes(b"\r\n")),
        // 14: Server-Side Template Injection (SSTI)
        14 => Some(MapleCharSet128::from_bytes(b"{}$%<")),
        _ => None,
    }
}

thread_local! {
    static SQL_PARSER: RefCell<Parser<'static>> = RefCell::new(Parser::new(Language::sql()));
    static HTML_PARSER: RefCell<Parser<'static>> = RefCell::new(Parser::new(Language::html()));
    static BASH_PARSER: RefCell<Parser<'static>> = RefCell::new(Parser::new(Language::bash()));
}

fn parse_with_cached(
    tls: &'static std::thread::LocalKey<RefCell<Parser<'static>>>,
    fallback_lang: fn() -> Language<'static>,
    source: &str,
) -> Option<Tree<'static>> {
    let from_tls = tls.try_with(|cell| {
        if let Ok(mut parser) = cell.try_borrow_mut() {
            Some(parser.parse(source).ok())
        } else {
            None
        }
    });
    match from_tls {
        Ok(Some(res)) => res,
        _ => {
            let mut local = Parser::new(fallback_lang());
            local.parse(source).ok()
        }
    }
}

fn find_sentinel_ranges(template: &str) -> Vec<(usize, usize)> {
    let mut ranges = Vec::new();
    let mut offset = 0;
    while let Some(rel) = template[offset..].find(TAINT_SENTINEL) {
        let start = offset + rel;
        let end = start + TAINT_SENTINEL.len();
        ranges.push((start, end));
        offset = end;
    }
    ranges
}

/// Finds the leaf token covering `byte_pos` (if `byte_pos` is not in skipped trivia).
fn find_leaf_at_byte<'t, 'g>(root: NodeRef<'t, 'g>, byte_pos: usize) -> Option<NodeRef<'t, 'g>> {
    let range = root.byte_range();
    if byte_pos < range.start || byte_pos >= range.end {
        return None;
    }
    let mut cur = root;
    loop {
        let mut next_child = None;
        for child in cur.children() {
            let r = child.byte_range();
            if r.start <= byte_pos && byte_pos < r.end {
                next_child = Some(child);
                break;
            }
        }
        match next_child {
            Some(child) => cur = child,
            None => {
                // Only treat as a real token if it's actually a leaf (no children).
                if cur.children().next().is_none() {
                    return Some(cur);
                }
                return None;
            }
        }
    }
}

fn ancestor_kinds<'t, 'g>(node: NodeRef<'t, 'g>) -> Vec<&'g str> {
    let mut kinds = Vec::new();
    let mut cur = Some(node);
    while let Some(n) = cur {
        kinds.push(n.kind());
        cur = n.parent();
    }
    kinds
}

fn node_text<'a>(node: NodeRef<'a, '_>) -> &'a str {
    std::str::from_utf8(node.text()).unwrap_or("")
}

// =============================================================================
// SQL Secondary Verification
// =============================================================================

/// Parses a reconstructed SQL sink template with Ironoak's SQL assembly parser
/// and determines whether [`TAINT_SENTINEL`] appears in an injectable position.
pub fn verify_sql_sink(template: &str) -> SinkVerdict {
    let ranges = find_sentinel_ranges(template);
    if ranges.is_empty() {
        return SinkVerdict::Safe {
            reason: "no tainted interpolation in SQL template".to_string(),
        };
    }

    let Some(tree) = parse_with_cached(&SQL_PARSER, Language::sql, template) else {
        return SinkVerdict::Unknown;
    };
    let root = tree.root();

    let mut best_verdict: Option<SinkVerdict> = None;

    for (start, _end) in ranges {
        let verdict = if let Some(leaf) = find_leaf_at_byte(root, start) {
            classify_sql_leaf(leaf, template)
        } else if is_in_sql_comment(template, start) {
            SinkVerdict::Safe {
                reason: "tainted value appears only inside SQL comment".to_string(),
            }
        } else if contains_sql_statement_keyword(template) {
            let (context, required_charset) = match sql_quote_context_at(template, start) {
                Some(b'\'') => (
                    "unparameterized SQL string literal",
                    SQL_SINGLE_QUOTED_CHARSET,
                ),
                Some(b'"') => (
                    "unparameterized SQL double-quoted literal/identifier",
                    SQL_DOUBLE_QUOTED_CHARSET,
                ),
                _ => ("SQL statement fragment", SQL_UNQUOTED_CHARSET),
            };
            SinkVerdict::Injectable {
                context: context.to_string(),
                bypasses_html_escape: false,
                required_charset,
            }
        } else {
            SinkVerdict::Unknown
        };

        best_verdict = Some(match best_verdict {
            None => verdict,
            Some(prev) => merge_verdicts(prev, verdict),
        });
    }

    best_verdict.unwrap_or(SinkVerdict::Unknown)
}

fn classify_sql_leaf(leaf: NodeRef<'_, '_>, template: &str) -> SinkVerdict {
    let leaf_kind = leaf.kind();
    let leaf_text = node_text(leaf);
    let ancestors = ancestor_kinds(leaf);

    if ancestors
        .iter()
        .any(|k| k.contains("comment") || *k == "line_comment" || *k == "block_comment")
    {
        return SinkVerdict::Safe {
            reason: "tainted value appears inside SQL comment".to_string(),
        };
    }

    // Detect double-quoted SQL literal or quoted identifier (`"...__MAPLE_TAINT__..."`).
    if leaf_text.starts_with('"') && leaf_text.ends_with('"') && leaf_text.len() >= 2 {
        return SinkVerdict::Injectable {
            context: "unparameterized SQL double-quoted literal/identifier".to_string(),
            bypasses_html_escape: false,
            required_charset: SQL_DOUBLE_QUOTED_CHARSET,
        };
    }

    // Detect single-quoted SQL string literal (e.g., `'__MAPLE_TAINT__'` or `'%__MAPLE_TAINT__%'`).
    let in_single_string = leaf_kind.contains("string")
        || ancestors.iter().any(|k| k.contains("string"))
        || (leaf_text.starts_with('\'') && leaf_text.ends_with('\'') && leaf_text.len() >= 2);

    if in_single_string {
        return SinkVerdict::Injectable {
            context: "unparameterized SQL string literal".to_string(),
            bypasses_html_escape: false,
            required_charset: SQL_SINGLE_QUOTED_CHARSET,
        };
    }

    // Identify the most specific enclosing SQL clause or statement.
    for &kind in &ancestors {
        let context = match kind {
            "where_clause" => Some("SQL WHERE clause expression"),
            "from_clause" | "table_reference" | "join_clause" => Some("SQL FROM/table identifier"),
            "order_by_clause" => Some("SQL ORDER BY clause"),
            "group_by_clause" => Some("SQL GROUP BY clause"),
            "having_clause" => Some("SQL HAVING clause"),
            "limit_clause" | "offset_clause" => Some("SQL LIMIT/OFFSET clause"),
            "select_list" | "select_item" => Some("SQL SELECT projection"),
            "column_assignment" | "assignment_list" | "set_clause" => {
                Some("SQL UPDATE SET assignment")
            }
            "values_clause" | "expression_list" => Some("SQL VALUES/expression list"),
            "function_call" => Some("SQL function call argument"),
            "column_reference" => Some("SQL column/identifier expression"),
            "select_statement" => Some("SQL SELECT statement"),
            "insert_statement" => Some("SQL INSERT statement"),
            "update_statement" => Some("SQL UPDATE statement"),
            "delete_statement" => Some("SQL DELETE statement"),
            "create_table_statement"
            | "create_view_statement"
            | "create_index_statement"
            | "create_database_statement"
            | "alter_table_statement"
            | "alter_database_statement"
            | "drop_table_statement"
            | "drop_database_statement"
            | "grant_statement" => Some("SQL DDL/DCL statement"),
            _ => None,
        };
        if let Some(ctx) = context {
            return SinkVerdict::Injectable {
                context: ctx.to_string(),
                bypasses_html_escape: false,
                required_charset: SQL_UNQUOTED_CHARSET,
            };
        }
    }

    if ancestors
        .iter()
        .any(|k| k.contains("expression") || k.contains("statement") || k.contains("clause"))
        || contains_sql_statement_keyword(template)
    {
        return SinkVerdict::Injectable {
            context: format!("SQL expression ({leaf_kind})"),
            bypasses_html_escape: false,
            required_charset: SQL_UNQUOTED_CHARSET,
        };
    }

    SinkVerdict::Unknown
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SqlCommentKind {
    Line,
    Block,
}

/// Returns `Some(b'\'')`, `Some(b'"')`, or `Some(b'`')` when `byte_pos` sits inside
/// an active SQL single-, double-, or backtick-quoted literal/identifier, ignoring comments.
fn sql_quote_context_at(src: &str, byte_pos: usize) -> Option<u8> {
    let b = src.as_bytes();
    let len = b.len();
    let mut i = 0;
    while i < len && i <= byte_pos {
        match b[i] {
            b'\'' | b'"' | b'`' => {
                let q = b[i];
                let start = i;
                i += 1;
                while i < len {
                    if b[i] == q {
                        if i + 1 < len && b[i + 1] == q {
                            i += 2;
                            continue;
                        }
                        i += 1;
                        break;
                    }
                    i += 1;
                }
                if byte_pos > start && byte_pos < i {
                    return Some(q);
                }
            }
            b'-' if i + 1 < len && b[i + 1] == b'-' => {
                i += 2;
                while i < len && b[i] != b'\n' && b[i] != b'\r' {
                    i += 1;
                }
            }
            b'/' if i + 1 < len && b[i + 1] == b'*' => {
                i += 2;
                while i + 1 < len && !(b[i] == b'*' && b[i + 1] == b'/') {
                    i += 1;
                }
                i = if i + 1 < len { i + 2 } else { len };
            }
            _ => i += 1,
        }
    }
    None
}

/// Returns `Some(SqlCommentKind::Line)` or `Some(SqlCommentKind::Block)` when `byte_pos`
/// lies inside a SQL `--` line comment or `/* ... */` block comment, properly ignoring
/// comment delimiters inside quoted literals.
fn sql_comment_context_at(src: &str, byte_pos: usize) -> Option<SqlCommentKind> {
    let b = src.as_bytes();
    let len = b.len();
    let mut i = 0;
    while i < len && i <= byte_pos {
        match b[i] {
            b'\'' | b'"' | b'`' => {
                let q = b[i];
                i += 1;
                while i < len {
                    if b[i] == q {
                        if i + 1 < len && b[i + 1] == q {
                            i += 2;
                            continue;
                        }
                        i += 1;
                        break;
                    }
                    i += 1;
                }
            }
            b'-' if i + 1 < len && b[i + 1] == b'-' => {
                let comment_start = i;
                i += 2;
                while i < len && b[i] != b'\n' && b[i] != b'\r' {
                    i += 1;
                }
                if byte_pos >= comment_start && byte_pos < i {
                    return Some(SqlCommentKind::Line);
                }
            }
            b'/' if i + 1 < len && b[i + 1] == b'*' => {
                let comment_start = i;
                i += 2;
                while i + 1 < len && !(b[i] == b'*' && b[i + 1] == b'/') {
                    i += 1;
                }
                if i + 1 < len {
                    i += 2;
                } else {
                    i = len;
                }
                if byte_pos >= comment_start && byte_pos < i {
                    return Some(SqlCommentKind::Block);
                }
            }
            _ => i += 1,
        }
    }
    None
}

/// Checks whether `byte_pos` lies inside a SQL `--` line comment or `/* ... */`
/// block comment, properly ignoring comment delimiters inside quoted literals.
fn is_in_sql_comment(src: &str, byte_pos: usize) -> bool {
    sql_comment_context_at(src, byte_pos).is_some()
}

fn contains_sql_statement_keyword(template: &str) -> bool {
    const SQL_KEYWORDS: &[&str] = &[
        "SELECT", "INSERT", "UPDATE", "DELETE", "EXEC", "EXECUTE", "CALL", "MERGE", "UNION",
        "DROP", "ALTER", "CREATE", "GRANT", "REVOKE", "TRUNCATE", "WHERE", "ORDER", "GROUP",
        "HAVING",
    ];
    template
        .split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
        .any(|tok| SQL_KEYWORDS.iter().any(|kw| tok.eq_ignore_ascii_case(kw)))
}

// =============================================================================
// HTML Secondary Verification
// =============================================================================

/// Same-length ASCII-alphabetic replacement used solely for HTML CST parsing so
/// tag names (`<__MAPLE_TAINT__>`) satisfy HTML's `[a-zA-Z]` tag-name start rule
/// without shifting any byte offsets.
const HTML_PARSE_SENTINEL: &str = "mapleTaintToken";
const _: () = assert!(TAINT_SENTINEL.len() == HTML_PARSE_SENTINEL.len());

/// Parses a reconstructed HTML sink template with Ironoak's HTML assembly parser
/// and classifies each occurrence of [`TAINT_SENTINEL`], taking into account
/// whether HTML entity escaping (`html_escaped`) was applied to the tainted data.
pub fn verify_html_sink(template: &str, html_escaped: bool) -> SinkVerdict {
    let ranges = find_sentinel_ranges(template);
    if ranges.is_empty() {
        return SinkVerdict::Safe {
            reason: "no tainted interpolation in HTML template".to_string(),
        };
    }

    let parse_input = template.replace(TAINT_SENTINEL, HTML_PARSE_SENTINEL);
    let Some(tree) = parse_with_cached(&HTML_PARSER, Language::html, &parse_input) else {
        return SinkVerdict::Unknown;
    };
    let root = tree.root();

    let mut best_verdict: Option<SinkVerdict> = None;

    for (start, _end) in ranges {
        let verdict = match find_leaf_at_byte(root, start) {
            Some(leaf) => classify_html_leaf(leaf, html_escaped),
            None => {
                // Check via byte-range descendant in case sentinel spans non-leaf raw content.
                let desc = root.descendant_for_byte_range(start, start + TAINT_SENTINEL.len());
                classify_html_leaf(desc, html_escaped)
            }
        };

        best_verdict = Some(match best_verdict {
            None => verdict,
            Some(prev) => merge_verdicts(prev, verdict),
        });
    }

    best_verdict.unwrap_or(SinkVerdict::Unknown)
}

fn merge_verdicts(a: SinkVerdict, b: SinkVerdict) -> SinkVerdict {
    fn rank(v: &SinkVerdict) -> u8 {
        match v {
            SinkVerdict::Injectable {
                bypasses_html_escape: true,
                ..
            } => 3,
            SinkVerdict::Injectable {
                bypasses_html_escape: false,
                ..
            } => 2,
            SinkVerdict::Unknown => 1,
            SinkVerdict::Safe { .. } => 0,
        }
    }
    match (a, b) {
        (
            SinkVerdict::Injectable {
                context: ctx_a,
                bypasses_html_escape: bypass_a,
                required_charset: cs_a,
            },
            SinkVerdict::Injectable {
                context: ctx_b,
                bypasses_html_escape: bypass_b,
                required_charset: cs_b,
            },
        ) => {
            let combined_cs = cs_a.union(cs_b);
            if bypass_b && !bypass_a {
                SinkVerdict::Injectable {
                    context: ctx_b,
                    bypasses_html_escape: true,
                    required_charset: combined_cs,
                }
            } else {
                SinkVerdict::Injectable {
                    context: ctx_a,
                    bypasses_html_escape: bypass_a || bypass_b,
                    required_charset: combined_cs,
                }
            }
        }
        (a, b) => {
            if rank(&b) > rank(&a) {
                b
            } else {
                a
            }
        }
    }
}

fn classify_html_leaf(node: NodeRef<'_, '_>, html_escaped: bool) -> SinkVerdict {
    // 1. Check enclosing attribute first (so `<script src="__MAPLE_TAINT__">` is
    //    classified as a dangerous attribute rather than script body).
    if let Some(attr_node) = find_ancestor_of_kind(node, "attribute") {
        let mut attr_name = String::new();
        let mut attr_val = String::new();
        let mut in_attr_name = false;

        for child in attr_node.children() {
            match child.kind() {
                "attribute_name" | "attribute_name_token" => {
                    attr_name = node_text(child).trim().to_ascii_lowercase();
                    if contains_node_range(child, node) {
                        in_attr_name = true;
                    }
                }
                "attribute_value" | "attribute_value_token" => {
                    attr_val = node_text(child).trim().to_string();
                }
                _ => {}
            }
        }

        if in_attr_name {
            return SinkVerdict::Injectable {
                context: "HTML attribute name".to_string(),
                bypasses_html_escape: true,
                required_charset: HTML_TAG_HEADER_CHARSET,
            };
        }

        let is_double_quoted =
            attr_val.starts_with('"') && attr_val.ends_with('"') && attr_val.len() >= 2;
        let is_single_quoted =
            attr_val.starts_with('\'') && attr_val.ends_with('\'') && attr_val.len() >= 2;
        let is_quoted = is_double_quoted || is_single_quoted;

        if let Some(base_charset) = dangerous_html_attribute_charset(&attr_name) {
            let required_charset = if is_quoted {
                base_charset
            } else {
                base_charset.union(HTML_UNQUOTED_ATTR_CHARSET)
            };
            return SinkVerdict::Injectable {
                context: format!("dangerous attribute ({attr_name})"),
                bypasses_html_escape: true,
                required_charset,
            };
        }

        // Unquoted HTML attribute values allow whitespace-separated attribute injection
        // (e.g., `x onmouseover=alert(1)`), which HTML entity escaping does NOT block.
        if !is_quoted {
            return SinkVerdict::Injectable {
                context: format!("unquoted HTML attribute ({attr_name})"),
                bypasses_html_escape: true,
                required_charset: HTML_UNQUOTED_ATTR_CHARSET,
            };
        }

        if html_escaped {
            return SinkVerdict::Safe {
                reason: format!("HTML-escaped quoted attribute ({attr_name})"),
            };
        }

        let required_charset = if is_double_quoted {
            HTML_DOUBLE_QUOTED_ATTR_CHARSET
        } else {
            HTML_SINGLE_QUOTED_ATTR_CHARSET
        };

        return SinkVerdict::Injectable {
            context: format!("quoted HTML attribute ({attr_name})"),
            bypasses_html_escape: false,
            required_charset,
        };
    }

    let ancestors = ancestor_kinds(node);

    // 2. Inside `<script>` or `<style>` element body (raw_text, outside start/end tags).
    let in_script_or_style = ancestors
        .iter()
        .any(|k| *k == "script_element" || *k == "style_element");
    let in_tag_header = ancestors.iter().any(|k| {
        matches!(
            *k,
            "start_tag"
                | "end_tag"
                | "optional_start_tag"
                | "optional_end_tag"
                | "erroneous_end_tag"
                | "self_closing_element"
                | "void_element"
        )
    });

    if in_script_or_style && !in_tag_header {
        return SinkVerdict::Injectable {
            context: "script/style body".to_string(),
            bypasses_html_escape: true,
            required_charset: HTML_SCRIPT_STYLE_CHARSET,
        };
    }

    // 3. Inside HTML comment (`<!-- ... -->`).
    if ancestors.contains(&"comment") {
        return if html_escaped {
            SinkVerdict::Safe {
                reason: "HTML-escaped comment".to_string(),
            }
        } else {
            SinkVerdict::Injectable {
                context: "HTML comment".to_string(),
                bypasses_html_escape: false,
                required_charset: HTML_PLAIN_TEXT_CHARSET,
            }
        };
    }

    // 4. Inside tag name or raw HTML tag header markup (HTML entity escaping does
    //    not block injecting dangerous tag names or whitespace-delimited attributes).
    let in_tag_name = ancestors
        .iter()
        .any(|k| *k == "tag_name" || *k == "void_tag_name" || *k == "optional_end_tag_name");
    if in_tag_name || in_tag_header {
        return SinkVerdict::Injectable {
            context: if in_tag_name {
                "HTML tag name".to_string()
            } else {
                "HTML tag header markup".to_string()
            },
            bypasses_html_escape: true,
            required_charset: HTML_TAG_HEADER_CHARSET,
        };
    }

    // 5. Plain text node (`text` or document text).
    if ancestors.contains(&"text") || node.kind() == "text" {
        return if html_escaped {
            SinkVerdict::Safe {
                reason: "HTML-escaped plain text node".to_string(),
            }
        } else {
            SinkVerdict::Injectable {
                context: "HTML plain text node".to_string(),
                bypasses_html_escape: false,
                required_charset: HTML_PLAIN_TEXT_CHARSET,
            }
        };
    }

    if html_escaped {
        SinkVerdict::Safe {
            reason: "HTML-escaped markup".to_string(),
        }
    } else {
        SinkVerdict::Injectable {
            context: "raw HTML markup".to_string(),
            bypasses_html_escape: false,
            required_charset: HTML_PLAIN_TEXT_CHARSET,
        }
    }
}

fn find_ancestor_of_kind<'t, 'g>(node: NodeRef<'t, 'g>, target: &str) -> Option<NodeRef<'t, 'g>> {
    let mut cur = Some(node);
    while let Some(n) = cur {
        if n.kind() == target {
            return Some(n);
        }
        cur = n.parent();
    }
    None
}

fn contains_node_range(outer: NodeRef<'_, '_>, inner: NodeRef<'_, '_>) -> bool {
    let o = outer.byte_range();
    let i = inner.byte_range();
    o.start <= i.start && i.end <= o.end
}

fn dangerous_html_attribute_charset(attr_name: &str) -> Option<MapleCharSet128> {
    if attr_name.len() >= 3
        && attr_name.starts_with("on")
        && attr_name[2..].bytes().all(|b| b.is_ascii_alphabetic())
    {
        return Some(HTML_EVENT_ATTR_CHARSET);
    }
    match attr_name {
        "href" | "src" | "action" | "formaction" | "xlink:href" | "srcdoc" | "data"
        | "background" | "poster" | "codebase" => Some(HTML_URL_ATTR_CHARSET),
        "style" => Some(HTML_SCRIPT_STYLE_CHARSET),
        _ => None,
    }
}

// =============================================================================
// Bash Secondary Verification
// =============================================================================

/// Parses a reconstructed shell command template with Ironoak's Bash assembly
/// parser and determines whether [`TAINT_SENTINEL`] appears in an injectable slot.
pub fn verify_bash_sink(template: &str) -> SinkVerdict {
    let ranges = find_sentinel_ranges(template);
    if ranges.is_empty() {
        return SinkVerdict::Safe {
            reason: "no tainted interpolation in Bash template".to_string(),
        };
    }

    let Some(tree) = parse_with_cached(&BASH_PARSER, Language::bash, template) else {
        return SinkVerdict::Unknown;
    };
    let root = tree.root();

    let mut best_verdict: Option<SinkVerdict> = None;

    for (start, _end) in ranges {
        let verdict = if let Some(leaf) = find_leaf_at_byte(root, start) {
            match classify_bash_leaf(leaf) {
                SinkVerdict::Unknown => SinkVerdict::Injectable {
                    context: "Bash command word".to_string(),
                    bypasses_html_escape: false,
                    required_charset: BASH_UNQUOTED_CHARSET,
                },
                other => other,
            }
        } else if is_in_bash_comment(template, start) {
            SinkVerdict::Safe {
                reason: "tainted value appears only inside Bash comment".to_string(),
            }
        } else {
            SinkVerdict::Injectable {
                context: "Bash unquoted shell text".to_string(),
                bypasses_html_escape: false,
                required_charset: BASH_UNQUOTED_CHARSET,
            }
        };

        best_verdict = Some(match best_verdict {
            None => verdict,
            Some(prev) => merge_verdicts(prev, verdict),
        });
    }

    best_verdict.unwrap_or(SinkVerdict::Unknown)
}

fn classify_bash_leaf(leaf: NodeRef<'_, '_>) -> SinkVerdict {
    let ancestors = ancestor_kinds(leaf);

    // Inspect innermost quoting vs command-substitution boundary first so
    // `echo "$(__MAPLE_TAINT__)"` is classified as unquoted command substitution
    // while `echo $('__MAPLE_TAINT__')` preserves its inner single-quote mask.
    for &k in &ancestors {
        match k {
            "command_substitution"
            | "heredoc_command_substitution"
            | "process_substitution"
            | "backtick_command_substitution" => {
                return SinkVerdict::Injectable {
                    context: "Bash command substitution / backticks".to_string(),
                    bypasses_html_escape: false,
                    required_charset: BASH_UNQUOTED_CHARSET,
                };
            }
            "single_quoted_string" => {
                return SinkVerdict::Injectable {
                    context: "single-quoted shell string (quote-breakout injectable)".to_string(),
                    bypasses_html_escape: false,
                    required_charset: BASH_SINGLE_QUOTED_CHARSET,
                };
            }
            "double_quoted_string" => {
                return SinkVerdict::Injectable {
                    context: "Bash double-quoted string".to_string(),
                    bypasses_html_escape: false,
                    required_charset: BASH_DOUBLE_QUOTED_CHARSET,
                };
            }
            _ => {}
        }
    }

    // Subshell `( ... )` is injectable.
    if ancestors.contains(&"subshell") {
        return SinkVerdict::Injectable {
            context: "Bash subshell".to_string(),
            bypasses_html_escape: false,
            required_charset: BASH_UNQUOTED_CHARSET,
        };
    }

    // Command-name position: inside `simple_command` and NOT inside `command_suffix` or `command_prefix`.
    if ancestors.contains(&"simple_command")
        && !ancestors.contains(&"command_suffix")
        && !ancestors.contains(&"command_suffixes")
        && !ancestors.contains(&"command_prefix")
        && !ancestors.contains(&"command_prefixes")
    {
        return SinkVerdict::Injectable {
            context: "Bash command-name position".to_string(),
            bypasses_html_escape: false,
            required_charset: BASH_UNQUOTED_CHARSET,
        };
    }

    if ancestors.contains(&"pipeline") {
        return SinkVerdict::Injectable {
            context: "Bash pipeline word".to_string(),
            bypasses_html_escape: false,
            required_charset: BASH_UNQUOTED_CHARSET,
        };
    }

    SinkVerdict::Injectable {
        context: "Bash unquoted word".to_string(),
        bypasses_html_escape: false,
        required_charset: BASH_UNQUOTED_CHARSET,
    }
}

fn is_in_bash_comment(src: &str, byte_pos: usize) -> bool {
    let b = src.as_bytes();
    let len = b.len();
    let mut i = 0;
    let mut in_single = false;
    let mut in_double = false;
    while i < len && i <= byte_pos {
        let ch = b[i];
        if in_single {
            if ch == b'\'' {
                in_single = false;
            }
            i += 1;
        } else if in_double {
            if ch == b'\\' && i + 1 < len {
                i += 2;
                continue;
            }
            if ch == b'"' {
                in_double = false;
            }
            i += 1;
        } else {
            match ch {
                b'\\' if i + 1 < len => {
                    i += 2;
                }
                b'\'' => {
                    in_single = true;
                    i += 1;
                }
                b'"' => {
                    in_double = true;
                    i += 1;
                }
                b'#' if i == 0 || matches!(b[i - 1], b' ' | b'\t' | b'\n' | b'\r' | b';') => {
                    let start = i;
                    while i < len && b[i] != b'\n' && b[i] != b'\r' {
                        i += 1;
                    }
                    if byte_pos >= start && byte_pos < i {
                        return true;
                    }
                }
                _ => i += 1,
            }
        }
    }
    false
}

// =============================================================================
// Multi-Hole Per-Slot Two-Compiler Proof Engine
// =============================================================================

fn find_pattern_ranges(template: &str, needle: &str) -> Vec<(usize, usize)> {
    let mut ranges = Vec::new();
    if needle.is_empty() {
        return ranges;
    }
    let mut offset = 0;
    while let Some(rel) = template[offset..].find(needle) {
        let start = offset + rel;
        let end = start + needle.len();
        ranges.push((start, end));
        offset = end;
    }
    ranges
}

fn replace_html_sentinels_same_len(template: &str) -> String {
    let mut out = template.replace(TAINT_SENTINEL, HTML_PARSE_SENTINEL);
    for (sentinel, replacement) in HOLE_SENTINELS.iter().zip(HTML_HOLE_PARSE_SENTINELS.iter()) {
        if out.contains(sentinel) {
            out = out.replace(sentinel, replacement);
        }
    }
    out
}

fn shape_kind_for_lang(lang: &str) -> Option<EmbeddedShapeKind> {
    if lang.eq_ignore_ascii_case("sql") {
        Some(EmbeddedShapeKind::Sql)
    } else if lang.eq_ignore_ascii_case("html") {
        Some(EmbeddedShapeKind::Html)
    } else if lang.eq_ignore_ascii_case("bash")
        || lang.eq_ignore_ascii_case("sh")
        || lang.eq_ignore_ascii_case("shell")
    {
        Some(EmbeddedShapeKind::Bash)
    } else if lang.eq_ignore_ascii_case("url") || lang.eq_ignore_ascii_case("uri") {
        Some(EmbeddedShapeKind::Url)
    } else if lang.eq_ignore_ascii_case("xpath") {
        Some(EmbeddedShapeKind::XPath)
    } else if lang.eq_ignore_ascii_case("ldap") {
        Some(EmbeddedShapeKind::Ldap)
    } else {
        None
    }
}

/// Evaluates a multi-hole sink template by parsing `template` ONCE with the target
/// embedded grammar (`"sql"`, `"html"`, `"bash"`, `"url"`, `"xpath"`, `"ldap"`) and checking
/// each tainted hole against its own exact AST/syntactic slot breakout charset.
pub fn verify_multi_hole_sink(
    lang: &str,
    template: &str,
    holes: &[HoleConstraint],
) -> MultiHoleVerdict {
    let Some(kind) = shape_kind_for_lang(lang) else {
        return MultiHoleVerdict::Inconclusive;
    };

    if !has_active_hole_in_template(template, holes) {
        return MultiHoleVerdict::Inconclusive;
    }

    match kind {
        EmbeddedShapeKind::Sql => {
            let Some(tree) = parse_with_cached(&SQL_PARSER, Language::sql, template) else {
                return MultiHoleVerdict::Inconclusive;
            };
            verify_sql_multi_hole_with_root(tree.root(), template, holes)
        }
        EmbeddedShapeKind::Html => {
            let parse_input = replace_html_sentinels_same_len(template);
            let Some(tree) = parse_with_cached(&HTML_PARSER, Language::html, &parse_input) else {
                return MultiHoleVerdict::Inconclusive;
            };
            verify_html_multi_hole_with_root(tree.root(), template, holes)
        }
        EmbeddedShapeKind::Bash => {
            let Some(tree) = parse_with_cached(&BASH_PARSER, Language::bash, template) else {
                return MultiHoleVerdict::Inconclusive;
            };
            verify_bash_multi_hole_with_root(tree.root(), template, holes)
        }
        EmbeddedShapeKind::Url => verify_multi_hole_with_classifier(
            EmbeddedShapeKind::Url,
            template,
            holes,
            |start, _end| classify_url_slot_at(template, start),
        ),
        EmbeddedShapeKind::XPath => verify_multi_hole_with_classifier(
            EmbeddedShapeKind::XPath,
            template,
            holes,
            |start, _end| Some(classify_xpath_slot_at(template, start)),
        ),
        EmbeddedShapeKind::Ldap => verify_multi_hole_with_classifier(
            EmbeddedShapeKind::Ldap,
            template,
            holes,
            |start, _end| Some(classify_ldap_slot_at(template, start)),
        ),
    }
}

fn has_active_hole_in_template(template: &str, holes: &[HoleConstraint]) -> bool {
    holes.iter().any(|h| {
        (h.hole_id as usize) < MAX_MULTI_HOLES
            && h.taint_mask != 0
            && !h.charset.is_empty()
            && template.contains(hole_sentinel(h.hole_id as usize))
    })
}

fn verify_multi_hole_with_classifier<F>(
    kind: EmbeddedShapeKind,
    template: &str,
    holes: &[HoleConstraint],
    mut classify_slot: F,
) -> MultiHoleVerdict
where
    F: FnMut(usize, usize) -> Option<(String, MapleCharSet128)>,
{
    let rule_id = kind.rule_id();
    let hazard = kind.hazard_bit();
    let mut slots_checked = 0usize;
    let mut had_unknown = false;

    for hole in holes {
        let idx = hole.hole_id as usize;
        if idx >= MAX_MULTI_HOLES || hole.taint_mask == 0 || hole.charset.is_empty() {
            continue;
        }
        let sentinel = hole_sentinel(idx);
        let ranges = find_pattern_ranges(template, sentinel);
        if ranges.is_empty() {
            continue;
        }
        for (start, end) in ranges {
            let Some((slot_kind, required_charset)) = classify_slot(start, end) else {
                had_unknown = true;
                continue;
            };
            slots_checked += 1;
            let witness_chars = hole.charset.intersect(required_charset);
            if !witness_chars.is_empty() && (hole.taint_mask & hazard) != 0 {
                return MultiHoleVerdict::Confirmed {
                    hole_id: hole.hole_id,
                    var_id: hole.var_id,
                    rule_id,
                    slot_kind,
                    required_charset,
                    witness_chars,
                };
            }
        }
    }

    if slots_checked > 0 && !had_unknown {
        MultiHoleVerdict::ProvenSafe {
            slots_checked,
            summary: format!(
                "all {slots_checked} tainted {} slot(s) proven breakout-disjoint",
                kind.lang_name()
            ),
        }
    } else {
        MultiHoleVerdict::Inconclusive
    }
}

fn verify_sql_multi_hole_with_root(
    root: NodeRef<'_, '_>,
    template: &str,
    holes: &[HoleConstraint],
) -> MultiHoleVerdict {
    verify_multi_hole_with_classifier(EmbeddedShapeKind::Sql, template, holes, |start, _end| {
        classify_sql_slot_at(root, template, start)
    })
}

fn verify_html_multi_hole_with_root(
    root: NodeRef<'_, '_>,
    template: &str,
    holes: &[HoleConstraint],
) -> MultiHoleVerdict {
    verify_multi_hole_with_classifier(EmbeddedShapeKind::Html, template, holes, |start, end| {
        Some(classify_html_slot_at(root, start, end))
    })
}

fn verify_bash_multi_hole_with_root(
    root: NodeRef<'_, '_>,
    template: &str,
    holes: &[HoleConstraint],
) -> MultiHoleVerdict {
    verify_multi_hole_with_classifier(EmbeddedShapeKind::Bash, template, holes, |start, _end| {
        Some(classify_bash_slot_at(root, template, start))
    })
}

fn classify_sql_slot_at(
    root: NodeRef<'_, '_>,
    template: &str,
    byte_pos: usize,
) -> Option<(String, MapleCharSet128)> {
    if let Some(leaf) = find_leaf_at_byte(root, byte_pos) {
        let leaf_kind = leaf.kind();
        let leaf_text = node_text(leaf);
        let ancestors = ancestor_kinds(leaf);

        if ancestors
            .iter()
            .any(|k| k.contains("comment") || *k == "line_comment" || *k == "block_comment")
        {
            return match sql_comment_context_at(template, byte_pos) {
                Some(SqlCommentKind::Block) => Some((
                    "SQL block comment".to_string(),
                    SQL_MH_BLOCK_COMMENT_CHARSET,
                )),
                _ => Some(("SQL line comment".to_string(), SQL_MH_LINE_COMMENT_CHARSET)),
            };
        }

        // Exact quote / backtick detection on both CST token and lexical quote context.
        if (leaf_text.starts_with('`') && leaf_text.ends_with('`') && leaf_text.len() >= 2)
            || sql_quote_context_at(template, byte_pos) == Some(b'`')
        {
            return Some((
                "SQL backtick-quoted identifier".to_string(),
                SQL_MH_BACKTICK_CHARSET,
            ));
        }

        if (leaf_text.starts_with('"') && leaf_text.ends_with('"') && leaf_text.len() >= 2)
            || sql_quote_context_at(template, byte_pos) == Some(b'"')
        {
            return Some((
                "SQL double-quoted literal/identifier".to_string(),
                SQL_MH_DOUBLE_QUOTED_CHARSET,
            ));
        }

        let in_single_string = leaf_kind.contains("string")
            || ancestors.iter().any(|k| k.contains("string"))
            || (leaf_text.starts_with('\'') && leaf_text.ends_with('\'') && leaf_text.len() >= 2)
            || sql_quote_context_at(template, byte_pos) == Some(b'\'');
        if in_single_string {
            return Some((
                "SQL single-quoted string literal".to_string(),
                SQL_MH_SINGLE_QUOTED_CHARSET,
            ));
        }

        for &kind in &ancestors {
            let slot_name = match kind {
                "where_clause" => Some("SQL WHERE clause expression"),
                "from_clause" | "table_reference" | "join_clause" => {
                    Some("SQL FROM/table identifier")
                }
                "order_by_clause" => Some("SQL ORDER BY clause"),
                "group_by_clause" => Some("SQL GROUP BY clause"),
                "having_clause" => Some("SQL HAVING clause"),
                "limit_clause" | "offset_clause" => Some("SQL LIMIT/OFFSET clause"),
                "select_list" | "select_item" => Some("SQL SELECT projection"),
                "column_assignment" | "assignment_list" | "set_clause" => {
                    Some("SQL UPDATE SET assignment")
                }
                "values_clause" | "expression_list" => Some("SQL VALUES/expression list"),
                "function_call" => Some("SQL function call argument"),
                "column_reference" => Some("SQL column/identifier expression"),
                "select_statement" => Some("SQL SELECT statement"),
                "insert_statement" => Some("SQL INSERT statement"),
                "update_statement" => Some("SQL UPDATE statement"),
                "delete_statement" => Some("SQL DELETE statement"),
                "create_table_statement"
                | "create_view_statement"
                | "create_index_statement"
                | "create_database_statement"
                | "alter_table_statement"
                | "alter_database_statement"
                | "drop_table_statement"
                | "drop_database_statement"
                | "grant_statement" => Some("SQL DDL/DCL statement"),
                _ => None,
            };
            if let Some(name) = slot_name {
                return Some((name.to_string(), SQL_UNQUOTED_CHARSET));
            }
        }

        if ancestors
            .iter()
            .any(|k| k.contains("expression") || k.contains("statement") || k.contains("clause"))
            || contains_sql_statement_keyword(template)
        {
            return Some((
                format!("SQL expression ({leaf_kind})"),
                SQL_UNQUOTED_CHARSET,
            ));
        }

        None
    } else if let Some(comment_kind) = sql_comment_context_at(template, byte_pos) {
        match comment_kind {
            SqlCommentKind::Line => {
                Some(("SQL line comment".to_string(), SQL_MH_LINE_COMMENT_CHARSET))
            }
            SqlCommentKind::Block => Some((
                "SQL block comment".to_string(),
                SQL_MH_BLOCK_COMMENT_CHARSET,
            )),
        }
    } else if contains_sql_statement_keyword(template) {
        let (slot_kind, req) = match sql_quote_context_at(template, byte_pos) {
            Some(b'\'') => (
                "SQL single-quoted string literal",
                SQL_MH_SINGLE_QUOTED_CHARSET,
            ),
            Some(b'"') => (
                "SQL double-quoted literal/identifier",
                SQL_MH_DOUBLE_QUOTED_CHARSET,
            ),
            Some(b'`') => ("SQL backtick-quoted identifier", SQL_MH_BACKTICK_CHARSET),
            _ => ("SQL statement fragment", SQL_UNQUOTED_CHARSET),
        };
        Some((slot_kind.to_string(), req))
    } else {
        None
    }
}

fn classify_html_slot_at(
    root: NodeRef<'_, '_>,
    start: usize,
    end: usize,
) -> (String, MapleCharSet128) {
    let node = find_leaf_at_byte(root, start)
        .unwrap_or_else(|| root.descendant_for_byte_range(start, end));

    if let Some(attr_node) = find_ancestor_of_kind(node, "attribute") {
        let mut attr_name = String::new();
        let mut attr_val = String::new();
        let mut in_attr_name = false;

        for child in attr_node.children() {
            match child.kind() {
                "attribute_name" | "attribute_name_token" => {
                    attr_name = node_text(child).trim().to_ascii_lowercase();
                    if contains_node_range(child, node) {
                        in_attr_name = true;
                    }
                }
                "attribute_value" | "attribute_value_token" => {
                    attr_val = node_text(child).trim().to_string();
                }
                _ => {}
            }
        }

        if in_attr_name {
            return ("HTML attribute name".to_string(), HTML_TAG_HEADER_CHARSET);
        }

        let is_double_quoted =
            attr_val.starts_with('"') && attr_val.ends_with('"') && attr_val.len() >= 2;
        let is_single_quoted =
            attr_val.starts_with('\'') && attr_val.ends_with('\'') && attr_val.len() >= 2;
        let is_quoted = is_double_quoted || is_single_quoted;

        if let Some(base_charset) = dangerous_html_attribute_charset(&attr_name) {
            let required_charset = if is_quoted {
                base_charset
            } else {
                base_charset.union(HTML_MH_UNQUOTED_ATTR_CHARSET)
            };
            return (
                format!("dangerous attribute ({attr_name})"),
                required_charset,
            );
        }

        if !is_quoted {
            return (
                format!("unquoted HTML attribute ({attr_name})"),
                HTML_MH_UNQUOTED_ATTR_CHARSET,
            );
        }

        if is_double_quoted {
            return (
                format!("double-quoted HTML attribute ({attr_name})"),
                HTML_DOUBLE_QUOTED_ATTR_CHARSET,
            );
        }

        return (
            format!("single-quoted HTML attribute ({attr_name})"),
            HTML_SINGLE_QUOTED_ATTR_CHARSET,
        );
    }

    let ancestors = ancestor_kinds(node);
    let in_script_or_style = ancestors
        .iter()
        .any(|k| *k == "script_element" || *k == "style_element");
    let in_tag_header = ancestors.iter().any(|k| {
        matches!(
            *k,
            "start_tag"
                | "end_tag"
                | "optional_start_tag"
                | "optional_end_tag"
                | "erroneous_end_tag"
                | "self_closing_element"
                | "void_element"
        )
    });

    if in_script_or_style && !in_tag_header {
        return ("script/style body".to_string(), HTML_SCRIPT_STYLE_CHARSET);
    }

    if ancestors.contains(&"comment") {
        return ("HTML comment".to_string(), HTML_MH_COMMENT_CHARSET);
    }

    let in_tag_name = ancestors
        .iter()
        .any(|k| *k == "tag_name" || *k == "void_tag_name" || *k == "optional_end_tag_name");
    if in_tag_name || in_tag_header {
        let label = if in_tag_name {
            "HTML tag name"
        } else {
            "HTML tag header markup"
        };
        return (label.to_string(), HTML_TAG_HEADER_CHARSET);
    }

    ("HTML plain text node".to_string(), HTML_PLAIN_TEXT_CHARSET)
}

fn classify_bash_slot_at(
    root: NodeRef<'_, '_>,
    template: &str,
    byte_pos: usize,
) -> (String, MapleCharSet128) {
    if let Some(leaf) = find_leaf_at_byte(root, byte_pos) {
        match classify_bash_leaf(leaf) {
            SinkVerdict::Injectable {
                context,
                required_charset,
                ..
            } => (context, required_charset),
            _ => ("Bash unquoted word".to_string(), BASH_UNQUOTED_CHARSET),
        }
    } else if is_in_bash_comment(template, byte_pos) {
        ("Bash comment".to_string(), BASH_MH_COMMENT_CHARSET)
    } else {
        (
            "Bash unquoted shell text".to_string(),
            BASH_UNQUOTED_CHARSET,
        )
    }
}

fn classify_xpath_slot_at(template: &str, byte_pos: usize) -> (String, MapleCharSet128) {
    let b = template.as_bytes();
    let len = b.len();
    let mut i = 0;
    while i < len && i <= byte_pos {
        match b[i] {
            b'\'' | b'"' => {
                let q = b[i];
                let start = i;
                i += 1;
                while i < len {
                    if b[i] == q {
                        i += 1;
                        break;
                    }
                    i += 1;
                }
                if byte_pos > start && byte_pos < i {
                    return if q == b'\'' {
                        (
                            "XPath single-quoted string literal".to_string(),
                            XPATH_SINGLE_QUOTED_CHARSET,
                        )
                    } else {
                        (
                            "XPath double-quoted string literal".to_string(),
                            XPATH_DOUBLE_QUOTED_CHARSET,
                        )
                    };
                }
            }
            _ => i += 1,
        }
    }
    (
        "XPath unquoted expression".to_string(),
        XPATH_UNQUOTED_CHARSET,
    )
}

fn classify_ldap_slot_at(template: &str, byte_pos: usize) -> (String, MapleCharSet128) {
    let mut depth = 0i32;
    let b = template.as_bytes();
    let limit = byte_pos.min(b.len());
    let mut i = 0;
    while i < limit {
        match b[i] {
            b'\\' if i + 1 < limit => i += 2,
            b'(' => {
                depth += 1;
                i += 1;
            }
            b')' => {
                if depth > 0 {
                    depth -= 1;
                }
                i += 1;
            }
            _ => i += 1,
        }
    }
    if depth > 0 {
        ("LDAP filter value".to_string(), LDAP_FILTER_CHARSET)
    } else {
        ("LDAP filter expression".to_string(), LDAP_FILTER_CHARSET)
    }
}

/// Finds the byte offset immediately after the last explicit `http://`, `https://`, or `ftp://`
/// scheme prefix (case-insensitive, non-alphanumeric boundary before scheme) occurring at or
/// before `byte_pos`, provided no whitespace or quote terminates the URL before `byte_pos`.
fn find_active_url_authority_start(template: &str, byte_pos: usize) -> Option<usize> {
    let prefix = template.get(..byte_pos)?;
    let lower = prefix.to_ascii_lowercase();
    let bytes = lower.as_bytes();
    let mut best_auth_start: Option<usize> = None;

    for scheme in ["https://", "http://", "ftp://"] {
        let mut offset = 0;
        while let Some(rel) = lower[offset..].find(scheme) {
            let pos = offset + rel;
            let clean_boundary =
                pos == 0 || !(bytes[pos - 1].is_ascii_alphanumeric() || bytes[pos - 1] == b'_');
            let auth_start = pos + scheme.len();
            if clean_boundary
                && auth_start <= byte_pos
                && best_auth_start.is_none_or(|prev| auth_start > prev)
            {
                best_auth_start = Some(auth_start);
            }
            offset = pos + 1;
        }
    }

    let auth_start = best_auth_start?;
    let between = &template[auth_start..byte_pos];
    if between
        .bytes()
        .any(|b| b.is_ascii_whitespace() || b == b'\'' || b == b'"' || b == b'<' || b == b'>')
    {
        return None;
    }
    Some(auth_start)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum UrlSlotPosition {
    AuthorityHost,
    StaticHostPathOrQuery,
}

fn classify_url_position_at(template: &str, byte_pos: usize) -> Option<UrlSlotPosition> {
    let auth_start = find_active_url_authority_start(template, byte_pos)?;
    let between = &template[auth_start..byte_pos];
    if let Some(delim_rel) = between.find(['/', '?', '#']) {
        // Hole sits after the first `/`, `?`, or `#`: check that the host/authority before the
        // delimiter is non-empty (so the host is static).
        let authority = &between[..delim_rel];
        if !authority.is_empty() {
            Some(UrlSlotPosition::StaticHostPathOrQuery)
        } else {
            None
        }
    } else {
        Some(UrlSlotPosition::AuthorityHost)
    }
}

fn classify_url_slot_at(template: &str, byte_pos: usize) -> Option<(String, MapleCharSet128)> {
    match classify_url_position_at(template, byte_pos)? {
        UrlSlotPosition::AuthorityHost => {
            Some(("URL authority/host".to_string(), URL_AUTHORITY_CHARSET))
        }
        UrlSlotPosition::StaticHostPathOrQuery => Some((
            "URL static-host path/query".to_string(),
            MapleCharSet128::EMPTY,
        )),
    }
}

// =============================================================================
// Zero-Catalog Two-Compiler Shape Detector
// =============================================================================

/// Detects whether an assembled string with compile-time constant skeleton
/// `const_skeleton` and interpolated holes `template` forms a genuine embedded
/// language statement/document (SQL, HTML, Bash, URL authority, XPath, or LDAP)
/// and runs exact per-slot two-compiler proof verification on `holes`.
///
/// Returns:
/// - `Some((kind, MultiHoleVerdict::Confirmed { .. }))` when an embedded shape is
///   verified and at least one tainted hole can break out of its exact slot.
/// - `Some((kind, MultiHoleVerdict::ProvenSafe { .. }))` when an embedded shape is
///   verified and EVERY tainted hole is mathematically proven disjoint from its
///   slot's breakout charset.
/// - `None` for plain English prose, logging, formatting strings, arithmetic
///   expressions, or unverified fragments.
pub fn detect_and_verify_erasure_shape(
    template: &str,
    const_skeleton: &str,
    holes: &[HoleConstraint],
) -> Option<(EmbeddedShapeKind, MultiHoleVerdict)> {
    if !has_active_hole_in_template(template, holes) {
        return None;
    }

    // 1. Explicit shell wrapper invocation (`sh -c`, `bash -c`, `/bin/sh`, `/bin/bash`, `cmd /c`)
    //    checked first so `sh -c "echo <div>__MAPLE_H0__</div>"` classifies as Bash.
    if has_explicit_shell_invocation(const_skeleton)
        && let Some(verdict) = verify_bash_shape(template, holes)
    {
        return Some((EmbeddedShapeKind::Bash, verdict));
    }

    // 2. XPath shape (`//` + `[@` + `=`, or `/*/` + `[@`).
    if has_xpath_skeleton_shape(const_skeleton) {
        let verdict = verify_multi_hole_sink("xpath", template, holes);
        if matches!(
            verdict,
            MultiHoleVerdict::Confirmed { .. } | MultiHoleVerdict::ProvenSafe { .. }
        ) {
            return Some((EmbeddedShapeKind::XPath, verdict));
        }
    }

    // 3. LDAP filter shape (`(` + LDAP combinator or attribute assertion).
    if has_ldap_skeleton_shape(const_skeleton) {
        let verdict = verify_multi_hole_sink("ldap", template, holes);
        if matches!(
            verdict,
            MultiHoleVerdict::Confirmed { .. } | MultiHoleVerdict::ProvenSafe { .. }
        ) {
            return Some((EmbeddedShapeKind::Ldap, verdict));
        }
    }

    // 4. SQL DML/DDL statement shape + Ironoak L2 SQL AST verification.
    if has_sql_skeleton_shape(const_skeleton, template)
        && let Some(verdict) = verify_sql_shape(template, holes)
    {
        return Some((EmbeddedShapeKind::Sql, verdict));
    }

    // 5. HTML element shape + Ironoak L2 HTML AST verification.
    if has_html_skeleton_shape(const_skeleton)
        && let Some(verdict) = verify_html_shape(template, holes)
    {
        return Some((EmbeddedShapeKind::Html, verdict));
    }

    // 6. Bash/Shell Unix command + pipe/chain/CLI shape + Ironoak L2 Bash AST verification.
    if has_bash_command_skeleton_shape(const_skeleton)
        && let Some(verdict) = verify_bash_shape(template, holes)
    {
        return Some((EmbeddedShapeKind::Bash, verdict));
    }

    // 7. URL authority/host shape (`http://`, `https://`, `ftp://` with a hole strictly
    //    inside the authority/host slot before any `/`, `?`, or `#`).
    if has_url_authority_skeleton_shape(const_skeleton, template, holes) {
        let verdict = verify_multi_hole_sink("url", template, holes);
        if matches!(
            verdict,
            MultiHoleVerdict::Confirmed { .. } | MultiHoleVerdict::ProvenSafe { .. }
        ) {
            return Some((EmbeddedShapeKind::Url, verdict));
        }
    }

    None
}

fn verify_sql_shape(template: &str, holes: &[HoleConstraint]) -> Option<MultiHoleVerdict> {
    let tree = parse_with_cached(&SQL_PARSER, Language::sql, template)?;
    let root = tree.root();
    if root.has_error() || !tree_has_sql_statement_node(root) {
        return None;
    }
    let verdict = verify_sql_multi_hole_with_root(root, template, holes);
    match verdict {
        MultiHoleVerdict::Confirmed { .. } | MultiHoleVerdict::ProvenSafe { .. } => Some(verdict),
        MultiHoleVerdict::Inconclusive => None,
    }
}

fn verify_html_shape(template: &str, holes: &[HoleConstraint]) -> Option<MultiHoleVerdict> {
    let parse_input = replace_html_sentinels_same_len(template);
    let tree = parse_with_cached(&HTML_PARSER, Language::html, &parse_input)?;
    let root = tree.root();
    if !tree_has_html_element_node(root) {
        return None;
    }
    let verdict = verify_html_multi_hole_with_root(root, template, holes);
    match verdict {
        MultiHoleVerdict::Confirmed { .. } | MultiHoleVerdict::ProvenSafe { .. } => Some(verdict),
        MultiHoleVerdict::Inconclusive => None,
    }
}

fn verify_bash_shape(template: &str, holes: &[HoleConstraint]) -> Option<MultiHoleVerdict> {
    let tree = parse_with_cached(&BASH_PARSER, Language::bash, template)?;
    let root = tree.root();
    if root.has_error() || !tree_has_bash_command_node(root) {
        return None;
    }
    let verdict = verify_bash_multi_hole_with_root(root, template, holes);
    match verdict {
        MultiHoleVerdict::Confirmed { .. } | MultiHoleVerdict::ProvenSafe { .. } => Some(verdict),
        MultiHoleVerdict::Inconclusive => None,
    }
}

fn tree_contains_any_kind(root: NodeRef<'_, '_>, predicate: fn(&str) -> bool) -> bool {
    let mut stack = vec![root];
    while let Some(node) = stack.pop() {
        if predicate(node.kind()) {
            return true;
        }
        for child in node.children() {
            stack.push(child);
        }
    }
    false
}

fn tree_has_sql_statement_node(root: NodeRef<'_, '_>) -> bool {
    tree_contains_any_kind(root, |k| {
        matches!(
            k,
            "select_statement"
                | "insert_statement"
                | "update_statement"
                | "delete_statement"
                | "with_clause"
                | "create_table_statement"
                | "alter_table_statement"
                | "drop_table_statement"
        )
    })
}

fn tree_has_html_element_node(root: NodeRef<'_, '_>) -> bool {
    tree_contains_any_kind(root, |k| {
        matches!(
            k,
            "element"
                | "script_element"
                | "style_element"
                | "void_element"
                | "self_closing_element"
                | "start_tag"
                | "optional_start_tag"
                | "optional_element"
        ) || k.ends_with("_element")
    })
}

fn tree_has_bash_command_node(root: NodeRef<'_, '_>) -> bool {
    tree_contains_any_kind(root, |k| {
        matches!(k, "simple_command" | "pipeline" | "and_or_list" | "list")
    })
}

fn ascii_words(s: &str) -> Vec<&str> {
    s.split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
        .filter(|w| !w.is_empty())
        .collect()
}

fn is_english_determiner(w: &str) -> bool {
    matches!(
        w.to_ascii_lowercase().as_str(),
        "a" | "an" | "the" | "your" | "my" | "our" | "their" | "this" | "that" | "any" | "some"
    )
}

fn has_sql_skeleton_shape(const_skeleton: &str, template: &str) -> bool {
    let words = ascii_words(const_skeleton);
    if words.len() < 2 {
        return false;
    }

    // 1. `INSERT INTO ...`
    for pair in words.windows(2) {
        if pair[0].eq_ignore_ascii_case("INSERT") && pair[1].eq_ignore_ascii_case("INTO") {
            return true;
        }
    }

    // 2. `DELETE FROM ...`
    for pair in words.windows(2) {
        if pair[0].eq_ignore_ascii_case("DELETE") && pair[1].eq_ignore_ascii_case("FROM") {
            return true;
        }
    }

    // 3. `UPDATE ... SET ...` (every valid SQL UPDATE SET assignment includes `=`)
    if let Some(upd_pos) = words.iter().position(|w| w.eq_ignore_ascii_case("UPDATE"))
        && words[upd_pos + 1..]
            .iter()
            .any(|w| w.eq_ignore_ascii_case("SET"))
        && const_skeleton.contains('=')
    {
        return true;
    }

    // 4. `SELECT ... FROM ...` (including `WITH ... SELECT ... FROM ...`)
    if let Some(sel_pos) = words.iter().position(|w| w.eq_ignore_ascii_case("SELECT"))
        && let Some(rel_from) = words[sel_pos + 1..]
            .iter()
            .position(|w| w.eq_ignore_ascii_case("FROM"))
    {
        let from_pos = sel_pos + 1 + rel_from;
        let has_sql_clause_or_op = words[sel_pos + 1..].iter().any(|w| {
            w.eq_ignore_ascii_case("WHERE")
                || w.eq_ignore_ascii_case("JOIN")
                || w.eq_ignore_ascii_case("ORDER")
                || w.eq_ignore_ascii_case("GROUP")
                || w.eq_ignore_ascii_case("HAVING")
                || w.eq_ignore_ascii_case("LIMIT")
                || w.eq_ignore_ascii_case("OFFSET")
                || w.eq_ignore_ascii_case("UNION")
                || w.eq_ignore_ascii_case("DISTINCT")
        }) || const_skeleton.as_bytes().iter().any(|b| {
            matches!(
                b,
                b'*' | b'=' | b'<' | b'>' | b',' | b'(' | b')' | b'\'' | b'"' | b'`' | b';'
            )
        });

        // Reject plain English prose like `"Select an option from the menu ..."`
        // that lacks SQL clauses/operators and uses English determiners after SELECT/FROM.
        let sel_next_is_det = words
            .get(sel_pos + 1)
            .is_some_and(|w| is_english_determiner(w));
        let from_next_is_det = words
            .get(from_pos + 1)
            .is_some_and(|w| is_english_determiner(w));
        if !has_sql_clause_or_op && (sel_next_is_det || from_next_is_det) {
            return false;
        }

        // Also reject prose like `"Select item from catalog __MAPLE_H0__"` where no SQL
        // clause/operator exists and the hole isn't directly replacing a projection/table.
        if !has_sql_clause_or_op {
            let tpl_words = ascii_words(template);
            let hole_after_select_or_from = tpl_words.windows(2).any(|w| {
                (w[0].eq_ignore_ascii_case("SELECT") || w[0].eq_ignore_ascii_case("FROM"))
                    && HOLE_SENTINELS.contains(&w[1])
            });
            let uppercase_sql = words[sel_pos] == "SELECT" && words[from_pos] == "FROM";
            if !hole_after_select_or_from && !uppercase_sql {
                return false;
            }
        }

        return true;
    }

    false
}

fn is_known_html_tag(tag_lower: &str) -> bool {
    matches!(
        tag_lower,
        "div"
            | "span"
            | "p"
            | "a"
            | "img"
            | "script"
            | "iframe"
            | "form"
            | "input"
            | "table"
            | "thead"
            | "tbody"
            | "tfoot"
            | "tr"
            | "td"
            | "th"
            | "ul"
            | "ol"
            | "li"
            | "h1"
            | "h2"
            | "h3"
            | "h4"
            | "h5"
            | "h6"
            | "body"
            | "html"
            | "head"
            | "title"
            | "style"
            | "button"
            | "svg"
            | "section"
            | "article"
            | "header"
            | "footer"
            | "nav"
            | "main"
            | "label"
            | "select"
            | "option"
            | "textarea"
            | "br"
            | "hr"
            | "meta"
            | "link"
            | "pre"
            | "code"
            | "strong"
            | "em"
            | "blockquote"
            | "video"
            | "audio"
            | "canvas"
            | "object"
            | "embed"
            | "b"
            | "i"
            | "u"
    )
}

fn has_html_skeleton_shape(const_skeleton: &str) -> bool {
    let bytes = const_skeleton.as_bytes();
    let len = bytes.len();
    let mut i = 0;

    while i < len {
        if bytes[i] != b'<' {
            i += 1;
            continue;
        }
        // Reject generic type parameters like `Vec<T>` or `Option<p>`.
        if i > 0 && (bytes[i - 1].is_ascii_alphanumeric() || bytes[i - 1] == b'_') {
            i += 1;
            continue;
        }
        let name_start = i + 1;
        if name_start >= len || !bytes[name_start].is_ascii_alphabetic() {
            i += 1;
            continue;
        }
        let mut name_end = name_start + 1;
        while name_end < len && (bytes[name_end].is_ascii_alphanumeric() || bytes[name_end] == b'-')
        {
            name_end += 1;
        }
        // Must be followed by `>`, `/`, or ASCII whitespace (so `<apple` does NOT match `<a`).
        if name_end >= len || !matches!(bytes[name_end], b'>' | b'/' | b' ' | b'\t' | b'\n' | b'\r')
        {
            i = name_end;
            continue;
        }

        // Locate the matching closing `>` of the opening tag.
        let Some(gt_rel) = const_skeleton[name_end..].find('>') else {
            i = name_end;
            continue;
        };
        let gt_pos = name_end + gt_rel;
        let tag_lower = const_skeleton[name_start..name_end].to_ascii_lowercase();
        let close_tag = format!("</{tag_lower}>");
        let has_matching_close = const_skeleton[gt_pos + 1..]
            .to_ascii_lowercase()
            .contains(&close_tag);

        // Matching `<tag ...>...</tag>` pair in const_skeleton is a strong HTML/XML tag signal.
        if has_matching_close {
            return true;
        }

        if is_known_html_tag(&tag_lower) {
            // Single-letter tags (`<a ...>`, `<p ...>`, `<b ...>`, `<i ...>`, `<u ...>`)
            // when followed by whitespace require an HTML attribute `=` inside `<tag ...>`
            // so C/JS expressions like `if (x < a && b > c)` never false-positive.
            if tag_lower.len() == 1 && bytes[name_end] != b'>' && bytes[name_end] != b'/' {
                let inside = &const_skeleton[name_end..gt_pos];
                if inside.contains('=') {
                    return true;
                }
            } else {
                return true;
            }
        }

        i = name_end;
    }

    false
}

fn has_explicit_shell_invocation(const_skeleton: &str) -> bool {
    let lower = const_skeleton.to_ascii_lowercase();
    const_skeleton.contains("/bin/sh")
        || const_skeleton.contains("/bin/bash")
        || const_skeleton.contains("/usr/bin/env sh")
        || const_skeleton.contains("/usr/bin/env bash")
        || contains_word_prefix(const_skeleton, "sh -c ")
        || contains_word_prefix(const_skeleton, "sh -c'")
        || contains_word_prefix(const_skeleton, "sh -c\"")
        || contains_word_prefix(const_skeleton, "bash -c ")
        || contains_word_prefix(const_skeleton, "bash -c'")
        || contains_word_prefix(const_skeleton, "bash -c\"")
        || contains_word_prefix(&lower, "cmd /c ")
        || contains_word_prefix(&lower, "cmd.exe /c ")
}

fn contains_word_prefix(haystack: &str, needle: &str) -> bool {
    let bytes = haystack.as_bytes();
    let mut offset = 0;
    while let Some(rel) = haystack[offset..].find(needle) {
        let pos = offset + rel;
        if pos == 0 || !(bytes[pos - 1].is_ascii_alphanumeric() || bytes[pos - 1] == b'_') {
            return true;
        }
        offset = pos + 1;
    }
    false
}

fn is_unix_command_name(cmd: &str) -> bool {
    matches!(
        cmd,
        "grep"
            | "egrep"
            | "fgrep"
            | "awk"
            | "sed"
            | "find"
            | "cat"
            | "curl"
            | "wget"
            | "tar"
            | "rm"
            | "mv"
            | "cp"
            | "chmod"
            | "chown"
            | "git"
            | "openssl"
            | "pdftotext"
            | "ffmpeg"
            | "convert"
            | "unzip"
            | "zip"
            | "gzip"
            | "gunzip"
            | "ssh"
            | "scp"
            | "rsync"
            | "ping"
            | "dig"
            | "nslookup"
            | "whois"
            | "ls"
            | "mkdir"
            | "tail"
            | "head"
            | "sort"
            | "cut"
            | "tr"
            | "xargs"
            | "echo"
            | "printf"
            | "docker"
            | "kubectl"
    )
}

fn is_unambiguous_unix_binary(cmd: &str) -> bool {
    matches!(
        cmd,
        "grep"
            | "egrep"
            | "fgrep"
            | "awk"
            | "sed"
            | "curl"
            | "wget"
            | "tar"
            | "rm"
            | "chmod"
            | "chown"
            | "git"
            | "openssl"
            | "pdftotext"
            | "ffmpeg"
            | "unzip"
            | "gzip"
            | "gunzip"
            | "ssh"
            | "scp"
            | "rsync"
            | "xargs"
            | "kubectl"
            | "docker"
    )
}

fn has_shell_operator(s: &str) -> bool {
    s.contains('|')
        || s.contains("&&")
        || s.contains("||")
        || s.contains(';')
        || s.contains("> ")
        || s.contains(">>")
        || s.contains("2>&1")
        || s.contains("$(")
        || s.contains('`')
}

fn has_cli_flag_or_unix_path(rest: &str) -> bool {
    let has_flag = rest.split_whitespace().any(|tok| {
        tok.starts_with('-') && tok.len() >= 2 && tok.as_bytes()[1].is_ascii_alphabetic()
    });
    let has_unix_path =
        rest.contains(" /") || rest.starts_with('/') || rest.contains("./") || rest.contains("../");
    has_flag || has_unix_path
}

fn has_bash_command_skeleton_shape(const_skeleton: &str) -> bool {
    let trimmed = const_skeleton.trim_start();
    if trimmed.is_empty() {
        return false;
    }

    // Must start with a real Unix command followed by space/tab.
    let first_end = trimmed.find([' ', '\t']).unwrap_or(trimmed.len());
    if first_end == trimmed.len() {
        return false;
    }
    let first_cmd = &trimmed[..first_end];
    let rest = &trimmed[first_end..];
    let cmd_name = if first_cmd.starts_with("/bin/")
        || first_cmd.starts_with("/usr/bin/")
        || first_cmd.starts_with("/usr/local/bin/")
    {
        first_cmd.rsplit('/').next().unwrap_or(first_cmd)
    } else {
        first_cmd
    };

    if is_unix_command_name(cmd_name) && has_shell_operator(const_skeleton) {
        return true;
    }

    if is_unambiguous_unix_binary(cmd_name)
        && (has_cli_flag_or_unix_path(rest) || cmd_name == "pdftotext")
    {
        return true;
    }

    false
}

fn has_xpath_double_slash(s: &str) -> bool {
    let bytes = s.as_bytes();
    let mut offset = 0;
    while let Some(rel) = s[offset..].find("//") {
        let pos = offset + rel;
        // Reject URL schemes such as `http://`, `https://`, `file://`.
        if pos == 0 || bytes[pos - 1] != b':' {
            return true;
        }
        offset = pos + 2;
    }
    false
}

fn has_xpath_skeleton_shape(const_skeleton: &str) -> bool {
    (has_xpath_double_slash(const_skeleton)
        && const_skeleton.contains("[@")
        && const_skeleton.contains('='))
        || (const_skeleton.contains("/*/") && const_skeleton.contains("[@"))
}

fn has_ldap_skeleton_shape(const_skeleton: &str) -> bool {
    let trimmed = const_skeleton.trim();
    if !trimmed.starts_with('(') {
        return false;
    }
    if trimmed.contains("(&(") || trimmed.contains("(|(") || trimmed.contains("(!(") {
        return true;
    }
    let lower = trimmed.to_ascii_lowercase();
    [
        "(uid=",
        "(cn=",
        "(samaccountname=",
        "(objectclass=",
        "(mail=",
        "(sn=",
        "(memberof=",
        "(userprincipalname=",
    ]
    .iter()
    .any(|pat| lower.contains(pat))
}

fn has_url_scheme_prefix(s: &str) -> bool {
    let trimmed = s.trim_start();
    let lower = trimmed.to_ascii_lowercase();
    lower.starts_with("https://") || lower.starts_with("http://") || lower.starts_with("ftp://")
}

fn has_url_authority_skeleton_shape(
    const_skeleton: &str,
    template: &str,
    holes: &[HoleConstraint],
) -> bool {
    if !has_url_scheme_prefix(const_skeleton) {
        return false;
    }
    // At least one active hole must occupy the URL authority/host slot (before any `/`, `?`, `#`).
    // Static-host path/query URLs (`https://api.example.com/v1/__MAPLE_H0__`) return `false` -> `None`.
    for hole in holes {
        let idx = hole.hole_id as usize;
        if idx >= MAX_MULTI_HOLES || hole.taint_mask == 0 || hole.charset.is_empty() {
            continue;
        }
        let sentinel = hole_sentinel(idx);
        for (start, _end) in find_pattern_ranges(template, sentinel) {
            if classify_url_position_at(template, start) == Some(UrlSlotPosition::AuthorityHost) {
                return true;
            }
        }
    }
    false
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn thread_local_parsers_are_deterministic_under_concurrency() {
        let sql_vuln = "SELECT * FROM users WHERE name = '__MAPLE_TAINT__'";
        let sql_safe = "SELECT * FROM users -- __MAPLE_TAINT__";
        let bash_vuln = "ls __MAPLE_TAINT__";
        let bash_safe = "echo ok # __MAPLE_TAINT__";
        let html_bypass = "<script>var u = '__MAPLE_TAINT__';</script>";
        let html_safe = "<p>__MAPLE_TAINT__</p>";

        let expected = (
            verify_sql_sink(sql_vuln),
            verify_sql_sink(sql_safe),
            verify_bash_sink(bash_vuln),
            verify_bash_sink(bash_safe),
            verify_html_sink(html_bypass, true),
            verify_html_sink(html_safe, true),
        );

        std::thread::scope(|s| {
            let handles: Vec<_> = (0..4)
                .map(|_| {
                    s.spawn(|| {
                        for _ in 0..16 {
                            let got = (
                                verify_sql_sink(sql_vuln),
                                verify_sql_sink(sql_safe),
                                verify_bash_sink(bash_vuln),
                                verify_bash_sink(bash_safe),
                                verify_html_sink(html_bypass, true),
                                verify_html_sink(html_safe, true),
                            );
                            assert_eq!(got, expected);
                        }
                    })
                })
                .collect();
            for h in handles {
                h.join().expect("worker thread succeeded");
            }
        });
    }
}
