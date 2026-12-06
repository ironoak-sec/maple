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
use maple_abi::MapleCharSet128;

/// Sentinel token substituted into reconstructed sink templates at tainted positions.
pub const TAINT_SENTINEL: &str = "__MAPLE_TAINT__";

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
    static JS_PARSER: RefCell<Parser<'static>> = RefCell::new(Parser::new(Language::javascript()));
    static PY_PARSER: RefCell<Parser<'static>> = RefCell::new(Parser::new(Language::python()));
    static PHP_PARSER: RefCell<Parser<'static>> = RefCell::new(Parser::new(Language::php_only()));
    static RUBY_PARSER: RefCell<Parser<'static>> = RefCell::new(Parser::new(Language::ruby()));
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

/// Returns `Some(b'\'')` or `Some(b'"')` when `byte_pos` sits inside an active
/// SQL single- or double-quoted literal, ignoring comments.
fn sql_quote_context_at(src: &str, byte_pos: usize) -> Option<u8> {
    let b = src.as_bytes();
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

/// Checks whether `byte_pos` lies inside a SQL `--` line comment or `/* ... */`
/// block comment, properly ignoring comment delimiters inside quoted literals.
fn is_in_sql_comment(src: &str, byte_pos: usize) -> bool {
    let b = src.as_bytes();
    let len = b.len();
    let mut i = 0;
    while i < len && i <= byte_pos {
        match b[i] {
            b'\'' => {
                i += 1;
                while i < len {
                    if b[i] == b'\'' {
                        if i + 1 < len && b[i + 1] == b'\'' {
                            i += 2;
                            continue;
                        }
                        i += 1;
                        break;
                    }
                    i += 1;
                }
            }
            b'"' => {
                i += 1;
                while i < len {
                    if b[i] == b'"' {
                        if i + 1 < len && b[i + 1] == b'"' {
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
                    return true;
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
                    return true;
                }
            }
            _ => i += 1,
        }
    }
    false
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

/// Template interpolation syntax fed into the unified Ironoak HTML+JS template
/// XSS prover [`verify_template_xss`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TemplateSyntax {
    /// Auto-escaped `{{ ... }}` templates (Jinja2, minijinja, Twig, Blade, Django,
    /// Handlebars, Go `html/template`).
    BraceDouble,
    /// ERB `<%= ... %>` templates (`require_explicit_escape` distinguishes raw `ERB.new`
    /// from auto-escaped ActionView / Rails templates).
    Erb { require_explicit_escape: bool },
    /// XSLT stylesheets (`<xsl:value-of .../>` and `{...}` attribute value templates).
    Xslt,
}

/// Unified Ironoak-backed template XSS verifier.
///
/// Replaces all per-engine hand-rolled HTML/attribute byte scanners: checks only
/// the template language's own unescaped escape hatches, substitutes [`TAINT_SENTINEL`]
/// into every auto-escaped interpolation slot, and delegates 100% of HTML/attribute/
/// `<script>`/`<style>`/URI/event-handler parsing to Ironoak's real HTML assembly
/// parser via [`verify_html_sink`].
pub fn verify_template_xss(template: &str, syntax: TemplateSyntax) -> SinkVerdict {
    let raw_injectable = |ctx: &str| SinkVerdict::Injectable {
        context: ctx.to_string(),
        bypasses_html_escape: true,
        required_charset: HTML_PLAIN_TEXT_CHARSET,
    };

    let substituted = match syntax {
        TemplateSyntax::BraceDouble => match lower_brace_double_template(template) {
            Ok(s) => s,
            Err(ctx) => return raw_injectable(ctx),
        },
        TemplateSyntax::Erb {
            require_explicit_escape,
        } => match lower_erb_template(template, require_explicit_escape) {
            Ok(s) => s,
            Err(ctx) => return raw_injectable(ctx),
        },
        TemplateSyntax::Xslt => match lower_xslt_template(template) {
            Ok(s) => s,
            Err(ctx) => return raw_injectable(ctx),
        },
    };

    verify_html_sink(&substituted, true)
}

fn lower_brace_double_template(tpl: &str) -> Result<String, &'static str> {
    let low = tpl.to_ascii_lowercase();
    if low.contains("{!!")
        || low.contains("{{{")
        || low.contains("<?php")
        || low.contains("<?=")
        || low.contains("@php")
    {
        return Err("raw unescaped template directive");
    }

    let bytes = tpl.as_bytes();
    let n = bytes.len();
    let mut out = String::with_capacity(n + 32);
    let mut i = 0usize;
    while i < n {
        if i + 1 < n && bytes[i] == b'{' {
            match bytes[i + 1] {
                b'{' => {
                    let Some(rel_end) = tpl[i + 2..].find("}}") else {
                        return Err("unclosed template interpolation");
                    };
                    let expr = &tpl[i + 2..i + 2 + rel_end];
                    let compact: String = expr
                        .chars()
                        .filter(|c| !c.is_ascii_whitespace())
                        .collect::<String>()
                        .to_ascii_lowercase();
                    if compact.contains("|safe")
                        || compact.contains("|raw")
                        || compact.contains("raw(")
                        || compact.contains("markupsafe")
                        || compact.contains("markup(")
                    {
                        return Err("unescaped raw template filter");
                    }
                    out.push_str(TAINT_SENTINEL);
                    i = i + 2 + rel_end + 2;
                    continue;
                }
                b'%' => {
                    let Some(rel_end) = tpl[i + 2..].find("%}") else {
                        return Err("unclosed template control block");
                    };
                    let blk = tpl[i + 2..i + 2 + rel_end].to_ascii_lowercase();
                    if blk.contains("autoescape")
                        && (blk.contains("false")
                            || blk.contains("off")
                            || blk.contains("none")
                            || blk.contains('0'))
                    {
                        return Err("template autoescape disabled");
                    }
                    i = i + 2 + rel_end + 2;
                    continue;
                }
                b'#' => {
                    let Some(rel_end) = tpl[i + 2..].find("#}") else {
                        return Err("unclosed template comment");
                    };
                    i = i + 2 + rel_end + 2;
                    continue;
                }
                _ => {}
            }
        }
        let ch = tpl[i..].chars().next().unwrap_or(' ');
        out.push(ch);
        i += ch.len_utf8();
    }
    Ok(out)
}

fn is_single_explicit_erb_escape(expr: &str) -> bool {
    let t = expr.trim();
    const ESCAPERS: &[&str] = &[
        "h(",
        "u(",
        "html_escape(",
        "escape_html(",
        "cgi.escapehtml(",
        "erb::util.h(",
        "erb::util.html_escape(",
        "rack::utils.escape_html(",
    ];
    let t_low = t.to_ascii_lowercase();
    let Some(prefix_len) = ESCAPERS
        .iter()
        .find(|p| t_low.starts_with(**p))
        .map(|p| p.len())
    else {
        return false;
    };
    if !t.ends_with(')') {
        return false;
    }
    // Verify the opening `(` of the escaper closes at the very last byte (rejects `h(a) + b`).
    let mut depth = 0i32;
    let mut in_sq = false;
    let mut in_dq = false;
    let mut esc = false;
    for (idx, b) in t.as_bytes().iter().enumerate().skip(prefix_len - 1) {
        if esc {
            esc = false;
            continue;
        }
        if in_sq {
            if *b == b'\\' {
                esc = true;
            } else if *b == b'\'' {
                in_sq = false;
            }
            continue;
        }
        if in_dq {
            if *b == b'\\' {
                esc = true;
            } else if *b == b'"' {
                in_dq = false;
            }
            continue;
        }
        match *b {
            b'\'' => in_sq = true,
            b'"' => in_dq = true,
            b'(' => depth += 1,
            b')' => {
                depth -= 1;
                if depth == 0 {
                    return idx + 1 == t.len();
                }
            }
            _ => {}
        }
    }
    false
}

fn lower_erb_template(tpl: &str, require_explicit_escape: bool) -> Result<String, &'static str> {
    let bytes = tpl.as_bytes();
    let n = bytes.len();
    let mut out = String::with_capacity(n + 32);
    let mut i = 0usize;
    while i < n {
        if i + 1 < n && bytes[i] == b'<' && bytes[i + 1] == b'%' {
            let Some(rel_end) = tpl[i + 2..].find("%>") else {
                return Err("unclosed ERB tag");
            };
            let body = &tpl[i + 2..i + 2 + rel_end];
            if body.starts_with('#') {
                i = i + 2 + rel_end + 2;
                continue;
            }
            if body.starts_with("==") || body.starts_with("-=") {
                return Err("raw ERB output tag");
            }
            if let Some(expr_raw) = body.strip_prefix('=') {
                let expr = expr_raw.trim().trim_end_matches('-').trim();
                let compact: String = expr
                    .chars()
                    .filter(|c| !c.is_ascii_whitespace())
                    .collect::<String>()
                    .to_ascii_lowercase();
                if compact.contains("raw(")
                    || compact.contains(".html_safe")
                    || compact.contains("safebuffer")
                    || compact.starts_with("raw")
                        && expr
                            .get(3..4)
                            .is_some_and(|c| c.starts_with(|ch: char| ch.is_ascii_whitespace()))
                {
                    return Err("raw ERB expression");
                }
                if require_explicit_escape && !is_single_explicit_erb_escape(expr) {
                    return Err("unescaped ERB output");
                }
                out.push_str(TAINT_SENTINEL);
            } else {
                let code_low = body.to_ascii_lowercase();
                if code_low.contains("_erbout")
                    || code_low.contains("@_out_buf")
                    || code_low.contains("concat(")
                    || code_low.contains("safe_concat")
                {
                    return Err("direct ERB output buffer write");
                }
            }
            i = i + 2 + rel_end + 2;
            continue;
        }
        let ch = tpl[i..].chars().next().unwrap_or(' ');
        out.push(ch);
        i += ch.len_utf8();
    }
    Ok(out)
}

fn lower_xslt_template(tpl: &str) -> Result<String, &'static str> {
    let compact: String = tpl
        .chars()
        .filter(|c| !c.is_ascii_whitespace())
        .collect::<String>()
        .to_ascii_lowercase();
    if compact.contains("disable-output-escaping=\"yes\"")
        || compact.contains("disable-output-escaping='yes'")
        || compact.contains("<xsl:attribute")
        || compact.contains("<xsl:copy-of")
    {
        return Err("raw XSLT output or dynamic attribute");
    }

    // Substitute `<xsl:value-of .../>` with `TAINT_SENTINEL`, strip XML/XSLT wrapper tags,
    // and substitute `{...}` attribute value templates inside HTML tag headers with `TAINT_SENTINEL`.
    let bytes = tpl.as_bytes();
    let n = bytes.len();
    let mut out = String::with_capacity(n + 32);
    let mut i = 0usize;
    let mut in_html_tag = false;
    while i < n {
        if bytes[i] == b'<' {
            let rest_low = tpl[i..].to_ascii_lowercase();
            if rest_low.starts_with("<?") {
                if let Some(end) = tpl[i + 2..].find("?>") {
                    i = i + 2 + end + 2;
                    continue;
                }
            } else if rest_low.starts_with("<xsl:value-of") {
                if let Some(end) = tpl[i..].find('>') {
                    let is_self_closing = tpl[i..i + end].trim_end().ends_with('/');
                    i = i + end + 1;
                    if !is_self_closing
                        && let Some(close) = tpl[i..].to_ascii_lowercase().find("</xsl:value-of>")
                    {
                        i += close + "</xsl:value-of>".len();
                    }
                    out.push_str(TAINT_SENTINEL);
                    continue;
                }
            } else if (rest_low.starts_with("<xsl:") || rest_low.starts_with("</xsl:"))
                && let Some(end) = tpl[i..].find('>')
            {
                i = i + end + 1;
                continue;
            }
            in_html_tag = true;
            out.push('<');
            i += 1;
            continue;
        }
        if bytes[i] == b'>' {
            in_html_tag = false;
            out.push('>');
            i += 1;
            continue;
        }
        if in_html_tag && bytes[i] == b'{' {
            if let Some(end) = tpl[i + 1..].find('}') {
                out.push_str(TAINT_SENTINEL);
                i = i + 1 + end + 1;
                continue;
            }
            return Err("unclosed XSLT attribute value template");
        }
        let ch = tpl[i..].chars().next().unwrap_or(' ');
        out.push(ch);
        i += ch.len_utf8();
    }
    Ok(out)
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
// Two-Compiler Differential AST-Invariance Prover (SQL / HTML / Bash / JS / Python / PHP / Ruby)
// =============================================================================

/// Maximum number of distinct tainted hole sentinels (`__MAPLE_H0__` .. `__MAPLE_H7__`)
/// supported in a single multi-hole template.
pub const MAX_MULTI_HOLES: usize = 8;

const HOLE_SENTINEL_PREFIX: &str = "__MAPLE_H";
const HOLE_SENTINEL_LEN: usize = 12; // "__MAPLE_H0__".len()

const SAFE_HOLE_TOKENS: [&str; MAX_MULTI_HOLES] = [
    "mapleh0", "mapleh1", "mapleh2", "mapleh3", "mapleh4", "mapleh5", "mapleh6", "mapleh7",
];

/// Priority-ordered ASCII structural bytes (punctuation, quotes, whitespace, control
/// line breaks) so unsanitized holes trigger an AST mutation on the first few parses.
const PRIORITY_STRUCTURAL_BYTES: &[u8] = &[
    b'\'', b'"', b'`', b';', b'<', b'>', b'$', b'(', b')', b' ', b'\n', b'\r', b'\t', b'\\', b'|',
    b'&', b'=', b'/', b'*', b'-', b'+', b'{', b'}', b'[', b']', b',', b':', b'#', b'!', b'?', b'~',
    b'^', b'%', b'@', b'.', b'_', 0x0b, 0x0c,
];

/// Real Ironoak-compiled embedded target languages (no hand-rolled byte scanners).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EmbeddedLang {
    Sql,
    Html,
    Bash,
    JavaScript,
    Python,
    Php,
    Ruby,
}

impl EmbeddedLang {
    pub fn rule_id(self) -> u32 {
        match self {
            Self::Sql => 1,
            Self::Bash => 2,
            Self::Html => 3,
            Self::JavaScript | Self::Python | Self::Php | Self::Ruby => 10,
        }
    }

    pub fn hazard_bit(self) -> u64 {
        match self {
            Self::Sql => maple_abi::HAZ_SQLI,
            Self::Bash => maple_abi::HAZ_CMDI,
            Self::Html => maple_abi::HAZ_XSS,
            Self::JavaScript | Self::Python | Self::Php | Self::Ruby => maple_abi::HAZ_CODEI,
        }
    }

    pub fn lang_name(self) -> &'static str {
        match self {
            Self::Sql => "sql",
            Self::Html => "html",
            Self::Bash => "bash",
            Self::JavaScript => "javascript",
            Self::Python => "python",
            Self::Php => "php",
            Self::Ruby => "ruby",
        }
    }

    pub fn from_name(name: &str) -> Option<Self> {
        match name {
            "sql" => Some(Self::Sql),
            "html" => Some(Self::Html),
            "bash" => Some(Self::Bash),
            "javascript" | "typescript" | "js" | "ts" => Some(Self::JavaScript),
            "python" | "py" => Some(Self::Python),
            "php" | "php_only" => Some(Self::Php),
            "ruby" | "rb" => Some(Self::Ruby),
            _ => None,
        }
    }
}

/// Per-hole abstract taint and surviving 128-bit ASCII character-set constraint.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HoleConstraint {
    pub hole_id: u8,
    pub var_id: u16,
    pub taint_mask: u64,
    pub charset: MapleCharSet128,
    /// True ONLY when `b'\n'` in `charset` comes strictly from a trailing-newline regex end
    /// anchor (`$` without `/D` in PHP, Python `$`, or `\Z`) whose regex body itself forbids `\n`.
    /// In that formal language, `\n` can ONLY appear as the final character (never followed by
    /// another token), so SQL probes test trailing `"{token}\n"` instead of impossible `"{token}\nmaplep"`.
    pub trailing_only_nl: bool,
}

/// Verdict produced by the two-compiler differential AST-invariance prover.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DifferentialVerdict {
    /// Proven by Ironoak differential AST parsing: a probe built solely from characters
    /// surviving in `hole.charset` mutates the target language's AST (or activates a
    /// nested JS/URI interpreter in `<script>` / `on*` / `href`).
    AstMutated {
        hole_id: u8,
        var_id: u16,
        rule_id: u32,
        lang: EmbeddedLang,
        slot_description: String,
        witness_probe: String,
        witness_chars: MapleCharSet128,
    },
    /// Proven AST-invariant: no probe built from characters surviving in ANY tainted
    /// hole's `MapleCharSet128` mutates the target language's AST.
    AstInvariant {
        lang: EmbeddedLang,
        slots_checked: usize,
        summary: String,
    },
    /// Template did not parse cleanly as the target language or contained no active holes.
    Inconclusive,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct HoleOccurrence {
    hole_id: u8,
    start: usize,
    end: usize,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct AstShapeNode {
    depth: u16,
    kind: &'static str,
    is_named: bool,
    has_error: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct AstShapeSig {
    root_has_error: bool,
    nodes: Vec<AstShapeNode>,
}

impl AstShapeSig {
    fn from_tree(parser: ProbeParser, tree: &Tree<'static>) -> Self {
        let root = tree.root();
        let root_has_error = root.has_error();
        let mut nodes = Vec::with_capacity(64);
        let mut stack: Vec<(NodeRef<'_, 'static>, u16)> = vec![(root, 0)];
        while let Some((node, depth)) = stack.pop() {
            let raw_kind = node.kind();
            let (kind, is_named) = match parser {
                // Ironoak's Bash grammar splits unquoted literal words into `identifier`,
                // `function_name`, or `word_text` purely on lexical spelling (e.g. `-`/`.`),
                // all reducing identically to a single plain `word` with no shell semantics.
                ProbeParser::Bash
                    if matches!(raw_kind, "identifier" | "function_name" | "word_text") =>
                {
                    ("word_text", true)
                }
                _ => (raw_kind, node.is_named()),
            };
            nodes.push(AstShapeNode {
                depth,
                kind,
                is_named,
                has_error: node.has_error(),
            });
            // Ironoak's HTML grammar tokenizes `<script>`/`<style>` bodies as one
            // `raw_byte` leaf per byte inside `raw_text`. Keeping the `raw_text` node
            // without expanding per-byte leaves ensures length changes inside `raw_text`
            // are not mistaken for HTML structure mutations (while `</script>` breakout
            // still mutates the enclosing `script_element` / sibling nodes, and JS AST
            // invariance is proven separately by `JS_PARSER`).
            if parser == ProbeParser::Html && raw_kind == "raw_text" {
                continue;
            }
            if depth < 256 {
                let start_len = stack.len();
                for child in node.children() {
                    stack.push((child, depth + 1));
                }
                stack[start_len..].reverse();
            }
        }
        Self {
            root_has_error,
            nodes,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ProbeParser {
    Sql,
    Html,
    Bash,
    JavaScript,
    Python,
    Php,
    Ruby,
}

impl ProbeParser {
    fn from_embedded(lang: EmbeddedLang) -> Self {
        match lang {
            EmbeddedLang::Sql => Self::Sql,
            EmbeddedLang::Html => Self::Html,
            EmbeddedLang::Bash => Self::Bash,
            EmbeddedLang::JavaScript => Self::JavaScript,
            EmbeddedLang::Python => Self::Python,
            EmbeddedLang::Php => Self::Php,
            EmbeddedLang::Ruby => Self::Ruby,
        }
    }

    fn parse(self, source: &str) -> Option<Tree<'static>> {
        match self {
            Self::Sql => parse_with_cached(&SQL_PARSER, Language::sql, source),
            Self::Html => parse_with_cached(&HTML_PARSER, Language::html, source),
            Self::Bash => parse_with_cached(&BASH_PARSER, Language::bash, source),
            Self::JavaScript => parse_with_cached(&JS_PARSER, Language::javascript, source),
            Self::Python => parse_with_cached(&PY_PARSER, Language::python, source),
            Self::Php => parse_with_cached(&PHP_PARSER, Language::php_only, source),
            Self::Ruby => parse_with_cached(&RUBY_PARSER, Language::ruby, source),
        }
    }
}

struct CandidateProbe {
    probe: String,
    witness_chars: MapleCharSet128,
}

/// Replaces `__MAPLE_H0__`..`__MAPLE_H7__` in `template` with safe alphanumeric
/// identifiers `mapleh0`..`mapleh7` (or `override_hole`'s probe for one hole),
/// returning the substituted string and the byte span of every hole occurrence.
fn substitute_multi_holes(
    template: &str,
    override_hole: Option<(u8, &str)>,
) -> (String, Vec<HoleOccurrence>) {
    let mut out = String::with_capacity(template.len());
    let mut occs = Vec::new();
    let bytes = template.as_bytes();
    let mut i = 0usize;

    while i < bytes.len() {
        let Some(rel) = template[i..].find(HOLE_SENTINEL_PREFIX) else {
            out.push_str(&template[i..]);
            break;
        };
        let pos = i + rel;
        out.push_str(&template[i..pos]);

        if pos + HOLE_SENTINEL_LEN <= bytes.len()
            && (b'0'..=b'7').contains(&bytes[pos + 9])
            && bytes[pos + 10] == b'_'
            && bytes[pos + 11] == b'_'
        {
            let hole_id = bytes[pos + 9] - b'0';
            let repl = match override_hole {
                Some((target_id, probe)) if target_id == hole_id => probe,
                _ => SAFE_HOLE_TOKENS[hole_id as usize],
            };
            let start = out.len();
            out.push_str(repl);
            let end = out.len();
            occs.push(HoleOccurrence {
                hole_id,
                start,
                end,
            });
            i = pos + HOLE_SENTINEL_LEN;
        } else {
            out.push_str(HOLE_SENTINEL_PREFIX);
            i = pos + HOLE_SENTINEL_PREFIX.len();
        }
    }

    (out, occs)
}

/// Splices `probe` into `safe_slice` at the given relative byte ranges (sorted, non-overlapping).
fn splice_ranges(safe_slice: &str, rel_ranges: &[(usize, usize)], probe: &str) -> String {
    let mut out = String::with_capacity(safe_slice.len() + probe.len() * rel_ranges.len());
    let mut cursor = 0usize;
    for &(start, end) in rel_ranges {
        if start >= cursor && end <= safe_slice.len() {
            out.push_str(&safe_slice[cursor..start]);
            out.push_str(probe);
            cursor = end;
        }
    }
    if cursor <= safe_slice.len() {
        out.push_str(&safe_slice[cursor..]);
    }
    out
}

fn tree_has_any_kind(tree: &Tree<'static>, predicate: impl Fn(&str) -> bool) -> bool {
    let mut stack = vec![tree.root()];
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

fn tree_has_named_descendant(tree: &Tree<'static>) -> bool {
    let root = tree.root();
    let mut stack: Vec<NodeRef<'_, 'static>> = root.children().collect();
    while let Some(node) = stack.pop() {
        if node.is_named() && !node.kind().contains("comment") {
            return true;
        }
        for child in node.children() {
            stack.push(child);
        }
    }
    false
}

fn is_valid_baseline(lang: EmbeddedLang, tree: &Tree<'static>) -> bool {
    let root = tree.root();
    match lang {
        EmbeddedLang::Sql => {
            if root.has_error() {
                return false;
            }
            tree_has_any_kind(tree, |k| {
                k.ends_with("_statement")
                    || matches!(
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
        EmbeddedLang::Html => tree_has_any_kind(tree, |k| {
            matches!(
                k,
                "element"
                    | "script_element"
                    | "style_element"
                    | "void_element"
                    | "self_closing_element"
                    | "start_tag"
                    | "optional_start_tag"
            )
        }),
        EmbeddedLang::Bash => {
            if root.has_error() {
                return false;
            }
            tree_has_any_kind(tree, |k| {
                matches!(
                    k,
                    "simple_command"
                        | "pipeline"
                        | "and_or_list"
                        | "list"
                        | "subshell"
                        | "command_substitution"
                )
            })
        }
        EmbeddedLang::JavaScript
        | EmbeddedLang::Python
        | EmbeddedLang::Php
        | EmbeddedLang::Ruby => {
            if root.has_error() {
                return false;
            }
            tree_has_named_descendant(tree)
        }
    }
}

fn all_bytes_in_charset(charset: MapleCharSet128, bytes: &[u8]) -> bool {
    bytes.iter().all(|&b| charset.contains_byte(b))
}

/// Builds candidate probes strictly from characters surviving in `charset`.
///
/// Every non-alphanumeric character in every generated probe is guaranteed to be
/// present in `charset`.
fn build_candidate_probes(
    parser: ProbeParser,
    hole_id: u8,
    charset: MapleCharSet128,
    trailing_only_nl: bool,
) -> Vec<CandidateProbe> {
    let mut probes = Vec::new();
    let token = SAFE_HOLE_TOKENS[hole_id as usize];

    // 1. Minimal single-character structural probes for every surviving non-alnum ASCII
    //    byte in 0x09..=0x7E, ordered by priority so unsanitized holes confirm on the
    //    first 1-2 parses with a minimal witness charset.
    for &b in PRIORITY_STRUCTURAL_BYTES {
        if !charset.contains_byte(b) || b.is_ascii_alphanumeric() {
            continue;
        }
        let ch = b as char;
        let single_cs = MapleCharSet128::from_bytes(&[b]);

        // For HTML, emit a well-formed `<maplep>` element probe right at `<` when `>`
        // also survives so plain-text injection produces a crisp element-injection witness.
        if parser == ProbeParser::Html && b == b'<' && charset.contains_byte(b'>') {
            probes.push(CandidateProbe {
                probe: "<maplep>".to_string(),
                witness_chars: MapleCharSet128::from_bytes(b"<>"),
            });
        }

        // For JavaScript, emit a well-formed `${maplep}` template-interpolation probe right
        // at `$` when `{` and `}` also survive so template-literal injection produces a crisp
        // `${maplep}` interpolation witness instead of splitting on a lone `$`.
        if parser == ProbeParser::JavaScript && b == b'$' && all_bytes_in_charset(charset, b"${}") {
            probes.push(CandidateProbe {
                probe: "${maplep}".to_string(),
                witness_chars: MapleCharSet128::from_bytes(b"${}"),
            });
        }

        // For PHP, emit crisp `{$maplep}` and `${maplep}` interpolation probes right at `$`
        // when `{` and `}` also survive inside double-quoted / heredoc string literals.
        if parser == ProbeParser::Php && b == b'$' && all_bytes_in_charset(charset, b"{$}") {
            probes.push(CandidateProbe {
                probe: "{$maplep}".to_string(),
                witness_chars: MapleCharSet128::from_bytes(b"{$}"),
            });
            probes.push(CandidateProbe {
                probe: "${maplep}".to_string(),
                witness_chars: MapleCharSet128::from_bytes(b"${}"),
            });
        }

        // For Ruby, emit crisp `#{maplep}`, `#@maplep`, and `#$maplep` interpolation probes
        // right at `#` for double-quoted, backtick, regex, and heredoc literals.
        if parser == ProbeParser::Ruby && b == b'#' {
            if all_bytes_in_charset(charset, b"#{}") {
                probes.push(CandidateProbe {
                    probe: "#{maplep}".to_string(),
                    witness_chars: MapleCharSet128::from_bytes(b"#{}"),
                });
            }
            if all_bytes_in_charset(charset, b"#@") {
                probes.push(CandidateProbe {
                    probe: "#@maplep".to_string(),
                    witness_chars: MapleCharSet128::from_bytes(b"#@"),
                });
            }
            if all_bytes_in_charset(charset, b"#$") {
                probes.push(CandidateProbe {
                    probe: "#$maplep".to_string(),
                    witness_chars: MapleCharSet128::from_bytes(b"#$"),
                });
            }
        }

        // Trailing escape probe for `\` (tests escaping a closing quote `'...'` or `"..."`).
        if b == b'\\' {
            probes.push(CandidateProbe {
                probe: format!("{token}\\"),
                witness_chars: single_cs,
            });
        }

        // Probe Alphabet Soundness: for SQL whitespace probes when `charset` contains NO ASCII
        // letters and NO SQL operators/quotes/delimiters (e.g., digits + PCRE trailing `\n` from
        // `preg_match("/^[0-9]*$/", $x)`), never synthesize letter tokens (`maplep`) outside
        // `charset`; test trailing whitespace instead (while any charset with alpha or SQL
        // operators still runs full mid-token and compound probes).
        if parser == ProbeParser::Sql
            && matches!(b, b' ' | b'\t' | b'\n' | b'\r')
            && charset.intersect(MapleCharSet128::alpha()).is_empty()
            && charset
                .intersect(MapleCharSet128::from_bytes(b"'\"\\;()=*-/<>,+"))
                .is_empty()
        {
            probes.push(CandidateProbe {
                probe: format!("{token}{ch}"),
                witness_chars: single_cs,
            });
            continue;
        }

        // Trailing-newline-only regex theorem: when `b'\n'` is permitted strictly at end-of-string
        // (e.g. PHP PCRE `^(asc|desc)$` without `/D`), NO character can follow `\n`. For SQL, test
        // the exact reachable trailing probe `"{token}\n"` (which STILL catches `-- $hole UNION`
        // comment breakouts while proving `ORDER BY asc\n` AST-invariant!).
        if parser == ProbeParser::Sql && b == b'\n' && trailing_only_nl {
            probes.push(CandidateProbe {
                probe: format!("{token}\n"),
                witness_chars: single_cs,
            });
            continue;
        }

        // Mid-token split probe.
        probes.push(CandidateProbe {
            probe: format!("{token}{ch}maplep"),
            witness_chars: single_cs,
        });
    }

    // 2. Multi-character compound breakout probes (strictly gated on EVERY non-alnum
    //    character in the probe surviving in `charset`).
    match parser {
        ProbeParser::Html => {
            if all_bytes_in_charset(charset, b"</>") {
                probes.push(CandidateProbe {
                    probe: "</script><maplep>".to_string(),
                    witness_chars: MapleCharSet128::from_bytes(b"</>"),
                });
                probes.push(CandidateProbe {
                    probe: "</style><maplep>".to_string(),
                    witness_chars: MapleCharSet128::from_bytes(b"</>"),
                });
            }
            if all_bytes_in_charset(charset, b"-><") {
                probes.push(CandidateProbe {
                    probe: "--><maplep>".to_string(),
                    witness_chars: MapleCharSet128::from_bytes(b"-><"),
                });
            }
            if all_bytes_in_charset(charset, b"\" =") {
                probes.push(CandidateProbe {
                    probe: format!("{token}\" x=y"),
                    witness_chars: MapleCharSet128::from_bytes(b"\" ="),
                });
            }
            if all_bytes_in_charset(charset, b"' =") {
                probes.push(CandidateProbe {
                    probe: format!("{token}' x=y"),
                    witness_chars: MapleCharSet128::from_bytes(b"' ="),
                });
            }
            if all_bytes_in_charset(charset, b" =") {
                probes.push(CandidateProbe {
                    probe: format!("{token} x=y"),
                    witness_chars: MapleCharSet128::from_bytes(b" ="),
                });
            }
        }
        ProbeParser::Bash => {
            if all_bytes_in_charset(charset, b"$()") {
                probes.push(CandidateProbe {
                    probe: "$(maplep)".to_string(),
                    witness_chars: MapleCharSet128::from_bytes(b"$()"),
                });
            }
            if charset.contains_byte(b'`') {
                probes.push(CandidateProbe {
                    probe: "`maplep`".to_string(),
                    witness_chars: MapleCharSet128::from_bytes(b"`"),
                });
            }
            if charset.contains_byte(b'$') {
                probes.push(CandidateProbe {
                    probe: "$maplep".to_string(),
                    witness_chars: MapleCharSet128::from_bytes(b"$"),
                });
            }
            if all_bytes_in_charset(charset, b"${}") {
                probes.push(CandidateProbe {
                    probe: "${maplep}".to_string(),
                    witness_chars: MapleCharSet128::from_bytes(b"${}"),
                });
            }
        }
        ProbeParser::Sql => {
            if all_bytes_in_charset(charset, b"*/") {
                probes.push(CandidateProbe {
                    probe: "*/maplep".to_string(),
                    witness_chars: MapleCharSet128::from_bytes(b"*/"),
                });
            }
            if all_bytes_in_charset(charset, b"- ") {
                probes.push(CandidateProbe {
                    probe: format!("{token}-- maplep"),
                    witness_chars: MapleCharSet128::from_bytes(b"- "),
                });
            }
            if charset.contains_byte(b'-') {
                probes.push(CandidateProbe {
                    probe: format!("{token}--maplep"),
                    witness_chars: MapleCharSet128::from_bytes(b"-"),
                });
            }
        }
        ProbeParser::JavaScript => {
            // Keyword probes built strictly from surviving lowercase ASCII letters:
            // inert inside quoted/template string literals, but mutate the JS AST in
            // unquoted code expressions where arbitrary identifiers/globals are executable.
            if all_bytes_in_charset(charset, b"return") {
                probes.push(CandidateProbe {
                    probe: "return".to_string(),
                    witness_chars: MapleCharSet128::from_bytes(b"return"),
                });
            }
            if all_bytes_in_charset(charset, b"import") {
                probes.push(CandidateProbe {
                    probe: "import".to_string(),
                    witness_chars: MapleCharSet128::from_bytes(b"import"),
                });
            }
            if all_bytes_in_charset(charset, b"*/") {
                probes.push(CandidateProbe {
                    probe: "*/maplep".to_string(),
                    witness_chars: MapleCharSet128::from_bytes(b"*/"),
                });
            }
        }
        ProbeParser::Python => {
            // Keyword probes built strictly from surviving lowercase ASCII letters:
            // inert inside quoted string literals, but mutate the Python AST in
            // unquoted code expressions where arbitrary identifiers/globals are executable.
            if all_bytes_in_charset(charset, b"return") {
                probes.push(CandidateProbe {
                    probe: "return".to_string(),
                    witness_chars: MapleCharSet128::from_bytes(b"return"),
                });
            }
            if all_bytes_in_charset(charset, b"import") {
                probes.push(CandidateProbe {
                    probe: "import".to_string(),
                    witness_chars: MapleCharSet128::from_bytes(b"import"),
                });
            }
            // Triple-quoted Python string breakout probes (gated on the quote char surviving).
            if charset.contains_byte(b'\'') {
                probes.push(CandidateProbe {
                    probe: format!("{token}'''maplep"),
                    witness_chars: MapleCharSet128::from_bytes(b"'"),
                });
            }
            if charset.contains_byte(b'"') {
                probes.push(CandidateProbe {
                    probe: format!("{token}\"\"\"maplep"),
                    witness_chars: MapleCharSet128::from_bytes(b"\""),
                });
            }
        }
        ProbeParser::Php => {
            // Keyword probes built strictly from surviving lowercase ASCII letters:
            // inert inside quoted string literals, but mutate the PHP AST in
            // unquoted code expressions where arbitrary identifiers/constructs are executable.
            if all_bytes_in_charset(charset, b"return") {
                probes.push(CandidateProbe {
                    probe: "return".to_string(),
                    witness_chars: MapleCharSet128::from_bytes(b"return"),
                });
            }
            if all_bytes_in_charset(charset, b"eval") {
                probes.push(CandidateProbe {
                    probe: "eval".to_string(),
                    witness_chars: MapleCharSet128::from_bytes(b"eval"),
                });
            }
            if all_bytes_in_charset(charset, b"function") {
                probes.push(CandidateProbe {
                    probe: "function".to_string(),
                    witness_chars: MapleCharSet128::from_bytes(b"function"),
                });
            }
            if all_bytes_in_charset(charset, b"*/") {
                probes.push(CandidateProbe {
                    probe: "*/maplep".to_string(),
                    witness_chars: MapleCharSet128::from_bytes(b"*/"),
                });
            }
        }
        ProbeParser::Ruby => {
            // Keyword probes built strictly from surviving lowercase ASCII letters:
            // inert inside quoted string literals, but mutate the Ruby AST in
            // unquoted code expressions where arbitrary identifiers/methods are executable.
            if all_bytes_in_charset(charset, b"return") {
                probes.push(CandidateProbe {
                    probe: "return".to_string(),
                    witness_chars: MapleCharSet128::from_bytes(b"return"),
                });
            }
            if all_bytes_in_charset(charset, b"end") {
                probes.push(CandidateProbe {
                    probe: "end".to_string(),
                    witness_chars: MapleCharSet128::from_bytes(b"end"),
                });
            }
            if all_bytes_in_charset(charset, b"eval") {
                probes.push(CandidateProbe {
                    probe: "eval".to_string(),
                    witness_chars: MapleCharSet128::from_bytes(b"eval"),
                });
            }
        }
    }

    probes
}

fn describe_node_slot(prefix: &str, tree: &Tree<'static>, start: usize, end: usize) -> String {
    let root = tree.root();
    let node = find_leaf_at_byte(root, start)
        .unwrap_or_else(|| root.descendant_for_byte_range(start, end));
    let ancestors = ancestor_kinds(node);

    // Prefer the most specific semantic container kind over generic root kinds.
    for &kind in &ancestors {
        if matches!(
            kind,
            "string_literal"
                | "single_quoted_string"
                | "double_quoted_string"
                | "single_string"
                | "double_string"
                | "shell_command_expression"
                | "quoted_identifier"
                | "attribute_value"
                | "attribute_name"
                | "script_element"
                | "style_element"
                | "tag_name"
                | "comment"
                | "text"
                | "command_substitution"
                | "backtick_command_substitution"
                | "subshell"
                | "where_clause"
                | "order_by_clause"
                | "from_clause"
                | "table_reference"
                | "values_clause"
                | "set_clause"
                | "template_string"
                | "formatted_string"
                | "string"
                | "identifier"
                | "simple_command"
        ) {
            return format!("{prefix} {kind}");
        }
    }

    format!("{prefix} {}", node.kind())
}

fn is_uri_bearing_html_attr(attr_name: &str) -> bool {
    matches!(
        attr_name,
        "href" | "src" | "action" | "formaction" | "data" | "xlink:href" | "srcdoc"
    )
}

fn is_event_handler_html_attr(attr_name: &str) -> bool {
    attr_name.len() >= 3
        && attr_name.starts_with("on")
        && attr_name[2..].bytes().all(|b| b.is_ascii_alphabetic())
}

/// Runs differential AST-invariance checks on an embedded JavaScript snippet extracted
/// from an HTML `<script>` body or `on*` event handler attribute.
fn check_nested_js_differential(
    js_safe: &str,
    rel_ranges: &[(usize, usize)],
    hole: HoleConstraint,
    context_label: &str,
) -> Option<DifferentialVerdict> {
    if rel_ranges.is_empty() {
        return None;
    }
    let safe_tree = ProbeParser::JavaScript.parse(js_safe)?;
    let safe_sig = AstShapeSig::from_tree(ProbeParser::JavaScript, &safe_tree);
    let slot_desc = describe_node_slot(context_label, &safe_tree, rel_ranges[0].0, rel_ranges[0].1);

    let probes = build_candidate_probes(ProbeParser::JavaScript, hole.hole_id, hole.charset, false);
    for cand in probes {
        let probe_src = splice_ranges(js_safe, rel_ranges, &cand.probe);
        let mutated = match ProbeParser::JavaScript.parse(&probe_src) {
            Some(probe_tree) => {
                AstShapeSig::from_tree(ProbeParser::JavaScript, &probe_tree) != safe_sig
            }
            None => true,
        };
        if mutated {
            return Some(DifferentialVerdict::AstMutated {
                hole_id: hole.hole_id,
                var_id: hole.var_id,
                rule_id: EmbeddedLang::Html.rule_id(),
                lang: EmbeddedLang::Html,
                slot_description: slot_desc,
                witness_probe: cand.probe,
                witness_chars: cand.witness_chars,
            });
        }
    }
    None
}

/// Inspects Ironoak's HTML CST at every occurrence of `hole` to check nested
/// JavaScript (`<script>` body, `on*` attributes) and URI-scheme (`href`/`src`/...)
/// interpreters before running outer HTML differential probes.
fn check_html_nested_interpreters(
    safe_html: &str,
    safe_tree: &Tree<'static>,
    occs: &[HoleOccurrence],
    hole: HoleConstraint,
) -> Option<DifferentialVerdict> {
    let root = safe_tree.root();
    let hole_occs: Vec<HoleOccurrence> = occs
        .iter()
        .copied()
        .filter(|o| o.hole_id == hole.hole_id)
        .collect();

    for occ in &hole_occs {
        let node = find_leaf_at_byte(root, occ.start)
            .unwrap_or_else(|| root.descendant_for_byte_range(occ.start, occ.end));

        // 1. Enclosing HTML attribute (`on*` JS event handler or URI attribute).
        if let Some(attr_node) = find_ancestor_of_kind(node, "attribute") {
            let mut attr_name = String::new();
            let mut attr_val_range: Option<std::ops::Range<usize>> = None;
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
                        attr_val_range = Some(child.byte_range());
                    }
                    _ => {}
                }
            }

            if !in_attr_name
                && let Some(val_range) = attr_val_range
                && val_range.end <= safe_html.len()
            {
                let raw_val = &safe_html[val_range.clone()];
                let (inner_start, inner_end) = if raw_val.len() >= 2
                    && ((raw_val.starts_with('"') && raw_val.ends_with('"'))
                        || (raw_val.starts_with('\'') && raw_val.ends_with('\'')))
                {
                    (val_range.start + 1, val_range.end - 1)
                } else {
                    (val_range.start, val_range.end)
                };

                // Case A (event handler attribute `on*`): differential JS AST parse.
                if is_event_handler_html_attr(&attr_name) && inner_start < inner_end {
                    let js_safe = &safe_html[inner_start..inner_end];
                    let rel_ranges: Vec<(usize, usize)> = hole_occs
                        .iter()
                        .filter(|o| o.start >= inner_start && o.end <= inner_end)
                        .map(|o| (o.start - inner_start, o.end - inner_start))
                        .collect();
                    let label = format!("HTML {attr_name} (JS");
                    if let Some(mut verdict) =
                        check_nested_js_differential(js_safe, &rel_ranges, hole, &label)
                    {
                        if let DifferentialVerdict::AstMutated {
                            ref mut slot_description,
                            ..
                        } = verdict
                        {
                            slot_description.push(')');
                        }
                        return Some(verdict);
                    }
                }

                // Case B (URI-bearing attribute where the hole sits at the start of the value).
                if is_uri_bearing_html_attr(&attr_name) && hole.charset.contains_byte(b':') {
                    let inner = &safe_html[inner_start..inner_end];
                    let leading_ws = inner
                        .bytes()
                        .take_while(|b| b.is_ascii_whitespace() || *b <= 0x1f)
                        .count();
                    let trimmed_start = inner_start + leading_ws;
                    if occ.start == trimmed_start {
                        let witness_probe =
                            if hole.charset.intersect(MapleCharSet128::alpha()).is_empty() {
                                ":".to_string()
                            } else {
                                "javascript:x".to_string()
                            };
                        return Some(DifferentialVerdict::AstMutated {
                            hole_id: hole.hole_id,
                            var_id: hole.var_id,
                            rule_id: EmbeddedLang::Html.rule_id(),
                            lang: EmbeddedLang::Html,
                            slot_description: format!("HTML URI attribute ({attr_name})"),
                            witness_probe,
                            witness_chars: MapleCharSet128::from_bytes(b":"),
                        });
                    }
                }
            }
            continue;
        }

        // 2. Inside `<script>` element body (outside start_tag / end_tag).
        if let Some(script_node) = find_ancestor_of_kind(node, "script_element") {
            let ancestors = ancestor_kinds(node);
            let in_tag_header = ancestors.iter().any(|k| {
                matches!(
                    *k,
                    "start_tag" | "end_tag" | "optional_start_tag" | "optional_end_tag"
                )
            });
            if !in_tag_header {
                let mut body_range: Option<std::ops::Range<usize>> = None;
                let mut start_tag_end = None;
                let mut end_tag_start = None;
                for child in script_node.children() {
                    match child.kind() {
                        "raw_text" => {
                            body_range = Some(child.byte_range());
                            break;
                        }
                        "start_tag" | "optional_start_tag" => {
                            start_tag_end = Some(child.byte_range().end);
                        }
                        "end_tag" | "optional_end_tag" => {
                            end_tag_start = Some(child.byte_range().start);
                        }
                        _ => {}
                    }
                }
                let range = body_range.or_else(|| {
                    let s = start_tag_end?;
                    let e = end_tag_start.unwrap_or(script_node.byte_range().end);
                    (s < e).then_some(s..e)
                });
                if let Some(r) = range
                    && r.end <= safe_html.len()
                {
                    let js_safe = &safe_html[r.clone()];
                    let rel_ranges: Vec<(usize, usize)> = hole_occs
                        .iter()
                        .filter(|o| o.start >= r.start && o.end <= r.end)
                        .map(|o| (o.start - r.start, o.end - r.start))
                        .collect();
                    if let Some(mut verdict) = check_nested_js_differential(
                        js_safe,
                        &rel_ranges,
                        hole,
                        "HTML <script> (JS",
                    ) {
                        if let DifferentialVerdict::AstMutated {
                            ref mut slot_description,
                            ..
                        } = verdict
                        {
                            slot_description.push(')');
                        }
                        return Some(verdict);
                    }
                }
            }
        }
    }

    None
}

/// Pure, first-principles Two-Compiler Differential AST-Invariance Prover.
///
/// Substitutes `__MAPLE_H0__`..`__MAPLE_H7__` with clean alphanumeric tokens
/// `mapleh0`..`mapleh7` to establish a baseline Ironoak CST shape signature, then
/// probes each tainted hole strictly using characters surviving in its
/// [`MapleCharSet128`]. If any probe mutates the Ironoak AST (or activates a nested
/// JS/URI interpreter inside HTML), returns [`DifferentialVerdict::AstMutated`];
/// otherwise returns [`DifferentialVerdict::AstInvariant`].
pub fn prove_differential_ast(
    lang: EmbeddedLang,
    template: &str,
    holes: &[HoleConstraint],
) -> DifferentialVerdict {
    let (safe_template, occs) = substitute_multi_holes(template, None);
    if occs.is_empty() {
        return DifferentialVerdict::Inconclusive;
    }

    let hazard = lang.hazard_bit();
    let active_holes: Vec<HoleConstraint> = holes
        .iter()
        .copied()
        .filter(|h| {
            (h.hole_id as usize) < MAX_MULTI_HOLES
                && (h.taint_mask & hazard) != 0
                && occs.iter().any(|o| o.hole_id == h.hole_id)
        })
        .collect();

    if active_holes.is_empty() {
        return DifferentialVerdict::Inconclusive;
    }

    let parser = ProbeParser::from_embedded(lang);
    let Some(safe_tree) = parser.parse(&safe_template) else {
        return DifferentialVerdict::Inconclusive;
    };

    if !is_valid_baseline(lang, &safe_tree) {
        // Dialect-tolerant SQL fallback: when a SQL sink template uses non-ANSI dialect syntax
        // (e.g. MS Access `&` string concat or single-quoted table/column names) that causes a
        // baseline parse error in Ironoak's ANSI SQL grammar, fall back to exact lexical quote
        // context analysis (`sql_quote_context_at`) across every active hole so unquoted SQL
        // with `after_sql_escape()` is STILL caught and quoted SQL with `after_sql_escape()` is
        // still proven safe!
        if lang == EmbeddedLang::Sql && contains_sql_statement_keyword(&safe_template) {
            return prove_sql_lexical_quote_fallback(&safe_template, &occs, &active_holes);
        }
        return DifferentialVerdict::Inconclusive;
    }

    let safe_sig = AstShapeSig::from_tree(parser, &safe_tree);
    let lang_prefix = match lang {
        EmbeddedLang::Sql => "SQL",
        EmbeddedLang::Html => "HTML",
        EmbeddedLang::Bash => "Bash",
        EmbeddedLang::JavaScript => "JavaScript",
        EmbeddedLang::Python => "Python",
        EmbeddedLang::Php => "PHP",
        EmbeddedLang::Ruby => "Ruby",
    };

    let mut slots_checked = 0usize;

    for hole in active_holes {
        slots_checked += 1;
        if hole.charset.is_empty() {
            continue;
        }

        // 1. Check nested HTML interpreters (<script>, on* event attrs, URI attrs).
        if lang == EmbeddedLang::Html
            && let Some(verdict) =
                check_html_nested_interpreters(&safe_template, &safe_tree, &occs, hole)
        {
            return verdict;
        }

        // 2. Core differential parse loop using probes built strictly from `hole.charset`.
        let hole_ranges: Vec<(usize, usize)> = occs
            .iter()
            .filter(|o| o.hole_id == hole.hole_id)
            .map(|o| (o.start, o.end))
            .collect();
        let slot_desc =
            describe_node_slot(lang_prefix, &safe_tree, hole_ranges[0].0, hole_ranges[0].1);

        let in_sql_string = lang == EmbeddedLang::Sql
            && hole_ranges.iter().any(|&(s, _)| {
                find_leaf_at_byte(safe_tree.root(), s).is_some_and(|leaf| leaf.kind() == "string")
            });

        // Standard SQL permits multiline string literals / quoted identifiers, whereas
        // Ironoak's SQL lexer regex excludes `\r\n` inside single-line quoted tokens.
        // Skip raw `\r`/`\n` probes only when every occurrence sits inside a SQL quoted
        // literal/identifier token (never inside unquoted SQL or `--` line comments).
        let effective_charset = if lang == EmbeddedLang::Sql
            && hole_ranges.iter().all(|&(s, _)| {
                find_leaf_at_byte(safe_tree.root(), s).is_some_and(|leaf| {
                    let text = node_text(leaf);
                    leaf.kind() == "string"
                        || (leaf.kind() == "identifier"
                            && matches!(text.as_bytes().first(), Some(b'"' | b'`' | b'[')))
                })
            }) {
            hole.charset
                .difference(MapleCharSet128::from_bytes(b"\r\n"))
        } else {
            hole.charset
        };

        let mut probes = build_candidate_probes(
            parser,
            hole.hole_id,
            effective_charset,
            hole.trailing_only_nl,
        );

        // For HTML tag-name slots (`<__MAPLE_H0__>`), check if lowercase `script`
        // mutates an ordinary `element` into a `script_element`.
        if lang == EmbeddedLang::Html && all_bytes_in_charset(hole.charset, b"script") {
            let in_tag_name = hole_ranges.iter().any(|&(s, e)| {
                let node = find_leaf_at_byte(safe_tree.root(), s)
                    .unwrap_or_else(|| safe_tree.root().descendant_for_byte_range(s, e));
                ancestor_kinds(node)
                    .iter()
                    .any(|k| matches!(*k, "tag_name" | "void_tag_name" | "optional_end_tag_name"))
            });
            if in_tag_name {
                probes.push(CandidateProbe {
                    probe: "script".to_string(),
                    witness_chars: MapleCharSet128::from_bytes(b"script"),
                });
            }
        }

        for cand in probes {
            let probe_src = splice_ranges(&safe_template, &hole_ranges, &cand.probe);
            let mutated = match parser.parse(&probe_src) {
                Some(probe_tree) => AstShapeSig::from_tree(parser, &probe_tree) != safe_sig,
                None => true,
            };
            if mutated {
                return DifferentialVerdict::AstMutated {
                    hole_id: hole.hole_id,
                    var_id: hole.var_id,
                    rule_id: lang.rule_id(),
                    lang,
                    slot_description: slot_desc,
                    witness_probe: cand.probe,
                    witness_chars: cand.witness_chars,
                };
            }
        }

        // In MySQL/MariaDB/non-strict SQL dialects, `\` inside a quoted string literal
        // escapes the closing quote (`'a\' OR 1=1--'`), whereas Ironoak's SQL lexer models
        // ANSI `''` quoting. Report `\` after the main differential loop so `'` remains the
        // primary witness whenever `'` survives, while `html.escape` leaving `\` is still caught.
        if in_sql_string && hole.charset.contains_byte(b'\\') {
            return DifferentialVerdict::AstMutated {
                hole_id: hole.hole_id,
                var_id: hole.var_id,
                rule_id: lang.rule_id(),
                lang,
                slot_description: slot_desc,
                witness_probe: format!("mapleh{}\\", hole.hole_id),
                witness_chars: MapleCharSet128::from_bytes(b"\\"),
            };
        }
    }

    DifferentialVerdict::AstInvariant {
        lang,
        slots_checked,
        summary: format!(
            "proven AST-invariant across {slots_checked} tainted {lang_prefix} slot(s)"
        ),
    }
}

/// Lexical SQL quote-context fallback for `prove_differential_ast(EmbeddedLang::Sql, ...)` when a
/// SQL sink template contains dialect-specific syntax outside ANSI SQL.
fn prove_sql_lexical_quote_fallback(
    safe_template: &str,
    occs: &[HoleOccurrence],
    active_holes: &[HoleConstraint],
) -> DifferentialVerdict {
    // Match SQL quotes, semicolons, parens, comparison/wildcard/bitwise/concat/comment-start
    // operators (do NOT treat bare `-` alone as SQLi breakout since signed integers `^-?[0-9]+$`
    // permit a leading minus sign without comments or operators!).
    const SQL_UNQUOTED_PUNCT: MapleCharSet128 = MapleCharSet128::from_bytes(b";'\"\\()=*<>|&/");
    const SQL_COMMENT_BREAK: MapleCharSet128 = MapleCharSet128::from_bytes(b"\r\n*/");
    const SQL_WS: MapleCharSet128 = MapleCharSet128::from_bytes(b" \t\n\r");

    let mut slots_checked = 0usize;
    for hole in active_holes {
        slots_checked += 1;
        if hole.charset.is_empty() {
            continue;
        }
        for occ in occs.iter().filter(|o| o.hole_id == hole.hole_id) {
            if is_in_sql_comment(safe_template, occ.start) {
                let cbreak = hole.charset.intersect(SQL_COMMENT_BREAK);
                if !cbreak.is_empty() {
                    return DifferentialVerdict::AstMutated {
                        hole_id: hole.hole_id,
                        var_id: hole.var_id,
                        rule_id: EmbeddedLang::Sql.rule_id(),
                        lang: EmbeddedLang::Sql,
                        slot_description: "SQL comment breakout".to_string(),
                        witness_probe: if cbreak.contains_byte(b'\n') {
                            "\n OR 1=1".to_string()
                        } else {
                            "*/ OR 1=1".to_string()
                        },
                        witness_chars: cbreak,
                    };
                }
                continue;
            }
            match sql_quote_context_at(safe_template, occ.start) {
                Some(b'\'') => {
                    let witness = hole.charset.intersect(SQL_SINGLE_QUOTED_CHARSET);
                    if !witness.is_empty() {
                        return DifferentialVerdict::AstMutated {
                            hole_id: hole.hole_id,
                            var_id: hole.var_id,
                            rule_id: EmbeddedLang::Sql.rule_id(),
                            lang: EmbeddedLang::Sql,
                            slot_description: "SQL single-quoted string literal".to_string(),
                            witness_probe: if witness.contains_byte(b'\'') {
                                "'".to_string()
                            } else {
                                "\\".to_string()
                            },
                            witness_chars: witness,
                        };
                    }
                }
                Some(b'"') => {
                    let witness = hole.charset.intersect(SQL_DOUBLE_QUOTED_CHARSET);
                    if !witness.is_empty() {
                        return DifferentialVerdict::AstMutated {
                            hole_id: hole.hole_id,
                            var_id: hole.var_id,
                            rule_id: EmbeddedLang::Sql.rule_id(),
                            lang: EmbeddedLang::Sql,
                            slot_description: "SQL double-quoted literal/identifier".to_string(),
                            witness_probe: if witness.contains_byte(b'"') {
                                "\"".to_string()
                            } else {
                                "\\".to_string()
                            },
                            witness_chars: witness,
                        };
                    }
                }
                _ => {
                    let punct = hole.charset.intersect(SQL_UNQUOTED_PUNCT);
                    let has_kw_breakout =
                        !hole.charset.intersect(MapleCharSet128::alpha()).is_empty()
                            && !hole.charset.intersect(SQL_WS).is_empty();
                    if !punct.is_empty() || has_kw_breakout {
                        let witness = if !punct.is_empty() {
                            punct
                        } else {
                            hole.charset.intersect(SQL_WS)
                        };
                        return DifferentialVerdict::AstMutated {
                            hole_id: hole.hole_id,
                            var_id: hole.var_id,
                            rule_id: EmbeddedLang::Sql.rule_id(),
                            lang: EmbeddedLang::Sql,
                            slot_description: "unquoted SQL expression".to_string(),
                            witness_probe: "1 OR 1=1".to_string(),
                            witness_chars: witness,
                        };
                    }
                }
            }
        }
    }

    DifferentialVerdict::AstInvariant {
        lang: EmbeddedLang::Sql,
        slots_checked,
        summary: format!(
            "proven quote-context invariant across {slots_checked} tainted SQL slot(s)"
        ),
    }
}

// =============================================================================
// Zero-Catalog Embedded Shape Detection (`detect_and_prove_embedded_shape`)
// =============================================================================

fn is_english_sql_determiner(word: &str) -> bool {
    matches!(
        word,
        "A" | "AN"
            | "THE"
            | "THIS"
            | "THAT"
            | "THESE"
            | "THOSE"
            | "YOUR"
            | "OUR"
            | "MY"
            | "ONE"
            | "ANY"
            | "SOME"
            | "EACH"
            | "EVERY"
            | "PLEASE"
    )
}

fn looks_like_sql_skeleton(const_skeleton: &str) -> bool {
    let words: Vec<String> = const_skeleton
        .split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
        .filter(|w| !w.is_empty())
        .map(|w| w.to_ascii_uppercase())
        .collect();

    if words.len() < 2 {
        return false;
    }

    // 1. Unambiguous adjacent SQL DML/DDL starters.
    for pair in words.windows(2) {
        let (a, b) = (pair[0].as_str(), pair[1].as_str());
        if matches!(
            (a, b),
            ("INSERT", "INTO")
                | ("REPLACE", "INTO")
                | ("DELETE", "FROM")
                | ("MERGE", "INTO")
                | ("CREATE", "TABLE")
                | ("CREATE", "VIEW")
                | ("CREATE", "INDEX")
                | ("CREATE", "DATABASE")
                | ("DROP", "TABLE")
                | ("DROP", "VIEW")
                | ("DROP", "INDEX")
                | ("DROP", "DATABASE")
                | ("ALTER", "TABLE")
                | ("TRUNCATE", "TABLE")
        ) {
            return true;
        }
    }

    // 2. `UPDATE ... SET ... =`
    if let Some(upd_idx) = words.iter().position(|w| w == "UPDATE")
        && let Some(rel_set) = words[upd_idx + 1..].iter().position(|w| w == "SET")
    {
        let _ = rel_set;
        if let Some(set_pos) = find_ascii_word_case_insensitive(const_skeleton, "SET")
            && const_skeleton[set_pos..].contains('=')
        {
            return true;
        }
    }

    // 3. `SELECT ... FROM ...` with prose-determiner rejection.
    if let Some(sel_idx) = words.iter().position(|w| w == "SELECT")
        && let Some(rel_from) = words[sel_idx + 1..].iter().position(|w| w == "FROM")
    {
        let from_idx = sel_idx + 1 + rel_from;
        let has_star = const_skeleton.contains('*');
        let has_sql_clause = words[from_idx + 1..].iter().any(|w| {
            matches!(
                w.as_str(),
                "WHERE"
                    | "JOIN"
                    | "INNER"
                    | "LEFT"
                    | "RIGHT"
                    | "ORDER"
                    | "GROUP"
                    | "HAVING"
                    | "LIMIT"
                    | "OFFSET"
                    | "UNION"
            )
        });
        let has_sql_op = const_skeleton.contains('=')
            || const_skeleton.contains(';')
            || const_skeleton.contains('\'');

        if has_star || has_sql_clause || has_sql_op {
            return true;
        }

        let after_select = words.get(sel_idx + 1).map(String::as_str);
        let after_from = words.get(from_idx + 1).map(String::as_str);
        let select_is_prose = after_select.is_some_and(is_english_sql_determiner);
        let from_is_prose = after_from.is_some_and(is_english_sql_determiner);

        if !select_is_prose && !from_is_prose {
            return true;
        }
    }

    false
}

fn find_ascii_word_case_insensitive(haystack: &str, needle: &str) -> Option<usize> {
    let hb = haystack.as_bytes();
    let nb = needle.as_bytes();
    if nb.is_empty() || nb.len() > hb.len() {
        return None;
    }
    for i in 0..=hb.len() - nb.len() {
        let left_ok = i == 0 || !(hb[i - 1].is_ascii_alphanumeric() || hb[i - 1] == b'_');
        let right_ok = i + nb.len() == hb.len()
            || !(hb[i + nb.len()].is_ascii_alphanumeric() || hb[i + nb.len()] == b'_');
        if left_ok && right_ok && hb[i..i + nb.len()].eq_ignore_ascii_case(nb) {
            return Some(i);
        }
    }
    None
}

fn is_known_html_tag(tag: &str) -> bool {
    matches!(
        tag,
        "html"
            | "head"
            | "body"
            | "div"
            | "span"
            | "p"
            | "a"
            | "img"
            | "script"
            | "style"
            | "iframe"
            | "form"
            | "input"
            | "button"
            | "textarea"
            | "select"
            | "option"
            | "label"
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
            | "br"
            | "hr"
            | "meta"
            | "link"
            | "title"
            | "section"
            | "article"
            | "header"
            | "footer"
            | "nav"
            | "main"
            | "aside"
            | "pre"
            | "code"
            | "strong"
            | "em"
            | "b"
            | "i"
            | "u"
            | "small"
            | "svg"
            | "object"
            | "embed"
            | "video"
            | "audio"
            | "source"
            | "canvas"
            | "template"
            | "dialog"
            | "details"
            | "summary"
            | "blockquote"
            | "figure"
            | "figcaption"
            | "fieldset"
            | "legend"
            | "base"
    )
}

fn looks_like_html_skeleton(const_skeleton: &str) -> bool {
    let bytes = const_skeleton.as_bytes();
    let len = bytes.len();
    let mut i = 0usize;

    while i < len {
        if bytes[i] != b'<' {
            i += 1;
            continue;
        }

        // HTML comment `<!--` or doctype `<!DOCTYPE`
        if i + 4 <= len && &bytes[i..i + 4] == b"<!--" {
            return true;
        }
        if i + 9 <= len && bytes[i..i + 9].eq_ignore_ascii_case(b"<!doctype") {
            return true;
        }

        // Reject TypeScript/Java/Rust generics like `Array<T>`, `Map<K, V>`, `std::vector<T>`.
        let preceded_by_ident = i > 0
            && (bytes[i - 1].is_ascii_alphanumeric()
                || bytes[i - 1] == b'_'
                || bytes[i - 1] == b':');
        if preceded_by_ident {
            i += 1;
            continue;
        }

        let mut j = i + 1;
        let is_closing = j < len && bytes[j] == b'/';
        if is_closing {
            j += 1;
        }

        let tag_start = j;
        if tag_start < len && bytes[tag_start].is_ascii_alphabetic() {
            while j < len && (bytes[j].is_ascii_alphanumeric() || bytes[j] == b'-') {
                j += 1;
            }
            let tag_lower = const_skeleton[tag_start..j].to_ascii_lowercase();
            let boundary_ok =
                j == len || matches!(bytes[j], b'>' | b'/' | b' ' | b'\t' | b'\n' | b'\r');

            if boundary_ok
                && (is_known_html_tag(&tag_lower) || (is_closing && j < len && bytes[j] == b'>'))
            {
                return true;
            }
        }

        i += 1;
    }

    false
}

fn has_explicit_shell_wrapper(const_skeleton: &str) -> bool {
    let lower = const_skeleton.to_ascii_lowercase();
    for wrapper in [
        "/bin/sh",
        "/bin/bash",
        "/bin/zsh",
        "/bin/dash",
        "/usr/bin/env",
        "sh -c",
        "bash -c",
        "zsh -c",
        "dash -c",
        "cmd /c",
        "cmd.exe /c",
        "powershell -c",
        "powershell -command",
    ] {
        if lower.contains(wrapper) {
            return true;
        }
    }
    false
}

fn looks_like_bash_skeleton(const_skeleton: &str) -> bool {
    if has_explicit_shell_wrapper(const_skeleton) {
        return true;
    }

    let trimmed = const_skeleton.trim_start();
    if trimmed.is_empty() {
        return false;
    }

    // Extract the leading command token (strip optional path prefix like `/usr/bin/grep`).
    let first_tok = trimmed
        .split(|c: char| c.is_ascii_whitespace() || matches!(c, ';' | '|' | '&'))
        .next()
        .unwrap_or("");
    let cmd = first_tok.rsplit('/').next().unwrap_or(first_tok);
    if cmd.is_empty()
        || !cmd
            .bytes()
            .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'-' || b == b'_')
    {
        return false;
    }

    // Unmistakable Unix shell utilities (never ordinary capitalized English sentences).
    const UNAMBIGUOUS_CMDS: &[&str] = &[
        "ls",
        "grep",
        "egrep",
        "fgrep",
        "rg",
        "awk",
        "sed",
        "xargs",
        "rm",
        "cp",
        "mv",
        "mkdir",
        "rmdir",
        "chmod",
        "chown",
        "tar",
        "gzip",
        "gunzip",
        "unzip",
        "curl",
        "wget",
        "ssh",
        "scp",
        "rsync",
        "ping",
        "dig",
        "nslookup",
        "nc",
        "netcat",
        "git",
        "docker",
        "kubectl",
        "python3",
        "whoami",
        "uname",
        "pkill",
        "systemctl",
        "openssl",
        "base64",
        "md5sum",
        "sha256sum",
        "ffmpeg",
        "pdftotext",
        "sendmail",
        "echo",
        "printf",
        "cat",
        "touch",
    ];

    if UNAMBIGUOUS_CMDS.contains(&cmd) {
        return true;
    }

    // Commands that also exist as English words require a shell operator, flag, path, or quote.
    const CONTEXTUAL_CMDS: &[&str] = &[
        "find", "sort", "head", "tail", "cut", "wc", "tr", "ln", "zip", "python", "node", "ruby",
        "perl", "php", "java", "gcc", "clang", "make", "env", "export", "ps", "kill", "id", "df",
        "du", "mount", "service", "diff", "patch", "tee", "convert", "mail", "sh", "bash",
    ];

    if CONTEXTUAL_CMDS.contains(&cmd) {
        let has_shell_syntax = const_skeleton.contains('|')
            || const_skeleton.contains("&&")
            || const_skeleton.contains("||")
            || const_skeleton.contains(';')
            || const_skeleton.contains("$(")
            || const_skeleton.contains('`')
            || const_skeleton.contains('\'')
            || const_skeleton.contains('"')
            || const_skeleton.contains(" -")
            || const_skeleton.contains("/etc/")
            || const_skeleton.contains("/var/")
            || const_skeleton.contains("/tmp/")
            || const_skeleton.contains("/usr/")
            || const_skeleton.contains("/bin/")
            || const_skeleton.contains("./");
        return has_shell_syntax;
    }

    false
}

/// Zero-catalog embedded language shape detector + differential AST-invariance prover.
///
/// Uses `const_skeleton` (compile-time constant text only) to guard against English prose,
/// log messages, and generic type syntax, then dispatches ONLY to the 3 real Ironoak-compiled
/// embedded parsers (`Sql`, `Html`, `Bash`) via [`prove_differential_ast`].
pub fn detect_and_prove_embedded_shape(
    template: &str,
    const_skeleton: &str,
    holes: &[HoleConstraint],
) -> Option<DifferentialVerdict> {
    let mut candidates = [None; 3];
    let mut count = 0usize;

    let explicit_bash = has_explicit_shell_wrapper(const_skeleton);
    if explicit_bash {
        candidates[count] = Some(EmbeddedLang::Bash);
        count += 1;
    }
    if looks_like_sql_skeleton(const_skeleton) {
        candidates[count] = Some(EmbeddedLang::Sql);
        count += 1;
    }
    if looks_like_html_skeleton(const_skeleton) {
        candidates[count] = Some(EmbeddedLang::Html);
        count += 1;
    }
    if !explicit_bash && looks_like_bash_skeleton(const_skeleton) {
        candidates[count] = Some(EmbeddedLang::Bash);
        count += 1;
    }

    for lang in candidates[..count].iter().flatten().copied() {
        let verdict = prove_differential_ast(lang, template, holes);
        match verdict {
            DifferentialVerdict::AstMutated { .. } | DifferentialVerdict::AstInvariant { .. } => {
                return Some(verdict);
            }
            DifferentialVerdict::Inconclusive => {}
        }
    }

    None
}

// =============================================================================
// Formal Path Traversal Algebraic Containment Prover (`rule_id = 4`)
// =============================================================================

/// Verdict produced by the formal POSIX/Win32 path traversal algebraic containment prover.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PathVerdict {
    /// Proven path-contained: no substitution drawn from any tainted hole's
    /// surviving [`MapleCharSet128`] can inject a directory separator, NUL byte,
    /// drive-letter prefix, or bare `..` parent-traversal segment.
    PathInvariant { detail: String },
    /// Proven path-escapable: surviving characters in `var_id`'s charset allow
    /// escaping the intended base directory or segment.
    PathEscapable {
        var_id: u16,
        witness_chars: Vec<char>,
        detail: String,
    },
    /// Template lacks a verifiable hole/base-directory structure or has an empty charset.
    Inconclusive,
}

/// Scans `template` for `__MAPLE_H0__`..`__MAPLE_H7__` placeholders and returns
/// their exact byte spans in `template`, sorted by ascending byte offset.
fn find_raw_hole_occurrences(template: &str) -> Vec<HoleOccurrence> {
    let mut occs = Vec::new();
    let bytes = template.as_bytes();
    let mut i = 0usize;

    while i < bytes.len() {
        let Some(rel) = template[i..].find(HOLE_SENTINEL_PREFIX) else {
            break;
        };
        let pos = i + rel;
        if pos + HOLE_SENTINEL_LEN <= bytes.len()
            && (b'0'..=b'7').contains(&bytes[pos + 9])
            && bytes[pos + 10] == b'_'
            && bytes[pos + 11] == b'_'
        {
            let hole_id = bytes[pos + 9] - b'0';
            occs.push(HoleOccurrence {
                hole_id,
                start: pos,
                end: pos + HOLE_SENTINEL_LEN,
            });
            i = pos + HOLE_SENTINEL_LEN;
        } else {
            i = pos + HOLE_SENTINEL_PREFIX.len();
        }
    }

    occs
}

/// Collects characters from `candidates` that are present in `cs`, preserving order.
fn collect_witness_chars(cs: MapleCharSet128, candidates: &[u8]) -> Vec<char> {
    candidates
        .iter()
        .copied()
        .filter(|&b| cs.contains_byte(b))
        .map(|b| b as char)
        .collect()
}

/// Formal POSIX/Win32 path traversal algebraic containment prover (`rule_id = 4`).
///
/// Proves whether every active `HAZ_PATH` hole in `template` is algebraically confined
/// to a single path segment under a non-empty literal prefix given its surviving
/// [`MapleCharSet128`].
pub fn prove_path_containment(template: &str, holes: &[HoleConstraint]) -> PathVerdict {
    if holes.is_empty() {
        return PathVerdict::Inconclusive;
    }

    let raw_occs = find_raw_hole_occurrences(template);
    if raw_occs.is_empty() {
        return PathVerdict::Inconclusive;
    }

    let matching_holes: Vec<HoleConstraint> = holes
        .iter()
        .copied()
        .filter(|h| {
            (h.hole_id as usize) < MAX_MULTI_HOLES
                && raw_occs.iter().any(|o| o.hole_id == h.hole_id)
        })
        .collect();
    if matching_holes.is_empty() {
        return PathVerdict::Inconclusive;
    }

    let active_holes: Vec<HoleConstraint> = matching_holes
        .iter()
        .copied()
        .filter(|h| (h.taint_mask & maple_abi::HAZ_PATH) != 0)
        .collect();
    if active_holes.is_empty() {
        // Only prove PathInvariant when at least one matched hole actually carried taint/param
        // provenance whose HAZ_PATH bit was explicitly cleared. If all matched holes have
        // `taint_mask == 0` (e.g. a clean prefix var while a tainted var came from another
        // CFG branch not reconstructed in `template`), stay conservative (`Inconclusive`).
        if matching_holes.iter().any(|h| h.taint_mask != 0) {
            return PathVerdict::PathInvariant {
                detail: "all path holes already cleared HAZ_PATH".to_string(),
            };
        }
        return PathVerdict::Inconclusive;
    }

    let mut any_inconclusive = false;
    let mut holes_checked = 0usize;

    for hole in active_holes {
        let cs = hole.charset;
        if cs.is_empty() {
            any_inconclusive = true;
            continue;
        }
        holes_checked += 1;

        // 1. Directory separator or NUL byte allows arbitrary path escape anywhere.
        if cs.contains_byte(b'/') || cs.contains_byte(b'\\') || cs.contains_byte(0) {
            let witness_chars = collect_witness_chars(cs, &[b'/', b'\\', 0]);
            return PathVerdict::PathEscapable {
                var_id: hole.var_id,
                witness_chars,
                detail: "path hole retains directory separator or NUL byte".to_string(),
            };
        }

        // Inspect every occurrence of this hole in `template`.
        for occ in raw_occs.iter().filter(|o| o.hole_id == hole.hole_id) {
            // 2. Unprefixed hole at index 0 (no literal base directory prefix).
            if occ.start == 0 {
                if cs.contains_byte(b':') || cs.contains_byte(b'.') {
                    let witness_chars = collect_witness_chars(cs, b":.");
                    return PathVerdict::PathEscapable {
                        var_id: hole.var_id,
                        witness_chars,
                        detail: "unprefixed path hole allows drive letter or relative traversal"
                            .to_string(),
                    };
                }
                // Even alnum-only at index 0 can open arbitrary filenames in CWD.
                any_inconclusive = true;
                continue;
            }

            // 3. Non-empty literal prefix before this hole, and `/`, `\`, `\0` are absent.
            //    Extract the enclosing path segment between the nearest `/` or `\` boundaries
            //    and inspect all literal bytes outside hole placeholders in that segment.
            let seg_start = template[..occ.start]
                .rfind(['/', '\\'])
                .map_or(0, |idx| idx + 1);
            let seg_end = template[occ.end..]
                .find(['/', '\\'])
                .map_or(template.len(), |rel| occ.end + rel);

            let mut has_non_dot_literal = false;
            let mut literal_dot_count = 0usize;
            let mut cursor = seg_start;
            for seg_occ in raw_occs
                .iter()
                .filter(|o| o.start >= seg_start && o.end <= seg_end)
            {
                if seg_occ.start > cursor {
                    for b in template.as_bytes()[cursor..seg_occ.start].iter().copied() {
                        if b == b'.' {
                            literal_dot_count += 1;
                        } else {
                            has_non_dot_literal = true;
                        }
                    }
                }
                cursor = seg_occ.end;
            }
            if cursor < seg_end {
                for b in template.as_bytes()[cursor..seg_end].iter().copied() {
                    if b == b'.' {
                        literal_dot_count += 1;
                    } else {
                        has_non_dot_literal = true;
                    }
                }
            }

            // NTFS Alternate Data Streams (`C:/data/report_foo:stream`, `report_foo:bar`) and
            // Windows drive-letter discard (`Path(base) / "D:evil"`): reject surviving `:`
            // whenever the path is Windows-rooted (`[A-Za-z]:` or contains `\`), OR the hole
            // sits at the end of its segment (`occ.end == seg_end`), OR the segment has no
            // non-dot literal (`!has_non_dot_literal`).
            let tpl_bytes = template.as_bytes();
            let is_windows_path = template.contains('\\')
                || (tpl_bytes.len() >= 2
                    && tpl_bytes[0].is_ascii_alphabetic()
                    && tpl_bytes[1] == b':');
            if cs.contains_byte(b':')
                && (is_windows_path || !has_non_dot_literal || occ.end == seg_end)
            {
                return PathVerdict::PathEscapable {
                    var_id: hole.var_id,
                    witness_chars: vec![':'],
                    detail: "path hole retains ':' (drive-letter / NTFS ADS escape)".to_string(),
                };
            }

            // If any literal character in this segment is not `.`, no separator-free
            // substitution can ever produce the bare `..` parent-traversal segment.
            if !has_non_dot_literal {
                if literal_dot_count <= 2 && cs.contains_byte(b'.') {
                    return PathVerdict::PathEscapable {
                        var_id: hole.var_id,
                        witness_chars: vec!['.'],
                        detail: "path segment allows '..' parent traversal".to_string(),
                    };
                }
                if literal_dot_count == 2 {
                    any_inconclusive = true;
                }
            }
        }
    }

    if any_inconclusive {
        return PathVerdict::Inconclusive;
    }

    PathVerdict::PathInvariant {
        detail: format!(
            "proven path-contained across {holes_checked} tainted hole(s) under literal prefix"
        ),
    }
}

// =============================================================================
// Unified RFC 3986 / WHATWG URL Origin & Authority-Invariance Prover
// (`rule_id = 5` SSRF & `rule_id = 11` Open Redirect)
// =============================================================================

/// Verdict produced by the RFC 3986 / WHATWG URL origin/authority-invariance prover.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum UrlVerdict {
    /// Proven origin/authority-invariant: attacker-controlled holes cannot alter
    /// the URL's scheme or authority/host.
    OriginInvariant { detail: String },
    /// Proven origin/authority-mutable: surviving characters in `var_id`'s charset
    /// allow redirecting or mutating the URL's scheme or authority/host.
    OriginMutable {
        var_id: u16,
        witness_chars: Vec<char>,
        detail: String,
    },
    /// URL template shape or charset could not be classified with confidence.
    Inconclusive,
}

fn first_surviving_witness_char(cs: MapleCharSet128) -> Option<char> {
    for &b in b"a0" {
        if cs.contains_byte(b) {
            return Some(b as char);
        }
    }
    for b in 0x21u8..=0x7Eu8 {
        if cs.contains_byte(b) {
            return Some(b as char);
        }
    }
    for b in 0u8..128u8 {
        if cs.contains_byte(b) {
            return Some(b as char);
        }
    }
    None
}

fn url_authority_witness_chars(cs: MapleCharSet128, preferred: &[u8]) -> Vec<char> {
    let mut chars = collect_witness_chars(cs, preferred);
    if chars.is_empty()
        && let Some(ch) = first_surviving_witness_char(cs)
    {
        chars.push(ch);
    }
    chars
}

/// Unified RFC 3986 / WHATWG URL origin & authority-invariance prover for
/// SSRF (`rule_id = 5`) and Open Redirect (`rule_id = 11`).
pub fn prove_url_origin_invariance(
    template: &str,
    holes: &[HoleConstraint],
    rule_id: u32,
) -> UrlVerdict {
    let hazard = match rule_id {
        5 => maple_abi::HAZ_SSRF,
        11 => maple_abi::HAZ_REDIRECT,
        _ => return UrlVerdict::Inconclusive,
    };

    if holes.is_empty() {
        return UrlVerdict::Inconclusive;
    }

    let trimmed = template.trim_start();
    let raw_occs = find_raw_hole_occurrences(trimmed);
    if raw_occs.is_empty() {
        return UrlVerdict::Inconclusive;
    }

    let matching_holes: Vec<HoleConstraint> = holes
        .iter()
        .copied()
        .filter(|h| {
            (h.hole_id as usize) < MAX_MULTI_HOLES
                && raw_occs.iter().any(|o| o.hole_id == h.hole_id)
        })
        .collect();
    if matching_holes.is_empty() {
        return UrlVerdict::Inconclusive;
    }

    let active_holes: Vec<HoleConstraint> = matching_holes
        .iter()
        .copied()
        .filter(|h| (h.taint_mask & hazard) != 0)
        .collect();
    if active_holes.is_empty() {
        if matching_holes.iter().any(|h| h.taint_mask != 0) {
            return UrlVerdict::OriginInvariant {
                detail: "all URL holes already cleared origin/authority hazard".to_string(),
            };
        }
        return UrlVerdict::Inconclusive;
    }

    let active_for_id = |hole_id: u8| -> Option<HoleConstraint> {
        active_holes.iter().copied().find(|h| h.hole_id == hole_id)
    };

    // Case 1: Full URL with fixed HTTP(S)/WS(S) scheme (`scheme://...`).
    let lower_prefix: String = trimmed
        .chars()
        .take(8)
        .collect::<String>()
        .to_ascii_lowercase();
    let scheme_end = if lower_prefix.starts_with("https://") {
        Some(8)
    } else if lower_prefix.starts_with("http://") {
        Some(7)
    } else if lower_prefix.starts_with("wss://") {
        Some(6)
    } else if lower_prefix.starts_with("ws://") {
        Some(5)
    } else {
        None
    };

    if let Some(scheme_end) = scheme_end {
        let after_scheme = &trimmed[scheme_end..];
        let auth_rel_end = after_scheme
            .find(['/', '?', '#'])
            .unwrap_or(after_scheme.len());
        let auth_abs_end = scheme_end + auth_rel_end;
        let authority = &after_scheme[..auth_rel_end];

        // If any active hole sits inside the authority (`scheme://...` before `/`, `?`, `#`),
        // the attacker can mutate the host/authority (or inject `@evil.com` / `.evil.com` / `:port`).
        for occ in &raw_occs {
            if occ.start < auth_abs_end
                && let Some(h) = active_for_id(occ.hole_id)
            {
                if h.charset.is_empty() {
                    return UrlVerdict::Inconclusive;
                }
                let witness_chars = url_authority_witness_chars(h.charset, b"@/\\.:?#");
                return UrlVerdict::OriginMutable {
                    var_id: h.var_id,
                    witness_chars,
                    detail: "URL hole sits inside scheme/authority before path delimiter"
                        .to_string(),
                };
            }
        }

        // Static non-empty host with no `@`, `\`, whitespace, or holes before `/`, `?`, `#`:
        // every hole sits strictly in the path/query/fragment under a fixed `scheme://host`.
        if !authority.is_empty()
            && !authority.contains("__MAPLE_H")
            && !authority.contains(['@', '\\'])
            && !authority.bytes().any(|b| b <= 0x20)
            && auth_rel_end < after_scheme.len()
        {
            return UrlVerdict::OriginInvariant {
                detail: format!(
                    "RFC 3986 authority locked to `{}` (all holes follow path/query/fragment delimiter)",
                    &trimmed[..auth_abs_end]
                ),
            };
        }

        return UrlVerdict::Inconclusive;
    }

    // Case 2: Relative URL path (Open Redirect `rule_id == 11` only; relative paths are
    // inconclusive for generic HTTP SSRF `rule_id == 5` since the base origin is unknown —
    // dual-hazard filesystem/URL sinks use `is_non_scheme_local_fs_root` explicitly).
    if trimmed.starts_with('/') {
        // Protocol-relative `//...` or WHATWG backslash authority `/\...`.
        if trimmed.starts_with("//") || trimmed.starts_with("/\\") {
            let after_prefix = &trimmed[2..];
            let auth_rel_end = after_prefix
                .find(['/', '?', '#'])
                .unwrap_or(after_prefix.len());
            let auth_abs_end = 2 + auth_rel_end;
            for occ in &raw_occs {
                if occ.start < auth_abs_end
                    && let Some(h) = active_for_id(occ.hole_id)
                {
                    if h.charset.is_empty() {
                        return UrlVerdict::Inconclusive;
                    }
                    let witness_chars = url_authority_witness_chars(h.charset, b"@/\\.:?#");
                    return UrlVerdict::OriginMutable {
                        var_id: h.var_id,
                        witness_chars,
                        detail: "protocol-relative URL hole sits inside authority".to_string(),
                    };
                }
            }
            return UrlVerdict::Inconclusive;
        }

        if rule_id != 11 {
            return UrlVerdict::Inconclusive;
        }

        let first_occ = raw_occs[0];
        // Subcase 2a: Leading `/` followed by a non-`/`, non-`\`, non-control/whitespace
        // literal character before any hole (e.g. `/users/__MAPLE_H0__`, `/dashboard?next=__MAPLE_H0__`).
        if first_occ.start > 1 {
            let between = &trimmed[1..first_occ.start];
            let first_non_ignorable = between
                .bytes()
                .find(|&b| !matches!(b, b'\t' | b'\n' | b'\r'));
            if let Some(b) = first_non_ignorable
                && b > 0x20
                && b != b'/'
                && b != b'\\'
            {
                return UrlVerdict::OriginInvariant {
                    detail: "same-origin relative URL locked by static leading path segment"
                        .to_string(),
                };
            }
        }

        // Subcase 2b: Leading `/` immediately followed by a hole (`/__MAPLE_H0__...`).
        // Soundness:
        // - If `H0` can be empty and is immediately followed by `/`, `\`, control/whitespace,
        //   or another hole (e.g. `res.redirect("/" + h0 + "/evil.com")` -> `//evil.com`),
        //   NEVER prove `OriginInvariant`!
        // - WHATWG URL parsing ignores ASCII tab/newline/CR and C0 control bytes, so `H0` must
        //   exclude `/`, `\`, and all bytes `<= 0x20` (`\t`, `\n`, `\r`, C0 controls, space).
        if first_occ.start == 1
            && let Some(h) = active_for_id(first_occ.hole_id)
        {
            if h.charset.is_empty() {
                return UrlVerdict::Inconclusive;
            }
            let tail = &trimmed[first_occ.end..];
            let tail_exposes_slash_if_empty = !tail.is_empty()
                && (tail.starts_with(HOLE_SENTINEL_PREFIX)
                    || tail
                        .as_bytes()
                        .first()
                        .is_some_and(|&b| b <= 0x20 || b == b'/' || b == b'\\'));
            let has_slash = h.charset.contains_byte(b'/') || h.charset.contains_byte(b'\\');
            let has_ctrl = !h
                .charset
                .intersect(MapleCharSet128::from_range(0, 0x20))
                .is_empty();
            if has_slash || has_ctrl {
                let mut witness_chars = if has_slash {
                    collect_witness_chars(h.charset, b"/\\")
                } else {
                    collect_witness_chars(h.charset, b"\t\n\r ")
                };
                if witness_chars.is_empty() {
                    witness_chars = url_authority_witness_chars(h.charset, b"/\\");
                }
                return UrlVerdict::OriginMutable {
                    var_id: h.var_id,
                    witness_chars,
                    detail:
                        "leading '/' followed by hole retaining '/', '\\', or control/whitespace allows protocol-relative redirect"
                            .to_string(),
                };
            }
            if tail_exposes_slash_if_empty {
                return UrlVerdict::OriginMutable {
                    var_id: h.var_id,
                    witness_chars: vec!['/'],
                    detail:
                        "leading '/' followed by possibly-empty hole before '/' or another hole allows '//host' protocol-relative redirect"
                            .to_string(),
                };
            }
            return UrlVerdict::OriginInvariant {
                detail: "leading '/' followed by hole excluding '/', '\\', and control bytes stays same-origin"
                    .to_string(),
            };
        }

        return UrlVerdict::Inconclusive;
    }

    // Case 3: Unprefixed hole (`__MAPLE_H0__...`) — attacker controls entire scheme + host.
    if raw_occs[0].start == 0
        && let Some(h) = active_for_id(raw_occs[0].hole_id)
    {
        if h.charset.is_empty() {
            return UrlVerdict::Inconclusive;
        }
        let witness_chars = url_authority_witness_chars(h.charset, b":/\\@.");
        return UrlVerdict::OriginMutable {
            var_id: h.var_id,
            witness_chars,
            detail: "unprefixed URL hole controls entire scheme and authority".to_string(),
        };
    }

    // Partial scheme/authority before `://` with an active hole (e.g. `http__MAPLE_H0__://host`).
    if let Some(sep_pos) = trimmed.find("://") {
        for occ in &raw_occs {
            if occ.start < sep_pos
                && let Some(h) = active_for_id(occ.hole_id)
            {
                if h.charset.is_empty() {
                    return UrlVerdict::Inconclusive;
                }
                let witness_chars = url_authority_witness_chars(h.charset, b":/\\@.");
                return UrlVerdict::OriginMutable {
                    var_id: h.var_id,
                    witness_chars,
                    detail: "URL hole sits inside scheme prefix".to_string(),
                };
            }
        }
    }

    UrlVerdict::Inconclusive
}

/// Proves whether a template evaluated on a **dual-hazard filesystem/URL sink** (such as PHP
/// `file_get_contents`, which is paired in IR with `OP_SINK(rule=4)` + `OP_SINK(rule=5)`) has a
/// static non-scheme local-filesystem root prefix (`/` (not `//` or `/\`), `./`, `../`, `.\`,
/// `..\`, or Windows drive `C:\` / `C:/` excluding `c://`) strictly before the first hole, making
/// URL scheme injection (`http://`/`https://`/`ftp://`/`php://`) mathematically impossible.
///
/// MUST ONLY be applied to dual-hazard file/URL sinks — NEVER to generic HTTP clients with a
/// `baseURL` (where `./` or `../` remain relative URL paths).
pub fn is_non_scheme_local_fs_root(template: &str, holes: &[HoleConstraint]) -> bool {
    let trimmed = template.trim_start();
    let raw_occs = find_raw_hole_occurrences(trimmed);
    let Some(first_occ) = raw_occs.first().copied() else {
        return false;
    };
    if first_occ.start == 0 {
        return false;
    }

    // 1. POSIX absolute root `/` (excluding protocol-relative `//` and `/\`)
    if trimmed.starts_with('/') && !trimmed.starts_with("//") && !trimmed.starts_with("/\\") {
        if first_occ.start > 1 {
            return trimmed.as_bytes()[1..first_occ.start]
                .iter()
                .any(|&b| b > 0x20 && b != b'/' && b != b'\\');
        }
        // Leading `/` immediately followed by hole (`/__MAPLE_H0__`): safe ONLY if the hole
        // excludes `/`, `\`, and control/whitespace bytes AND tail doesn't expose `/` if empty.
        let tail = &trimmed[first_occ.end..];
        let tail_exposes_slash = !tail.is_empty()
            && (tail.starts_with(HOLE_SENTINEL_PREFIX)
                || tail
                    .as_bytes()
                    .first()
                    .is_some_and(|&b| b <= 0x20 || b == b'/' || b == b'\\'));
        if tail_exposes_slash {
            return false;
        }
        return holes.iter().any(|h| {
            h.hole_id == first_occ.hole_id
                && !h.charset.is_empty()
                && !h.charset.contains_byte(b'/')
                && !h.charset.contains_byte(b'\\')
                && h.charset
                    .intersect(MapleCharSet128::from_range(0, 0x20))
                    .is_empty()
        });
    }

    // 2. Relative `./` / `.\` or `../` / `..\` or Windows drive `C:\` / `C:/` (not `c://`)
    let b = trimmed.as_bytes();
    (first_occ.start >= 2 && (trimmed.starts_with("./") || trimmed.starts_with(".\\")))
        || (first_occ.start >= 3 && (trimmed.starts_with("../") || trimmed.starts_with("..\\")))
        || (first_occ.start >= 3
            && b[0].is_ascii_alphabetic()
            && b[1] == b':'
            && (b[2] == b'\\' || (b[2] == b'/' && b.get(3) != Some(&b'/'))))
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
        let py_hole = [HoleConstraint {
            hole_id: 0,
            var_id: 1,
            taint_mask: maple_abi::HAZ_CODEI,
            charset: MapleCharSet128::word(),
            trailing_only_nl: false,
        }];

        let expected = (
            [
                verify_sql_sink(sql_vuln),
                verify_sql_sink(sql_safe),
                verify_bash_sink(bash_vuln),
                verify_bash_sink(bash_safe),
                verify_html_sink(html_bypass, true),
                verify_html_sink(html_safe, true),
            ],
            [
                prove_differential_ast(EmbeddedLang::Python, "lookup('__MAPLE_H0__')", &py_hole),
                prove_differential_ast(EmbeddedLang::Python, "calc(__MAPLE_H0__)", &py_hole),
                prove_differential_ast(
                    EmbeddedLang::JavaScript,
                    "lookup(`__MAPLE_H0__`)",
                    &py_hole,
                ),
                prove_differential_ast(EmbeddedLang::JavaScript, "calc(__MAPLE_H0__)", &py_hole),
                prove_differential_ast(EmbeddedLang::Php, "lookup('__MAPLE_H0__');", &py_hole),
                prove_differential_ast(EmbeddedLang::Php, "calc(__MAPLE_H0__);", &py_hole),
                prove_differential_ast(EmbeddedLang::Ruby, "lookup('__MAPLE_H0__')", &py_hole),
                prove_differential_ast(EmbeddedLang::Ruby, "calc(__MAPLE_H0__)", &py_hole),
            ],
        );

        std::thread::scope(|s| {
            let handles: Vec<_> = (0..4)
                .map(|_| {
                    s.spawn(|| {
                        for _ in 0..16 {
                            let got = (
                                [
                                    verify_sql_sink(sql_vuln),
                                    verify_sql_sink(sql_safe),
                                    verify_bash_sink(bash_vuln),
                                    verify_bash_sink(bash_safe),
                                    verify_html_sink(html_bypass, true),
                                    verify_html_sink(html_safe, true),
                                ],
                                [
                                    prove_differential_ast(
                                        EmbeddedLang::Python,
                                        "lookup('__MAPLE_H0__')",
                                        &py_hole,
                                    ),
                                    prove_differential_ast(
                                        EmbeddedLang::Python,
                                        "calc(__MAPLE_H0__)",
                                        &py_hole,
                                    ),
                                    prove_differential_ast(
                                        EmbeddedLang::JavaScript,
                                        "lookup(`__MAPLE_H0__`)",
                                        &py_hole,
                                    ),
                                    prove_differential_ast(
                                        EmbeddedLang::JavaScript,
                                        "calc(__MAPLE_H0__)",
                                        &py_hole,
                                    ),
                                    prove_differential_ast(
                                        EmbeddedLang::Php,
                                        "lookup('__MAPLE_H0__');",
                                        &py_hole,
                                    ),
                                    prove_differential_ast(
                                        EmbeddedLang::Php,
                                        "calc(__MAPLE_H0__);",
                                        &py_hole,
                                    ),
                                    prove_differential_ast(
                                        EmbeddedLang::Ruby,
                                        "lookup('__MAPLE_H0__')",
                                        &py_hole,
                                    ),
                                    prove_differential_ast(
                                        EmbeddedLang::Ruby,
                                        "calc(__MAPLE_H0__)",
                                        &py_hole,
                                    ),
                                ],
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

    #[test]
    fn ast_shape_sig_python_and_js_invariance_and_slot_mutations() {
        let sig = |parser: ProbeParser, src: &str| {
            let tree = parser.parse(src).expect("parse should succeed");
            AstShapeSig::from_tree(parser, &tree)
        };

        // Python string literals: `mapleh0`, `12345`, `mapleh0x`, `return` share identical AST shape.
        let py_str_base = sig(ProbeParser::Python, "lookup('mapleh0')");
        assert_eq!(py_str_base, sig(ProbeParser::Python, "lookup('12345')"));
        assert_eq!(py_str_base, sig(ProbeParser::Python, "lookup('mapleh0x')"));
        assert_eq!(py_str_base, sig(ProbeParser::Python, "lookup('return')"));
        assert_ne!(
            py_str_base,
            sig(ProbeParser::Python, "lookup('mapleh0'maplep')")
        );
        assert_ne!(py_str_base, sig(ProbeParser::Python, "lookup('mapleh0\\')"));
        assert_ne!(
            py_str_base,
            sig(ProbeParser::Python, "lookup('mapleh0\nmaplep')")
        );

        // Python unquoted call arg: `mapleh0` vs `mapleh0x` identical; operators & `return` mutate.
        let py_call_base = sig(ProbeParser::Python, "calc(mapleh0)");
        assert_eq!(py_call_base, sig(ProbeParser::Python, "calc(mapleh0x)"));
        for mutated in [
            "calc(return)",
            "calc(mapleh0(maplep)",
            "calc(mapleh0)maplep)",
            "calc(mapleh0;maplep)",
            "calc(mapleh0+maplep)",
            "calc(mapleh0,maplep)",
        ] {
            assert_ne!(
                py_call_base,
                sig(ProbeParser::Python, mutated),
                "expected Python AST mutation for `{mutated}`"
            );
        }

        // JavaScript double-quoted string: `mapleh0`, `12345`, `mapleh0x`, `return` share shape.
        let js_dq_base = sig(ProbeParser::JavaScript, r#"lookup("mapleh0")"#);
        assert_eq!(
            js_dq_base,
            sig(ProbeParser::JavaScript, r#"lookup("12345")"#)
        );
        assert_eq!(
            js_dq_base,
            sig(ProbeParser::JavaScript, r#"lookup("mapleh0x")"#)
        );
        assert_eq!(
            js_dq_base,
            sig(ProbeParser::JavaScript, r#"lookup("return")"#)
        );
        assert_ne!(
            js_dq_base,
            sig(ProbeParser::JavaScript, r#"lookup("mapleh0"maplep")"#)
        );
        assert_ne!(
            js_dq_base,
            sig(ProbeParser::JavaScript, "lookup(\"mapleh0\\\")")
        );
        assert_ne!(
            js_dq_base,
            sig(ProbeParser::JavaScript, "lookup(\"mapleh0\nmaplep\")")
        );

        // JavaScript template literal: `mapleh0`, `12345`, `mapleh0x`, `return` share shape;
        // backtick and `${maplep}` mutate.
        let js_tpl_base = sig(ProbeParser::JavaScript, "lookup(`mapleh0`)");
        assert_eq!(js_tpl_base, sig(ProbeParser::JavaScript, "lookup(`12345`)"));
        assert_eq!(
            js_tpl_base,
            sig(ProbeParser::JavaScript, "lookup(`mapleh0x`)")
        );
        assert_eq!(
            js_tpl_base,
            sig(ProbeParser::JavaScript, "lookup(`return`)")
        );
        assert_ne!(
            js_tpl_base,
            sig(ProbeParser::JavaScript, "lookup(`mapleh0`maplep`)")
        );
        assert_ne!(
            js_tpl_base,
            sig(ProbeParser::JavaScript, "lookup(`${maplep}`)")
        );

        // JavaScript unquoted call arg: `mapleh0` vs `mapleh0x` identical; operators & `return` mutate.
        let js_call_base = sig(ProbeParser::JavaScript, "calc(mapleh0)");
        assert_eq!(js_call_base, sig(ProbeParser::JavaScript, "calc(mapleh0x)"));
        for mutated in [
            "calc(return)",
            "calc(mapleh0(maplep)",
            "calc(mapleh0)maplep)",
            "calc(mapleh0;maplep)",
            "calc(mapleh0+maplep)",
            "calc(mapleh0,maplep)",
        ] {
            assert_ne!(
                js_call_base,
                sig(ProbeParser::JavaScript, mutated),
                "expected JavaScript AST mutation for `{mutated}`"
            );
        }
    }

    #[test]
    fn path_containment_rejects_separator_and_colon_escape_in_joined_segments() {
        // Challenger 1.9b: `Path("/var/data") / hole` (`base + "/" + hole`) MUST NOT be proven safe
        // when `hole` retains `/`, `\`, or `:` (allowing `/etc/passwd` or `C:\...` / `C:secret`).
        let all_hole = [HoleConstraint {
            hole_id: 0,
            var_id: 1,
            taint_mask: maple_abi::BIT_HTTP_PARAM | maple_abi::HAZ_PATH,
            charset: MapleCharSet128::ALL,
            trailing_only_nl: false,
        }];
        assert!(matches!(
            prove_path_containment("/var/data/__MAPLE_H0__", &all_hole),
            PathVerdict::PathEscapable { .. }
        ));

        // Even if `/` and `\` and `.` are removed, retaining `:` still allows drive-letter discard
        // (`Path("C:/data") / "D:secret"`) and NTFS ADS escape (`"C:/data/report_" + hole`).
        let colon_hole = [HoleConstraint {
            hole_id: 0,
            var_id: 1,
            taint_mask: maple_abi::BIT_HTTP_PARAM | maple_abi::HAZ_PATH,
            charset: MapleCharSet128::ALL.difference(MapleCharSet128::from_bytes(b"/\\.\0")),
            trailing_only_nl: false,
        }];
        assert!(matches!(
            prove_path_containment("/var/data/__MAPLE_H0__", &colon_hole),
            PathVerdict::PathEscapable { witness_chars, .. } if witness_chars.contains(&':')
        ));
        assert!(matches!(
            prove_path_containment("C:/data/report___MAPLE_H0__", &colon_hole),
            PathVerdict::PathEscapable { witness_chars, .. } if witness_chars.contains(&':')
        ));
        assert!(matches!(
            prove_path_containment("C:/data/report___MAPLE_H0__.txt", &colon_hole),
            PathVerdict::PathEscapable { witness_chars, .. } if witness_chars.contains(&':')
        ));

        // Strict alnum/underscore/hyphen filename under static base IS proven safe.
        let safe_hole = [HoleConstraint {
            hole_id: 0,
            var_id: 1,
            taint_mask: maple_abi::BIT_HTTP_PARAM | maple_abi::HAZ_PATH,
            charset: MapleCharSet128::alnum().union(MapleCharSet128::from_bytes(b"_-")),
            trailing_only_nl: false,
        }];
        assert!(matches!(
            prove_path_containment("/var/data/__MAPLE_H0__", &safe_hole),
            PathVerdict::PathInvariant { .. }
        ));
        assert!(matches!(
            prove_path_containment("C:/data/report___MAPLE_H0__", &safe_hole),
            PathVerdict::PathInvariant { .. }
        ));
    }

    #[test]
    fn ssrf_origin_invariance_proves_local_fs_roots_safe_and_keeps_scheme_and_unprefixed_mutable() {
        let ssrf_all = [HoleConstraint {
            hole_id: 0,
            var_id: 1,
            taint_mask: maple_abi::BIT_HTTP_PARAM | maple_abi::HAZ_SSRF,
            charset: MapleCharSet128::ALL,
            trailing_only_nl: false,
        }];
        let ssrf_basename = [HoleConstraint {
            hole_id: 0,
            var_id: 1,
            taint_mask: maple_abi::BIT_HTTP_PARAM | maple_abi::HAZ_SSRF,
            charset: MapleCharSet128::ALL.difference(MapleCharSet128::from_bytes(b"/\\\0")),
            trailing_only_nl: false,
        }];

        // Generic HTTP client SSRF (`prove_url_origin_invariance`, rule 5) MUST stay Inconclusive
        // on relative paths (`./`, `../`, `/dir/`) since a baseURL may exist!
        for rel_tpl in [
            "/dir/__MAPLE_H0__",
            "./uploads/__MAPLE_H0__",
            "../data/__MAPLE_H0__",
        ] {
            assert_eq!(
                prove_url_origin_invariance(rel_tpl, &ssrf_basename, 5),
                UrlVerdict::Inconclusive,
                "generic HTTP SSRF must stay Inconclusive on relative path `{rel_tpl}`"
            );
        }

        // Dual-hazard file/URL local-filesystem root prover (`is_non_scheme_local_fs_root`):
        for safe_tpl in [
            "/dir/__MAPLE_H0__",
            "./uploads/__MAPLE_H0__",
            "../data/__MAPLE_H0__",
            r"C:\data\__MAPLE_H0__",
            "C:/data/__MAPLE_H0__",
        ] {
            assert!(
                is_non_scheme_local_fs_root(safe_tpl, &ssrf_basename),
                "expected local-fs root `{safe_tpl}` to prevent URL scheme injection"
            );
        }
        for vuln_tpl in [
            "__MAPLE_H0__",
            "http://__MAPLE_H0__",
            "https://__MAPLE_H0__/api",
            "//__MAPLE_H0__",
            "/__MAPLE_H0__",
        ] {
            assert!(
                !is_non_scheme_local_fs_root(vuln_tpl, &ssrf_all),
                "expected `{vuln_tpl}` NOT to be proven a safe local-fs root"
            );
        }

        // Unprefixed hole (`file_get_contents($x)`), scheme-prefixed (`"http://" . $x`),
        // and protocol-relative (`"//" . $x`) MUST remain OriginMutable for SSRF!
        for vuln_tpl in [
            "__MAPLE_H0__",
            "http://__MAPLE_H0__",
            "https://__MAPLE_H0__/api",
            "//__MAPLE_H0__",
        ] {
            assert!(
                matches!(
                    prove_url_origin_invariance(vuln_tpl, &ssrf_all, 5),
                    UrlVerdict::OriginMutable { .. }
                ),
                "expected SSRF OriginMutable for `{vuln_tpl}`"
            );
        }

        // Red-Team 4A: Open Redirect (`rule_id = 11`) Subcase 2b empty-hole `//` & control-byte bypasses!
        let redir_alnum = [HoleConstraint {
            hole_id: 0,
            var_id: 1,
            taint_mask: maple_abi::BIT_HTTP_PARAM | maple_abi::HAZ_REDIRECT,
            charset: MapleCharSet128::alnum(),
            trailing_only_nl: false,
        }];
        // `res.redirect("/" + h0 + "/evil.com")`: if `h0 == ""`, becomes `"//evil.com"` -> OriginMutable!
        assert!(matches!(
            prove_url_origin_invariance("/__MAPLE_H0__/evil.com", &redir_alnum, 11),
            UrlVerdict::OriginMutable { .. }
        ));
        // `res.redirect("/" + h0)` where `h0` retains `\t` (WHATWG strips tabs) -> OriginMutable!
        let redir_with_tab = [HoleConstraint {
            hole_id: 0,
            var_id: 1,
            taint_mask: maple_abi::BIT_HTTP_PARAM | maple_abi::HAZ_REDIRECT,
            charset: MapleCharSet128::alnum().with_byte(b'\t'),
            trailing_only_nl: false,
        }];
        assert!(matches!(
            prove_url_origin_invariance("/__MAPLE_H0__", &redir_with_tab, 11),
            UrlVerdict::OriginMutable { .. }
        ));
        // `res.redirect("/" + alnum)` with no trailing `/` and no control/slash chars -> OriginInvariant!
        assert!(matches!(
            prove_url_origin_invariance("/__MAPLE_H0__", &redir_alnum, 11),
            UrlVerdict::OriginInvariant { .. }
        ));
    }

    #[test]
    fn unified_ironoak_template_xss_prover_handles_brace_erb_and_xslt() {
        // 1. BraceDouble (Jinja2, minijinja, Blade, Twig, Go html/template)
        assert!(matches!(
            verify_template_xss(
                "<p>Héllo — {{ user }}</p><div class=\"{{ cls }}\">{{ msg }}</div>",
                TemplateSyntax::BraceDouble
            ),
            SinkVerdict::Safe { .. }
        ));
        for unsafe_brace in [
            "{{ x |  safe }}",
            "<p>{!! $x !!}</p>",
            "<p>{{{ x }}}</p>",
            "<p><?php echo $x; ?></p>",
            "<p>@php echo $x; @endphp</p>",
            "{% autoescape false %}<p>{{ x }}</p>{% endautoescape %}",
            "<a href=\" {{ x }}\">go</a>",
            "<a href=\"{{ $url }}\">go</a>",
            "<script>var u = '{{ x }}';</script>",
            "<style>body { color: {{ x }}; }</style>",
            "<div onclick=\"{{ x }}\"></div>",
            "<div data-x={{ x }}></div>",
        ] {
            assert!(
                matches!(
                    verify_template_xss(unsafe_brace, TemplateSyntax::BraceDouble),
                    SinkVerdict::Injectable { .. }
                ),
                "expected BraceDouble Injectable for `{unsafe_brace}`"
            );
        }

        // 2. ERB (auto-escaped Rails vs raw ERB requiring explicit `h(...)`)
        assert!(matches!(
            verify_template_xss(
                "<p><%= user %></p>",
                TemplateSyntax::Erb {
                    require_explicit_escape: false
                }
            ),
            SinkVerdict::Safe { .. }
        ));
        assert!(matches!(
            verify_template_xss(
                "<p><%= h(user) %></p>",
                TemplateSyntax::Erb {
                    require_explicit_escape: true
                }
            ),
            SinkVerdict::Safe { .. }
        ));
        assert!(matches!(
            verify_template_xss(
                "<p><%= user %></p>",
                TemplateSyntax::Erb {
                    require_explicit_escape: true
                }
            ),
            SinkVerdict::Injectable { .. }
        ));
        for unsafe_erb in [
            "<p><%=  raw(x) %></p>",
            "<p><%= x.html_safe %></p>",
            "<p><%-= x %></p>",
            "<p><%== x %></p>",
            "<% _erbout << x %>",
            "<a href='<%= h(x) %>'>go</a>",
            "<script><%= h(x) %></script>",
            "<p><%= h(a) + b %></p>",
        ] {
            assert!(
                matches!(
                    verify_template_xss(
                        unsafe_erb,
                        TemplateSyntax::Erb {
                            require_explicit_escape: true
                        }
                    ),
                    SinkVerdict::Injectable { .. }
                ),
                "expected ERB Injectable for `{unsafe_erb}`"
            );
        }

        // 3. XSLT
        assert!(matches!(
            verify_template_xss(
                r#"<?xml version="1.0" encoding="UTF-8" standalone="yes"?>
                   <xsl:stylesheet version="1.0" xmlns:xsl="http://www.w3.org/1999/XSL/Transform">
                     <xsl:output method="html" omit-xml-declaration="yes"/>
                     <xsl:template match="/"><p>Héllo — <xsl:value-of select="$x"/></p></xsl:template>
                   </xsl:stylesheet>"#,
                TemplateSyntax::Xslt
            ),
            SinkVerdict::Safe { .. }
        ));
        for unsafe_xslt in [
            r#"<p><xsl:value-of select="$x" disable-output-escaping = "yes"/></p>"#,
            r#"<p><xsl:value-of select="$x" disable-output-escaping='yes'/></p>"#,
            r#"<script><xsl:value-of select="$x"/></script>"#,
            r#"<STYLE><xsl:value-of select="$x"/></STYLE>"#,
            r#"<a><xsl:attribute name="href"><xsl:value-of select="$u"/></xsl:attribute></a>"#,
            r#"<a href="{$url}">x</a>"#,
            r#"<a xlink:href = "{$url}">x</a>"#,
            r#"<img src="{$x}"/>"#,
            r#"<form action="{$x}"/>"#,
            r#"<button formaction = "{$x}"/>"#,
            r#"<div ONERROR = "{$x}"/>"#,
            r#"<img/onload="{$x}"/>"#,
        ] {
            assert!(
                matches!(
                    verify_template_xss(unsafe_xslt, TemplateSyntax::Xslt),
                    SinkVerdict::Injectable { .. }
                ),
                "expected XSLT Injectable for `{unsafe_xslt}`"
            );
        }
    }
}
