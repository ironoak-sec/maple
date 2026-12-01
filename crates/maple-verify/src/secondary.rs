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
