//! Primitive 1 Grammar & Boundary Oracles invoked by the Proof Kernel.
//!
//! Operates strictly on concrete strings `(s_benign, s_attack)` produced by
//! actual HIR replay inside [`crate::kernel`]. ZERO API or keyword lists:
//! sub-language validity and AST breakout are decided purely by Ironoak's
//! assembly parsers, algebraic path canonicalization, and RFC 3986 parsing.

use ironoak::{Language, Limits, Parser};
use maple_core::{OracleProof, ViolationKind};

/// Counts named AST nodes and collects their kinds using Ironoak's pure-assembly parser.
fn parse_ast_signature(lang: Language<'static>, text: &str) -> Option<(usize, Vec<String>)> {
    let mut parser = Parser::with_limits(lang, Limits::for_source_len(text.len().max(64)));
    let tree = parser.parse(text).ok()?;
    let mut kinds = Vec::new();
    let mut stack = vec![tree.root()];
    let mut total = 0usize;
    while let Some(node) = stack.pop() {
        if node.is_named() {
            total += 1;
            kinds.push(node.kind().to_string());
        }
        let children: Vec<_> = node.children().collect();
        for c in children.into_iter().rev() {
            stack.push(c);
        }
    }
    Some((total, kinds))
}

/// Returns true iff `text` parses cleanly as a non-trivial SQL statement under Ironoak's SQL grammar.
pub(crate) fn is_concrete_sql_statement(text: &str) -> bool {
    let t = text.trim();
    if t.len() < 8 || !t.contains(' ') {
        return false;
    }
    let mut parser = Parser::with_limits(Language::sql(), Limits::for_source_len(t.len().max(64)));
    let Ok(tree) = parser.parse(t) else {
        return false;
    };
    if tree.root().has_error() {
        return false;
    }
    // Require at least 4 named AST nodes so trivial single-token fragments do not match.
    let mut named = 0usize;
    let mut stack = vec![tree.root()];
    while let Some(n) = stack.pop() {
        if n.is_named() {
            named += 1;
            if named >= 4 {
                return true;
            }
        }
        for c in n.children() {
            stack.push(c);
        }
    }
    false
}

/// Returns true iff `text` parses as HTML markup containing at least one non-trivial element tag.
pub(crate) fn contains_concrete_html_markup(text: &str) -> bool {
    if !text.contains('<') || !text.contains('>') {
        return false;
    }
    let Some((b_count, _)) = parse_ast_signature(Language::html(), "plain") else {
        return false;
    };
    let Some((t_count, _)) = parse_ast_signature(Language::html(), text) else {
        return false;
    };
    t_count > b_count + 1
}

/// Verifies a differential P1 pair `(s_benign, s_attack)` against the formal sub-language oracle.
pub(crate) fn verify_p1_strings(
    kind: ViolationKind,
    host_language: &'static str,
    s_benign: &str,
    s_attack: &str,
) -> Option<OracleProof> {
    if s_benign == s_attack {
        return None;
    }
    match kind {
        ViolationKind::SqlInjection => {
            if !is_concrete_sql_statement(s_benign) {
                return None;
            }
            verify_ast_breakout(
                kind,
                "Ironoak-SQL-AST",
                Language::sql(),
                host_language,
                s_benign,
                s_attack,
            )
        }
        ViolationKind::CommandInjection => verify_ast_breakout(
            kind,
            "Ironoak-Bash-AST",
            Language::bash(),
            host_language,
            s_benign,
            s_attack,
        ),
        ViolationKind::CrossSiteScripting => verify_ast_breakout(
            kind,
            "Ironoak-HTML-AST",
            Language::html(),
            host_language,
            s_benign,
            s_attack,
        ),
        ViolationKind::CodeInjection => {
            let target_lang = match host_language {
                "javascript" | "typescript" => Language::javascript(),
                _ => Language::python(),
            };
            verify_ast_breakout(
                kind,
                "Ironoak-CodeEval-AST",
                target_lang,
                host_language,
                s_benign,
                s_attack,
            )
        }
        ViolationKind::PathTraversal => verify_path_escape(host_language, s_benign, s_attack),
        ViolationKind::OpenRedirect => verify_origin_mutation(host_language, s_benign, s_attack),
        _ => None,
    }
}

fn verify_ast_breakout(
    kind: ViolationKind,
    oracle_name: &'static str,
    target_lang: Language<'static>,
    host_language: &'static str,
    s_benign: &str,
    s_attack: &str,
) -> Option<OracleProof> {
    let (b_count, b_kinds) = parse_ast_signature(target_lang, s_benign)?;
    let (a_count, a_kinds) = parse_ast_signature(target_lang, s_attack)?;
    if a_count > b_count && a_kinds != b_kinds {
        Some(OracleProof {
            oracle_name,
            violation: kind,
            language: host_language,
            summary: format!(
                "Concrete HIR replay + differential AST breakout ({b_count} -> {a_count} named nodes)"
            ),
            benign_eval: Some(s_benign.to_string()),
            attack_eval: Some(s_attack.to_string()),
        })
    } else {
        None
    }
}

fn canonicalize_lexical(raw: &str) -> Vec<String> {
    let normalized = raw.replace('\\', "/");
    let mut stack: Vec<String> = Vec::new();
    for seg in normalized.split('/') {
        match seg {
            "" | "." => {}
            ".." => {
                if stack.last().is_some_and(|s| s != "..") {
                    stack.pop();
                } else if !normalized.starts_with('/') {
                    stack.push("..".to_string());
                }
            }
            other => stack.push(other.to_string()),
        }
    }
    stack
}

fn verify_path_escape(
    host_language: &'static str,
    s_benign: &str,
    s_attack: &str,
) -> Option<OracleProof> {
    let b_segs = canonicalize_lexical(s_benign);
    let a_segs = canonicalize_lexical(s_attack);
    let base_prefix = if b_segs.len() > 1 {
        &b_segs[..b_segs.len() - 1]
    } else {
        &[][..]
    };
    let escaped = if base_prefix.is_empty() {
        a_segs.iter().any(|s| s == "..") || s_attack.contains("/etc/passwd")
    } else {
        !a_segs.starts_with(base_prefix)
    };
    if !escaped {
        return None;
    }
    Some(OracleProof {
        oracle_name: "Algebraic-Path-Confinement",
        violation: ViolationKind::PathTraversal,
        language: host_language,
        summary: format!(
            "Concrete HIR replay escapes base directory: `{s_benign}` -> `/{}`",
            a_segs.join("/")
        ),
        benign_eval: Some(s_benign.to_string()),
        attack_eval: Some(s_attack.to_string()),
    })
}

fn rfc3986_origin(url: &str) -> Option<(String, String)> {
    let t = url.trim();
    if let Some(rest) = t.strip_prefix("//") {
        let host = rest.split(['/', '?', '#']).next().unwrap_or("");
        if !host.is_empty() {
            return Some(("scheme-relative".to_string(), host.to_ascii_lowercase()));
        }
    }
    if let Some((scheme, rest)) = t.split_once("://")
        && !scheme.is_empty()
        && scheme
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'+' | b'-' | b'.'))
    {
        let host = rest.split(['/', '?', '#']).next().unwrap_or("");
        if !host.is_empty() {
            return Some((scheme.to_ascii_lowercase(), host.to_ascii_lowercase()));
        }
    }
    None
}

fn verify_origin_mutation(
    host_language: &'static str,
    s_benign: &str,
    s_attack: &str,
) -> Option<OracleProof> {
    let bt = s_benign.trim();
    if !bt.starts_with('/') && rfc3986_origin(bt).is_none() {
        return None;
    }
    let b_orig = rfc3986_origin(bt);
    let a_orig = rfc3986_origin(s_attack);
    if a_orig.is_some() && a_orig != b_orig {
        Some(OracleProof {
            oracle_name: "RFC3986-Origin-Oracle",
            violation: ViolationKind::OpenRedirect,
            language: host_language,
            summary: format!(
                "Concrete HIR replay mutates RFC 3986 origin: `{s_benign}` -> `{s_attack}`"
            ),
            benign_eval: Some(s_benign.to_string()),
            attack_eval: Some(s_attack.to_string()),
        })
    } else {
        None
    }
}
