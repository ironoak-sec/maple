//! Primitive 1 Oracle: Differential Ironoak Assembly Parser AST Oracles
//! + Algebraic Path Containment + RFC 3986 URL Origin Verification.

use ironoak::{Language, Limits, Parser};
use maple_core::{
    EntryPoint, OracleMint, OracleProof, PathStep, VerifiedWitness, ViolationKind, WitnessInput,
};

/// Symbolic string template with explicit attacker-controlled hole(s).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TemplatePiece {
    Literal(String),
    Hole { source: String },
}

/// Evaluates a symbolic string template by substituting `val` into every hole.
pub fn render_template(pieces: &[TemplatePiece], val: &str) -> String {
    let mut out = String::new();
    for p in pieces {
        match p {
            TemplatePiece::Literal(lit) => out.push_str(lit),
            TemplatePiece::Hole { .. } => out.push_str(val),
        }
    }
    out
}

/// Returns true iff the template actually contains at least one attacker hole.
pub fn has_hole(pieces: &[TemplatePiece]) -> bool {
    pieces
        .iter()
        .any(|p| matches!(p, TemplatePiece::Hole { .. }))
}

/// Extracts the first hole's source label.
fn first_source(pieces: &[TemplatePiece]) -> String {
    pieces
        .iter()
        .find_map(|p| match p {
            TemplatePiece::Hole { source } => Some(source.clone()),
            TemplatePiece::Literal(_) => None,
        })
        .unwrap_or_else(|| "input".to_string())
}

/// Verifies a Primitive 1 candidate `(E, pi, template)` against the real formal oracle.
pub fn verify_p1(
    kind: ViolationKind,
    host_language: &'static str,
    entry: EntryPoint,
    path: Vec<PathStep>,
    pieces: &[TemplatePiece],
) -> Option<VerifiedWitness> {
    if !has_hole(pieces) {
        return None;
    }
    match kind {
        ViolationKind::SqlInjection => verify_differential_ast(
            &DiffAstSpec {
                kind,
                oracle_name: "Ironoak-SQL-AST",
                target_lang: Language::sql(),
                host_language,
                benign: "mapleval1",
                attacks: &["' OR 1=1--", "\" OR 1=1--", "1 OR 1=1", "); DROP TABLE t--"],
            },
            entry,
            path,
            pieces,
        ),
        ViolationKind::CommandInjection => verify_differential_ast(
            &DiffAstSpec {
                kind,
                oracle_name: "Ironoak-Bash-AST",
                target_lang: Language::bash(),
                host_language,
                benign: "mapleval1",
                attacks: &["a; id #", "a && id", "$(id)", "' ; id #"],
            },
            entry,
            path,
            pieces,
        ),
        ViolationKind::CrossSiteScripting => {
            verify_differential_html_xss(host_language, entry, path, pieces)
        }
        ViolationKind::CodeInjection => {
            let target_lang = match host_language {
                "javascript" | "typescript" => Language::javascript(),
                _ => Language::python(),
            };
            verify_differential_ast(
                &DiffAstSpec {
                    kind,
                    oracle_name: "Ironoak-CodeEval-AST",
                    target_lang,
                    host_language,
                    benign: "mapleval1",
                    attacks: &["1; __pwn__()", "' + __pwn__() + '", "\" + __pwn__() + \""],
                },
                entry,
                path,
                pieces,
            )
        }
        ViolationKind::PathTraversal => verify_path_traversal(host_language, entry, path, pieces),
        ViolationKind::OpenRedirect => verify_open_redirect(host_language, entry, path, pieces),
        _ => None,
    }
}

struct DiffAstSpec<'a> {
    kind: ViolationKind,
    oracle_name: &'static str,
    target_lang: Language<'static>,
    host_language: &'static str,
    benign: &'a str,
    attacks: &'a [&'a str],
}

/// Counts named AST node kinds produced by Ironoak's real assembly parser.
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

fn verify_differential_ast(
    spec: &DiffAstSpec<'_>,
    entry: EntryPoint,
    path: Vec<PathStep>,
    pieces: &[TemplatePiece],
) -> Option<VerifiedWitness> {
    let benign_str = render_template(pieces, spec.benign);
    let (b_count, b_kinds) = parse_ast_signature(spec.target_lang, &benign_str)?;
    let source = first_source(pieces);

    for &atk in spec.attacks {
        let atk_str = render_template(pieces, atk);
        let Some((a_count, a_kinds)) = parse_ast_signature(spec.target_lang, &atk_str) else {
            continue;
        };
        // Non-interference violation: attack input strictly grew/mutated the parsed AST
        // (not merely changing a string literal's text content!).
        let mutated = a_count > b_count && a_kinds != b_kinds;
        if mutated {
            let proof = OracleProof {
                oracle_name: spec.oracle_name,
                violation: spec.kind,
                language: spec.host_language,
                summary: format!(
                    "Differential AST breakout proven ({b_count} named nodes -> {a_count} named nodes)"
                ),
                benign_eval: Some(benign_str),
                attack_eval: Some(atk_str),
            };
            let input = WitnessInput::Differential {
                source,
                benign: spec.benign.to_string(),
                attack: atk.to_string(),
            };
            return Some(OracleMint::new_for_oracle().mint(entry, path, input, proof));
        }
    }
    None
}

fn verify_differential_html_xss(
    host_language: &'static str,
    entry: EntryPoint,
    path: Vec<PathStep>,
    pieces: &[TemplatePiece],
) -> Option<VerifiedWitness> {
    let benign = "mapleval1";
    let benign_str = render_template(pieces, benign);
    let (b_count, b_kinds) = parse_ast_signature(Language::html(), &benign_str)?;
    let source = first_source(pieces);

    for atk in [
        "<script>maple_xss()</script>",
        "\"><img src=x onerror=maple_xss()>",
        "'><script>maple_xss()</script>",
    ] {
        let atk_str = render_template(pieces, atk);
        let Some((a_count, a_kinds)) = parse_ast_signature(Language::html(), &atk_str) else {
            continue;
        };
        let introduced_script_or_elem = a_count > b_count && a_kinds != b_kinds;
        if introduced_script_or_elem {
            let proof = OracleProof {
                oracle_name: "Ironoak-HTML-AST",
                violation: ViolationKind::CrossSiteScripting,
                language: host_language,
                summary: format!(
                    "Differential HTML AST breakout proven ({b_count} named nodes -> {a_count} named nodes)"
                ),
                benign_eval: Some(benign_str),
                attack_eval: Some(atk_str),
            };
            let input = WitnessInput::Differential {
                source,
                benign: benign.to_string(),
                attack: atk.to_string(),
            };
            return Some(OracleMint::new_for_oracle().mint(entry, path, input, proof));
        }
    }
    None
}

/// Lexical POSIX/Win32 path canonicalization for algebraic confinement proof.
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

fn verify_path_traversal(
    host_language: &'static str,
    entry: EntryPoint,
    path: Vec<PathStep>,
    pieces: &[TemplatePiece],
) -> Option<VerifiedWitness> {
    let benign = "report.txt";
    let attack = "../../../../etc/passwd";
    let benign_path = render_template(pieces, benign);
    let attack_path = render_template(pieces, attack);

    let b_segs = canonicalize_lexical(&benign_path);
    let a_segs = canonicalize_lexical(&attack_path);

    // Base directory prefix is everything before the benign filename.
    let base_prefix = if b_segs.len() > 1 {
        &b_segs[..b_segs.len() - 1]
    } else {
        &[][..]
    };

    let escaped = if base_prefix.is_empty() {
        a_segs.iter().any(|s| s == "..") || attack_path.contains("/etc/passwd")
    } else {
        !a_segs.starts_with(base_prefix)
    };

    if !escaped {
        return None;
    }

    let proof = OracleProof {
        oracle_name: "Algebraic-Path-Confinement",
        violation: ViolationKind::PathTraversal,
        language: host_language,
        summary: format!(
            "Canonical path escapes base directory: `{benign_path}` -> `/{}`",
            a_segs.join("/")
        ),
        benign_eval: Some(benign_path),
        attack_eval: Some(attack_path),
    };
    let input = WitnessInput::Differential {
        source: first_source(pieces),
        benign: benign.to_string(),
        attack: attack.to_string(),
    };
    Some(OracleMint::new_for_oracle().mint(entry, path, input, proof))
}

/// Extracts `(scheme, authority)` per RFC 3986 if the string specifies an external origin.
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

fn verify_open_redirect(
    host_language: &'static str,
    entry: EntryPoint,
    path: Vec<PathStep>,
    pieces: &[TemplatePiece],
) -> Option<VerifiedWitness> {
    let benign = "/dashboard";
    let benign_url = render_template(pieces, benign);
    let b_orig = rfc3986_origin(&benign_url);
    let source = first_source(pieces);

    for atk in ["https://evil.example/phish", "//evil.example/phish"] {
        let atk_url = render_template(pieces, atk);
        let a_orig = rfc3986_origin(&atk_url);
        if a_orig.is_some() && a_orig != b_orig {
            let proof = OracleProof {
                oracle_name: "RFC3986-Origin-Oracle",
                violation: ViolationKind::OpenRedirect,
                language: host_language,
                summary: format!(
                    "Redirect target mutates RFC 3986 origin: `{benign_url}` -> `{atk_url}`"
                ),
                benign_eval: Some(benign_url),
                attack_eval: Some(atk_url),
            };
            let input = WitnessInput::Differential {
                source,
                benign: benign.to_string(),
                attack: atk.to_string(),
            };
            return Some(OracleMint::new_for_oracle().mint(entry, path, input, proof));
        }
    }
    None
}
