//! Lowerer 3: Dockerfile.

use std::collections::HashSet;

use ironoak::{NodeRef, Tree};

use super::helpers::{node_line, node_span, node_text, split_top_level, unquote};
use super::{PropVal, ResourceGraph, ResourceNode};

// =============================================================================
// Lowerer 3: Dockerfile
// =============================================================================

pub(super) fn lower_dockerfile(tree: &Tree<'_>, _source: &str, graph: &mut ResourceGraph) {
    let mut stage_idx: usize = 0;
    let mut stage_aliases: HashSet<String> = HashSet::new();

    let mut stack = vec![tree.root()];
    let mut instructions: Vec<NodeRef<'_, '_>> = Vec::new();
    while let Some(cur) = stack.pop() {
        let k = cur.kind();
        if !k.starts_with('_') && k.ends_with("_instruction") {
            instructions.push(cur);
            continue;
        }
        let mut kids: Vec<_> = cur.children().collect();
        kids.reverse();
        stack.extend(kids);
    }

    for inst in instructions {
        let raw = node_text(inst).trim();
        let span = node_span(inst);
        let line = node_line(inst);

        match inst.kind() {
            "from_instruction" => {
                stage_idx += 1;
                let (image, alias) = parse_dockerfile_from(raw);
                let mut props = vec![
                    ("image".to_string(), PropVal::Str(image.clone())),
                    ("stage".to_string(), PropVal::Int(stage_idx as i64)),
                    (
                        "is_stage_ref".to_string(),
                        PropVal::Bool(stage_aliases.contains(&image.to_ascii_lowercase())),
                    ),
                ];
                if let Some(a) = alias {
                    stage_aliases.insert(a.to_ascii_lowercase());
                    props.push(("alias".to_string(), PropVal::Str(a)));
                }
                graph.resources.push(ResourceNode {
                    provider: "dockerfile".to_string(),
                    kind: "dockerfile.FROM".to_string(),
                    name: image,
                    properties: props,
                    mutations: Vec::new(),
                    mutation_calls: Vec::new(),
                    byte_span: span,
                    line,
                });
            }
            "run_instruction" => {
                let cmd = strip_leading_keyword(raw, "RUN");
                graph.resources.push(ResourceNode {
                    provider: "dockerfile".to_string(),
                    kind: "dockerfile.RUN".to_string(),
                    name: format!("stage-{stage_idx}-run"),
                    properties: vec![
                        ("command".to_string(), PropVal::Str(cmd)),
                        ("stage".to_string(), PropVal::Int(stage_idx as i64)),
                    ],
                    mutations: Vec::new(),
                    mutation_calls: Vec::new(),
                    byte_span: span,
                    line,
                });
            }
            "env_instruction" | "arg_instruction" => {
                let is_env = inst.kind() == "env_instruction";
                let kw = if is_env { "ENV" } else { "ARG" };
                let body = strip_leading_keyword(raw, kw);
                let pairs = parse_dockerfile_kv_pairs(&body);
                let mut props: Vec<(String, PropVal)> = pairs
                    .into_iter()
                    .map(|(k, v)| (k, PropVal::Str(v)))
                    .collect();
                props.push(("__stage__".to_string(), PropVal::Int(stage_idx as i64)));
                graph.resources.push(ResourceNode {
                    provider: "dockerfile".to_string(),
                    kind: if is_env {
                        "dockerfile.ENV".to_string()
                    } else {
                        "dockerfile.ARG".to_string()
                    },
                    name: format!("stage-{stage_idx}-{kw}"),
                    properties: props,
                    mutations: Vec::new(),
                    mutation_calls: Vec::new(),
                    byte_span: span,
                    line,
                });
            }
            "copy_instruction" | "add_instruction" => {
                let is_add = inst.kind() == "add_instruction";
                let kw = if is_add { "ADD" } else { "COPY" };
                let body = strip_leading_keyword(raw, kw);
                let paths = parse_dockerfile_copy_sources(&body);
                let sources: Vec<PropVal> = paths.into_iter().map(PropVal::Str).collect();
                graph.resources.push(ResourceNode {
                    provider: "dockerfile".to_string(),
                    kind: if is_add {
                        "dockerfile.ADD".to_string()
                    } else {
                        "dockerfile.COPY".to_string()
                    },
                    name: format!("stage-{stage_idx}-{kw}"),
                    properties: vec![
                        ("sources".to_string(), PropVal::List(sources)),
                        ("raw".to_string(), PropVal::Str(body)),
                    ],
                    mutations: Vec::new(),
                    mutation_calls: Vec::new(),
                    byte_span: span,
                    line,
                });
            }
            "user_instruction" => {
                let user = strip_leading_keyword(raw, "USER").trim().to_string();
                graph.resources.push(ResourceNode {
                    provider: "dockerfile".to_string(),
                    kind: "dockerfile.USER".to_string(),
                    name: user.clone(),
                    properties: vec![
                        ("user".to_string(), PropVal::Str(user)),
                        ("stage".to_string(), PropVal::Int(stage_idx as i64)),
                    ],
                    mutations: Vec::new(),
                    mutation_calls: Vec::new(),
                    byte_span: span,
                    line,
                });
            }
            "expose_instruction" => {
                let body = strip_leading_keyword(raw, "EXPOSE");
                let ports: Vec<PropVal> = body
                    .split_whitespace()
                    .map(|p| PropVal::Str(p.to_string()))
                    .collect();
                graph.resources.push(ResourceNode {
                    provider: "dockerfile".to_string(),
                    kind: "dockerfile.EXPOSE".to_string(),
                    name: body.clone(),
                    properties: vec![
                        ("ports".to_string(), PropVal::List(ports)),
                        ("stage".to_string(), PropVal::Int(stage_idx as i64)),
                    ],
                    mutations: Vec::new(),
                    mutation_calls: Vec::new(),
                    byte_span: span,
                    line,
                });
            }
            "workdir_instruction" => {
                let path = strip_leading_keyword(raw, "WORKDIR").trim().to_string();
                graph.resources.push(ResourceNode {
                    provider: "dockerfile".to_string(),
                    kind: "dockerfile.WORKDIR".to_string(),
                    name: path.clone(),
                    properties: vec![
                        ("path".to_string(), PropVal::Str(path)),
                        ("stage".to_string(), PropVal::Int(stage_idx as i64)),
                    ],
                    mutations: Vec::new(),
                    mutation_calls: Vec::new(),
                    byte_span: span,
                    line,
                });
            }
            "maintainer_instruction" => {
                let maint = strip_leading_keyword(raw, "MAINTAINER").trim().to_string();
                graph.resources.push(ResourceNode {
                    provider: "dockerfile".to_string(),
                    kind: "dockerfile.MAINTAINER".to_string(),
                    name: maint.clone(),
                    properties: vec![
                        ("maintainer".to_string(), PropVal::Str(maint)),
                        ("stage".to_string(), PropVal::Int(stage_idx as i64)),
                    ],
                    mutations: Vec::new(),
                    mutation_calls: Vec::new(),
                    byte_span: span,
                    line,
                });
            }
            _ => {}
        }
    }
}

fn strip_leading_keyword(raw: &str, kw: &str) -> String {
    let trimmed = raw.trim();
    if trimmed.len() >= kw.len() && trimmed[..kw.len()].eq_ignore_ascii_case(kw) {
        trimmed[kw.len()..].trim().to_string()
    } else {
        trimmed.to_string()
    }
}

fn parse_dockerfile_from(raw: &str) -> (String, Option<String>) {
    let body = strip_leading_keyword(raw, "FROM");
    let tokens: Vec<&str> = body.split_whitespace().collect();
    let mut i = 0;
    while i < tokens.len() && tokens[i].starts_with("--") {
        i += 1;
    }
    let image = tokens.get(i).copied().unwrap_or("").to_string();
    let alias = if i + 2 < tokens.len() && tokens[i + 1].eq_ignore_ascii_case("AS") {
        Some(tokens[i + 2].to_string())
    } else {
        None
    };
    (image, alias)
}

fn parse_dockerfile_kv_pairs(body: &str) -> Vec<(String, String)> {
    let mut pairs = Vec::new();
    let cleaned = body.replace("\\\r\n", " ").replace("\\\n", " ");
    let trimmed = cleaned.trim();
    if trimmed.is_empty() {
        return pairs;
    }
    if trimmed.contains('=') {
        // Key=value pairs (possibly space-separated)
        for token in split_shell_words(trimmed) {
            if let Some((k, v)) = token.split_once('=') {
                pairs.push((k.trim().to_string(), unquote(v)));
            } else if !token.is_empty() {
                pairs.push((token, String::new()));
            }
        }
    } else {
        // Legacy `ENV KEY value with spaces` or `ARG KEY`
        let mut parts = trimmed.splitn(2, char::is_whitespace);
        if let Some(k) = parts.next() {
            let v = parts.next().map(unquote).unwrap_or_default();
            pairs.push((k.trim().to_string(), v));
        }
    }
    pairs
}

fn split_shell_words(s: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut cur = String::new();
    let mut in_single = false;
    let mut in_double = false;
    let mut chars = s.chars().peekable();
    while let Some(c) = chars.next() {
        if in_single {
            if c == '\'' {
                in_single = false;
            } else {
                cur.push(c);
            }
        } else if in_double {
            if c == '\\'
                && let Some(next) = chars.next()
            {
                cur.push(next);
            } else if c == '"' {
                in_double = false;
            } else {
                cur.push(c);
            }
        } else {
            match c {
                '\'' => in_single = true,
                '"' => in_double = true,
                w if w.is_whitespace() => {
                    if !cur.is_empty() {
                        out.push(std::mem::take(&mut cur));
                    }
                }
                _ => cur.push(c),
            }
        }
    }
    if !cur.is_empty() {
        out.push(cur);
    }
    out
}

fn parse_dockerfile_copy_sources(body: &str) -> Vec<String> {
    let cleaned = body.replace("\\\r\n", " ").replace("\\\n", " ");
    let trimmed = cleaned.trim();
    // Handle JSON exec form `["src1", "dst"]`
    if trimmed.starts_with('[') && trimmed.ends_with(']') {
        let inner = &trimmed[1..trimmed.len() - 1];
        let mut elems: Vec<String> = split_top_level(inner, ',')
            .into_iter()
            .map(unquote)
            .filter(|s| !s.is_empty())
            .collect();
        if elems.len() >= 2 {
            elems.pop(); // drop destination
        }
        return elems;
    }
    let mut args: Vec<String> = split_shell_words(trimmed)
        .into_iter()
        .filter(|tok| !tok.starts_with("--"))
        .collect();
    if args.len() >= 2 {
        args.pop(); // drop destination
    }
    args
}
