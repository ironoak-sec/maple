//! Lowerer 4: Terraform HCL.

use ironoak::{NodeRef, Tree};

use super::helpers::{
    node_line, node_span, node_text, parse_embedded_json, parse_hcl_or_json_value, split_top_level,
    unquote,
};
use super::{PropVal, ResourceGraph, ResourceNode};

// =============================================================================
// Lowerer 4: Terraform HCL
// =============================================================================

pub(super) fn lower_hcl(tree: &Tree<'_>, _source: &str, graph: &mut ResourceGraph) {
    let mut stack = vec![tree.root()];
    while let Some(cur) = stack.pop() {
        if cur.kind() == "block" {
            let mut block_type = String::new();
            let mut labels = Vec::new();
            let mut body_node = None;

            for child in cur.children() {
                match child.kind() {
                    "attr_name" | "identifier" if block_type.is_empty() => {
                        block_type = node_text(child).trim().to_string();
                    }
                    "block_label" => {
                        labels.push(unquote(node_text(child)));
                    }
                    "block_labels" => {
                        collect_hcl_labels(child, &mut labels);
                    }
                    "body" => {
                        body_node = Some(child);
                    }
                    _ => {}
                }
            }

            if (block_type == "resource" || block_type == "data") && labels.len() >= 2 {
                let res_kind = labels[0].clone();
                let res_name = labels[1].clone();
                let props = body_node.map(lower_hcl_body).unwrap_or_default();
                graph.resources.push(ResourceNode {
                    provider: "terraform".to_string(),
                    kind: res_kind,
                    name: res_name,
                    properties: props,
                    mutations: Vec::new(),
                    mutation_calls: Vec::new(),
                    byte_span: node_span(cur),
                    line: node_line(cur),
                });
                continue;
            }
            if block_type == "module" && !labels.is_empty() {
                let mod_name = labels[0].clone();
                let props = body_node.map(lower_hcl_body).unwrap_or_default();
                graph.resources.push(ResourceNode {
                    provider: "terraform".to_string(),
                    kind: "module".to_string(),
                    name: mod_name,
                    properties: props,
                    mutations: Vec::new(),
                    mutation_calls: Vec::new(),
                    byte_span: node_span(cur),
                    line: node_line(cur),
                });
                continue;
            }
        }
        let mut kids: Vec<_> = cur.children().collect();
        kids.reverse();
        stack.extend(kids);
    }
}

fn collect_hcl_labels(node: NodeRef<'_, '_>, out: &mut Vec<String>) {
    let mut stack = vec![node];
    while let Some(cur) = stack.pop() {
        if cur.kind() == "block_label" {
            out.push(unquote(node_text(cur)));
            continue;
        }
        let mut kids: Vec<_> = cur.children().collect();
        kids.reverse();
        stack.extend(kids);
    }
}

fn lower_hcl_body(body: NodeRef<'_, '_>) -> Vec<(String, PropVal)> {
    let mut props = Vec::new();
    let mut stack = vec![body];
    while let Some(cur) = stack.pop() {
        match cur.kind() {
            "attribute" => {
                let kids: Vec<_> = cur.children().collect();
                if let Some(eq_idx) = kids.iter().position(|c| c.kind() == "=")
                    && eq_idx > 0
                    && eq_idx + 1 < kids.len()
                {
                    let key = node_text(kids[0]).trim().to_string();
                    let val = eval_hcl_expr(kids[eq_idx + 1]);
                    props.push((key, val));
                }
                continue;
            }
            "block" if cur.id() != body.id() => {
                let mut sub_type = String::new();
                let mut sub_body = None;
                for child in cur.children() {
                    if (child.kind() == "attr_name" || child.kind() == "identifier")
                        && sub_type.is_empty()
                    {
                        sub_type = node_text(child).trim().to_string();
                    } else if child.kind() == "body" {
                        sub_body = Some(child);
                    }
                }
                if !sub_type.is_empty() {
                    let sub_props = sub_body.map(lower_hcl_body).unwrap_or_default();
                    props.push((sub_type, PropVal::Map(sub_props)));
                }
                continue;
            }
            _ => {}
        }
        let mut kids: Vec<_> = cur.children().collect();
        kids.reverse();
        stack.extend(kids);
    }
    props
}

fn eval_hcl_expr(node: NodeRef<'_, '_>) -> PropVal {
    let raw = node_text(node).trim();
    match raw {
        "true" => return PropVal::Bool(true),
        "false" => return PropVal::Bool(false),
        "null" => return PropVal::Null,
        _ => {}
    }
    if let Ok(n) = raw.parse::<i64>() {
        return PropVal::Int(n);
    }
    if raw.starts_with('"')
        && raw.ends_with('"')
        && raw.len() >= 2
        && !raw[1..raw.len() - 1].contains('"')
    {
        return PropVal::Str(unquote(raw));
    }

    // Heredoc JSON policy: `<<EOF\n{ ... }\nEOF`
    if raw.starts_with("<<")
        && let Some(nl) = raw.find('\n')
    {
        let rest = &raw[nl + 1..];
        if let Some(last_nl) = rest.rfind('\n') {
            let inner = rest[..last_nl].trim();
            if inner.starts_with('{')
                && let Some(parsed) = parse_embedded_json(inner)
            {
                return parsed;
            }
            return PropVal::Str(inner.to_string());
        }
    }

    // `jsonencode({ ... })`
    if let Some(inner) = raw
        .strip_prefix("jsonencode(")
        .and_then(|s| s.strip_suffix(')'))
    {
        let t = inner.trim();
        if let Some(parsed) = parse_hcl_or_json_value(t) {
            return parsed;
        }
    }

    // HCL list `[...]`
    if raw.starts_with('[') && raw.ends_with(']') {
        let inner = raw[1..raw.len() - 1].trim();
        if inner.is_empty() {
            return PropVal::List(Vec::new());
        }
        let items = split_top_level(inner, ',')
            .into_iter()
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .map(|s| parse_hcl_or_json_value(s).unwrap_or_else(|| PropVal::Str(unquote(s))))
            .collect();
        return PropVal::List(items);
    }

    // HCL object `{ ... }`
    if raw.starts_with('{')
        && raw.ends_with('}')
        && let Some(parsed) = parse_hcl_or_json_value(raw)
    {
        return parsed;
    }

    if raw.starts_with('"') && raw.ends_with('"') && raw.len() >= 2 {
        return PropVal::Str(unquote(raw));
    }

    PropVal::Ident(raw.to_string())
}
