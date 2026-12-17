//! TOML (`toml`) CST extractor feeding the unified configuration evaluator.

use ironoak::{NodeRef, Tree};

use crate::iac::IacFinding;

use super::config::{ConfigEntry, ConfigVal, evaluate_config_entries, split_dotted_config_key};
use super::helpers::{node_span, node_text, unquote_simple, unquote_toml_string};

pub(super) fn analyze_toml(tree: &Tree<'_>, source: &str, findings: &mut Vec<IacFinding>) {
    let entries = extract_toml_entries(tree.root());
    evaluate_config_entries("toml", "toml.pair", &entries, source, findings);
}

fn extract_toml_entries(root: NodeRef<'_, '_>) -> Vec<ConfigEntry> {
    let mut entries = Vec::new();
    let mut current_table: Vec<String> = Vec::new();

    // Walk `document` items in source order.
    let mut stack = vec![root];
    while let Some(node) = stack.pop() {
        match node.kind() {
            "table" | "array_of_tables" => {
                if let Some(key_node) = find_direct_child(node, "key") {
                    current_table = extract_toml_key_parts(key_node);
                }
                continue;
            }
            "pair" => {
                if let Some(entry) = extract_toml_pair(node, &current_table) {
                    entries.push(entry);
                }
                continue;
            }
            _ => {}
        }
        let mut kids: Vec<_> = node.children().collect();
        kids.reverse();
        stack.extend(kids);
    }

    entries
}

fn find_direct_child<'t, 'g>(node: NodeRef<'t, 'g>, kind: &str) -> Option<NodeRef<'t, 'g>> {
    node.children().find(|c| c.kind() == kind)
}

fn extract_toml_key_parts(key_node: NodeRef<'_, '_>) -> Vec<String> {
    let mut parts = Vec::new();
    let mut stack = vec![key_node];
    while let Some(cur) = stack.pop() {
        match cur.kind() {
            "bare_key" => parts.push(node_text(cur).trim().to_string()),
            "quoted_key" => {
                let unquoted = unquote_simple(node_text(cur));
                parts.extend(split_dotted_config_key(&unquoted));
            }
            _ => {
                let mut kids: Vec<_> = cur.children().collect();
                kids.reverse();
                stack.extend(kids);
            }
        }
    }
    parts
}

fn extract_toml_pair(pair_node: NodeRef<'_, '_>, prefix: &[String]) -> Option<ConfigEntry> {
    let mut key_parts = Vec::new();
    let mut val_node = None;
    for child in pair_node.children() {
        match child.kind() {
            "key" => key_parts = extract_toml_key_parts(child),
            "string" | "integer" | "float" | "boolean" | "datetime" | "array" | "inline_table" => {
                val_node = Some(child);
            }
            "value" => {
                val_node = child.children().find(|c| c.is_named());
            }
            _ => {}
        }
    }
    let leaf_key = key_parts.last()?.clone();
    let mut full_path = prefix.to_vec();
    full_path.extend(key_parts);
    let value = val_node
        .map(|n| toml_node_to_val(n, &full_path))
        .unwrap_or(ConfigVal::Null);
    Some(ConfigEntry {
        path: full_path,
        key: leaf_key,
        value,
        byte_span: node_span(pair_node),
    })
}

fn toml_node_to_val(node: NodeRef<'_, '_>, path: &[String]) -> ConfigVal {
    match node.kind() {
        "string" => ConfigVal::Str(unquote_toml_string(node_text(node))),
        "boolean" => ConfigVal::Bool(node_text(node).trim() == "true"),
        "integer" => {
            let cleaned = node_text(node).trim().replace('_', "");
            cleaned
                .parse::<i64>()
                .map(ConfigVal::Int)
                .unwrap_or_else(|_| ConfigVal::Str(cleaned))
        }
        "float" | "datetime" => ConfigVal::Str(node_text(node).trim().to_string()),
        "array" => {
            let mut items = Vec::new();
            collect_toml_array_items(node, path, &mut items);
            ConfigVal::List(items)
        }
        "inline_table" => {
            let mut sub_entries = Vec::new();
            collect_toml_inline_pairs(node, path, &mut sub_entries);
            ConfigVal::Map(sub_entries)
        }
        _ => {
            for child in node.children() {
                if child.is_named() {
                    return toml_node_to_val(child, path);
                }
            }
            ConfigVal::Null
        }
    }
}

fn collect_toml_array_items(arr_node: NodeRef<'_, '_>, path: &[String], out: &mut Vec<ConfigVal>) {
    let mut stack = vec![arr_node];
    while let Some(cur) = stack.pop() {
        if cur.id() != arr_node.id()
            && matches!(
                cur.kind(),
                "string" | "integer" | "float" | "boolean" | "datetime" | "array" | "inline_table"
            )
        {
            out.push(toml_node_to_val(cur, path));
            continue;
        }
        let mut kids: Vec<_> = cur.children().collect();
        kids.reverse();
        stack.extend(kids);
    }
}

fn collect_toml_inline_pairs(
    tbl_node: NodeRef<'_, '_>,
    path: &[String],
    out: &mut Vec<ConfigEntry>,
) {
    let mut stack = vec![tbl_node];
    while let Some(cur) = stack.pop() {
        if cur.kind() == "pair" {
            if let Some(e) = extract_toml_pair(cur, path) {
                out.push(e);
            }
            continue;
        }
        if cur.id() != tbl_node.id() && cur.kind() == "inline_table" {
            continue;
        }
        let mut kids: Vec<_> = cur.children().collect();
        kids.reverse();
        stack.extend(kids);
    }
}
