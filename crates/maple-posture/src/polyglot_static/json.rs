//! Application-configuration JSON (`json`) CST extractor and IaC manifest skip guard.

use ironoak::{NodeRef, Tree};

use crate::iac::IacFinding;

use super::config::{ConfigEntry, ConfigVal, evaluate_config_entries, split_dotted_config_key};
use super::helpers::{node_span, node_text, unquote_simple};

pub(super) fn analyze_json(tree: &Tree<'_>, source: &str, findings: &mut Vec<IacFinding>) {
    let root_val = json_node_to_val(tree.root(), &[]);
    let ConfigVal::Map(entries) = root_val else {
        return;
    };

    // CRITICAL: Never fire on IaC JSON manifests already owned by `iac.rs`
    // (CloudFormation, Azure ARM, Kubernetes, Terraform JSON).
    if is_iac_json_document(&entries) {
        return;
    }

    evaluate_config_entries("json", "json.pair", &entries, source, findings);
}

fn is_iac_json_document(entries: &[ConfigEntry]) -> bool {
    let find_key = |target: &str| entries.iter().find(|e| e.key.eq_ignore_ascii_case(target));

    // 1. CloudFormation (`AWSTemplateFormatVersion`, or `Resources` map with `Type` children)
    if find_key("AWSTemplateFormatVersion").is_some() {
        return true;
    }
    if let Some(res_entry) = find_key("Resources")
        && let ConfigVal::Map(res_map) = &res_entry.value
        && res_map.iter().any(
            |r| matches!(&r.value, ConfigVal::Map(props) if props.iter().any(|p| p.key == "Type")),
        )
    {
        return true;
    }

    // 2. Azure ARM (`$schema` containing `deploymentTemplate`, or `resources` array with `Microsoft.*` type)
    if let Some(schema_entry) = find_key("$schema")
        && let Some(schema_str) = schema_entry.value.as_str()
        && schema_str
            .to_ascii_lowercase()
            .contains("deploymenttemplate")
    {
        return true;
    }
    if let Some(res_entry) = find_key("resources")
        && let ConfigVal::List(items) = &res_entry.value
    {
        if find_key("contentVersion").is_some() {
            return true;
        }
        let has_ms_type = items.iter().any(|item| {
            matches!(item, ConfigVal::Map(m) if m.iter().any(|p| {
                p.key.eq_ignore_ascii_case("type")
                    && p.value
                        .as_str()
                        .is_some_and(|s| s.to_ascii_lowercase().starts_with("microsoft."))
            }))
        });
        if has_ms_type {
            return true;
        }
    }

    // 3. Kubernetes manifest (`apiVersion` + `kind` strings)
    if find_key("apiVersion").is_some_and(|e| e.value.as_str().is_some())
        && find_key("kind").is_some_and(|e| e.value.as_str().is_some())
    {
        return true;
    }

    // 4. Terraform JSON (`.tf.json`: top-level `terraform` block or `resource`/`data` map of provider resources)
    if find_key("terraform").is_some_and(|e| matches!(e.value, ConfigVal::Map(_))) {
        return true;
    }
    for tf_block in ["resource", "data"] {
        if let Some(res_entry) = find_key(tf_block)
            && let ConfigVal::Map(res_map) = &res_entry.value
            && res_map.iter().any(|r| {
                let k = r.key.to_ascii_lowercase();
                k.starts_with("aws_")
                    || k.starts_with("azurerm_")
                    || k.starts_with("google_")
                    || k.starts_with("kubernetes_")
            })
        {
            return true;
        }
    }

    false
}

fn json_node_to_val(node: NodeRef<'_, '_>, path: &[String]) -> ConfigVal {
    match node.kind() {
        "document" | "value" => {
            for child in node.children() {
                if child.is_named() {
                    return json_node_to_val(child, path);
                }
            }
            ConfigVal::Null
        }
        "object" => {
            let mut entries = Vec::new();
            collect_json_pairs(node, path, &mut entries);
            ConfigVal::Map(entries)
        }
        "array" => {
            let mut items = Vec::new();
            collect_json_elements(node, path, &mut items);
            ConfigVal::List(items)
        }
        "string" => ConfigVal::Str(unquote_simple(node_text(node))),
        "number" => {
            let t = node_text(node).trim();
            t.parse::<i64>()
                .map(ConfigVal::Int)
                .unwrap_or_else(|_| ConfigVal::Str(t.to_string()))
        }
        "true" => ConfigVal::Bool(true),
        "false" => ConfigVal::Bool(false),
        "null" => ConfigVal::Null,
        _ => {
            for child in node.children() {
                if child.is_named() {
                    return json_node_to_val(child, path);
                }
            }
            ConfigVal::Null
        }
    }
}

fn collect_json_pairs(obj_node: NodeRef<'_, '_>, path: &[String], out: &mut Vec<ConfigEntry>) {
    let mut stack = vec![obj_node];
    while let Some(cur) = stack.pop() {
        if cur.kind() == "pair" {
            let mut key = None;
            let mut val_node = None;
            for c in cur.children() {
                if c.kind() == "string" && key.is_none() {
                    key = Some(unquote_simple(node_text(c)));
                } else if c.kind() == "value" {
                    val_node = Some(c);
                }
            }
            if let (Some(k), Some(vn)) = (key, val_node) {
                let key_parts = split_dotted_config_key(&k);
                let leaf_key = key_parts.last().cloned().unwrap_or_else(|| k.clone());
                let mut child_path = path.to_vec();
                child_path.extend(key_parts);
                let val = json_node_to_val(vn, &child_path);
                out.push(ConfigEntry {
                    path: child_path,
                    key: leaf_key,
                    value: val,
                    byte_span: node_span(cur),
                });
            }
            continue;
        }
        if cur.id() != obj_node.id() && cur.kind() == "object" {
            continue;
        }
        let mut kids: Vec<_> = cur.children().collect();
        kids.reverse();
        stack.extend(kids);
    }
}

fn collect_json_elements(arr_node: NodeRef<'_, '_>, path: &[String], out: &mut Vec<ConfigVal>) {
    let mut stack = vec![arr_node];
    while let Some(cur) = stack.pop() {
        if cur.kind() == "value" {
            out.push(json_node_to_val(cur, path));
            continue;
        }
        if cur.id() != arr_node.id() && cur.kind() == "array" {
            continue;
        }
        let mut kids: Vec<_> = cur.children().collect();
        kids.reverse();
        stack.extend(kids);
    }
}
