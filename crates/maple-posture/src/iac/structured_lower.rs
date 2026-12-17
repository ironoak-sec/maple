//! Lowerer 5: JSON (CloudFormation / Azure ARM) & YAML (Kubernetes / CloudFormation / Compose / Ansible / GitHub Actions).

use ironoak::{NodeRef, Tree};

use super::helpers::{
    canon_key, get_prop, json_node_to_propval, line_for_byte, node_span, node_text,
    parse_embedded_json, parse_hcl_or_json_value, split_top_level, unquote,
};
use super::{PropVal, ResourceGraph, ResourceNode};

// =============================================================================
// Lowerer 5: JSON (CloudFormation JSON) & YAML (Kubernetes + CloudFormation YAML)
// =============================================================================

pub(super) fn lower_json(tree: &Tree<'_>, source: &str, graph: &mut ResourceGraph) {
    let root_val = json_node_to_propval(tree.root());
    lower_structured_document(&root_val, source, tree.root(), graph);
}

/// Line-oriented YAML CST record extracted from Ironoak's YAML tree.
#[derive(Debug, Clone)]
enum YamlLine {
    DocSep,
    Mapping {
        indent: usize,
        from_seq: bool,
        seq_indent: usize,
        key: String,
        val: Option<String>,
        is_block_scalar: bool,
    },
    SeqScalar {
        indent: usize,
        val: String,
    },
}

pub(super) fn lower_yaml(tree: &Tree<'_>, source: &str, graph: &mut ResourceGraph) {
    let lines = collect_yaml_lines(tree.root(), source);
    // Split into multi-document chunks on `---`
    let mut docs: Vec<Vec<YamlLine>> = vec![Vec::new()];
    for item in lines {
        if matches!(item, YamlLine::DocSep) {
            if !docs.last().is_some_and(Vec::is_empty) {
                docs.push(Vec::new());
            }
        } else {
            docs.last_mut().expect("non-empty docs").push(item);
        }
    }

    for doc_lines in docs {
        if doc_lines.is_empty() {
            continue;
        }
        let mut idx = 0;
        let doc_val = match &doc_lines[0] {
            YamlLine::Mapping {
                from_seq: true,
                seq_indent,
                ..
            } => parse_yaml_sequence(&doc_lines, &mut idx, *seq_indent),
            YamlLine::SeqScalar { indent, .. } => {
                parse_yaml_sequence(&doc_lines, &mut idx, *indent)
            }
            _ => parse_yaml_mapping(&doc_lines, &mut idx, 0),
        };
        lower_structured_document(&doc_val, source, tree.root(), graph);
    }
}

fn is_yaml_block_scalar_header(s: &str) -> bool {
    let t = s.trim();
    let Some(first) = t.as_bytes().first().copied() else {
        return false;
    };
    if first != b'|' && first != b'>' {
        return false;
    }
    t[1..]
        .bytes()
        .all(|b| matches!(b, b'-' | b'+' | b'0'..=b'9'))
}

fn extract_yaml_block_scalar(
    source_lines: &[&str],
    header_row: usize,
    parent_indent: usize,
) -> (String, usize) {
    let mut collected: Vec<&str> = Vec::new();
    let mut r = header_row + 1;
    while r < source_lines.len() {
        let line = source_lines[r];
        if line.trim().is_empty() {
            collected.push("");
            r += 1;
            continue;
        }
        let indent = line
            .bytes()
            .take_while(|&b| b == b' ' || b == b'\t')
            .count();
        if indent > parent_indent {
            collected.push(line);
            r += 1;
        } else {
            break;
        }
    }
    while collected.last().is_some_and(|l| l.is_empty()) {
        collected.pop();
    }
    let min_indent = collected
        .iter()
        .filter(|l| !l.is_empty())
        .map(|l| l.bytes().take_while(|&b| b == b' ' || b == b'\t').count())
        .min()
        .unwrap_or(0);
    let body = collected
        .into_iter()
        .map(|l| {
            if l.len() >= min_indent {
                &l[min_indent..]
            } else {
                l
            }
        })
        .collect::<Vec<_>>()
        .join("\n");
    (body, r)
}

fn collect_yaml_lines(root: NodeRef<'_, '_>, source: &str) -> Vec<YamlLine> {
    let source_lines: Vec<&str> = source.lines().collect();
    let mut skip_until_row: usize = 0;
    let mut out = Vec::new();
    let mut stack = vec![root];
    while let Some(cur) = stack.pop() {
        match cur.kind() {
            "document_start" => {
                if cur.start_position().row < skip_until_row {
                    continue;
                }
                out.push(YamlLine::DocSep);
                continue;
            }
            "block_sequence_item" => {
                if cur.start_position().row < skip_until_row {
                    continue;
                }
                let seq_indent = cur.start_position().column;
                if let Some(pair) = find_first_descendant(cur, "block_mapping_pair") {
                    if let Some((key, val)) = extract_yaml_pair(pair) {
                        let (final_val, is_block_scalar) = match val {
                            Some(ref v) if is_yaml_block_scalar_header(v) => {
                                let (body, next_row) = extract_yaml_block_scalar(
                                    &source_lines,
                                    pair.start_position().row,
                                    seq_indent,
                                );
                                skip_until_row = skip_until_row.max(next_row);
                                (Some(body), true)
                            }
                            other => (other, false),
                        };
                        out.push(YamlLine::Mapping {
                            indent: pair.start_position().column,
                            from_seq: true,
                            seq_indent,
                            key,
                            val: final_val,
                            is_block_scalar,
                        });
                    }
                } else {
                    let raw = node_text(cur).trim();
                    let stripped = raw.strip_prefix('-').unwrap_or(raw).trim();
                    if !stripped.is_empty() {
                        out.push(YamlLine::SeqScalar {
                            indent: seq_indent,
                            val: stripped.to_string(),
                        });
                    }
                }
                continue;
            }
            "block_mapping_pair" => {
                if cur.start_position().row < skip_until_row {
                    continue;
                }
                if let Some((key, val)) = extract_yaml_pair(cur) {
                    let pair_indent = cur.start_position().column;
                    let (final_val, is_block_scalar) = match val {
                        Some(ref v) if is_yaml_block_scalar_header(v) => {
                            let (body, next_row) = extract_yaml_block_scalar(
                                &source_lines,
                                cur.start_position().row,
                                pair_indent,
                            );
                            skip_until_row = skip_until_row.max(next_row);
                            (Some(body), true)
                        }
                        other => (other, false),
                    };
                    out.push(YamlLine::Mapping {
                        indent: pair_indent,
                        from_seq: false,
                        seq_indent: pair_indent,
                        key,
                        val: final_val,
                        is_block_scalar,
                    });
                }
                continue;
            }
            _ => {}
        }
        let mut kids: Vec<_> = cur.children().collect();
        kids.reverse();
        stack.extend(kids);
    }
    out
}

fn find_first_descendant<'t, 'g>(node: NodeRef<'t, 'g>, kind: &str) -> Option<NodeRef<'t, 'g>> {
    let mut stack = vec![node];
    while let Some(cur) = stack.pop() {
        if cur.kind() == kind {
            return Some(cur);
        }
        let mut kids: Vec<_> = cur.children().collect();
        kids.reverse();
        stack.extend(kids);
    }
    None
}

fn extract_yaml_pair(pair: NodeRef<'_, '_>) -> Option<(String, Option<String>)> {
    let mut key = None;
    let mut val = None;
    for child in pair.children() {
        if child.kind() == "mapping_key" {
            key = Some(unquote(node_text(child).trim()));
        } else if child.kind() == "mapping_value" {
            let t = strip_yaml_inline_comment(node_text(child).trim());
            if !t.is_empty() {
                val = Some(t);
            }
        }
    }
    key.map(|k| (k, val))
}

fn strip_yaml_inline_comment(s: &str) -> String {
    let t = s.trim();
    if t.starts_with('"') || t.starts_with('\'') {
        return t.to_string();
    }
    if let Some(pos) = t.find(" #") {
        t[..pos].trim().to_string()
    } else {
        t.to_string()
    }
}

fn parse_yaml_scalar(raw: &str) -> PropVal {
    let t = raw.trim();
    if t.starts_with('[') && t.ends_with(']') {
        let inner = t[1..t.len() - 1].trim();
        if inner.is_empty() {
            return PropVal::List(Vec::new());
        }
        return PropVal::List(
            split_top_level(inner, ',')
                .into_iter()
                .map(parse_yaml_scalar)
                .collect(),
        );
    }
    if t.starts_with('{')
        && t.ends_with('}')
        && let Some(v) = parse_hcl_or_json_value(t)
    {
        return v;
    }
    match t {
        "true" | "True" | "TRUE" => PropVal::Bool(true),
        "false" | "False" | "FALSE" => PropVal::Bool(false),
        "null" | "Null" | "NULL" | "~" => PropVal::Null,
        _ => {
            if let Ok(n) = t.parse::<i64>() {
                PropVal::Int(n)
            } else {
                PropVal::Str(unquote(t))
            }
        }
    }
}

fn parse_yaml_block_scalar_val(raw: &str) -> PropVal {
    let t = raw.trim();
    if t.starts_with('{')
        && t.ends_with('}')
        && let Some(parsed) = parse_embedded_json(t)
    {
        return parsed;
    }
    PropVal::Str(raw.to_string())
}

fn parse_yaml_mapping(lines: &[YamlLine], idx: &mut usize, min_indent: usize) -> PropVal {
    let mut entries = Vec::new();
    while *idx < lines.len() {
        match &lines[*idx] {
            YamlLine::Mapping {
                indent,
                from_seq,
                key,
                val,
                is_block_scalar,
                ..
            } => {
                if *from_seq || *indent < min_indent {
                    break;
                }
                let my_indent = *indent;
                let k = key.clone();
                let v_opt = val.clone();
                let block_scalar = *is_block_scalar;
                *idx += 1;
                let value = match v_opt {
                    Some(v) if block_scalar => parse_yaml_block_scalar_val(&v),
                    Some(v) => parse_yaml_scalar(&v),
                    None => parse_yaml_nested(lines, idx, my_indent),
                };
                entries.push((k, value));
            }
            _ => break,
        }
    }
    PropVal::Map(entries)
}

fn parse_yaml_nested(lines: &[YamlLine], idx: &mut usize, parent_indent: usize) -> PropVal {
    let Some(next) = lines.get(*idx) else {
        return PropVal::Null;
    };
    match next {
        YamlLine::SeqScalar { indent, .. } if *indent >= parent_indent => {
            parse_yaml_sequence(lines, idx, *indent)
        }
        YamlLine::Mapping {
            from_seq: true,
            seq_indent,
            ..
        } if *seq_indent >= parent_indent => parse_yaml_sequence(lines, idx, *seq_indent),
        YamlLine::Mapping {
            from_seq: false,
            indent,
            ..
        } if *indent > parent_indent => parse_yaml_mapping(lines, idx, *indent),
        _ => PropVal::Null,
    }
}

fn parse_yaml_sequence(lines: &[YamlLine], idx: &mut usize, seq_col: usize) -> PropVal {
    let mut items = Vec::new();
    while *idx < lines.len() {
        match &lines[*idx] {
            YamlLine::SeqScalar { indent, val } => {
                if *indent != seq_col {
                    break;
                }
                let v = parse_yaml_scalar(val);
                *idx += 1;
                items.push(v);
            }
            YamlLine::Mapping {
                from_seq: true,
                seq_indent,
                indent,
                key,
                val,
                is_block_scalar,
                ..
            } => {
                if *seq_indent != seq_col {
                    break;
                }
                let item_map_indent = *indent;
                let k = key.clone();
                let v_opt = val.clone();
                let first_block_scalar = *is_block_scalar;
                *idx += 1;
                let first_val = match v_opt {
                    Some(v) if first_block_scalar => parse_yaml_block_scalar_val(&v),
                    Some(v) => parse_yaml_scalar(&v),
                    None => parse_yaml_nested(lines, idx, item_map_indent),
                };
                let mut map_entries = vec![(k, first_val)];
                // Collect remaining mapping pairs belonging to this sequence item object.
                while *idx < lines.len() {
                    if let YamlLine::Mapping {
                        from_seq: false,
                        indent: sub_indent,
                        key: sk,
                        val: sv,
                        is_block_scalar: sub_block_scalar,
                        ..
                    } = &lines[*idx]
                    {
                        if *sub_indent < item_map_indent {
                            break;
                        }
                        let cur_indent = *sub_indent;
                        let sk_owned = sk.clone();
                        let sv_owned = sv.clone();
                        let sub_is_block = *sub_block_scalar;
                        *idx += 1;
                        let v = match sv_owned {
                            Some(raw) if sub_is_block => parse_yaml_block_scalar_val(&raw),
                            Some(raw) => parse_yaml_scalar(&raw),
                            None => parse_yaml_nested(lines, idx, cur_indent),
                        };
                        map_entries.push((sk_owned, v));
                    } else {
                        break;
                    }
                }
                items.push(PropVal::Map(map_entries));
            }
            _ => break,
        }
    }
    PropVal::List(items)
}

/// Lowers a parsed YAML/JSON document (`PropVal::Map` or root `PropVal::List`) into
/// Kubernetes, CloudFormation, Azure ARM, Docker Compose, or Ansible [`ResourceNode`]s.
fn lower_structured_document(
    doc: &PropVal,
    source: &str,
    root: NodeRef<'_, '_>,
    graph: &mut ResourceGraph,
) {
    // 0. Root-level YAML sequence -> Ansible playbook or task list (`- name: ...`)
    if let Some(items) = doc.as_list() {
        lower_ansible_sequence(items, source, graph);
        return;
    }

    let Some(entries) = doc.as_map() else {
        return;
    };

    // 1. Kubernetes manifest detection (`apiVersion` + `kind`)
    if let (Some(_api_ver), Some(k8s_kind)) = (
        get_prop(entries, "apiVersion").and_then(PropVal::as_str),
        get_prop(entries, "kind").and_then(PropVal::as_str),
    ) {
        if k8s_kind == "List"
            && let Some(items) = get_prop(entries, "items").and_then(PropVal::as_list)
        {
            for item in items {
                lower_structured_document(item, source, root, graph);
            }
            return;
        }
        let name = get_prop(entries, "metadata")
            .and_then(PropVal::as_map)
            .and_then(|m| get_prop(m, "name"))
            .and_then(PropVal::as_str)
            .unwrap_or(k8s_kind)
            .to_string();
        let line = find_token_line(source, &name).unwrap_or(1);
        graph.resources.push(ResourceNode {
            provider: "kubernetes".to_string(),
            kind: k8s_kind.to_string(),
            name,
            properties: entries.to_vec(),
            mutations: Vec::new(),
            mutation_calls: Vec::new(),
            byte_span: node_span(root),
            line,
        });
        return;
    }

    // 2. Azure ARM template detection (`$schema` containing `deploymentTemplate` or
    //    `resources: [ { "type": "Microsoft.*", "properties": {...} } ]`)
    let schema_is_arm = get_prop(entries, "$schema")
        .and_then(PropVal::as_str)
        .is_some_and(|s| s.to_ascii_lowercase().contains("deploymenttemplate"));
    if let Some(arm_list) = get_prop(entries, "resources").and_then(PropVal::as_list) {
        let looks_like_arm = schema_is_arm
            || arm_list.iter().any(|item| {
                item.as_map()
                    .and_then(|m| get_prop(m, "type"))
                    .and_then(PropVal::as_str)
                    .is_some_and(|t| t.to_ascii_lowercase().starts_with("microsoft."))
            });
        if looks_like_arm {
            lower_azure_arm_resources(arm_list, source, graph);
            return;
        }
    }

    // 3. CloudFormation template detection (`Resources` map containing entries with `Type`)
    if let Some(resources_map) = get_prop(entries, "Resources").and_then(PropVal::as_map) {
        for (logical_id, res_val) in resources_map {
            let Some(res_entries) = res_val.as_map() else {
                continue;
            };
            let Some(cfn_type) = get_prop(res_entries, "Type").and_then(PropVal::as_str) else {
                continue;
            };
            let props = get_prop(res_entries, "Properties")
                .and_then(PropVal::as_map)
                .map(|m| m.to_vec())
                .unwrap_or_default();
            let (byte_start, line) =
                find_token_offset_and_line(source, logical_id).unwrap_or((0, 1));
            graph.resources.push(ResourceNode {
                provider: "cloudformation".to_string(),
                kind: cfn_type.to_string(),
                name: logical_id.clone(),
                properties: props,
                mutations: Vec::new(),
                mutation_calls: Vec::new(),
                byte_span: (byte_start, byte_start + logical_id.len()),
                line,
            });
        }
        return;
    }

    // 4. Docker Compose YAML detection (`services: { <name>: { ... } }`)
    if let Some(services_map) = get_prop(entries, "services").and_then(PropVal::as_map)
        && services_map.iter().any(|(_, v)| v.as_map().is_some())
    {
        for (svc_name, svc_val) in services_map {
            let Some(svc_props) = svc_val.as_map() else {
                continue;
            };
            let (byte_start, line) = find_token_offset_and_line(source, svc_name).unwrap_or((0, 1));
            graph.resources.push(ResourceNode {
                provider: "docker-compose".to_string(),
                kind: "docker-compose.service".to_string(),
                name: svc_name.clone(),
                properties: svc_props.to_vec(),
                mutations: Vec::new(),
                mutation_calls: Vec::new(),
                byte_span: (byte_start, byte_start + svc_name.len()),
                line,
            });
        }
        return;
    }

    // 5. GitHub Actions workflow YAML detection (top-level `jobs:` + `on:` or job `steps:`)
    if let Some(jobs_map) = get_prop(entries, "jobs").and_then(PropVal::as_map) {
        let has_on = get_prop(entries, "on").is_some();
        let has_steps = jobs_map.iter().any(|(_, jv)| {
            jv.as_map()
                .and_then(|jm| get_prop(jm, "steps"))
                .and_then(PropVal::as_list)
                .is_some()
        });
        if has_on || has_steps {
            for (job_name, job_val) in jobs_map {
                let Some(job_props) = job_val.as_map() else {
                    continue;
                };
                let Some(steps) = get_prop(job_props, "steps").and_then(PropVal::as_list) else {
                    continue;
                };
                for (step_idx, step_val) in steps.iter().enumerate() {
                    let Some(step_props) = step_val.as_map() else {
                        continue;
                    };
                    let step_name = get_prop(step_props, "name")
                        .and_then(PropVal::as_str)
                        .map(str::to_string)
                        .unwrap_or_else(|| format!("{job_name}.step[{step_idx}]"));
                    let locate_tok = get_prop(step_props, "run")
                        .and_then(PropVal::as_str)
                        .and_then(|s| s.lines().find(|l| !l.trim().is_empty()))
                        .map(str::trim)
                        .or_else(|| get_prop(step_props, "name").and_then(PropVal::as_str))
                        .unwrap_or(job_name.as_str());
                    let (byte_start, line) = find_token_offset_and_line(source, locate_tok)
                        .or_else(|| find_token_offset_and_line(source, job_name))
                        .unwrap_or((0, 1));
                    graph.resources.push(ResourceNode {
                        provider: "github-actions".to_string(),
                        kind: "github-actions.step".to_string(),
                        name: step_name,
                        properties: step_props.to_vec(),
                        mutations: Vec::new(),
                        mutation_calls: Vec::new(),
                        byte_span: (byte_start, byte_start + locate_tok.len()),
                        line,
                    });
                }
            }
        }
    }
}

fn lower_azure_arm_resources(items: &[PropVal], source: &str, graph: &mut ResourceGraph) {
    for item in items {
        let Some(res_entries) = item.as_map() else {
            continue;
        };
        let Some(arm_type) = get_prop(res_entries, "type").and_then(PropVal::as_str) else {
            continue;
        };
        let arm_name = get_prop(res_entries, "name")
            .and_then(PropVal::as_str)
            .unwrap_or(arm_type);
        let props = get_prop(res_entries, "properties")
            .and_then(PropVal::as_map)
            .map(|m| m.to_vec())
            .unwrap_or_default();
        let (byte_start, line) = find_token_offset_and_line(source, arm_name)
            .or_else(|| find_token_offset_and_line(source, arm_type))
            .unwrap_or((0, 1));
        graph.resources.push(ResourceNode {
            provider: "azure-arm".to_string(),
            kind: arm_type.to_string(),
            name: arm_name.to_string(),
            properties: props,
            mutations: Vec::new(),
            mutation_calls: Vec::new(),
            byte_span: (byte_start, byte_start + arm_name.len()),
            line,
        });
        if let Some(children) = get_prop(res_entries, "resources").and_then(PropVal::as_list) {
            lower_azure_arm_resources(children, source, graph);
        }
    }
}

fn lower_ansible_sequence(items: &[PropVal], source: &str, graph: &mut ResourceGraph) {
    for item in items {
        let Some(map) = item.as_map() else {
            continue;
        };
        // Playbook play with `tasks` / `pre_tasks` / `post_tasks` / `handlers`
        let mut had_task_lists = false;
        for list_key in ["tasks", "pre_tasks", "post_tasks", "handlers"] {
            if let Some(sub_tasks) = get_prop(map, list_key).and_then(PropVal::as_list) {
                had_task_lists = true;
                lower_ansible_sequence(sub_tasks, source, graph);
            }
        }
        // Task block with `block` / `rescue` / `always`
        for list_key in ["block", "rescue", "always"] {
            if let Some(sub_tasks) = get_prop(map, list_key).and_then(PropVal::as_list) {
                had_task_lists = true;
                lower_ansible_sequence(sub_tasks, source, graph);
            }
        }
        if had_task_lists {
            continue;
        }

        // Direct Ansible task entry: `- name: ... \n  <module>: { ... }`
        let task_name = get_prop(map, "name")
            .and_then(PropVal::as_str)
            .unwrap_or("ansible-task");
        for (k, v) in map {
            if is_ansible_meta_key(k) {
                continue;
            }
            let props = match v {
                PropVal::Map(m) => m.clone(),
                other => vec![("_raw".to_string(), other.clone())],
            };
            let (byte_start, line) = find_token_offset_and_line(source, task_name)
                .or_else(|| find_token_offset_and_line(source, k))
                .unwrap_or((0, 1));
            graph.resources.push(ResourceNode {
                provider: "ansible".to_string(),
                kind: k.clone(),
                name: task_name.to_string(),
                properties: props,
                mutations: Vec::new(),
                mutation_calls: Vec::new(),
                byte_span: (byte_start, byte_start + task_name.len()),
                line,
            });
        }
    }
}

fn is_ansible_meta_key(key: &str) -> bool {
    matches!(
        canon_key(key).as_str(),
        "name"
            | "hosts"
            | "gatherfacts"
            | "roles"
            | "vars"
            | "varsfiles"
            | "when"
            | "register"
            | "tags"
            | "become"
            | "becomeuser"
            | "becomemethod"
            | "ignoreerrors"
            | "changedwhen"
            | "failedwhen"
            | "loop"
            | "loopcontrol"
            | "withitems"
            | "withdict"
            | "notify"
            | "delegateto"
            | "runonce"
            | "environment"
            | "nolog"
            | "retries"
            | "delay"
            | "until"
            | "checkmode"
            | "diff"
            | "connection"
            | "strategy"
            | "collections"
    )
}

fn find_token_line(source: &str, token: &str) -> Option<usize> {
    find_token_offset_and_line(source, token).map(|(_, line)| line)
}

fn find_token_offset_and_line(source: &str, token: &str) -> Option<(usize, usize)> {
    if token.is_empty() {
        return None;
    }
    let idx = source.find(token)?;
    Some((idx, line_for_byte(source, idx)))
}
