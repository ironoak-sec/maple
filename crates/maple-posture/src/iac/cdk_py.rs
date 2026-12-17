//! Lowerer 2: Imperative AWS CDK v2 (Python).

use ironoak::{NodeRef, Tree};

use super::cdk_common::{
    CdkLowerCtx, infer_kind_from_mutator, is_known_cdk_mutator, is_simple_ident,
    is_tracked_cdk_construct, split_method_call,
};
use super::helpers::{canon_key, node_line, node_span, node_text, split_top_level, unquote};
use super::{MutationCall, PropVal, ResourceGraph, ResourceNode};

// =============================================================================
// Lowerer 2: Imperative AWS CDK v2 (Python)
// =============================================================================

fn is_cdk_py_source(source: &str) -> bool {
    source.contains("aws_cdk")
}

pub(super) fn lower_cdk_py(tree: &Tree<'_>, source: &str, graph: &mut ResourceGraph) {
    if !is_cdk_py_source(source) {
        return;
    }
    let mut ctx = CdkLowerCtx::new();
    collect_py_imports(tree.root(), &mut ctx);
    walk_py_node(tree.root(), &mut ctx, graph, None);
}

fn collect_py_imports(node: NodeRef<'_, '_>, ctx: &mut CdkLowerCtx) {
    let mut stack = vec![node];
    while let Some(cur) = stack.pop() {
        if cur.kind() == "simple_statement" {
            let txt = node_text(cur).trim();
            if let Some(rest) = txt.strip_prefix("from ")
                && let Some((module_part, names_part)) = rest.split_once(" import ")
            {
                let mod_name = module_part.trim();
                let inner = names_part
                    .trim()
                    .trim_start_matches('(')
                    .trim_end_matches(')');
                if mod_name == "aws_cdk" {
                    // `from aws_cdk import aws_s3 as s3, aws_ec2 as ec2, SecretValue`
                    for item in inner.split(',') {
                        let p = item.trim();
                        if let Some((orig, alias)) = p.split_once(" as ") {
                            let clean_mod = orig.trim().strip_prefix("aws_").unwrap_or(orig.trim());
                            ctx.alias_to_module
                                .insert(alias.trim().to_string(), clean_mod.to_string());
                        } else if !p.is_empty() {
                            let clean_mod = p.strip_prefix("aws_").unwrap_or(p);
                            if p.starts_with("aws_") {
                                ctx.alias_to_module
                                    .insert(p.to_string(), clean_mod.to_string());
                            } else {
                                ctx.alias_to_module.insert(p.to_string(), "cdk".to_string());
                            }
                        }
                    }
                } else if let Some(sub) = mod_name.strip_prefix("aws_cdk.aws_") {
                    let short = sub.split('.').next().unwrap_or(sub);
                    for item in inner.split(',') {
                        let p = item.trim();
                        if let Some((orig, alias)) = p.split_once(" as ") {
                            ctx.alias_to_module.insert(
                                alias.trim().to_string(),
                                format!("{short}.{}", orig.trim()),
                            );
                        } else if !p.is_empty() {
                            ctx.alias_to_module.insert(p.to_string(), short.to_string());
                        }
                    }
                }
            } else if let Some(rest) = txt.strip_prefix("import ") {
                for item in rest.split(',') {
                    let p = item.trim();
                    if let Some((orig, alias)) = p.split_once(" as ")
                        && let Some(sub) = orig.trim().strip_prefix("aws_cdk.aws_")
                    {
                        ctx.alias_to_module
                            .insert(alias.trim().to_string(), sub.to_string());
                    }
                }
            }
            continue;
        }
        let mut kids: Vec<_> = cur.children().collect();
        kids.reverse();
        stack.extend(kids);
    }
}

fn walk_py_node(
    node: NodeRef<'_, '_>,
    ctx: &mut CdkLowerCtx,
    graph: &mut ResourceGraph,
    binding_var: Option<&str>,
) {
    let kind = node.kind();

    // 1. Python assignment: `ssl = False` or `sg = ec2.SecurityGroup(...)`
    if kind == "assignment" || kind == "annotated_assignment" {
        let kids: Vec<_> = node.children().collect();
        if let Some(eq_pos) = kids.iter().position(|c| c.kind() == "=")
            && eq_pos > 0
            && eq_pos + 1 < kids.len()
        {
            let lhs = node_text(kids[0]).trim();
            let vname = lhs.strip_prefix("self.").unwrap_or(lhs).to_string();
            let rhs = kids[eq_pos + 1];
            let val = eval_py_expr(rhs, ctx);
            ctx.env.insert(vname.clone(), val);
            walk_py_node(rhs, ctx, graph, Some(&vname));
            return;
        }
    }

    // 2. Python call expression (`postfix` / `stmt_postfix` ending with `(` ... `)`)
    if matches!(kind, "postfix" | "stmt_postfix" | "call_postfix")
        && let Some((callee_node, args_opt)) = py_as_call(node)
    {
        handle_py_call(node, callee_node, args_opt, ctx, graph, binding_var);
        return;
    }

    for child in node.children() {
        walk_py_node(child, ctx, graph, binding_var);
    }
}

fn py_as_call<'t, 'g>(node: NodeRef<'t, 'g>) -> Option<(NodeRef<'t, 'g>, Option<NodeRef<'t, 'g>>)> {
    let kids: Vec<_> = node.children().collect();
    if kids.len() >= 3 && kids.last().is_some_and(|c| c.kind() == ")") {
        let lp_idx = kids.iter().rposition(|c| c.kind() == "(")?;
        if lp_idx >= 1 {
            let callee = kids[0];
            let args_opt = if lp_idx + 1 < kids.len() - 1 {
                Some(kids[lp_idx + 1])
            } else {
                None
            };
            return Some((callee, args_opt));
        }
    }
    None
}

fn collect_py_args<'t, 'g>(
    args_opt: Option<NodeRef<'t, 'g>>,
) -> (Vec<NodeRef<'t, 'g>>, Vec<(String, NodeRef<'t, 'g>)>) {
    let mut positional = Vec::new();
    let mut keyword = Vec::new();
    let Some(args_node) = args_opt else {
        return (positional, keyword);
    };
    let mut stack = vec![args_node];
    while let Some(cur) = stack.pop() {
        if cur.kind() == "argument" {
            let kids: Vec<_> = cur.children().collect();
            if let Some(eq_idx) = kids.iter().position(|c| c.kind() == "=")
                && eq_idx > 0
                && eq_idx + 1 < kids.len()
            {
                let k = node_text(kids[0]).trim().to_string();
                keyword.push((k, kids[eq_idx + 1]));
            } else {
                positional.push(cur);
            }
            continue;
        }
        if cur.id() != args_node.id()
            && matches!(cur.kind(), "postfix" | "stmt_postfix" | "call_postfix")
        {
            continue;
        }
        let mut kids: Vec<_> = cur.children().collect();
        kids.reverse();
        stack.extend(kids);
    }
    (positional, keyword)
}

fn handle_py_call(
    node: NodeRef<'_, '_>,
    callee_node: NodeRef<'_, '_>,
    args_opt: Option<NodeRef<'_, '_>>,
    ctx: &mut CdkLowerCtx,
    graph: &mut ResourceGraph,
    binding_var: Option<&str>,
) {
    let callee_text = node_text(callee_node).trim();
    let (pos_nodes, kw_nodes) = collect_py_args(args_opt);

    let pos_vals: Vec<PropVal> = pos_nodes.iter().map(|&n| eval_py_expr(n, ctx)).collect();
    let kw_vals: Vec<(String, PropVal)> = kw_nodes
        .iter()
        .map(|(k, n)| (k.clone(), eval_py_expr(*n, ctx)))
        .collect();

    // Walk nested calls inside arguments (e.g., `SecretValue.unsafe_plain_text(...)`, `iam.PolicyStatement(...)`)
    walk_py_node(callee_node, ctx, graph, None);
    for &p in &pos_nodes {
        walk_py_node(p, ctx, graph, None);
    }
    for (_, v) in &kw_nodes {
        walk_py_node(*v, ctx, graph, None);
    }

    let callee_canon = canon_key(callee_text);

    // Static secret / managed policy factories
    if callee_canon.ends_with("unsafeplaintext")
        || (callee_canon.contains("secretvalue") && callee_canon.ends_with("plaintext"))
    {
        let mut props = Vec::new();
        if let Some(first) = pos_vals.first() {
            props.push(("value".to_string(), first.clone()));
        }
        graph.resources.push(ResourceNode {
            provider: "aws-cdk".to_string(),
            kind: "cdk.SecretValue.unsafePlainText".to_string(),
            name: binding_var.unwrap_or("SecretValue").to_string(),
            properties: props,
            mutations: Vec::new(),
            mutation_calls: Vec::new(),
            byte_span: node_span(node),
            line: node_line(node),
        });
        return;
    }

    if callee_canon.ends_with("fromawsmanagedpolicyname") {
        let mut props = Vec::new();
        if let Some(first) = pos_vals.first() {
            props.push(("managedPolicyName".to_string(), first.clone()));
        }
        graph.resources.push(ResourceNode {
            provider: "aws-cdk".to_string(),
            kind: "iam.ManagedPolicy".to_string(),
            name: binding_var.unwrap_or("ManagedPolicy").to_string(),
            properties: props,
            mutations: Vec::new(),
            mutation_calls: Vec::new(),
            byte_span: node_span(node),
            line: node_line(node),
        });
        return;
    }

    // Check if it is a CDK construct instantiation
    let normalized_kind = ctx.normalize_construct_kind(callee_text);
    if is_tracked_cdk_construct(&normalized_kind) {
        let construct_id = pos_vals
            .get(1)
            .and_then(PropVal::as_str)
            .map(str::to_string)
            .or_else(|| binding_var.map(str::to_string))
            .unwrap_or_else(|| normalized_kind.clone());
        let idx = graph.resources.len();
        graph.resources.push(ResourceNode {
            provider: "aws-cdk".to_string(),
            kind: normalized_kind,
            name: construct_id,
            properties: kw_vals,
            mutations: Vec::new(),
            mutation_calls: Vec::new(),
            byte_span: node_span(node),
            line: node_line(node),
        });
        if let Some(v) = binding_var {
            ctx.var_to_resource.insert(v.to_string(), idx);
        }
        return;
    }

    // Check if it is a mutator call on a tracked construct variable
    if let Some((raw_recv, method)) = split_method_call(callee_text) {
        let recv_key = raw_recv
            .trim()
            .strip_prefix("self.")
            .unwrap_or(raw_recv.trim());
        let mut arg_summaries: Vec<String> =
            pos_vals.iter().map(PropVal::to_summary_string).collect();
        for (k, v) in &kw_vals {
            arg_summaries.push(format!("{k}={}", v.to_summary_string()));
        }
        let summary = format!("{method}({})", arg_summaries.join(", "));
        let mcall = MutationCall {
            method: method.to_string(),
            args: pos_vals,
            kwargs: kw_vals,
            raw_text: node_text(node).trim().to_string(),
            byte_span: node_span(node),
            line: node_line(node),
        };

        if let Some(&res_idx) = ctx.var_to_resource.get(recv_key) {
            graph.resources[res_idx].mutations.push(summary);
            graph.resources[res_idx].mutation_calls.push(mcall);
            return;
        }

        if is_known_cdk_mutator(method) {
            let synthetic_kind = infer_kind_from_mutator(method);
            let idx = graph.resources.len();
            graph.resources.push(ResourceNode {
                provider: "aws-cdk".to_string(),
                kind: synthetic_kind.to_string(),
                name: recv_key.to_string(),
                properties: Vec::new(),
                mutations: vec![summary],
                mutation_calls: vec![mcall],
                byte_span: node_span(node),
                line: node_line(node),
            });
            if let Some(v) = binding_var {
                ctx.var_to_resource.insert(v.to_string(), idx);
            }
        }
    }
}

fn eval_py_expr(node: NodeRef<'_, '_>, ctx: &CdkLowerCtx) -> PropVal {
    let mut cur = node;
    loop {
        let kids: Vec<_> = cur.children().collect();
        if kids.len() == 1 {
            cur = kids[0];
        } else if kids.len() == 3 && kids[0].kind() == "(" && kids[2].kind() == ")" {
            cur = kids[1];
        } else {
            break;
        }
    }

    let text = node_text(cur).trim();
    match text {
        "True" => return PropVal::Bool(true),
        "False" => return PropVal::Bool(false),
        "None" => return PropVal::Null,
        _ => {}
    }
    if let Ok(n) = text.parse::<i64>() {
        return PropVal::Int(n);
    }
    if (text.starts_with('"') && text.ends_with('"') && text.len() >= 2)
        || (text.starts_with('\'') && text.ends_with('\'') && text.len() >= 2)
    {
        return PropVal::Str(unquote(text));
    }

    // Python dict literal `{ "K": "V" }`
    if text.starts_with('{') && text.ends_with('}') {
        let mut map = Vec::new();
        let mut stack = vec![cur];
        while let Some(n) = stack.pop() {
            if n.kind() == "dict_entry" {
                let kids: Vec<_> = n.children().collect();
                if let Some(colon) = kids.iter().position(|c| c.kind() == ":")
                    && colon > 0
                    && colon + 1 < kids.len()
                {
                    let k = unquote(node_text(kids[0]).trim());
                    let v = eval_py_expr(kids[colon + 1], ctx);
                    map.push((k, v));
                }
                continue;
            }
            let mut kids: Vec<_> = n.children().collect();
            kids.reverse();
            stack.extend(kids);
        }
        return PropVal::Map(map);
    }

    // Python list literal `[ ... ]`
    if text.starts_with('[') && text.ends_with(']') {
        let mut items = Vec::new();
        let mut stack = vec![cur];
        while let Some(n) = stack.pop() {
            if n.kind() == "list_item" {
                items.push(eval_py_expr(n, ctx));
                continue;
            }
            if n.id() != cur.id() {
                let nt = node_text(n).trim();
                if (nt.starts_with('[') && nt.ends_with(']'))
                    || (nt.starts_with('{') && nt.ends_with('}'))
                    || py_as_call(n).is_some()
                {
                    continue;
                }
            }
            let mut kids: Vec<_> = n.children().collect();
            kids.reverse();
            stack.extend(kids);
        }
        if !items.is_empty() {
            return PropVal::List(items);
        }
        let inner = text[1..text.len() - 1].trim();
        if !inner.is_empty() {
            for elem in split_top_level(inner, ',') {
                let e = elem.trim();
                if e.is_empty() {
                    continue;
                }
                if (e.starts_with('"') && e.ends_with('"'))
                    || (e.starts_with('\'') && e.ends_with('\''))
                {
                    items.push(PropVal::Str(unquote(e)));
                } else if is_simple_ident(e)
                    && let Some(resolved) = ctx.env.get(e)
                {
                    items.push(resolved.clone());
                } else {
                    items.push(PropVal::Ident(e.to_string()));
                }
            }
        }
        return PropVal::List(items);
    }

    // Local variable resolution
    if is_simple_ident(text)
        && let Some(resolved) = ctx.env.get(text)
    {
        return resolved.clone();
    }

    // Resolve nested helper calls in Python expressions:
    // - Keyword-arg helper calls like `codebuild.BuildEnvironment(privileged=True)`,
    //   `cognito.PasswordPolicy(require_symbols=False)`, `s3.BlockPublicAccess(...)`,
    //   `opensearch.EncryptionAtRestOptions(enabled=False)`, and
    //   `ec2.BlockDeviceVolume.ebs(20, encrypted=False)` lower into a structured
    //   `PropVal::Map` (with `"__callee__"` preserved) matching TypeScript object literals.
    // - Pure positional calls like `ec2.Port.tcp(port_var)` lower to `PropVal::Ident`.
    if let Some((callee, args_opt)) = py_as_call(cur) {
        let callee_str = node_text(callee).trim();
        let (pos, kw) = collect_py_args(args_opt);
        if !kw.is_empty() {
            let mut entries = vec![(
                "__callee__".to_string(),
                PropVal::Ident(callee_str.to_string()),
            )];
            if !pos.is_empty() {
                let pos_vals: Vec<PropVal> = pos.iter().map(|&n| eval_py_expr(n, ctx)).collect();
                entries.push(("__args__".to_string(), PropVal::List(pos_vals)));
            }
            for (k, v) in &kw {
                entries.push((k.clone(), eval_py_expr(*v, ctx)));
            }
            return PropVal::Map(entries);
        }
        if !pos.is_empty() {
            let parts: Vec<String> = pos
                .iter()
                .map(|&n| eval_py_expr(n, ctx).to_summary_string())
                .collect();
            return PropVal::Ident(format!("{callee_str}({})", parts.join(", ")));
        }
    }

    PropVal::Ident(text.to_string())
}
