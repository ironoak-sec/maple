//! Lowerer 1: Imperative AWS CDK v2 (TypeScript / JavaScript).

use ironoak::{NodeRef, Tree};

use super::cdk_common::{
    CdkLowerCtx, extract_cdk_construct_name_and_props, infer_kind_from_mutator,
    is_known_cdk_mutator, is_simple_ident, is_tracked_cdk_construct, split_method_call,
};
use super::helpers::{canon_key, node_line, node_span, node_text, unquote};
use super::{MutationCall, PropVal, ResourceGraph, ResourceNode};

// =============================================================================
// Lowerer 1: Imperative AWS CDK v2 (TypeScript / JavaScript)
// =============================================================================

fn is_cdk_ts_source(source: &str) -> bool {
    source.contains("aws-cdk-lib") || source.contains("@aws-cdk/") || source.contains("aws-cdk/")
}

pub(super) fn lower_cdk_ts(tree: &Tree<'_>, source: &str, graph: &mut ResourceGraph) {
    if !is_cdk_ts_source(source) {
        return;
    }
    let mut ctx = CdkLowerCtx::new();
    collect_ts_imports(tree.root(), &mut ctx);
    walk_ts_node(tree.root(), &mut ctx, graph, None);
}

fn collect_ts_imports(node: NodeRef<'_, '_>, ctx: &mut CdkLowerCtx) {
    let mut stack = vec![node];
    while let Some(cur) = stack.pop() {
        if cur.kind() == "variable_declarator" {
            let txt = node_text(cur);
            if txt.contains("require(")
                && let Some(module) = extract_cdk_module_from_import_text(txt)
                && let Some((lhs, _)) = txt.split_once('=')
            {
                let lhs_trim = lhs.trim();
                if is_simple_ident(lhs_trim) {
                    ctx.alias_to_module.insert(lhs_trim.to_string(), module);
                } else if lhs_trim.starts_with('{') && lhs_trim.ends_with('}') {
                    let inner = &lhs_trim[1..lhs_trim.len() - 1];
                    for part in inner.split(',') {
                        let p = part.trim();
                        if let Some((orig, alias)) = p.split_once(':') {
                            ctx.alias_to_module.insert(
                                alias.trim().to_string(),
                                format!("{module}.{}", orig.trim()),
                            );
                        } else if !p.is_empty() {
                            ctx.alias_to_module.insert(p.to_string(), module.clone());
                        }
                    }
                }
            }
        }
        if cur.kind() == "import_declaration" {
            let txt = node_text(cur);
            if let Some(module) = extract_cdk_module_from_import_text(txt) {
                // `import * as s3 from 'aws-cdk-lib/aws-s3'`
                if let Some(after_as) = txt.split(" as ").nth(1) {
                    let alias = after_as
                        .split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
                        .next()
                        .unwrap_or("");
                    if !alias.is_empty() {
                        ctx.alias_to_module
                            .insert(alias.to_string(), module.clone());
                    }
                }
                // `import { Bucket, BlockPublicAccess } from 'aws-cdk-lib/aws-s3'`
                if let Some(brace_start) = txt.find('{')
                    && let Some(brace_end) = txt[brace_start + 1..].find('}')
                {
                    let inner = &txt[brace_start + 1..brace_start + 1 + brace_end];
                    for part in inner.split(',') {
                        let p = part.trim();
                        if p.is_empty() {
                            continue;
                        }
                        if let Some((orig, alias)) = p.split_once(" as ") {
                            ctx.alias_to_module.insert(
                                alias.trim().to_string(),
                                format!("{module}.{}", orig.trim()),
                            );
                        } else if module == "cdk" {
                            // `import { aws_s3 as s3, SecretValue } from 'aws-cdk-lib'`
                            ctx.alias_to_module.insert(p.to_string(), module.clone());
                        } else {
                            ctx.alias_to_module.insert(p.to_string(), module.clone());
                        }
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

fn extract_cdk_module_from_import_text(txt: &str) -> Option<String> {
    // Find quoted module specifier
    for quote in ['\'', '"'] {
        if let Some(idx) = txt.rfind(quote)
            && let Some(start) = txt[..idx].rfind(quote)
        {
            let spec = &txt[start + 1..idx];
            if let Some(rest) = spec.strip_prefix("aws-cdk-lib/aws-") {
                return Some(rest.split('/').next().unwrap_or(rest).to_string());
            }
            if let Some(rest) = spec.strip_prefix("@aws-cdk/aws-") {
                return Some(rest.split('/').next().unwrap_or(rest).to_string());
            }
            if spec == "aws-cdk-lib" || spec == "@aws-cdk/core" {
                return Some("cdk".to_string());
            }
        }
    }
    None
}

fn walk_ts_node(
    node: NodeRef<'_, '_>,
    ctx: &mut CdkLowerCtx,
    graph: &mut ResourceGraph,
    binding_var: Option<&str>,
) {
    let kind = node.kind();

    // 1. Variable declaration: `const x = <expr>`
    if kind == "variable_declarator" {
        let mut var_name: Option<String> = None;
        let mut init_node: Option<NodeRef<'_, '_>> = None;
        let mut saw_eq = false;
        for child in node.children() {
            let ck = child.kind();
            if var_name.is_none()
                && matches!(
                    ck,
                    "identifier_token" | "identifier_name" | "binding_pattern" | "identifier"
                )
            {
                let t = node_text(child).trim();
                if is_simple_ident(t) {
                    var_name = Some(t.to_string());
                }
            } else if ck == "=" {
                saw_eq = true;
            } else if saw_eq {
                init_node = Some(child);
                break;
            } else if ck == "optional_initializer" {
                for ic in child.children() {
                    if ic.kind() != "=" {
                        init_node = Some(ic);
                        break;
                    }
                }
            }
        }
        if let (Some(vname), Some(rhs)) = (var_name, init_node) {
            let val = eval_ts_expr(rhs, ctx);
            ctx.env.insert(vname.clone(), val);
            walk_ts_node(rhs, ctx, graph, Some(&vname));
            return;
        }
    }

    // 2. Assignment expression: `this.sg = new ...` or `x = false`
    if kind == "assignment_expression" || kind == "statement_assignment" {
        let kids: Vec<_> = node.children().collect();
        if let Some(eq_pos) = kids.iter().position(|c| c.kind() == "=")
            && eq_pos > 0
            && eq_pos + 1 < kids.len()
        {
            let lhs = node_text(kids[0]).trim();
            let vname = lhs.strip_prefix("this.").unwrap_or(lhs).to_string();
            let rhs = kids[eq_pos + 1];
            let val = eval_ts_expr(rhs, ctx);
            ctx.env.insert(vname.clone(), val);
            walk_ts_node(rhs, ctx, graph, Some(&vname));
            return;
        }
    }

    // 3. `new Construct(scope, id, props)` expression
    if let Some((ctor_name, args_node)) = ts_as_new_expression(node) {
        let normalized_kind = ctx.normalize_construct_kind(&ctor_name);
        let arg_nodes = collect_ts_args(args_node);
        let evaluated_args: Vec<PropVal> =
            arg_nodes.iter().map(|&a| eval_ts_expr(a, ctx)).collect();

        // Also walk inside arguments to capture nested constructs (e.g., `new iam.PolicyStatement`
        // or `SecretValue.unsafePlainText` inside construct properties).
        for &a in &arg_nodes {
            walk_ts_node(a, ctx, graph, None);
        }

        if is_tracked_cdk_construct(&normalized_kind) {
            let (name, props) = extract_cdk_construct_name_and_props(
                &normalized_kind,
                &evaluated_args,
                binding_var,
            );
            let idx = graph.resources.len();
            graph.resources.push(ResourceNode {
                provider: "aws-cdk".to_string(),
                kind: normalized_kind,
                name,
                properties: props,
                mutations: Vec::new(),
                mutation_calls: Vec::new(),
                byte_span: node_span(node),
                line: node_line(node),
            });
            if let Some(v) = binding_var {
                ctx.var_to_resource.insert(v.to_string(), idx);
            }
        }
        return;
    }

    // 4. Call expressions: mutators (`sg.addIngressRule(...)`) & static factories (`SecretValue.unsafePlainText(...)`, `ManagedPolicy.fromAwsManagedPolicyName(...)`)
    if (kind == "call_expression" || kind == "statement_call_expression")
        && handle_ts_call(node, ctx, graph, binding_var)
    {
        return;
    }

    for child in node.children() {
        walk_ts_node(child, ctx, graph, binding_var);
    }
}

fn ts_as_new_expression<'t, 'g>(node: NodeRef<'t, 'g>) -> Option<(String, NodeRef<'t, 'g>)> {
    let kids: Vec<_> = node.children().collect();
    if kids.len() >= 3 && kids[0].kind() == "new" {
        let ctor_text = node_text(kids[1]).trim().to_string();
        let args_node = kids
            .iter()
            .rev()
            .find(|c| c.kind() == "arguments" || node_text(**c).trim_start().starts_with('('))?;
        return Some((ctor_text, *args_node));
    }
    None
}

fn handle_ts_call(
    node: NodeRef<'_, '_>,
    ctx: &mut CdkLowerCtx,
    graph: &mut ResourceGraph,
    binding_var: Option<&str>,
) -> bool {
    let kids: Vec<_> = node.children().collect();
    if kids.len() < 2 {
        return false;
    }
    let callee_node = kids[0];
    let args_node = *kids.last().expect("kids.len() >= 2");
    let callee_text = node_text(callee_node).trim();
    let arg_nodes = collect_ts_args(args_node);
    let evaluated_args: Vec<PropVal> = arg_nodes.iter().map(|&a| eval_ts_expr(a, ctx)).collect();

    // First walk receiver and arguments so nested constructs / chained calls are captured.
    walk_ts_node(callee_node, ctx, graph, None);
    for &a in &arg_nodes {
        walk_ts_node(a, ctx, graph, None);
    }

    // Check static CDK factories: SecretValue.unsafePlainText / ManagedPolicy.fromAwsManagedPolicyName
    let callee_canon = canon_key(callee_text);
    if callee_canon.ends_with("unsafeplaintext")
        || (callee_canon.contains("secretvalue") && callee_canon.ends_with("plaintext"))
    {
        let mut props = Vec::new();
        if let Some(first) = evaluated_args.first() {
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
        return true;
    }

    if callee_canon.ends_with("fromawsmanagedpolicyname") {
        let mut props = Vec::new();
        if let Some(first) = evaluated_args.first() {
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
        return true;
    }

    // Check method call: `<recv>.<method>(...)`
    if let Some((raw_recv, method)) = split_method_call(callee_text) {
        let recv_key = raw_recv
            .trim()
            .strip_prefix("this.")
            .unwrap_or(raw_recv.trim());
        let summary = format!(
            "{method}({})",
            evaluated_args
                .iter()
                .map(PropVal::to_summary_string)
                .collect::<Vec<_>>()
                .join(", ")
        );
        let mcall = MutationCall {
            method: method.to_string(),
            args: evaluated_args,
            kwargs: Vec::new(),
            raw_text: node_text(node).trim().to_string(),
            byte_span: node_span(node),
            line: node_line(node),
        };

        if let Some(&res_idx) = ctx.var_to_resource.get(recv_key) {
            graph.resources[res_idx].mutations.push(summary);
            graph.resources[res_idx].mutation_calls.push(mcall);
            return true;
        }

        // Also handle direct mutators called on chained receivers (e.g., `api.root.addMethod('GET')`).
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
            return true;
        }
    }

    true
}

fn collect_ts_args<'t, 'g>(args_node: NodeRef<'t, 'g>) -> Vec<NodeRef<'t, 'g>> {
    let mut out = Vec::new();
    let mut stack = vec![args_node];
    while let Some(cur) = stack.pop() {
        if cur.kind() == "argument" {
            out.push(cur);
            continue;
        }
        // Don't descend into nested calls/objects/arrays when collecting top-level arguments.
        if cur.id() != args_node.id()
            && matches!(
                cur.kind(),
                "call_expression"
                    | "statement_call_expression"
                    | "object_literal"
                    | "candidate_object"
                    | "noncandidate_object"
                    | "candidate_array"
                    | "noncandidate_array"
            )
        {
            continue;
        }
        let mut kids: Vec<_> = cur.children().collect();
        kids.reverse();
        stack.extend(kids);
    }
    out
}

fn eval_ts_expr(node: NodeRef<'_, '_>, ctx: &CdkLowerCtx) -> PropVal {
    // Unwrap single-child wrappers like `argument`, `expression`, `parenthesized`, etc.
    let mut cur = node;
    loop {
        let kind = cur.kind();
        if matches!(
            kind,
            "object_literal"
                | "candidate_object"
                | "noncandidate_object"
                | "candidate_array"
                | "noncandidate_array"
                | "string"
                | "template_string"
                | "number"
                | "true"
                | "false"
                | "null"
                | "identifier_token"
        ) {
            break;
        }
        let kids: Vec<_> = cur.children().collect();
        if kids.len() == 1 {
            cur = kids[0];
        } else if kids.len() == 3 && kids[0].kind() == "(" && kids[2].kind() == ")" {
            cur = kids[1];
        } else {
            break;
        }
    }

    let kind = cur.kind();
    let text = node_text(cur).trim();

    match kind {
        "true" => return PropVal::Bool(true),
        "false" => return PropVal::Bool(false),
        "null" => return PropVal::Null,
        "number" => {
            if let Ok(n) = text.parse::<i64>() {
                return PropVal::Int(n);
            }
            return PropVal::Ident(text.to_string());
        }
        "string" | "template_string" => return PropVal::Str(unquote(text)),
        "object_literal" | "candidate_object" | "noncandidate_object" => {
            return PropVal::Map(eval_ts_object(cur, ctx));
        }
        "candidate_array" | "noncandidate_array" => {
            return PropVal::List(eval_ts_array(cur, ctx));
        }
        _ => {}
    }

    // Fallback literals / identifiers by text
    match text {
        "true" => return PropVal::Bool(true),
        "false" => return PropVal::Bool(false),
        "null" | "undefined" => return PropVal::Null,
        _ => {}
    }
    if let Ok(n) = text.parse::<i64>() {
        return PropVal::Int(n);
    }
    if (text.starts_with('"') && text.ends_with('"') && text.len() >= 2)
        || (text.starts_with('\'') && text.ends_with('\'') && text.len() >= 2)
        || (text.starts_with('`') && text.ends_with('`') && text.len() >= 2)
    {
        return PropVal::Str(unquote(text));
    }
    // Check local variable binding resolution!
    if is_simple_ident(text)
        && let Some(resolved) = ctx.env.get(text)
    {
        return resolved.clone();
    }
    // Check if it's a `new Helper({ ... })` expression (e.g., `new s3.BlockPublicAccess({ ... })`)
    if let Some((ctor_name, args_node)) = ts_as_new_expression(cur) {
        let arg_nodes = collect_ts_args(args_node);
        let eval_args: Vec<PropVal> = arg_nodes.iter().map(|&a| eval_ts_expr(a, ctx)).collect();
        if eval_args.iter().any(|a| matches!(a, PropVal::Map(_))) {
            let mut entries = vec![("__callee__".to_string(), PropVal::Ident(ctor_name))];
            for arg in eval_args {
                if let PropVal::Map(m) = arg {
                    entries.extend(m);
                }
            }
            return PropVal::Map(entries);
        }
    }

    // Check if it's a call expression with arguments (e.g., `ec2.Port.tcp(portVar)` or
    // `ec2.BlockDeviceVolume.ebs(20, { encrypted: false })`).
    if (kind == "call_expression" || kind == "statement_call_expression")
        && let Some(first) = cur.children().next()
        && let Some(last) = cur.children().last()
    {
        let callee = node_text(first).trim();
        let arg_nodes = collect_ts_args(last);
        if !arg_nodes.is_empty() {
            let eval_args: Vec<PropVal> = arg_nodes.iter().map(|&a| eval_ts_expr(a, ctx)).collect();
            if eval_args.iter().any(|a| matches!(a, PropVal::Map(_))) {
                let mut entries =
                    vec![("__callee__".to_string(), PropVal::Ident(callee.to_string()))];
                let mut positional = Vec::new();
                for arg in eval_args {
                    if let PropVal::Map(m) = arg {
                        entries.extend(m);
                    } else {
                        positional.push(arg);
                    }
                }
                if !positional.is_empty() {
                    entries.push(("__args__".to_string(), PropVal::List(positional)));
                }
                return PropVal::Map(entries);
            }
            let resolved_args: Vec<String> =
                eval_args.iter().map(PropVal::to_summary_string).collect();
            return PropVal::Ident(format!("{callee}({})", resolved_args.join(", ")));
        }
    }

    PropVal::Ident(text.to_string())
}

fn eval_ts_object(obj_node: NodeRef<'_, '_>, ctx: &CdkLowerCtx) -> Vec<(String, PropVal)> {
    // Unwrap `object_literal` -> `noncandidate_object` / `candidate_object`
    let mut root_obj = obj_node;
    if root_obj.kind() == "object_literal" {
        let kids: Vec<_> = root_obj.children().collect();
        if kids.len() == 1 && matches!(kids[0].kind(), "candidate_object" | "noncandidate_object") {
            root_obj = kids[0];
        }
    }

    let mut entries = Vec::new();
    let mut stack = vec![root_obj];
    while let Some(cur) = stack.pop() {
        match cur.kind() {
            "nonshorthand_property" => {
                let kids: Vec<_> = cur.children().collect();
                if let Some(colon) = kids.iter().position(|c| c.kind() == ":")
                    && colon > 0
                    && colon + 1 < kids.len()
                {
                    let key = unquote(node_text(kids[0]).trim());
                    let val = eval_ts_expr(kids[colon + 1], ctx);
                    entries.push((key, val));
                    continue;
                }
            }
            "shorthand_property" => {
                let key = node_text(cur).trim().to_string();
                let val = ctx
                    .env
                    .get(&key)
                    .cloned()
                    .unwrap_or_else(|| PropVal::Ident(key.clone()));
                entries.push((key, val));
                continue;
            }
            // Don't descend into nested object literals (evaluated recursively via `eval_ts_expr`).
            "object_literal" | "candidate_object" | "noncandidate_object"
                if cur.id() != root_obj.id() =>
            {
                continue;
            }
            _ => {}
        }
        let mut kids: Vec<_> = cur.children().collect();
        kids.reverse();
        stack.extend(kids);
    }
    entries
}

fn eval_ts_array(arr_node: NodeRef<'_, '_>, ctx: &CdkLowerCtx) -> Vec<PropVal> {
    let mut items = Vec::new();
    let mut stack = vec![arr_node];
    while let Some(cur) = stack.pop() {
        if cur.id() != arr_node.id() {
            match cur.kind() {
                "array_value_expression"
                | "array_identifier_expression"
                | "object_candidate_expression"
                | "spread_element" => {
                    items.push(eval_ts_expr(cur, ctx));
                    continue;
                }
                "candidate_array" | "noncandidate_array" => {
                    items.push(PropVal::List(eval_ts_array(cur, ctx)));
                    continue;
                }
                "object_literal" | "candidate_object" | "noncandidate_object" => {
                    items.push(PropVal::Map(eval_ts_object(cur, ctx)));
                    continue;
                }
                "string" | "template_string" | "number" | "true" | "false" | "null" => {
                    items.push(eval_ts_expr(cur, ctx));
                    continue;
                }
                _ => {}
            }
        }
        let mut kids: Vec<_> = cur.children().collect();
        kids.reverse();
        stack.extend(kids);
    }
    items
}
