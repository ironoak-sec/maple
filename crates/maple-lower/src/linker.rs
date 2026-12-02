//! Zero-build polyglot cross-file call-graph linker and Tarjan SCC topological sorter.
//!
//! Resolves every [`PendingCallSite`] across `&mut [LoweredFile]` using 4-layer precision:
//! 1. Same-file function or `self`/`this` method in the enclosing class.
//! 2. Explicitly imported symbol or module-qualified call (`from db import ...`,
//!    `import { run } from './db'`, `use crate::db::run`, `import db; db.run()`, etc.).
//! 3. Same-package / same-directory symbol match (Java, Go, Kotlin, C#, Swift, etc.).
//! 4. Unique workspace `Class.method` or unambiguous non-generic function name (never
//!    blindly linking generic names like `get`, `set`, `toString`, `add`, `run`).
//!
//! Patches `OP_CALL_SUMMARY.imm = target_func_id as u64`, builds [`MapleSummaryEdge`]s
//! for `maple_compose_summaries`, and computes an iterative Tarjan SCC bottom-up
//! topological order so leaf callees are solved before callers.

use std::collections::{HashMap, HashSet};

use maple_abi::{MapleSummaryEdge, OP_CALL_SUMMARY, OP_NOP};

use crate::lower::{
    FileImport, LoweredFile, LoweredFunction, PendingCallSite, merge_field_str_expr,
};
use crate::str_expr::{SinkStrExpr, StrExpr};

/// Hard per-function cap on tracked `(receiver_var, field_name) -> StrExpr` entries
/// for cross-file OOP builder composition.
const MAX_RECEIVER_FIELD_ENTRIES: usize = 16;

/// Output of linking a workspace of lowered files.
#[derive(Clone, Debug)]
pub struct LinkedWorkspace {
    /// Total number of functions across all files (`0..total_functions`).
    pub total_functions: usize,
    /// Maps global `func_id` -> `(file_index, local_func_index)`.
    pub func_locations: Vec<(usize, usize)>,
    /// Resolved inter-procedural call edges ready for `maple_compose_summaries`.
    pub summary_edges: Vec<MapleSummaryEdge>,
    /// Bottom-up Tarjan SCC topological order of global function indices (callees before callers).
    pub topo_order: Vec<usize>,
    /// Number of call sites successfully resolved.
    pub resolved_calls: usize,
    /// Number of call sites left unresolved (external/stdlib/ambiguous).
    pub unresolved_calls: usize,
}

struct WorkspaceIndex {
    /// `(file_idx, func_name) -> global func_ids`
    by_file_name: HashMap<(usize, String), Vec<u32>>,
    /// `(file_idx, class_name, method_name) -> global func_id`
    by_file_class_method: HashMap<(usize, String, String), u32>,
    /// Normalized module key (e.g. `"db"`, `"services/db"`, `"services.db"`) -> `file_idx` list
    module_to_files: HashMap<String, Vec<usize>>,
    /// Directory path of each file (`"src/services"` or `""`)
    file_dirs: Vec<String>,
    /// Package / namespace of each file (if declared)
    file_packages: Vec<Option<String>>,
    /// Source language of each file (`file_idx -> language`)
    file_languages: Vec<&'static str>,
    /// Source language of each global function (`func_id -> language`)
    func_languages: Vec<&'static str>,
    /// File index of each global function (`func_id -> file_idx`)
    func_files: Vec<usize>,
    /// Whether each global function has a concrete body (`false` for abstract/interface decls)
    func_has_body: Vec<bool>,
    /// Enclosing class/struct name of each global function
    func_class_names: Vec<Option<String>>,
    /// Concrete factory return types for each global function
    func_factory_returns: Vec<Vec<String>>,
    /// `(package_or_dir, func_name) -> global func_ids`
    by_pkg_name: HashMap<(String, String), Vec<u32>>,
    /// `(package_or_dir, class_name, method_name) -> global func_ids`
    by_pkg_class_method: HashMap<(String, String, String), Vec<u32>>,
    /// `(class_name, method_name) -> global func_ids`
    by_class_method: HashMap<(String, String), Vec<u32>>,
    /// `func_name -> global func_ids` (excluding `<top_level>`)
    by_global_name: HashMap<String, Vec<u32>>,
    /// Class hierarchy graph (`parent -> [children...]`) for CHA dispatch
    parent_to_children: HashMap<String, Vec<String>>,
    /// Set of concrete classes instantiated & returned by factory functions across the workspace
    workspace_factory_types: HashSet<String>,
}

/// Links all functions and call sites across `files`, patching `OP_CALL_SUMMARY.imm`,
/// emitting `MapleSummaryEdge`s, and returning bottom-up Tarjan SCC order.
pub fn link_workspace(files: &mut [LoweredFile]) -> LinkedWorkspace {
    // 1. Assign contiguous global function IDs and build workspace indexes.
    let mut func_locations = Vec::new();
    let mut by_file_name: HashMap<(usize, String), Vec<u32>> = HashMap::new();
    let mut by_file_class_method: HashMap<(usize, String, String), u32> = HashMap::new();
    let mut module_to_files: HashMap<String, Vec<usize>> = HashMap::new();
    let mut file_dirs = Vec::with_capacity(files.len());
    let mut file_packages = Vec::with_capacity(files.len());
    let mut file_languages = Vec::with_capacity(files.len());
    let mut func_languages = Vec::new();
    let mut func_files = Vec::new();
    let mut func_has_body = Vec::new();
    let mut func_class_names = Vec::new();
    let mut func_factory_returns = Vec::new();
    let mut by_pkg_name: HashMap<(String, String), Vec<u32>> = HashMap::new();
    let mut by_pkg_class_method: HashMap<(String, String, String), Vec<u32>> = HashMap::new();
    let mut by_class_method: HashMap<(String, String), Vec<u32>> = HashMap::new();
    let mut by_global_name: HashMap<String, Vec<u32>> = HashMap::new();
    let mut parent_to_children: HashMap<String, Vec<String>> = HashMap::new();
    let mut workspace_factory_types: HashSet<String> = HashSet::new();

    for (file_idx, file) in files.iter_mut().enumerate() {
        let dir = file_directory(&file.path);
        let pkg_key = file
            .package_or_module
            .clone()
            .unwrap_or_else(|| dir.clone());
        file_dirs.push(dir.clone());
        file_packages.push(file.package_or_module.clone());
        file_languages.push(file.language);

        for h in &file.hierarchies {
            let entry = parent_to_children.entry(h.parent.clone()).or_default();
            if !entry.contains(&h.child) {
                entry.push(h.child.clone());
            }
        }

        for mkey in module_keys_for_path(&file.path, file.package_or_module.as_deref()) {
            let entry = module_to_files.entry(mkey).or_default();
            if !entry.contains(&file_idx) {
                entry.push(file_idx);
            }
        }

        for (local_idx, func) in file.functions.iter_mut().enumerate() {
            let gid = func_locations.len() as u32;
            func.func_id = gid;
            func_locations.push((file_idx, local_idx));
            func_languages.push(file.language);
            func_files.push(file_idx);
            func_has_body.push(func.has_body);
            func_class_names.push(func.class_name.clone());
            for ft in &func.factory_returns {
                workspace_factory_types.insert(ft.clone());
            }
            func_factory_returns.push(func.factory_returns.clone());

            if func.name == "<top_level>" {
                continue;
            }

            by_file_name
                .entry((file_idx, func.name.clone()))
                .or_default()
                .push(gid);

            if let Some(ref cls) = func.class_name {
                by_file_class_method.insert((file_idx, cls.clone(), func.name.clone()), gid);
                by_pkg_class_method
                    .entry((pkg_key.clone(), cls.clone(), func.name.clone()))
                    .or_default()
                    .push(gid);
                by_class_method
                    .entry((cls.clone(), func.name.clone()))
                    .or_default()
                    .push(gid);
            }

            by_pkg_name
                .entry((pkg_key.clone(), func.name.clone()))
                .or_default()
                .push(gid);

            by_global_name
                .entry(func.name.clone())
                .or_default()
                .push(gid);
        }
    }

    let index = WorkspaceIndex {
        by_file_name,
        by_file_class_method,
        module_to_files,
        file_dirs,
        file_packages,
        file_languages,
        func_languages,
        func_files,
        func_has_body,
        func_class_names,
        func_factory_returns,
        by_pkg_name,
        by_pkg_class_method,
        by_class_method,
        by_global_name,
        parent_to_children,
        workspace_factory_types,
    };

    let total_functions = func_locations.len();
    let mut summary_edges = Vec::new();
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); total_functions];
    let mut seen_edges: HashSet<(u32, u32)> = HashSet::new();
    let mut resolved_targets_by_func: Vec<Vec<Vec<u32>>> = vec![Vec::new(); total_functions];
    let mut resolved_calls = 0usize;
    let mut unresolved_calls = 0usize;

    // 2. Resolve every PendingCallSite and patch `OP_CALL_SUMMARY.imm`.
    for (file_idx, file) in files.iter_mut().enumerate() {
        let imports = file.imports.clone();
        for func in &mut file.functions {
            let caller_gid = func.func_id;
            let caller_class = func.class_name.as_deref();

            let mut nop_sink_insts: HashSet<u32> = HashSet::new();
            let mut resolved_cs_targets: Vec<Option<u32>> = vec![None; func.call_sites.len()];
            let mut per_cs_targets: Vec<Vec<u32>> = vec![Vec::new(); func.call_sites.len()];
            for (cs_idx, cs) in func.call_sites.iter().enumerate() {
                let factory_ret_types: &[String] = cs
                    .receiver_source_call
                    .and_then(|src_cs| resolved_cs_targets.get(src_cs).copied().flatten())
                    .and_then(|fgid| index.func_factory_returns.get(fgid as usize))
                    .map(Vec::as_slice)
                    .unwrap_or(&[]);

                let targets = resolve_call_site_targets(
                    &index,
                    file_idx,
                    caller_gid,
                    caller_class,
                    &imports,
                    cs,
                    factory_ret_types,
                );
                if let Some(&primary_gid) = targets.first() {
                    resolved_calls += 1;
                    resolved_cs_targets[cs_idx] = Some(primary_gid);
                    per_cs_targets[cs_idx] = targets.clone();
                    if let Some(inst) = func.insts.get_mut(cs.inst_idx as usize)
                        && inst.op == OP_CALL_SUMMARY
                    {
                        inst.imm = primary_gid as u64;
                    }
                    // Resolved workspace calls rely on true inter-procedural summaries rather than
                    // speculative external secondary-sink / MNET instructions.
                    for &sink_idx in &cs.speculative_sink_insts {
                        if let Some(sinst) = func.insts.get_mut(sink_idx as usize) {
                            sinst.op = OP_NOP;
                            sinst.aux = 0;
                            sinst.dst = 0;
                            sinst.src1 = 0;
                            sinst.src2 = 0;
                            sinst.imm = 0;
                            nop_sink_insts.insert(sink_idx);
                        }
                    }
                    let is_conditional_call = cs.block_idx != 0 && func.blocks.len() > 1;
                    for target_gid in targets {
                        summary_edges.push(MapleSummaryEdge {
                            caller_idx: caller_gid,
                            callee_idx: target_gid,
                            arg_param_map: cs.arg_param_map,
                            ret_reaches_caller_ret: u32::from(cs.ret_reaches_caller_ret),
                            pad: u32::from(is_conditional_call),
                            arg_sanitize_mask: cs.arg_sanitize_mask,
                        });
                        if seen_edges.insert((caller_gid, target_gid)) {
                            adj[caller_gid as usize].push(target_gid as usize);
                        }
                    }
                } else {
                    unresolved_calls += 1;
                }
            }
            resolved_targets_by_func[caller_gid as usize] = per_cs_targets;
            if !nop_sink_insts.is_empty() {
                func.sink_templates
                    .retain(|t| !nop_sink_insts.contains(&t.inst_idx));
                func.sink_str_exprs
                    .retain(|s| !nop_sink_insts.contains(&s.inst_idx));
                func.pending_call_sinks
                    .retain(|s| !nop_sink_insts.contains(&s.inst_idx));
            }
        }
    }

    // 3. Compute iterative Tarjan SCC bottom-up topological order (leaves / callees first).
    let topo_order = tarjan_scc_bottom_up(total_functions, &adj);

    // 4. Bottom-up cross-file `StrExpr` & workspace class-field composition.
    compose_workspace_str_exprs(
        files,
        &index,
        &func_locations,
        &resolved_targets_by_func,
        &topo_order,
    );

    LinkedWorkspace {
        total_functions,
        func_locations,
        summary_edges,
        topo_order,
        resolved_calls,
        unresolved_calls,
    }
}

/// Composes first-class [`StrExpr`]s across workspace class fields and resolved cross-file
/// function calls in bottom-up topological order (`topo_order`, callees before callers).
fn compose_workspace_str_exprs(
    files: &mut [LoweredFile],
    index: &WorkspaceIndex,
    func_locations: &[(usize, usize)],
    resolved_targets_by_func: &[Vec<Vec<u32>>],
    topo_order: &[usize],
) {
    let total_functions = func_locations.len();

    // 4a-pre. Extract per-method OOP builder field summaries BEFORE workspace-wide field
    //         fallback mutates `sink_str_exprs`/`ret_str_expr`, recovering exact `StrPart::Field`
    //         placeholders for both forward-order and reverse-order methods.
    let mut method_field_writes: Vec<Vec<(String, String, StrExpr)>> =
        vec![Vec::new(); total_functions];
    let mut method_field_sinks: Vec<Vec<(StrExpr, String)>> = vec![Vec::new(); total_functions];
    let mut method_field_rets: Vec<Option<StrExpr>> = vec![None; total_functions];

    for (gid, &(f_idx, l_idx)) in func_locations.iter().enumerate() {
        let func = &files[f_idx].functions[l_idx];
        method_field_writes[gid] = func.field_str_writes.clone();

        if func.field_str_reads.is_empty() && func.inherited_field_expansions.is_empty() {
            continue;
        }
        for sse in func
            .sink_str_exprs
            .iter()
            .chain(func.pending_call_sinks.iter())
        {
            if method_field_sinks[gid].len() >= 8 {
                break;
            }
            let sym = unexpand_method_fields(&sse.expr, func);
            if sym.has_field()
                && !method_field_sinks[gid]
                    .iter()
                    .any(|(e, c)| e == &sym && c == &sse.callee_name)
            {
                method_field_sinks[gid].push((sym, sse.callee_name.clone()));
            }
        }
        if let Some(ref re) = func.ret_str_expr {
            let sym = unexpand_method_fields(re, func);
            if sym.has_field() {
                method_field_rets[gid] = Some(sym);
            }
        } else if let Some(rv) = func.ret_call_var
            && let Some((_, _, fname)) = func.field_str_reads.iter().find(|(v, _, _)| *v == rv)
        {
            method_field_rets[gid] = Some(StrExpr::field(fname));
        }
    }

    // 4a. Merge workspace-wide class-field `StrExpr`s across all files.
    let mut workspace_field_str_exprs: HashMap<(String, String), StrExpr> = HashMap::new();
    for file in files.iter() {
        for (k, expr) in &file.field_str_exprs {
            merge_field_str_expr(&mut workspace_field_str_exprs, k.clone(), expr.clone());
        }
    }

    // Build child -> parents lookup for inherited field `StrExpr` fallback.
    let mut child_to_parents: HashMap<String, Vec<String>> = HashMap::new();
    for (parent, children) in &index.parent_to_children {
        for child in children {
            let entry = child_to_parents.entry(child.clone()).or_default();
            if !entry.contains(parent) {
                entry.push(parent.clone());
            }
        }
    }

    // 4b. Resolve deferred `self.field` / `this.field` reads (e.g. peer methods declared before
    //     the setter, inherited base-class fields, or split-file `impl` / partial classes).
    if !workspace_field_str_exprs.is_empty() {
        for file in files.iter_mut() {
            for func in &mut file.functions {
                if func.field_str_reads.is_empty() {
                    continue;
                }
                let already_expanded: HashSet<u16> = func
                    .inherited_field_expansions
                    .iter()
                    .map(|(v, _, _)| *v)
                    .collect();
                let reads = std::mem::take(&mut func.field_str_reads);
                for (dst_var, cls, fname) in reads {
                    if already_expanded.contains(&dst_var) {
                        continue;
                    }
                    let found = lookup_field_str_expr(
                        &workspace_field_str_exprs,
                        &child_to_parents,
                        &cls,
                        &fname,
                    );
                    let Some(field_expr) = found else {
                        continue;
                    };
                    let rebound = field_expr.rebind_holes(dst_var);
                    for sse in &mut func.sink_str_exprs {
                        if sse.expr.contains_hole(dst_var) {
                            sse.expr = sse.expr.substitute_var(dst_var, &rebound);
                        }
                    }
                    for pcs in &mut func.pending_call_sinks {
                        if pcs.expr.contains_hole(dst_var) {
                            pcs.expr = pcs.expr.substitute_var(dst_var, &rebound);
                        }
                    }
                    if let Some(ref mut ret_expr) = func.ret_str_expr
                        && ret_expr.contains_hole(dst_var)
                    {
                        *ret_expr = ret_expr
                            .substitute_var(dst_var, &rebound)
                            .bind_params(&func.param_vars);
                    }
                    for cs in &mut func.call_sites {
                        for (i, &av) in cs.arg_vars.iter().enumerate() {
                            if let Some(slot) = cs.arg_str_exprs.get_mut(i) {
                                if let Some(existing) = slot {
                                    if existing.contains_hole(dst_var) {
                                        *existing = existing.substitute_var(dst_var, &rebound);
                                    }
                                } else if av == dst_var {
                                    *slot = Some(rebound.clone());
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    // 4c. Bottom-up inter-procedural `StrExpr` & cross-file OOP builder composition in `topo_order`.
    let mut resolved_ret_str_exprs: Vec<Option<StrExpr>> = vec![None; total_functions];
    for (gid, &(f_idx, l_idx)) in func_locations.iter().enumerate() {
        resolved_ret_str_exprs[gid] = files[f_idx].functions[l_idx].ret_str_expr.clone();
    }

    for &gid in topo_order {
        let (f_idx, l_idx) = func_locations[gid];
        let func = &mut files[f_idx].functions[l_idx];
        let cs_targets = &resolved_targets_by_func[gid];
        let mut internal_builder_call_insts: HashSet<u32> = HashSet::new();
        let mut receiver_field_str_exprs: HashMap<(u16, String), StrExpr> = HashMap::new();
        let mut synthesized_field_sinks: Vec<SinkStrExpr> = Vec::new();

        // Precompute which call site indices write each register so we resolve the latest
        // producing call site before a sink when a variable is reused across multiple calls.
        let mut var_writer_calls: HashMap<u16, Vec<(usize, u32)>> = HashMap::new();
        for (idx, cs) in func.call_sites.iter().enumerate() {
            var_writer_calls
                .entry(cs.ret_var)
                .or_default()
                .push((idx, cs.inst_idx));
            for &alias in &cs.ret_alias_vars {
                var_writer_calls
                    .entry(alias)
                    .or_default()
                    .push((idx, cs.inst_idx));
            }
        }

        let num_cs = func.call_sites.len();
        for cs_idx in 0..num_cs {
            let targets = match cs_targets.get(cs_idx) {
                Some(t) if !t.is_empty() => t,
                _ => continue,
            };

            let (
                cs_inst_idx,
                cs_block_idx,
                cs_ret_var,
                cs_recv_var,
                cs_recv_name,
                cs_arg_vars,
                cs_arg_exprs,
                cs_ret_aliases,
                cs_span,
            ) = {
                let cs = &func.call_sites[cs_idx];
                (
                    cs.inst_idx,
                    cs.block_idx,
                    cs.ret_var,
                    cs.receiver_var,
                    cs.receiver_name.clone(),
                    cs.arg_vars.clone(),
                    cs.arg_str_exprs.clone(),
                    cs.ret_alias_vars.clone(),
                    (cs.start_byte, cs.end_byte),
                )
            };
            let arg_refs: Vec<Option<&StrExpr>> = cs_arg_exprs.iter().map(Option::as_ref).collect();

            // Forward same-class `self.helper()` / `this.helper()` field sinks & writes upward.
            if matches!(cs_recv_name.as_deref(), Some("self" | "this" | "$this")) {
                for &tgid in targets {
                    let t = tgid as usize;
                    if t == gid {
                        continue;
                    }
                    let child_sinks = method_field_sinks[t].clone();
                    for (se, cname) in child_sinks {
                        if method_field_sinks[gid].len() >= 8 {
                            break;
                        }
                        if !method_field_sinks[gid]
                            .iter()
                            .any(|(e, c)| e == &se && c == &cname)
                        {
                            method_field_sinks[gid].push((se, cname));
                        }
                    }
                }
            }

            // Instantiate OOP receiver field writes (`b.where_name(raw)` or `b = QueryBuilder(raw)`).
            let mut wrote_any_field = false;
            for &tgid in targets {
                for (_cls, fname, bound_field) in &method_field_writes[tgid as usize] {
                    let fallback = cs_recv_var.unwrap_or(cs_ret_var);
                    let inst_field =
                        bound_field.instantiate_for_call(&arg_refs, &cs_arg_vars, fallback);
                    if !inst_field.has_const() {
                        continue;
                    }
                    wrote_any_field = true;
                    if let Some(rv) = cs_recv_var {
                        insert_bounded_receiver_field(
                            &mut receiver_field_str_exprs,
                            rv,
                            fname,
                            inst_field.clone(),
                        );
                    }
                    insert_bounded_receiver_field(
                        &mut receiver_field_str_exprs,
                        cs_ret_var,
                        fname,
                        inst_field.clone(),
                    );
                    for &alias in &cs_ret_aliases {
                        insert_bounded_receiver_field(
                            &mut receiver_field_str_exprs,
                            alias,
                            fname,
                            inst_field.clone(),
                        );
                    }
                }
            }
            // Fluent builder chaining (`b.where_name(raw).where_org(org).execute_query()`):
            // preserve prior receiver fields onto the returned fluent reference.
            if wrote_any_field && let Some(rv) = cs_recv_var {
                let prior: Vec<(String, StrExpr)> = receiver_field_str_exprs
                    .iter()
                    .filter(|&(&(v, _), _)| v == rv)
                    .map(|((_, f), e)| (f.clone(), e.clone()))
                    .collect();
                for (fname, fexpr) in prior {
                    insert_bounded_receiver_field(
                        &mut receiver_field_str_exprs,
                        cs_ret_var,
                        &fname,
                        fexpr.clone(),
                    );
                    for &alias in &cs_ret_aliases {
                        insert_bounded_receiver_field(
                            &mut receiver_field_str_exprs,
                            alias,
                            &fname,
                            fexpr.clone(),
                        );
                    }
                }
            }

            // Instantiate OOP receiver field-consuming sinks (`b.execute_query()`).
            if let Some(rv) = cs_recv_var {
                for &tgid in targets {
                    for (sym_sink, inner_callee) in &method_field_sinks[tgid as usize] {
                        let (sub_fields, sub_any) = sym_sink.substitute_fields(|fname| {
                            receiver_field_str_exprs.get(&(rv, fname.to_string()))
                        });
                        if !sub_any || sub_fields.has_field() {
                            continue;
                        }
                        let inst_sink =
                            sub_fields.instantiate_for_call(&arg_refs, &cs_arg_vars, rv);
                        if inst_sink.is_erasure_shape() {
                            synthesized_field_sinks.push(SinkStrExpr {
                                inst_idx: cs_inst_idx,
                                block_idx: cs_block_idx,
                                expr: inst_sink,
                                known_rule_id: None,
                                callee_name: inner_callee.clone(),
                                span: cs_span,
                            });
                        }
                    }
                }
            }

            // Prefer receiver-field-specialized return (`q = b.build()`) when available,
            // otherwise fall back to standard cross-file `ret_str_expr`.
            let field_ret_expr = cs_recv_var.and_then(|rv| {
                targets.iter().find_map(|&tgid| {
                    let sym_ret = method_field_rets.get(tgid as usize)?.as_ref()?;
                    let (sub, sub_any) = sym_ret.substitute_fields(|fname| {
                        receiver_field_str_exprs.get(&(rv, fname.to_string()))
                    });
                    (sub_any && !sub.has_field() && sub.has_const()).then_some(sub)
                })
            });

            let best_callee_expr = field_ret_expr.or_else(|| {
                targets
                    .iter()
                    .filter_map(|&tgid| resolved_ret_str_exprs.get(tgid as usize)?.as_ref())
                    .max_by_key(|e| {
                        (
                            usize::from(e.has_param()),
                            usize::from(e.has_hole()),
                            e.parts.len(),
                        )
                    })
                    .cloned()
            });

            let Some(callee_expr) = best_callee_expr else {
                continue;
            };

            let all_targets_have_body = targets.iter().all(|&tgid| {
                index
                    .func_has_body
                    .get(tgid as usize)
                    .copied()
                    .unwrap_or(false)
            });

            if all_targets_have_body {
                internal_builder_call_insts.insert(cs_inst_idx);
            }

            let instantiated =
                callee_expr.instantiate_for_call(&arg_refs, &cs_arg_vars, cs_ret_var);

            let mut vars_to_sub: Vec<u16> = Vec::with_capacity(1 + cs_ret_aliases.len());
            vars_to_sub.push(cs_ret_var);
            for alias in cs_ret_aliases {
                if !vars_to_sub.contains(&alias) {
                    vars_to_sub.push(alias);
                }
            }

            let is_latest_writer = |var: u16, target_inst_idx: u32| -> bool {
                if target_inst_idx <= cs_inst_idx {
                    return false;
                }
                let Some(writers) = var_writer_calls.get(&var) else {
                    return true;
                };
                !writers.iter().any(|&(other_cs, other_inst)| {
                    other_cs != cs_idx && other_inst > cs_inst_idx && other_inst < target_inst_idx
                })
            };

            // Propagate into subsequent calls' `arg_str_exprs` inside the same function
            // so chained builders (`c = build_where(u); q = wrap_select(c); exec(q)`) compose!
            for later_cs in &mut func.call_sites[cs_idx + 1..] {
                let later_inst = later_cs.inst_idx;
                for (arg_i, &av) in later_cs.arg_vars.iter().enumerate() {
                    if let Some(slot) = later_cs.arg_str_exprs.get_mut(arg_i) {
                        if let Some(existing) = slot {
                            for &v in &vars_to_sub {
                                if existing.contains_hole(v) && is_latest_writer(v, later_inst) {
                                    *existing = existing.substitute_var(v, &instantiated);
                                }
                            }
                        } else if vars_to_sub.contains(&av) && is_latest_writer(av, later_inst) {
                            *slot = Some(instantiated.clone());
                        }
                    }
                }
            }

            // Substitute into `sink_str_exprs`.
            for sse in &mut func.sink_str_exprs {
                for &v in &vars_to_sub {
                    if sse.expr.contains_hole(v) && is_latest_writer(v, sse.inst_idx) {
                        sse.expr = sse.expr.substitute_var(v, &instantiated);
                    }
                }
            }

            // Substitute into `pending_call_sinks` (direct pass-through `q = build_query(u); exec(q)`).
            for pcs in &mut func.pending_call_sinks {
                for &v in &vars_to_sub {
                    if pcs.expr.contains_hole(v) && is_latest_writer(v, pcs.inst_idx) {
                        pcs.expr = pcs.expr.substitute_var(v, &instantiated);
                    }
                }
            }

            // Compose into `func.ret_str_expr` (or pass-through `func.ret_call_var`) so callers of
            // `func` see the full multi-hop symbolic string expression!
            if let Some(ref mut ret_expr) = func.ret_str_expr {
                let mut changed = false;
                for &v in &vars_to_sub {
                    if ret_expr.contains_hole(v) {
                        *ret_expr = ret_expr.substitute_var(v, &instantiated);
                        changed = true;
                    }
                }
                if changed {
                    *ret_expr = ret_expr.bind_params(&func.param_vars);
                }
            } else if let Some(rv) = func.ret_call_var
                && vars_to_sub.contains(&rv)
                && instantiated.has_const()
            {
                func.ret_str_expr = Some(instantiated.bind_params(&func.param_vars));
            }
        }

        // Remove unknown-call `SinkStrExpr`s targeting internal resolved string-builders so
        // zero-catalog shape detection fires ONLY at the true escaping boundary or known sink!
        if !internal_builder_call_insts.is_empty() {
            func.sink_str_exprs.retain(|sse| {
                !(sse.known_rule_id.is_none()
                    && internal_builder_call_insts.contains(&sse.inst_idx))
            });
        }

        // Append OOP receiver-field-composed sinks synthesized at runner call sites (`b.execute_query()`).
        for synth in synthesized_field_sinks {
            let dup = func.sink_str_exprs.iter().any(|existing| {
                existing.inst_idx == synth.inst_idx
                    && existing.known_rule_id == synth.known_rule_id
                    && existing.expr == synth.expr
            });
            if !dup {
                func.sink_str_exprs.push(synth);
            }
        }

        // Promote any resolved `pending_call_sinks` that now form an erasure shape.
        let pending = std::mem::take(&mut func.pending_call_sinks);
        for pcs in pending {
            if !pcs.expr.is_erasure_shape() {
                continue;
            }
            if pcs.callee_name == "<http_return>" && !pcs.expr.has_html_markup() {
                continue;
            }
            if pcs.known_rule_id.is_none() && internal_builder_call_insts.contains(&pcs.inst_idx) {
                continue;
            }
            let dup = func.sink_str_exprs.iter().any(|existing| {
                existing.inst_idx == pcs.inst_idx
                    && existing.known_rule_id == pcs.known_rule_id
                    && existing.expr == pcs.expr
            });
            if !dup {
                func.sink_str_exprs.push(pcs);
            }
        }

        resolved_ret_str_exprs[gid] = func.ret_str_expr.clone();
    }
}

fn unexpand_method_fields(expr: &StrExpr, func: &LoweredFunction) -> StrExpr {
    let mut out = expr.clone();
    for (dst_var, field_name, expanded) in &func.inherited_field_expansions {
        if out.contains_hole(*dst_var) {
            out = out.unexpand_field(*dst_var, expanded, field_name);
        }
    }
    for (dst_var, _cls, field_name) in &func.field_str_reads {
        if out.contains_hole(*dst_var) {
            out = out.substitute_var(*dst_var, &StrExpr::field(field_name));
        }
    }
    out.bind_params(&func.param_vars)
}

fn insert_bounded_receiver_field(
    map: &mut HashMap<(u16, String), StrExpr>,
    recv_var: u16,
    field_name: &str,
    expr: StrExpr,
) {
    let key = (recv_var, field_name.to_string());
    if map.contains_key(&key) || map.len() < MAX_RECEIVER_FIELD_ENTRIES {
        map.insert(key, expr);
    }
}

fn lookup_field_str_expr<'a>(
    fields: &'a HashMap<(String, String), StrExpr>,
    child_to_parents: &HashMap<String, Vec<String>>,
    class_name: &str,
    field_name: &str,
) -> Option<&'a StrExpr> {
    if let Some(expr) = fields.get(&(class_name.to_string(), field_name.to_string())) {
        return Some(expr);
    }
    let mut visited: HashSet<String> = HashSet::new();
    let mut stack: Vec<String> = vec![class_name.to_string()];
    visited.insert(class_name.to_string());
    while let Some(cur) = stack.pop() {
        if let Some(parents) = child_to_parents.get(&cur) {
            for parent in parents {
                if let Some(expr) = fields.get(&(parent.clone(), field_name.to_string())) {
                    return Some(expr);
                }
                if visited.insert(parent.clone()) {
                    stack.push(parent.clone());
                }
            }
        }
    }
    None
}

fn resolve_call_site_targets(
    index: &WorkspaceIndex,
    file_idx: usize,
    caller_gid: u32,
    caller_class: Option<&str>,
    imports: &[FileImport],
    cs: &PendingCallSite,
    factory_ret_types: &[String],
) -> Vec<u32> {
    let caller_lang = index.file_languages[file_idx];
    let method = cs.method_name.as_str();
    let recv_type_clean = cs.receiver_type.as_deref().map(|t| {
        let base = t.split('<').next().unwrap_or(t).trim();
        base.rsplit(['.', ':', '>']).next().unwrap_or(base).trim()
    });

    // If the receiver came directly from a factory returning a concrete subtype (e.g. `Factory.create()`
    // returning `new Impl()`), try concrete `FactoryType.method` FIRST before interface dispatch!
    if cs.receiver_name.is_some() && !factory_ret_types.is_empty() {
        let mut concrete_factory_targets = Vec::new();
        for fty in factory_ret_types {
            if let Some(cands) = index
                .by_class_method
                .get(&(fty.clone(), method.to_string()))
            {
                for &gid in cands {
                    if index.func_has_body[gid as usize]
                        && same_language_family(caller_lang, index.func_languages[gid as usize])
                        && !concrete_factory_targets.contains(&gid)
                    {
                        concrete_factory_targets.push(gid);
                    }
                }
            }
        }
        if !concrete_factory_targets.is_empty() {
            return concrete_factory_targets;
        }
    }

    if let Some(direct_gid) =
        resolve_call_site(index, file_idx, caller_gid, caller_class, imports, cs)
    {
        if index.func_has_body[direct_gid as usize] {
            return vec![direct_gid];
        }
        // Interface / abstract / ambient / extern prototype (no body): perform CHA dispatch
        // to concrete subtypes when available; otherwise leave unresolved so speculative
        // secondary-parse sinks & MNET inference on bodiless external declarations are preserved.
        let base_type = recv_type_clean
            .map(str::to_string)
            .or_else(|| index.func_class_names[direct_gid as usize].clone());
        if let Some(ref bt) = base_type {
            let cha =
                resolve_cha_targets(index, caller_lang, file_idx, bt, method, factory_ret_types);
            if !cha.is_empty() {
                return cha;
            }
        }
        return Vec::new();
    }

    // Unresolved method call with known base/interface receiver type: try CHA dispatch!
    if cs.receiver_name.is_some() {
        if let Some(rt) = recv_type_clean
            && !rt.is_empty()
        {
            let cha =
                resolve_cha_targets(index, caller_lang, file_idx, rt, method, factory_ret_types);
            if !cha.is_empty() {
                return cha;
            }
        }
        for fty in factory_ret_types {
            let cha =
                resolve_cha_targets(index, caller_lang, file_idx, fty, method, factory_ret_types);
            if !cha.is_empty() {
                return cha;
            }
        }
    }

    Vec::new()
}

fn resolve_cha_targets(
    index: &WorkspaceIndex,
    caller_lang: &str,
    caller_file: usize,
    base_type: &str,
    method: &str,
    preferred_factory_types: &[String],
) -> Vec<u32> {
    let mut visited: HashSet<String> = HashSet::new();
    let mut queue: Vec<String> = vec![base_type.to_string()];
    let mut descendants: Vec<String> = Vec::new();
    visited.insert(base_type.to_string());

    while let Some(cur) = queue.pop() {
        if let Some(children) = index.parent_to_children.get(&cur) {
            for child in children {
                if visited.insert(child.clone()) {
                    descendants.push(child.clone());
                    queue.push(child.clone());
                }
            }
        }
    }

    if descendants.is_empty() {
        return Vec::new();
    }

    let mut all_concrete: Vec<u32> = Vec::new();
    for desc in &descendants {
        if let Some(cands) = index
            .by_class_method
            .get(&(desc.clone(), method.to_string()))
        {
            for &gid in cands {
                if index.func_has_body[gid as usize]
                    && same_language_family(caller_lang, index.func_languages[gid as usize])
                    && !all_concrete.contains(&gid)
                {
                    all_concrete.push(gid);
                }
            }
        }
    }

    if all_concrete.is_empty() {
        return Vec::new();
    }

    // 1. Prefer subtypes explicitly returned by the receiver's factory call
    if !preferred_factory_types.is_empty() {
        let matched: Vec<u32> = all_concrete
            .iter()
            .copied()
            .filter(|&gid| {
                index.func_class_names[gid as usize]
                    .as_deref()
                    .is_some_and(|c| preferred_factory_types.iter().any(|p| p == c))
            })
            .collect();
        if !matched.is_empty() {
            return matched;
        }
    }

    // 2. Next prefer concrete subtypes returned by any factory method in the workspace
    let ws_factory_matched: Vec<u32> = all_concrete
        .iter()
        .copied()
        .filter(|&gid| {
            index.func_class_names[gid as usize]
                .as_deref()
                .is_some_and(|c| index.workspace_factory_types.contains(c))
        })
        .collect();
    let mut chosen = if !ws_factory_matched.is_empty() {
        ws_factory_matched
    } else {
        all_concrete
    };

    // Order same-file implementations first for deterministic primary `OP_CALL_SUMMARY` target
    chosen.sort_by_key(|&gid| {
        (
            usize::from(index.func_files[gid as usize] != caller_file),
            gid,
        )
    });
    chosen
}

fn resolve_constructor_in_file(
    index: &WorkspaceIndex,
    file_idx: usize,
    class_name: &str,
) -> Option<u32> {
    for ctor_name in [
        class_name,
        "__init__",
        "constructor",
        "__construct",
        "initialize",
        "init",
    ] {
        if let Some(&gid) = index.by_file_class_method.get(&(
            file_idx,
            class_name.to_string(),
            ctor_name.to_string(),
        )) {
            return Some(gid);
        }
    }
    None
}

fn resolve_constructor_global(
    index: &WorkspaceIndex,
    caller_lang: &str,
    caller_gid: u32,
    class_name: &str,
) -> Option<u32> {
    for ctor_name in [
        class_name,
        "__init__",
        "constructor",
        "__construct",
        "initialize",
        "init",
    ] {
        if let Some(cands) = index
            .by_class_method
            .get(&(class_name.to_string(), ctor_name.to_string()))
        {
            let same_lang: Vec<u32> = cands
                .iter()
                .copied()
                .filter(|&g| {
                    g != caller_gid
                        && same_language_family(caller_lang, index.func_languages[g as usize])
                })
                .collect();
            if same_lang.len() == 1 {
                return Some(same_lang[0]);
            }
        }
    }
    None
}

fn resolve_call_site(
    index: &WorkspaceIndex,
    file_idx: usize,
    caller_gid: u32,
    caller_class: Option<&str>,
    imports: &[FileImport],
    cs: &PendingCallSite,
) -> Option<u32> {
    let method = cs.method_name.as_str();
    let recv = cs.receiver_name.as_deref();
    let recv_type = cs.receiver_type.as_deref().map(|t| {
        let base = t.split('<').next().unwrap_or(t).trim();
        base.rsplit(['.', ':', '>']).next().unwrap_or(base).trim()
    });

    // -------------------------------------------------------------------------
    // Layer 1: Same-file function or `self`/`this` method in same class
    // -------------------------------------------------------------------------
    if let Some(r) = recv {
        if matches!(r, "self" | "this" | "$this" | "cls")
            && let Some(cls) = caller_class
            && let Some(&gid) =
                index
                    .by_file_class_method
                    .get(&(file_idx, cls.to_string(), method.to_string()))
        {
            return Some(gid);
        }
        // Inline object construction in same file (`new Test().method(...)`,
        // `new com.foo.Helper(a, b).method(...)`, `new Inner<String>().method(...)`)
        if let Some(cls_leaf) = extract_inline_new_class(r)
            && let Some(&gid) = index.by_file_class_method.get(&(
                file_idx,
                cls_leaf.to_string(),
                method.to_string(),
            ))
        {
            return Some(gid);
        }
        // Static / qualified class call in same file (`MyClass.helper()`)
        if let Some(&gid) =
            index
                .by_file_class_method
                .get(&(file_idx, r.to_string(), method.to_string()))
        {
            return Some(gid);
        }
        // Ruby / Rust `Class.new(...)` constructor call in same file
        if method == "new"
            && let Some(gid) = resolve_constructor_in_file(index, file_idx, r)
        {
            return Some(gid);
        }
        // Typed variable / field call in same file (`svc.helper()` where `svc: MyClass`)
        if let Some(rt) = recv_type
            && !rt.is_empty()
            && let Some(&gid) =
                index
                    .by_file_class_method
                    .get(&(file_idx, rt.to_string(), method.to_string()))
        {
            return Some(gid);
        }
        // Same-file expression with a single unique non-generic function in this file
        // (checked before falling out to noisy package/workspace-wide pools, while
        // preserving explicitly imported module calls for Layer 2)
        if !is_generic_method_name(method)
            && !recv_matches_any_import(imports, r, recv_type)
            && let Some(cands) = index.by_file_name.get(&(file_idx, method.to_string()))
            && cands.len() == 1
            && cands[0] != caller_gid
        {
            return Some(cands[0]);
        }
    } else {
        // Prefer same-file constructor `Class.Class` / `Class.__init__` / `Class.constructor` for `new Class(...)`
        if let Some(gid) = resolve_constructor_in_file(index, file_idx, method) {
            return Some(gid);
        }
        if let Some(cands) = index.by_file_name.get(&(file_idx, method.to_string())) {
            if cands.len() == 1 {
                return Some(cands[0]);
            }
            // Prefer same-class method if overloaded
            if let Some(cls) = caller_class
                && let Some(&gid) =
                    index
                        .by_file_class_method
                        .get(&(file_idx, cls.to_string(), method.to_string()))
            {
                return Some(gid);
            }
            if let Some(&first) = cands.first() {
                return Some(first);
            }
        }
    }

    // -------------------------------------------------------------------------
    // Layer 2: Explicitly imported symbol or module-qualified call
    // -------------------------------------------------------------------------
    let caller_dir = &index.file_dirs[file_idx];
    for imp in imports {
        let target_files = resolve_import_target_files(index, caller_dir, &imp.module_path);
        if target_files.is_empty() {
            continue;
        }

        if let Some(r) = recv {
            // Case 2a: Module/namespace-qualified call (`db.run_query()`, `alias.foo()`)
            let mod_leaf = module_leaf(&imp.module_path);
            let recv_matches_import = r == mod_leaf
                || imp.imported_names.iter().any(|(orig, alias)| {
                    alias.as_deref() == Some(r) || (alias.is_none() && orig == r)
                });
            let type_matches_import = recv_type.is_some_and(|rt| {
                rt == mod_leaf
                    || imp.imported_names.iter().any(|(orig, alias)| {
                        alias.as_deref() == Some(rt) || (alias.is_none() && orig == rt)
                    })
            });
            if recv_matches_import || type_matches_import {
                for &tf in &target_files {
                    if let Some(rt) = recv_type
                        && let Some(&gid) = index.by_file_class_method.get(&(
                            tf,
                            rt.to_string(),
                            method.to_string(),
                        ))
                    {
                        return Some(gid);
                    }
                    if recv_matches_import {
                        if let Some(cands) = index.by_file_name.get(&(tf, method.to_string()))
                            && let Some(&gid) = cands.first()
                        {
                            return Some(gid);
                        }
                        if let Some(&gid) =
                            index
                                .by_file_class_method
                                .get(&(tf, r.to_string(), method.to_string()))
                        {
                            return Some(gid);
                        }
                    }
                }
            }
        } else {
            // Case 2b: Directly imported symbol (`from db import find_user`, `import { findUser as f } from './db'`)
            for (orig, alias) in &imp.imported_names {
                let local_name = alias.as_deref().unwrap_or(orig.as_str());
                if local_name == method {
                    for &tf in &target_files {
                        if let Some(cands) = index.by_file_name.get(&(tf, orig.clone()))
                            && let Some(&gid) = cands.first()
                        {
                            return Some(gid);
                        }
                    }
                }
            }
            // Case 2c: Wildcard import (`from db import *`, `#include "db.h"`)
            if imp.is_wildcard {
                for &tf in &target_files {
                    if let Some(cands) = index.by_file_name.get(&(tf, method.to_string()))
                        && cands.len() == 1
                    {
                        return Some(cands[0]);
                    }
                }
            }
        }
    }

    let caller_lang = index.file_languages[file_idx];

    // -------------------------------------------------------------------------
    // Layer 3: Same-package / same-directory symbol match (same language family)
    // -------------------------------------------------------------------------
    let pkg_key = index.file_packages[file_idx]
        .clone()
        .unwrap_or_else(|| caller_dir.clone());
    // 3a. Same-package `Class.method` (Java/Go/Kotlin/C# same-package & inner-class instantiation)
    if let Some(r) = recv {
        if let Some(rt) = recv_type
            && !rt.is_empty()
            && let Some(cands) = index.by_pkg_class_method.get(&(
                pkg_key.clone(),
                rt.to_string(),
                method.to_string(),
            ))
        {
            let filtered: Vec<u32> = cands
                .iter()
                .copied()
                .filter(|&g| {
                    g != caller_gid
                        && same_language_family(caller_lang, index.func_languages[g as usize])
                })
                .collect();
            if filtered.len() == 1 {
                return Some(filtered[0]);
            }
        }
        let class_leaf = extract_inline_new_class(r)
            .unwrap_or_else(|| r.rsplit(['.', ':', '>']).next().unwrap_or(r));
        if let Some(cands) = index.by_pkg_class_method.get(&(
            pkg_key.clone(),
            class_leaf.to_string(),
            method.to_string(),
        )) {
            let filtered: Vec<u32> = cands
                .iter()
                .copied()
                .filter(|&g| {
                    g != caller_gid
                        && same_language_family(caller_lang, index.func_languages[g as usize])
                })
                .collect();
            if filtered.len() == 1 {
                return Some(filtered[0]);
            }
        }
    }
    if let Some(cands) = index.by_pkg_name.get(&(pkg_key, method.to_string())) {
        let filtered: Vec<u32> = cands
            .iter()
            .copied()
            .filter(|&g| {
                g != caller_gid
                    && same_language_family(caller_lang, index.func_languages[g as usize])
            })
            .collect();
        if filtered.len() == 1 && (recv.is_none() || !is_generic_method_name(method)) {
            return Some(filtered[0]);
        }
    }

    // -------------------------------------------------------------------------
    // Layer 4: Unique workspace `Class.method` or unambiguous non-generic bare function
    // (strictly guarded by language family and `recv.is_none()` for bare fallback)
    // -------------------------------------------------------------------------
    if let Some(r) = recv {
        if method == "new"
            && let Some(gid) = resolve_constructor_global(index, caller_lang, caller_gid, r)
        {
            return Some(gid);
        }
        if let Some(rt) = recv_type
            && !rt.is_empty()
            && let Some(cands) = index
                .by_class_method
                .get(&(rt.to_string(), method.to_string()))
        {
            let same_lang: Vec<u32> = cands
                .iter()
                .copied()
                .filter(|&g| same_language_family(caller_lang, index.func_languages[g as usize]))
                .collect();
            if same_lang.len() == 1 {
                return Some(same_lang[0]);
            }
        }
        let class_leaf = extract_inline_new_class(r)
            .unwrap_or_else(|| r.rsplit(['.', ':', '>']).next().unwrap_or(r));
        if let Some(cands) = index
            .by_class_method
            .get(&(class_leaf.to_string(), method.to_string()))
        {
            let same_lang: Vec<u32> = cands
                .iter()
                .copied()
                .filter(|&g| same_language_family(caller_lang, index.func_languages[g as usize]))
                .collect();
            if same_lang.len() == 1 {
                return Some(same_lang[0]);
            }
        }
        return None;
    }

    // Constructor call across workspace (`new Foo(arg)` / `Foo(arg)` -> `Foo.Foo`/`Foo.__init__`/etc.)
    if let Some(gid) = resolve_constructor_global(index, caller_lang, caller_gid, method) {
        return Some(gid);
    }

    if !is_generic_method_name(method)
        && let Some(cands) = index.by_global_name.get(method)
    {
        let same_lang: Vec<u32> = cands
            .iter()
            .copied()
            .filter(|&g| {
                g != caller_gid
                    && same_language_family(caller_lang, index.func_languages[g as usize])
            })
            .collect();
        if same_lang.len() == 1 {
            return Some(same_lang[0]);
        }
    }

    None
}

fn same_language_family(a: &str, b: &str) -> bool {
    a == b
        || matches!(
            (a, b),
            ("typescript", "javascript")
                | ("javascript", "typescript")
                | ("php", "php_only")
                | ("php_only", "php")
                | ("c", "cpp")
                | ("cpp", "c")
        )
}

fn resolve_import_target_files(
    index: &WorkspaceIndex,
    caller_dir: &str,
    module_path: &str,
) -> Vec<usize> {
    let mut keys = Vec::new();
    let trimmed = module_path.trim();
    if trimmed.is_empty() {
        return Vec::new();
    }

    // Handle relative imports (`./db`, `../services/db`, `.db`, `..db`)
    if trimmed.starts_with("./") || trimmed.starts_with("../") {
        let joined = join_relative_path(caller_dir, trimmed);
        let stripped = strip_known_ext(&joined);
        keys.push(stripped.clone());
        keys.push(stripped.replace('/', "."));
        if let Some(leaf) = stripped.rsplit('/').next() {
            keys.push(leaf.to_string());
        }
    } else if trimmed.starts_with('.') {
        // Python relative import `.service` or `..db`
        let dots = trimmed.bytes().take_while(|&b| b == b'.').count();
        let rest = trimmed[dots..].replace('.', "/");
        let mut base = caller_dir.to_string();
        for _ in 1..dots {
            base = parent_dir(&base);
        }
        let joined = if base.is_empty() {
            rest.clone()
        } else if rest.is_empty() {
            base
        } else {
            format!("{base}/{rest}")
        };
        keys.push(joined.clone());
        keys.push(joined.replace('/', "."));
        if !rest.is_empty() {
            keys.push(rest);
        }
    }

    // Normalize Rust `crate::foo::bar` / PHP `App\Services\Db` / Java `com.app.Db` / Go `pkg/db`
    let norm_slash = strip_known_ext(
        trimmed
            .trim_start_matches("crate::")
            .trim_start_matches("super::")
            .trim_start_matches("self::")
            .replace("::", "/")
            .replace(['\\', '.'], "/")
            .as_str(),
    );
    keys.push(norm_slash.clone());
    keys.push(norm_slash.replace('/', "."));
    keys.push(strip_known_ext(trimmed));
    let leaf = module_leaf(trimmed);
    if !leaf.is_empty() {
        keys.push(leaf.to_string());
    }

    let mut out = Vec::new();
    for k in keys {
        if let Some(fids) = index.module_to_files.get(&k) {
            for &fid in fids {
                if !out.contains(&fid) {
                    out.push(fid);
                }
            }
            if !out.is_empty() {
                break;
            }
        }
    }
    out
}

fn module_keys_for_path(path: &str, package: Option<&str>) -> Vec<String> {
    let norm = path.replace('\\', "/");
    let norm = norm.trim_start_matches("./");
    let stripped = strip_known_ext(norm);
    let mut keys = Vec::new();

    if !stripped.is_empty() {
        keys.push(stripped.clone());
        keys.push(stripped.replace('/', "."));
        // Suffix paths (`src/services/db` -> `services/db`, `db`)
        let parts: Vec<&str> = stripped.split('/').filter(|p| !p.is_empty()).collect();
        for start in 1..parts.len() {
            let sub = parts[start..].join("/");
            keys.push(sub.clone());
            keys.push(sub.replace('/', "."));
        }
        // Index / __init__ / mod files represent their parent directory module!
        if let Some(last) = parts.last()
            && matches!(*last, "index" | "__init__" | "mod")
            && parts.len() >= 2
        {
            let dir_mod = parts[..parts.len() - 1].join("/");
            keys.push(dir_mod.clone());
            keys.push(dir_mod.replace('/', "."));
            if let Some(dir_leaf) = parts.get(parts.len() - 2) {
                keys.push((*dir_leaf).to_string());
            }
        }
    }

    if let Some(pkg) = package {
        keys.push(pkg.to_string());
        keys.push(pkg.replace('.', "/"));
    }

    keys
}

fn strip_known_ext(path: &str) -> String {
    const EXTS: &[&str] = &[
        ".py", ".ts", ".tsx", ".js", ".jsx", ".mjs", ".cjs", ".java", ".kt", ".kts", ".swift",
        ".go", ".rs", ".php", ".rb", ".cs", ".c", ".cc", ".cpp", ".h", ".hpp", ".sh", ".bash",
    ];
    for ext in EXTS {
        if let Some(stem) = path.strip_suffix(ext) {
            return stem.to_string();
        }
    }
    path.to_string()
}

fn file_directory(path: &str) -> String {
    let norm = path.replace('\\', "/");
    match norm.rsplit_once('/') {
        Some((dir, _)) => dir.trim_start_matches("./").to_string(),
        None => String::new(),
    }
}

fn parent_dir(dir: &str) -> String {
    match dir.rsplit_once('/') {
        Some((p, _)) => p.to_string(),
        None => String::new(),
    }
}

fn join_relative_path(base_dir: &str, rel: &str) -> String {
    let mut segs: Vec<&str> = base_dir
        .split('/')
        .filter(|s| !s.is_empty() && *s != ".")
        .collect();
    for part in rel.split('/') {
        match part {
            "" | "." => {}
            ".." => {
                segs.pop();
            }
            other => segs.push(other),
        }
    }
    segs.join("/")
}

fn module_leaf(module_path: &str) -> &str {
    let stripped = module_path.trim_end_matches(".*").trim_end_matches("::*");
    let leaf = stripped
        .rsplit(['/', '.', ':', '\\'])
        .find(|s| !s.is_empty())
        .unwrap_or(stripped);
    leaf.strip_suffix(".py")
        .or_else(|| leaf.strip_suffix(".ts"))
        .or_else(|| leaf.strip_suffix(".js"))
        .or_else(|| leaf.strip_suffix(".h"))
        .unwrap_or(leaf)
}

/// Extracts the constructed class leaf name from an inline object construction receiver
/// such as `"new Test()"`, `"new com.foo.Helper(a, b)"`, `"new Inner<String>()"`, or `"(new Foo())"`.
fn extract_inline_new_class(recv: &str) -> Option<&str> {
    let mut s = recv.trim();
    while let Some(inner) = s.strip_prefix('(').and_then(|t| t.strip_suffix(')')) {
        s = inner.trim();
    }
    let rest = s.strip_prefix("new ")?.trim_start();
    let type_part = rest
        .split(['(', '<', '{', ' ', '\t', '\n', '\r'])
        .next()?
        .trim();
    let leaf = type_part.rsplit(['.', ':']).next()?.trim();
    if leaf.is_empty() { None } else { Some(leaf) }
}

/// Returns true if `recv` or `recv_type` explicitly matches a module leaf or imported symbol
/// from `imports` (so Layer 1 same-file fallback defers to Layer 2 explicit import resolution).
fn recv_matches_any_import(imports: &[FileImport], recv: &str, recv_type: Option<&str>) -> bool {
    for imp in imports {
        let mod_leaf = module_leaf(&imp.module_path);
        if recv == mod_leaf
            || imp.imported_names.iter().any(|(orig, alias)| {
                alias.as_deref() == Some(recv) || (alias.is_none() && orig == recv)
            })
        {
            return true;
        }
        if let Some(rt) = recv_type
            && !rt.is_empty()
            && (rt == mod_leaf
                || imp.imported_names.iter().any(|(orig, alias)| {
                    alias.as_deref() == Some(rt) || (alias.is_none() && orig == rt)
                }))
        {
            return true;
        }
    }
    false
}

/// Generic method/function names that must never be linked blindly across unrelated files.
fn is_generic_method_name(name: &str) -> bool {
    matches!(
        name,
        "get"
            | "set"
            | "put"
            | "add"
            | "remove"
            | "delete"
            | "clear"
            | "size"
            | "len"
            | "length"
            | "count"
            | "isEmpty"
            | "is_empty"
            | "contains"
            | "keys"
            | "values"
            | "toString"
            | "to_string"
            | "equals"
            | "hashCode"
            | "clone"
            | "copy"
            | "close"
            | "open"
            | "read"
            | "write"
            | "flush"
            | "init"
            | "new"
            | "default"
            | "run"
            | "start"
            | "stop"
            | "call"
            | "apply"
            | "map"
            | "filter"
            | "push"
            | "pop"
            | "append"
            | "format"
            | "parse"
            | "exec"
            | "query"
            | "send"
            | "log"
            | "info"
            | "debug"
            | "warn"
            | "error"
            | "next"
            | "hasNext"
            | "iter"
            | "into"
            | "from"
            | "as_str"
            | "unwrap"
            | "expect"
            | "ok"
            | "err"
            | "main"
            | "<top_level>"
    )
}

// -----------------------------------------------------------------------------
// Iterative Tarjan SCC Algorithm (Bottom-Up Topological Order: Callees First)
// -----------------------------------------------------------------------------

fn tarjan_scc_bottom_up(num_nodes: usize, adj: &[Vec<usize>]) -> Vec<usize> {
    const UNVISITED: u32 = u32::MAX;

    let mut index_counter: u32 = 0;
    let mut indices = vec![UNVISITED; num_nodes];
    let mut lowlink = vec![0u32; num_nodes];
    let mut on_stack = vec![false; num_nodes];
    let mut tarjan_stack: Vec<usize> = Vec::with_capacity(num_nodes);
    let mut call_stack: Vec<(usize, usize)> = Vec::new();
    let mut topo_order: Vec<usize> = Vec::with_capacity(num_nodes);

    for start in 0..num_nodes {
        if indices[start] != UNVISITED {
            continue;
        }
        indices[start] = index_counter;
        lowlink[start] = index_counter;
        index_counter += 1;
        tarjan_stack.push(start);
        on_stack[start] = true;
        call_stack.push((start, 0));

        while let Some((v, next_edge)) = call_stack.last_mut() {
            let v_node = *v;
            let edge_idx = *next_edge;

            if edge_idx < adj[v_node].len() {
                *next_edge += 1;
                let w = adj[v_node][edge_idx];
                if indices[w] == UNVISITED {
                    indices[w] = index_counter;
                    lowlink[w] = index_counter;
                    index_counter += 1;
                    tarjan_stack.push(w);
                    on_stack[w] = true;
                    call_stack.push((w, 0));
                } else if on_stack[w] {
                    lowlink[v_node] = lowlink[v_node].min(indices[w]);
                }
            } else {
                call_stack.pop();
                if let Some(&(parent, _)) = call_stack.last() {
                    lowlink[parent] = lowlink[parent].min(lowlink[v_node]);
                }
                if lowlink[v_node] == indices[v_node] {
                    // Pop entire SCC: callees finish before callers, so pushing here yields
                    // bottom-up topological order (leaves first, callers last).
                    let mut scc = Vec::new();
                    while let Some(w) = tarjan_stack.pop() {
                        on_stack[w] = false;
                        scc.push(w);
                        if w == v_node {
                            break;
                        }
                    }
                    // Deterministic order within a cyclic SCC.
                    scc.sort_unstable();
                    topo_order.extend(scc);
                }
            }
        }
    }

    topo_order
}
