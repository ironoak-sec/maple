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

use std::collections::{HashMap, HashSet, VecDeque};

use maple_abi::{
    MAPLE_ARG_NONE, MAPLE_MAX_PARAMS, MAPLE_NO_BLOCK, MapleSummaryEdge, OP_ARG, OP_CALL_SUMMARY,
    OP_NOP, OP_RETURN, OP_SINK, OP_SOURCE,
};

use crate::lower::{FileImport, LoweredFile, PendingCallSite};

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
    /// Reverse class hierarchy graph (`child -> [parents...]`) for inherited `self`/`super` lookup
    child_to_parents: HashMap<String, Vec<String>>,
    /// Set of concrete classes instantiated & returned by factory functions across the workspace
    workspace_factory_types: HashSet<String>,
}

/// Links all functions and call sites across `files`, patching `OP_CALL_SUMMARY.imm`,
/// emitting `MapleSummaryEdge`s, and returning bottom-up Tarjan SCC order.
pub fn link_workspace(files: &mut [LoweredFile]) -> LinkedWorkspace {
    // 1. Assign contiguous global function IDs and build workspace indexes.
    let mut func_locations = Vec::new();
    let mut func_param_names: Vec<Vec<String>> = Vec::new();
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
    let mut child_to_parents: HashMap<String, Vec<String>> = HashMap::new();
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
            let pentry = child_to_parents.entry(h.child.clone()).or_default();
            if !pentry.contains(&h.parent) {
                pentry.push(h.parent.clone());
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
            func_param_names.push(func.param_names.clone());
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
                let fcm_key = (file_idx, cls.clone(), func.name.clone());
                let should_insert = match by_file_class_method.get(&fcm_key) {
                    None => true,
                    Some(&existing) => func.has_body && !func_has_body[existing as usize],
                };
                if should_insert {
                    by_file_class_method.insert(fcm_key, gid);
                }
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

    // Definition-over-declaration precedence: stably order concrete definitions (`has_body == true`)
    // before forward prototypes / ambient declarations (`has_body == false`) in every candidate list.
    for cands in by_file_name.values_mut() {
        cands.sort_by_key(|&gid| !func_has_body[gid as usize]);
    }
    for cands in by_pkg_name.values_mut() {
        cands.sort_by_key(|&gid| !func_has_body[gid as usize]);
    }
    for cands in by_pkg_class_method.values_mut() {
        cands.sort_by_key(|&gid| !func_has_body[gid as usize]);
    }
    for cands in by_class_method.values_mut() {
        cands.sort_by_key(|&gid| !func_has_body[gid as usize]);
    }
    for cands in by_global_name.values_mut() {
        cands.sort_by_key(|&gid| !func_has_body[gid as usize]);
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
        child_to_parents,
        workspace_factory_types,
    };

    let total_functions = func_locations.len();
    let mut summary_edges = Vec::new();
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); total_functions];
    let mut seen_edges: HashSet<(u32, u32)> = HashSet::new();
    let mut resolved_calls = 0usize;
    let mut unresolved_calls = 0usize;

    // 2. Resolve every PendingCallSite and patch `OP_CALL_SUMMARY.imm`.
    for (file_idx, file) in files.iter_mut().enumerate() {
        let imports = file.imports.clone();
        for func in &mut file.functions {
            let caller_gid = func.func_id;
            let caller_class = func.class_name.as_deref();

            let mut resolved_cs_targets: Vec<Option<u32>> = vec![None; func.call_sites.len()];
            for cs_idx in 0..func.call_sites.len() {
                let factory_ret_types: &[String] = func.call_sites[cs_idx]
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
                    &func.call_sites[cs_idx],
                    factory_ret_types,
                );
                if let Some(&primary_gid) = targets.first() {
                    resolved_calls += 1;
                    resolved_cs_targets[cs_idx] = Some(primary_gid);
                    func.call_sites[cs_idx].resolved_targets = targets.clone();
                    let cs_inst_idx = func.call_sites[cs_idx].inst_idx;
                    if let Some(inst) = func.insts.get_mut(cs_inst_idx as usize)
                        && inst.op == OP_CALL_SUMMARY
                    {
                        inst.imm = primary_gid as u64;
                    }
                    // Keyword-argument-to-parameter binding: remap `OP_ARG.aux` and
                    // `arg_param_map` from syntactic argument position to the callee's true
                    // formal parameter index, neutralizing unknown kwargs (`**kwargs`) to
                    // `OP_NOP` so they never falsely bind to `param 0`.
                    if func.call_sites[cs_idx]
                        .arg_kw_names
                        .iter()
                        .any(Option::is_some)
                    {
                        let callee_param_names = &func_param_names[primary_gid as usize];
                        let arg_kw_names = &func.call_sites[cs_idx].arg_kw_names;
                        let old_param_map = func.call_sites[cs_idx].arg_param_map;
                        let mut new_arg_param_map = [MAPLE_ARG_NONE; MAPLE_MAX_PARAMS];
                        let block_start = func
                            .blocks
                            .get(func.call_sites[cs_idx].block_idx as usize)
                            .map_or(0, |b| b.inst_start as usize);
                        let mut i = (cs_inst_idx as usize).min(func.insts.len());
                        while i > block_start {
                            i -= 1;
                            let inst = &mut func.insts[i];
                            if inst.op != OP_ARG {
                                break;
                            }
                            let pos = inst.aux as usize;
                            if let Some(Some(kw)) = arg_kw_names.get(pos) {
                                let kw_norm = kw.trim_start_matches('$');
                                let target_p = callee_param_names
                                    .iter()
                                    .position(|p| p.trim_start_matches('$') == kw_norm);
                                if let Some(tp) = target_p
                                    && tp < MAPLE_MAX_PARAMS
                                {
                                    inst.aux = tp as u8;
                                    if pos < MAPLE_MAX_PARAMS
                                        && old_param_map[pos] != MAPLE_ARG_NONE
                                    {
                                        new_arg_param_map[tp] = old_param_map[pos];
                                    }
                                } else {
                                    inst.op = OP_NOP;
                                    inst.aux = 0;
                                    inst.dst = 0;
                                    inst.src1 = 0;
                                    inst.src2 = 0;
                                    inst.imm = 0;
                                }
                            } else if pos < MAPLE_MAX_PARAMS {
                                new_arg_param_map[pos] = old_param_map[pos];
                            }
                        }
                        func.call_sites[cs_idx].arg_param_map = new_arg_param_map;
                    }
                    // Resolved workspace calls rely on true inter-procedural summaries rather than
                    // speculative external secondary-sink / MNET instructions.
                    for &sink_idx in &func.call_sites[cs_idx].speculative_sink_insts {
                        if let Some(sinst) = func.insts.get_mut(sink_idx as usize) {
                            sinst.op = OP_NOP;
                            sinst.aux = 0;
                            sinst.dst = 0;
                            sinst.src1 = 0;
                            sinst.src2 = 0;
                            sinst.imm = 0;
                        }
                    }
                } else {
                    func.call_sites[cs_idx].resolved_targets.clear();
                    unresolved_calls += 1;
                    // Workspace-internal OOP / polymorphic calls (self/this/super receivers or
                    // methods concretely implemented by >= 2 classes in the same language family)
                    // are internal dispatch sites, not unseen external library APIs: neutralize
                    // speculative MNET `OP_SINK` / `OP_SOURCE` while keeping `OP_COPY` / `OP_MERGE`
                    // receiver-chain propagation intact.
                    if is_workspace_internal_oop_call(&index, file_idx, &func.call_sites[cs_idx]) {
                        for &sink_idx in &func.call_sites[cs_idx].speculative_sink_insts {
                            if let Some(sinst) = func.insts.get_mut(sink_idx as usize)
                                && matches!(sinst.op, OP_SINK | OP_SOURCE)
                            {
                                sinst.op = OP_NOP;
                                sinst.aux = 0;
                                sinst.dst = 0;
                                sinst.src1 = 0;
                                sinst.src2 = 0;
                                sinst.imm = 0;
                            }
                        }
                    }
                }
            }
        }
    }

    // 2b. Transitive `is_noreturn` fixed-point propagation (bounded to 8 iterations) and
    //     CFG termination/pruning at call sites whose resolved targets are all `noreturn`.
    let has_return: Vec<bool> = func_locations
        .iter()
        .map(|&(fi, li)| {
            files[fi].functions[li]
                .insts
                .iter()
                .any(|i| i.op == OP_RETURN)
        })
        .collect();
    let mut is_noreturn = vec![false; total_functions];
    for _ in 0..8 {
        let mut changed = false;
        for (gid, &(fi, li)) in func_locations.iter().enumerate() {
            if is_noreturn[gid] || has_return[gid] {
                continue;
            }
            let func = &files[fi].functions[li];
            if !func.has_body || func.blocks.is_empty() || func.name == "<top_level>" {
                continue;
            }
            let nblocks = func.blocks.len();
            let mut block_is_nr = vec![false; nblocks];
            for &nb in &func.noreturn_blocks {
                if (nb as usize) < nblocks {
                    block_is_nr[nb as usize] = true;
                }
            }
            for cs in &func.call_sites {
                let bidx = cs.block_idx as usize;
                if bidx < nblocks
                    && !cs.resolved_targets.is_empty()
                    && cs
                        .resolved_targets
                        .iter()
                        .all(|&tgid| is_noreturn.get(tgid as usize).copied().unwrap_or(false))
                {
                    block_is_nr[bidx] = true;
                }
            }
            let mut visited = vec![false; nblocks];
            let mut work = vec![0usize];
            visited[0] = true;
            let mut has_exit = false;
            let mut all_exits_nr = true;
            while let Some(b) = work.pop() {
                if block_is_nr[b] {
                    has_exit = true;
                    continue;
                }
                let blk = func.blocks[b];
                if blk.succ_true == MAPLE_NO_BLOCK && blk.succ_false == MAPLE_NO_BLOCK {
                    has_exit = true;
                    all_exits_nr = false;
                    break;
                }
                for succ in [blk.succ_true, blk.succ_false] {
                    if succ != MAPLE_NO_BLOCK {
                        let sidx = succ as usize;
                        if sidx < nblocks && !visited[sidx] {
                            visited[sidx] = true;
                            work.push(sidx);
                        }
                    }
                }
            }
            if has_exit && all_exits_nr {
                is_noreturn[gid] = true;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    if is_noreturn.iter().any(|&v| v) {
        for file in files.iter_mut() {
            for func in &mut file.functions {
                let mut earliest_nr: HashMap<usize, u32> = HashMap::new();
                for cs in &func.call_sites {
                    if !cs.resolved_targets.is_empty()
                        && cs
                            .resolved_targets
                            .iter()
                            .all(|&tgid| is_noreturn.get(tgid as usize).copied().unwrap_or(false))
                    {
                        let bidx = cs.block_idx as usize;
                        earliest_nr
                            .entry(bidx)
                            .and_modify(|e| {
                                if cs.inst_idx < *e {
                                    *e = cs.inst_idx;
                                }
                            })
                            .or_insert(cs.inst_idx);
                    }
                }
                for (bidx, nr_inst_idx) in earliest_nr {
                    if let Some(blk) = func.blocks.get_mut(bidx) {
                        blk.succ_true = MAPLE_NO_BLOCK;
                        blk.succ_false = MAPLE_NO_BLOCK;
                        if nr_inst_idx >= blk.inst_start {
                            let new_len = nr_inst_idx - blk.inst_start + 1;
                            if new_len < blk.inst_len {
                                blk.inst_len = new_len;
                            }
                        }
                    }
                }
            }
        }
    }

    // 2c. Emit `MapleSummaryEdge`s and call-graph adjacency for active resolved call sites.
    for file in files.iter() {
        for func in &file.functions {
            let caller_gid = func.func_id;
            for cs in &func.call_sites {
                if cs.resolved_targets.is_empty() {
                    continue;
                }
                if let Some(blk) = func.blocks.get(cs.block_idx as usize)
                    && cs.inst_idx >= blk.inst_start.saturating_add(blk.inst_len)
                {
                    continue;
                }
                let arg_param_map = cs.arg_param_map;
                let ret_reaches = u32::from(cs.ret_reaches_caller_ret);
                let arg_sanitize_mask = cs.arg_sanitize_mask;
                for &target_gid in &cs.resolved_targets {
                    summary_edges.push(MapleSummaryEdge {
                        caller_idx: caller_gid,
                        callee_idx: target_gid,
                        arg_param_map,
                        ret_reaches_caller_ret: ret_reaches,
                        pad: 0,
                        arg_sanitize_mask,
                    });
                    if seen_edges.insert((caller_gid, target_gid)) {
                        adj[caller_gid as usize].push(target_gid as usize);
                    }
                }
            }
        }
    }

    // 3. Compute iterative Tarjan SCC bottom-up topological order (leaves / callees first).
    let topo_order = tarjan_scc_bottom_up(total_functions, &adj);

    LinkedWorkspace {
        total_functions,
        func_locations,
        summary_edges,
        topo_order,
        resolved_calls,
        unresolved_calls,
    }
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

/// Picks a candidate from `cands` with strict definition-over-declaration precedence:
/// - If any candidate has a concrete body (`has_body == true`), selects it when unambiguous
///   (or first when `allow_first` is true).
/// - Otherwise (only bodiless declarations/prototypes exist), returns the candidate when
///   unambiguous (or first when `allow_first` is true) so callers may record a fallback prototype.
fn pick_preferred_candidate(
    index: &WorkspaceIndex,
    cands: &[u32],
    allow_first: bool,
) -> Option<u32> {
    let concrete: Vec<u32> = cands
        .iter()
        .copied()
        .filter(|&g| index.func_has_body[g as usize])
        .collect();
    if !concrete.is_empty() {
        return if allow_first || concrete.len() == 1 {
            Some(concrete[0])
        } else {
            None
        };
    }
    if allow_first || cands.len() == 1 {
        cands.first().copied()
    } else {
        None
    }
}

fn resolve_constructor_in_file(
    index: &WorkspaceIndex,
    file_idx: usize,
    class_name: &str,
) -> Option<u32> {
    let mut fallback = None;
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
            if index.func_has_body[gid as usize] {
                return Some(gid);
            }
            fallback.get_or_insert(gid);
        }
    }
    fallback
}

fn resolve_constructor_global(
    index: &WorkspaceIndex,
    caller_lang: &str,
    caller_gid: u32,
    class_name: &str,
) -> Option<u32> {
    let mut fallback = None;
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
            if let Some(gid) = pick_preferred_candidate(index, &same_lang, false) {
                if index.func_has_body[gid as usize] {
                    return Some(gid);
                }
                fallback.get_or_insert(gid);
            }
        }
    }
    fallback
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
    // First bodiless declaration/prototype matched in an earlier layer; returned only if no
    // concrete (`has_body == true`) definition of the symbol exists in any layer.
    let mut fallback_proto: Option<u32> = None;

    macro_rules! accept_or_defer {
        ($gid:expr) => {{
            let g = $gid;
            if index.func_has_body[g as usize] {
                return Some(g);
            }
            fallback_proto.get_or_insert(g);
        }};
    }

    // When calling `other_obj.method(...)` on a receiver that is neither `self`/`this`/`$this`/
    // `cls`/`static`, nor the enclosing class name, nor an inline `new CallerClass()`, nor typed
    // as `caller_class`, never falsely resolve to an instance method of `caller_class`.
    let exclude_caller_class = recv.and_then(|r| {
        caller_class.filter(|&cls| {
            !matches!(r, "self" | "this" | "$this" | "cls" | "static")
                && r != cls
                && extract_inline_new_class(r) != Some(cls)
                && recv_type != Some(cls)
        })
    });

    // -------------------------------------------------------------------------
    // Layer 1: Same-file function or `self`/`this`/`super` method in same class / hierarchy
    // -------------------------------------------------------------------------
    let caller_lang = index.file_languages[file_idx];
    if let Some(r) = recv {
        if matches!(r, "self" | "this" | "$this" | "cls" | "static")
            && let Some(cls) = caller_class
        {
            if let Some(&gid) =
                index
                    .by_file_class_method
                    .get(&(file_idx, cls.to_string(), method.to_string()))
            {
                accept_or_defer!(gid);
            }
            if let Some(gid) =
                resolve_ancestor_method(index, file_idx, caller_lang, caller_gid, cls, method, true)
            {
                accept_or_defer!(gid);
            }
        } else if is_super_receiver(r)
            && let Some(cls) = caller_class
            && let Some(gid) = resolve_ancestor_method(
                index,
                file_idx,
                caller_lang,
                caller_gid,
                cls,
                method,
                false,
            )
        {
            accept_or_defer!(gid);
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
            accept_or_defer!(gid);
        }
        // Static / qualified class call in same file (`MyClass.helper()`)
        if let Some(&gid) =
            index
                .by_file_class_method
                .get(&(file_idx, r.to_string(), method.to_string()))
        {
            accept_or_defer!(gid);
        }
        // Ruby / Rust `Class.new(...)` constructor call in same file
        if method == "new"
            && let Some(gid) = resolve_constructor_in_file(index, file_idx, r)
        {
            accept_or_defer!(gid);
        }
        // Typed variable / field call in same file (`svc.helper()` where `svc: MyClass`)
        if let Some(rt) = recv_type
            && !rt.is_empty()
            && let Some(&gid) =
                index
                    .by_file_class_method
                    .get(&(file_idx, rt.to_string(), method.to_string()))
        {
            accept_or_defer!(gid);
        }
        // Same-file expression with a single unique non-generic function in this file
        // (checked before falling out to noisy package/workspace-wide pools, while
        // preserving explicitly imported module calls for Layer 2)
        if !is_generic_method_name(method)
            && !recv_matches_any_import(imports, r, recv_type)
            && let Some(cands) = index.by_file_name.get(&(file_idx, method.to_string()))
        {
            let non_self: Vec<u32> = cands
                .iter()
                .copied()
                .filter(|&g| {
                    g != caller_gid
                        && exclude_caller_class.is_none_or(|cls| {
                            index.func_class_names[g as usize].as_deref() != Some(cls)
                        })
                })
                .collect();
            if let Some(gid) = pick_preferred_candidate(index, &non_self, false) {
                accept_or_defer!(gid);
            }
        }
    } else {
        // Prefer same-file constructor `Class.Class` / `Class.__init__` / `Class.constructor` for `new Class(...)`
        if let Some(gid) = resolve_constructor_in_file(index, file_idx, method) {
            accept_or_defer!(gid);
        }
        if let Some(cands) = index.by_file_name.get(&(file_idx, method.to_string())) {
            let concrete: Vec<u32> = cands
                .iter()
                .copied()
                .filter(|&g| index.func_has_body[g as usize])
                .collect();
            if concrete.len() == 1 {
                return Some(concrete[0]);
            }
            if !concrete.is_empty() {
                // Prefer same-class concrete method if overloaded
                if let Some(cls) = caller_class
                    && let Some(&gid) = index.by_file_class_method.get(&(
                        file_idx,
                        cls.to_string(),
                        method.to_string(),
                    ))
                    && index.func_has_body[gid as usize]
                {
                    return Some(gid);
                }
                return Some(concrete[0]);
            }
            // Only forward declaration prototype(s) exist in this file: defer and keep searching
            // imported modules / package / workspace for a concrete definition (`has_body == true`).
            if let Some(&first) = cands.first() {
                fallback_proto.get_or_insert(first);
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
                        accept_or_defer!(gid);
                    }
                    if recv_matches_import {
                        if let Some(cands) = index.by_file_name.get(&(tf, method.to_string()))
                            && let Some(gid) = pick_preferred_candidate(index, cands, true)
                        {
                            accept_or_defer!(gid);
                        }
                        if let Some(&gid) =
                            index
                                .by_file_class_method
                                .get(&(tf, r.to_string(), method.to_string()))
                        {
                            accept_or_defer!(gid);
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
                            && let Some(gid) = pick_preferred_candidate(index, cands, true)
                        {
                            accept_or_defer!(gid);
                        }
                    }
                }
            }
            // Case 2c: Wildcard import (`from db import *`, `#include "db.h"`)
            if imp.is_wildcard {
                for &tf in &target_files {
                    if let Some(cands) = index.by_file_name.get(&(tf, method.to_string()))
                        && let Some(gid) = pick_preferred_candidate(index, cands, false)
                    {
                        accept_or_defer!(gid);
                    }
                }
            }
        }
    }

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
            if let Some(gid) = pick_preferred_candidate(index, &filtered, false) {
                accept_or_defer!(gid);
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
            if let Some(gid) = pick_preferred_candidate(index, &filtered, false) {
                accept_or_defer!(gid);
            }
        }
    }
    let has_class_scoped_proto = recv.is_some()
        && fallback_proto.is_some_and(|g| index.func_class_names[g as usize].is_some());
    if !has_class_scoped_proto
        && let Some(cands) = index.by_pkg_name.get(&(pkg_key, method.to_string()))
    {
        let filtered: Vec<u32> = cands
            .iter()
            .copied()
            .filter(|&g| {
                g != caller_gid
                    && same_language_family(caller_lang, index.func_languages[g as usize])
                    && exclude_caller_class.is_none_or(|cls| {
                        index.func_class_names[g as usize].as_deref() != Some(cls)
                    })
            })
            .collect();
        if (recv.is_none() || !is_generic_method_name(method))
            && let Some(gid) = pick_preferred_candidate(index, &filtered, false)
        {
            accept_or_defer!(gid);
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
            accept_or_defer!(gid);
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
            if let Some(gid) = pick_preferred_candidate(index, &same_lang, false) {
                accept_or_defer!(gid);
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
            if let Some(gid) = pick_preferred_candidate(index, &same_lang, false) {
                accept_or_defer!(gid);
            }
        }
        // Unique-Concrete-Method Static Devirtualization (RTA): when a non-generic receiver
        // method name (len >= 4) has EXACTLY 1 concrete workspace class implementation in the
        // same language family, resolve directly to it for sound inter-procedural summaries
        // (e.g. `wrapped.get_form_parameter(...)` -> `request_wrapper.get_form_parameter`).
        if !is_generic_method_name(method)
            && method.len() >= 4
            && let Some(cands) = index.by_global_name.get(method)
        {
            let concrete_class_methods: Vec<u32> = cands
                .iter()
                .copied()
                .filter(|&g| {
                    g != caller_gid
                        && index.func_has_body[g as usize]
                        && index.func_class_names[g as usize].is_some()
                        && same_language_family(caller_lang, index.func_languages[g as usize])
                        && exclude_caller_class.is_none_or(|cls| {
                            index.func_class_names[g as usize].as_deref() != Some(cls)
                        })
                })
                .collect();
            if concrete_class_methods.len() == 1 {
                accept_or_defer!(concrete_class_methods[0]);
            }
        }
        return fallback_proto;
    }

    // Constructor call across workspace (`new Foo(arg)` / `Foo(arg)` -> `Foo.Foo`/`Foo.__init__`/etc.)
    if let Some(gid) = resolve_constructor_global(index, caller_lang, caller_gid, method) {
        accept_or_defer!(gid);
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
        if let Some(gid) = pick_preferred_candidate(index, &same_lang, false) {
            accept_or_defer!(gid);
        }
    }

    fallback_proto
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

fn is_super_receiver(r: &str) -> bool {
    matches!(r, "super" | "super()" | "parent") || r.starts_with("super(")
}

fn is_internal_self_receiver(r: &str) -> bool {
    matches!(r, "self" | "this" | "$this" | "cls" | "static") || is_super_receiver(r)
}

/// Returns true when an unresolved call site is a workspace-internal OOP / polymorphic dispatch:
/// - its receiver is an internal self/hierarchy receiver (`self`, `this`, `$this`, `cls`, `super`,
///   `super()`, `parent`, `static`), OR
/// - it is a receiver-qualified method call (`receiver_name.is_some()`, or `callee_raw` contains
///   `.` / `->`) whose method name has `>= 2` concrete class implementations in the same language
///   family within the workspace (true polymorphic/interface dispatch).
fn is_workspace_internal_oop_call(
    index: &WorkspaceIndex,
    file_idx: usize,
    cs: &PendingCallSite,
) -> bool {
    if let Some(recv) = cs.receiver_name.as_deref() {
        if is_internal_self_receiver(recv) {
            return true;
        }
    } else if let Some((recv_prefix, _)) = cs
        .callee_raw
        .rsplit_once('.')
        .or_else(|| cs.callee_raw.rsplit_once("->"))
    {
        if is_internal_self_receiver(recv_prefix.trim()) {
            return true;
        }
    } else {
        return false;
    }
    let caller_lang = index.file_languages[file_idx];
    index
        .by_global_name
        .get(&cs.method_name)
        .is_some_and(|cands| {
            cands
                .iter()
                .filter(|&&g| {
                    index.func_has_body[g as usize]
                        && index.func_class_names[g as usize].is_some()
                        && same_language_family(caller_lang, index.func_languages[g as usize])
                })
                .take(2)
                .count()
                >= 2
        })
}

/// Walks declared inheritance edges (`child_to_parents`) in BFS order to resolve inherited
/// `self`/`this`/`super` methods cleanly without linking unrelated classes.
fn resolve_ancestor_method(
    index: &WorkspaceIndex,
    file_idx: usize,
    caller_lang: &str,
    caller_gid: u32,
    start_class: &str,
    method: &str,
    include_start: bool,
) -> Option<u32> {
    let mut visited: HashSet<&str> = HashSet::new();
    let mut queue: VecDeque<&str> = VecDeque::new();
    visited.insert(start_class);
    if include_start {
        queue.push_back(start_class);
    } else if let Some(parents) = index.child_to_parents.get(start_class) {
        for p in parents {
            if visited.insert(p.as_str()) {
                queue.push_back(p.as_str());
            }
        }
    }

    let mut fallback_proto: Option<u32> = None;
    while let Some(cur) = queue.pop_front() {
        if let Some(&gid) =
            index
                .by_file_class_method
                .get(&(file_idx, cur.to_string(), method.to_string()))
            && gid != caller_gid
        {
            if index.func_has_body[gid as usize] {
                return Some(gid);
            }
            fallback_proto.get_or_insert(gid);
        }
        if let Some(cands) = index
            .by_class_method
            .get(&(cur.to_string(), method.to_string()))
        {
            let same_lang: Vec<u32> = cands
                .iter()
                .copied()
                .filter(|&g| {
                    g != caller_gid
                        && same_language_family(caller_lang, index.func_languages[g as usize])
                })
                .collect();
            if let Some(gid) = pick_preferred_candidate(index, &same_lang, false) {
                if index.func_has_body[gid as usize] {
                    return Some(gid);
                }
                fallback_proto.get_or_insert(gid);
            }
        }
        if let Some(parents) = index.child_to_parents.get(cur) {
            for p in parents {
                if visited.insert(p.as_str()) {
                    queue.push_back(p.as_str());
                }
            }
        }
    }
    fallback_proto
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lower::{LoweredFunction, TypeHierarchy};
    use maple_abi::{HAZ_DESER, MapleBlock, MapleInst, OP_COPY, OP_MERGE};

    fn dummy_func(
        name: &str,
        class_name: Option<&str>,
        has_body: bool,
        insts: Vec<MapleInst>,
        call_sites: Vec<PendingCallSite>,
    ) -> LoweredFunction {
        let len = insts.len() as u32;
        LoweredFunction {
            func_id: 0,
            file_id: 0,
            name: name.to_string(),
            qualified_name: match class_name {
                Some(c) => format!("{c}.{name}"),
                None => name.to_string(),
            },
            class_name: class_name.map(str::to_string),
            start_byte: 0,
            end_byte: 0,
            param_names: vec!["x".to_string()],
            param_vars: vec![0],
            num_params: 1,
            num_vars: 4,
            is_entrypoint: false,
            is_non_public: false,
            has_body,
            factory_returns: Vec::new(),
            decorators: Vec::new(),
            blocks: vec![MapleBlock {
                inst_start: 0,
                inst_len: len,
                succ_true: MAPLE_NO_BLOCK,
                succ_false: MAPLE_NO_BLOCK,
            }],
            insts,
            inst_spans: vec![(0, 0); len as usize],
            const_strs: Vec::new(),
            call_sites,
            charset_masks: Vec::new(),
            noreturn_blocks: Vec::new(),
        }
    }

    fn dummy_call_site(
        inst_idx: u32,
        receiver_name: Option<&str>,
        method_name: &str,
        speculative_sink_insts: Vec<u32>,
    ) -> PendingCallSite {
        PendingCallSite {
            inst_idx,
            block_idx: 0,
            callee_raw: match receiver_name {
                Some(r) => format!("{r}.{method_name}"),
                None => method_name.to_string(),
            },
            receiver_name: receiver_name.map(str::to_string),
            receiver_type: None,
            method_name: method_name.to_string(),
            receiver_var: receiver_name.map(|_| 1),
            arg_vars: vec![0],
            arg_kw_names: Vec::new(),
            ret_var: 2,
            arg_param_map: [MAPLE_ARG_NONE; MAPLE_MAX_PARAMS],
            arg_sanitize_mask: 0,
            ret_reaches_caller_ret: false,
            start_byte: 0,
            end_byte: 0,
            resolved_targets: Vec::new(),
            receiver_source_call: None,
            speculative_sink_insts,
        }
    }

    fn dummy_file(
        file_id: u32,
        path: &str,
        language: &'static str,
        hierarchies: Vec<TypeHierarchy>,
        functions: Vec<LoweredFunction>,
    ) -> LoweredFile {
        LoweredFile {
            file_id,
            path: path.to_string(),
            language,
            package_or_module: None,
            imports: Vec::new(),
            classes: Vec::new(),
            class_fields: HashMap::new(),
            hierarchies,
            functions,
            direct_findings: Vec::new(),
        }
    }

    fn mnet_speculative_insts() -> Vec<MapleInst> {
        vec![
            MapleInst {
                op: OP_CALL_SUMMARY,
                aux: 1,
                dst: 2,
                src1: 1,
                src2: 0,
                imm: u32::MAX as u64,
            },
            MapleInst {
                op: OP_SINK,
                aux: 0,
                dst: 6,
                src1: 0,
                src2: 0,
                imm: HAZ_DESER,
            },
            MapleInst {
                op: OP_SOURCE,
                aux: 0,
                dst: 2,
                src1: 0,
                src2: 0,
                imm: 1,
            },
            MapleInst {
                op: OP_MERGE,
                aux: 0,
                dst: 2,
                src1: 1,
                src2: 0,
                imm: 0,
            },
            MapleInst {
                op: OP_COPY,
                aux: 0,
                dst: 3,
                src1: 2,
                src2: 0,
                imm: 0,
            },
        ]
    }

    #[test]
    fn polymorphic_and_self_calls_neutralize_speculative_mnet_sink_and_source_only() {
        // Two concrete workspace classes implementing `deserialize`
        let f_impls = dummy_file(
            0,
            "models/types.py",
            "python",
            Vec::new(),
            vec![
                dummy_func(
                    "deserialize",
                    Some("JsonType"),
                    true,
                    Vec::new(),
                    Vec::new(),
                ),
                dummy_func("deserialize", Some("XmlType"), true, Vec::new(), Vec::new()),
            ],
        );

        // Caller with:
        // 1. Polymorphic unresolved call `cast_type.deserialize(v)` (>=2 concrete class defs)
        // 2. Unresolved `self.process_lhs(v)` (internal self receiver)
        // 3. Unresolved external library call `third_party.magic_exec(v)` (0 workspace defs)
        let poly_fn = dummy_func(
            "decode_poly",
            Some("Field"),
            true,
            mnet_speculative_insts(),
            vec![dummy_call_site(
                0,
                Some("cast_type"),
                "deserialize",
                vec![1, 2, 3, 4],
            )],
        );
        let self_fn = dummy_func(
            "compile_lhs",
            Some("Lookup"),
            true,
            mnet_speculative_insts(),
            vec![dummy_call_site(
                0,
                Some("self"),
                "process_lhs",
                vec![1, 2, 3, 4],
            )],
        );
        let ext_fn = dummy_func(
            "call_external",
            Some("Service"),
            true,
            mnet_speculative_insts(),
            vec![dummy_call_site(
                0,
                Some("third_party"),
                "magic_exec",
                vec![1, 2, 3, 4],
            )],
        );
        let f_caller = dummy_file(
            1,
            "app/service.py",
            "python",
            Vec::new(),
            vec![poly_fn, self_fn, ext_fn],
        );

        let mut files = vec![f_impls, f_caller];
        link_workspace(&mut files);

        // 1. Polymorphic call: OP_SINK and OP_SOURCE -> OP_NOP; OP_MERGE and OP_COPY preserved
        let poly = &files[1].functions[0];
        assert!(poly.call_sites[0].resolved_targets.is_empty());
        assert_eq!(poly.insts[1].op, OP_NOP);
        assert_eq!(poly.insts[2].op, OP_NOP);
        assert_eq!(poly.insts[3].op, OP_MERGE);
        assert_eq!(poly.insts[4].op, OP_COPY);

        // 2. Internal self call: OP_SINK and OP_SOURCE -> OP_NOP; OP_MERGE and OP_COPY preserved
        let self_f = &files[1].functions[1];
        assert!(self_f.call_sites[0].resolved_targets.is_empty());
        assert_eq!(self_f.insts[1].op, OP_NOP);
        assert_eq!(self_f.insts[2].op, OP_NOP);
        assert_eq!(self_f.insts[3].op, OP_MERGE);
        assert_eq!(self_f.insts[4].op, OP_COPY);

        // 3. Unseen external API: MNET OP_SINK and OP_SOURCE remain active
        let ext = &files[1].functions[2];
        assert!(ext.call_sites[0].resolved_targets.is_empty());
        assert_eq!(ext.insts[1].op, OP_SINK);
        assert_eq!(ext.insts[2].op, OP_SOURCE);
        assert_eq!(ext.insts[3].op, OP_MERGE);
        assert_eq!(ext.insts[4].op, OP_COPY);
    }

    #[test]
    fn inherited_self_and_super_calls_resolve_across_files() {
        let base_file = dummy_file(
            0,
            "base/compiler.py",
            "python",
            Vec::new(),
            vec![dummy_func(
                "process_lhs",
                Some("BaseLookup"),
                true,
                Vec::new(),
                Vec::new(),
            )],
        );
        let child_file = dummy_file(
            1,
            "sub/exact.py",
            "python",
            vec![TypeHierarchy {
                child: "ExactLookup".to_string(),
                parent: "BaseLookup".to_string(),
            }],
            vec![
                dummy_func(
                    "as_sql",
                    Some("ExactLookup"),
                    true,
                    mnet_speculative_insts(),
                    vec![dummy_call_site(
                        0,
                        Some("self"),
                        "process_lhs",
                        vec![1, 2, 3, 4],
                    )],
                ),
                dummy_func(
                    "process_lhs",
                    Some("ExactLookup"),
                    true,
                    mnet_speculative_insts(),
                    vec![dummy_call_site(
                        0,
                        Some("super()"),
                        "process_lhs",
                        vec![1, 2, 3, 4],
                    )],
                ),
            ],
        );

        let mut files = vec![base_file, child_file];
        link_workspace(&mut files);

        let base_gid = files[0].functions[0].func_id;
        // `self.process_lhs` in `ExactLookup.as_sql` hits same-file override `ExactLookup.process_lhs`
        let exact_override_gid = files[1].functions[1].func_id;
        assert_eq!(
            files[1].functions[0].call_sites[0].resolved_targets,
            vec![exact_override_gid]
        );
        // `super().process_lhs` in `ExactLookup.process_lhs` resolves to `BaseLookup.process_lhs`
        assert_eq!(
            files[1].functions[1].call_sites[0].resolved_targets,
            vec![base_gid]
        );
    }

    #[test]
    fn keyword_args_remap_op_arg_and_param_map_and_drop_unknown_kwargs() {
        // Callee: `def get_connection(backend=None, fail_silently=False)`
        let mut callee = dummy_func("get_connection", None, true, Vec::new(), Vec::new());
        callee.param_names = vec!["backend".to_string(), "fail_silently".to_string()];
        callee.param_vars = vec![0, 1];
        callee.num_params = 2;

        let mail_file = dummy_file(0, "django/core/mail.py", "python", Vec::new(), vec![callee]);

        // Caller: `mail.get_connection(fail_silently=tainted, extra=other)`
        // Syntactic arg 0 (`fail_silently`) comes from caller param 0; syntactic arg 1 (`extra`)
        // is an unmatched kwarg (`**kwds`) coming from caller param 1.
        let mut cs = dummy_call_site(2, Some("mail"), "get_connection", Vec::new());
        cs.arg_vars = vec![0, 1];
        cs.arg_kw_names = vec![Some("fail_silently".to_string()), Some("extra".to_string())];
        cs.arg_param_map[0] = 0;
        cs.arg_param_map[1] = 1;

        let insts = vec![
            MapleInst {
                op: OP_ARG,
                aux: 0,
                dst: 0,
                src1: 0,
                src2: 0,
                imm: 0,
            },
            MapleInst {
                op: OP_ARG,
                aux: 1,
                dst: 0,
                src1: 1,
                src2: 0,
                imm: 0,
            },
            MapleInst {
                op: OP_CALL_SUMMARY,
                aux: 2,
                dst: 2,
                src1: 1,
                src2: 0,
                imm: u32::MAX as u64,
            },
        ];
        let caller = dummy_func("send_mail", None, true, insts, vec![cs]);
        let mut caller_file = dummy_file(1, "app/views.py", "python", Vec::new(), vec![caller]);
        caller_file.imports.push(FileImport {
            module_path: "django.core.mail".to_string(),
            imported_names: vec![("mail".to_string(), None)],
            is_wildcard: false,
            start_byte: 0,
            end_byte: 0,
        });

        let mut files = vec![mail_file, caller_file];
        let linked = link_workspace(&mut files);

        let caller_fn = &files[1].functions[0];
        let callee_gid = files[0].functions[0].func_id;
        assert_eq!(caller_fn.call_sites[0].resolved_targets, vec![callee_gid]);

        // Arg 0 (`fail_silently=tainted`) must remap to formal param 1, NOT param 0 (`backend`)!
        assert_eq!(caller_fn.insts[0].op, OP_ARG);
        assert_eq!(caller_fn.insts[0].aux, 1);
        assert_eq!(caller_fn.insts[0].src1, 0);

        // Unmatched kwarg (`extra=other`) must be neutralized to OP_NOP.
        assert_eq!(caller_fn.insts[1].op, OP_NOP);

        // `arg_param_map` must map param 1 -> caller param 0, leaving param 0 unmapped.
        assert_eq!(caller_fn.call_sites[0].arg_param_map[0], MAPLE_ARG_NONE);
        assert_eq!(caller_fn.call_sites[0].arg_param_map[1], 0);
        assert_eq!(linked.summary_edges.len(), 1);
        assert_eq!(linked.summary_edges[0].arg_param_map[0], MAPLE_ARG_NONE);
        assert_eq!(linked.summary_edges[0].arg_param_map[1], 0);
    }

    #[test]
    fn same_file_non_self_receiver_does_not_resolve_to_caller_class_method() {
        // Mirrors Rails `EncryptedAttributeType`: defines `decrypt(value)` and calls
        // `encryptor.decrypt(value)` from `decrypt_as_text(value)`.
        let decrypt_fn = dummy_func(
            "decrypt",
            Some("EncryptedAttributeType"),
            true,
            Vec::new(),
            Vec::new(),
        );
        let decrypt_as_text = dummy_func(
            "decrypt_as_text",
            Some("EncryptedAttributeType"),
            true,
            mnet_speculative_insts(),
            vec![dummy_call_site(
                0,
                Some("encryptor"),
                "decrypt",
                vec![1, 2, 3, 4],
            )],
        );
        let self_decrypt = dummy_func(
            "decrypt_via_self",
            Some("EncryptedAttributeType"),
            true,
            mnet_speculative_insts(),
            vec![dummy_call_site(
                0,
                Some("self"),
                "decrypt",
                vec![1, 2, 3, 4],
            )],
        );
        let mut typed_cs = dummy_call_site(0, Some("other"), "decrypt", vec![1, 2, 3, 4]);
        typed_cs.receiver_type = Some("EncryptedAttributeType".to_string());
        let typed_decrypt = dummy_func(
            "decrypt_via_typed",
            Some("EncryptedAttributeType"),
            true,
            mnet_speculative_insts(),
            vec![typed_cs],
        );

        let file = dummy_file(
            0,
            "active_record/encryption/encrypted_attribute_type.rb",
            "ruby",
            Vec::new(),
            vec![decrypt_fn, decrypt_as_text, self_decrypt, typed_decrypt],
        );
        let mut files = vec![file];
        link_workspace(&mut files);

        let decrypt_gid = files[0].functions[0].func_id;
        // `encryptor.decrypt(value)` must NOT falsely resolve to `EncryptedAttributeType.decrypt`
        // (and since `decrypt` only has 1 class — the excluded caller class — it is not
        // falsely treated as a multi-class polymorphic dispatch).
        let other_fn = &files[0].functions[1];
        assert!(other_fn.call_sites[0].resolved_targets.is_empty());

        // `self.decrypt(value)` and typed `other: EncryptedAttributeType` DO resolve to `decrypt`
        assert_eq!(
            files[0].functions[2].call_sites[0].resolved_targets,
            vec![decrypt_gid]
        );
        assert_eq!(
            files[0].functions[3].call_sites[0].resolved_targets,
            vec![decrypt_gid]
        );
    }

    #[test]
    fn single_class_method_and_dotted_callee_raw_neutralize_speculative_mnet() {
        // 1. Only 1 concrete class defines `decode_attr` in Ruby (receiver_name = Some(...))
        let f_impl = dummy_file(
            0,
            "models/type.rb",
            "ruby",
            Vec::new(),
            vec![
                dummy_func(
                    "decode_attr",
                    Some("CastType"),
                    true,
                    Vec::new(),
                    Vec::new(),
                ),
                dummy_func(
                    "deserialize",
                    Some("CastType"),
                    true,
                    Vec::new(),
                    Vec::new(),
                ),
                dummy_func(
                    "deserialize",
                    Some("JsonType"),
                    true,
                    Vec::new(),
                    Vec::new(),
                ),
            ],
        );

        let single_cls_caller = dummy_func(
            "read_single",
            Some("Record"),
            true,
            mnet_speculative_insts(),
            vec![dummy_call_site(
                0,
                Some("cast_type"),
                "decode_attr",
                vec![1, 2, 3, 4],
            )],
        );
        // 2. Ruby parenthesized / chained call where `receiver_name` is None but `callee_raw` has `.`
        let mut dotted_cs = dummy_call_site(0, None, "deserialize", vec![1, 2, 3, 4]);
        dotted_cs.callee_raw = "cast_type.deserialize".to_string();
        let dotted_caller = dummy_func(
            "read_dotted",
            Some("Record"),
            true,
            mnet_speculative_insts(),
            vec![dotted_cs],
        );
        let f_caller = dummy_file(
            1,
            "other/record.rb",
            "ruby",
            Vec::new(),
            vec![single_cls_caller, dotted_caller],
        );

        let mut files = vec![f_impl, f_caller];
        link_workspace(&mut files);

        let decode_gid = files[0].functions[0].func_id;
        // Unique concrete workspace class method (`== 1`, non-generic, len >= 4) devirtualizes
        // directly to `CastType.decode_attr` so true inter-procedural summaries run (neutralizing
        // speculative MNET instructions).
        let single_fn = &files[1].functions[0];
        assert_eq!(single_fn.call_sites[0].resolved_targets, vec![decode_gid]);
        assert_eq!(single_fn.insts[1].op, OP_NOP);
        assert_eq!(single_fn.insts[2].op, OP_NOP);

        // Dotted `callee_raw` with `receiver_name == None` and `>= 2` concrete class implementations
        // (`CastType.deserialize`, `JsonType.deserialize`) neutralizes MNET OP_SINK/OP_SOURCE only.
        let dotted_fn = &files[1].functions[1];
        assert!(dotted_fn.call_sites[0].resolved_targets.is_empty());
        assert_eq!(dotted_fn.insts[1].op, OP_NOP);
        assert_eq!(dotted_fn.insts[2].op, OP_NOP);
        assert_eq!(dotted_fn.insts[3].op, OP_MERGE);
        assert_eq!(dotted_fn.insts[4].op, OP_COPY);
    }
}
