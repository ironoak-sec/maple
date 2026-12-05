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

use maple_abi::{MAPLE_NO_BLOCK, MapleSummaryEdge, OP_CALL_SUMMARY, OP_NOP, OP_RETURN};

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
            let non_self: Vec<u32> = cands.iter().copied().filter(|&g| g != caller_gid).collect();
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
