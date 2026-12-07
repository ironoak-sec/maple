//! Exact closed-world cross-file call-graph linker for Maple V2.
//!
//! Resolves [`PendingCallSite`]s across lowered files into global function indices,
//! patches `OP_CALL_SUMMARY.imm`, and emits [`MapleSummaryEdge`] descriptors for
//! `maple_runtime::compose_summaries`.
//!
//! Resolution follows strict closed-world soundness (no open-world CHA, no ambiguous
//! leaf-name collisions, no bare-method shadowing of unrelated classes).

use std::collections::{HashMap, HashSet};

use ironoak_hir::HirImport;
use maple_abi::{
    MAPLE_ARG_NONE, MAPLE_MAX_PARAMS, MapleInst, MapleSummaryEdge, OP_CALL_SUMMARY,
    OP_CHARSET_INTERSECT, OP_CONST_BINOP, OP_COPY, OP_LOAD_KEY, OP_MERGE, OP_RETURN, OP_SANITIZE,
};

use crate::compiler::{LoweredFile, LoweredFunction, PendingCallSite};

/// Result of closed-world workspace linking.
#[derive(Clone, Debug)]
pub struct LinkedWorkspace {
    pub functions: Vec<LoweredFunction>,
    pub edges: Vec<MapleSummaryEdge>,
    /// Maps `(caller_global_idx, inst_idx)` to `callee_global_idx`.
    pub resolved_calls: HashMap<(u32, u32), u32>,
}

/// Links all [`LoweredFile`]s in a workspace into a single [`LinkedWorkspace`].
pub fn link_workspace(files: Vec<LoweredFile>) -> LinkedWorkspace {
    let mut file_imports: HashMap<u32, Vec<HirImport>> = HashMap::with_capacity(files.len());
    let mut file_stems: HashMap<u32, String> = HashMap::with_capacity(files.len());
    let mut stem_to_files: HashMap<String, Vec<u32>> = HashMap::new();
    let mut functions: Vec<LoweredFunction> = Vec::new();

    for f in files {
        let stem = path_module_stem(&f.path);
        file_stems.insert(f.file_id, stem.clone());
        if !stem.is_empty() {
            stem_to_files.entry(stem).or_default().push(f.file_id);
        }
        file_imports.insert(f.file_id, f.imports);
        functions.extend(f.functions);
    }

    let index = SymbolIndex::build(&functions, &stem_to_files);
    let mut edges = Vec::new();
    let mut resolved_calls = HashMap::new();

    // Collect resolution targets first so we can mutate `functions[caller].insts` cleanly.
    let mut patches: Vec<(usize, u32, u32, MapleSummaryEdge)> = Vec::new();

    for (caller_idx, caller) in functions.iter().enumerate() {
        let imports = file_imports
            .get(&caller.file_id)
            .map(Vec::as_slice)
            .unwrap_or(&[]);

        for call in &caller.call_sites {
            let Some(callee_idx) = index.resolve(caller, call, imports) else {
                continue;
            };
            let edge = build_summary_edge(caller_idx as u32, callee_idx, caller, call);
            patches.push((caller_idx, call.inst_idx, callee_idx, edge));
        }
    }

    for (caller_idx, inst_idx, callee_idx, edge) in patches {
        if let Some(inst) = functions[caller_idx].insts.get_mut(inst_idx as usize)
            && inst.op == OP_CALL_SUMMARY
        {
            inst.imm = callee_idx as u64;
            resolved_calls.insert((caller_idx as u32, inst_idx), callee_idx);
            edges.push(edge);
        }
    }

    LinkedWorkspace {
        functions,
        edges,
        resolved_calls,
    }
}

// -----------------------------------------------------------------------------
// Closed-World Symbol Index
// -----------------------------------------------------------------------------

struct SymbolIndex {
    /// `(file_id, qualified_name_lower)` -> global idx
    by_file_qname: HashMap<(u32, String), u32>,
    /// `(file_id, fn_name_lower)` for top-level (non-method) fns -> global idx
    by_file_top_fn: HashMap<(u32, String), Vec<u32>>,
    /// `(file_id, class_lower, method_lower)` -> global idx
    by_file_class_method: HashMap<(u32, String, String), u32>,
    /// `(class_lower, method_lower)` -> all matching global indices across workspace
    by_class_method: HashMap<(String, String), Vec<u32>>,
    /// `fn_name_lower` (non-method, non-closure) -> all matching global indices across workspace
    by_unique_fn: HashMap<String, Vec<u32>>,
    /// Module stem -> file IDs
    stem_to_files: HashMap<String, Vec<u32>>,
}

impl SymbolIndex {
    fn build(functions: &[LoweredFunction], stem_to_files: &HashMap<String, Vec<u32>>) -> Self {
        let mut by_file_qname = HashMap::with_capacity(functions.len());
        let mut by_file_top_fn: HashMap<(u32, String), Vec<u32>> = HashMap::new();
        let mut by_file_class_method = HashMap::new();
        let mut by_class_method: HashMap<(String, String), Vec<u32>> = HashMap::new();
        let mut by_unique_fn: HashMap<String, Vec<u32>> = HashMap::new();

        for (i, f) in functions.iter().enumerate() {
            let gid = i as u32;
            let qlow = f.qualified_name.to_ascii_lowercase();
            let nlow = f.name.to_ascii_lowercase();
            by_file_qname.insert((f.file_id, qlow), gid);

            if let Some(cls) = &f.class_name {
                let clow = cls.to_ascii_lowercase();
                by_file_class_method.insert((f.file_id, clow.clone(), nlow.clone()), gid);
                by_class_method.entry((clow, nlow)).or_default().push(gid);
            } else if !f.name.starts_with("__closure_") && f.name != "<module>" {
                by_file_top_fn
                    .entry((f.file_id, nlow.clone()))
                    .or_default()
                    .push(gid);
                by_unique_fn.entry(nlow).or_default().push(gid);
            }
        }

        Self {
            by_file_qname,
            by_file_top_fn,
            by_file_class_method,
            by_class_method,
            by_unique_fn,
            stem_to_files: stem_to_files.clone(),
        }
    }

    fn resolve(
        &self,
        caller: &LoweredFunction,
        call: &PendingCallSite,
        imports: &[HirImport],
    ) -> Option<u32> {
        let callee_raw = call.callee_name.trim();
        if callee_raw.is_empty() {
            return None;
        }
        let callee_low = callee_raw.to_ascii_lowercase();
        let (qual_opt, leaf_low) = split_qualifier(&callee_low);

        // 1. Exact same-file qualified name (handles lifted closures & nested local functions!)
        if let Some(&gid) = self
            .by_file_qname
            .get(&(caller.file_id, callee_low.clone()))
        {
            return Some(gid);
        }
        let nested_key = format!("{}::{leaf_low}", caller.qualified_name.to_ascii_lowercase());
        if let Some(&gid) = self.by_file_qname.get(&(caller.file_id, nested_key)) {
            return Some(gid);
        }

        // 2. Same-class method (`this.foo`, `self.foo`, or unqualified `foo` inside a class)
        let is_self_recv = matches!(qual_opt.as_deref(), Some("this" | "self" | "cls"));
        if (is_self_recv || qual_opt.is_none())
            && let Some(cls) = &caller.class_name
        {
            let clow = cls.to_ascii_lowercase();
            if let Some(&gid) =
                self.by_file_class_method
                    .get(&(caller.file_id, clow.clone(), leaf_low.clone()))
            {
                return Some(gid);
            }
            if let Some(cands) = self.by_class_method.get(&(clow, leaf_low.clone()))
                && cands.len() == 1
            {
                return Some(cands[0]);
            }
        }

        // 3. Same-file top-level function (when call is unqualified)
        if qual_opt.is_none()
            && let Some(cands) = self.by_file_top_fn.get(&(caller.file_id, leaf_low.clone()))
            && cands.len() == 1
        {
            return Some(cands[0]);
        }

        // 4. Static receiver type match (`PendingCallSite::receiver_type`) or explicit `Class.method`
        if let Some(rty) = &call.receiver_type {
            let ty_leaf = type_leaf_lower(rty);
            if let Some(cands) = self.by_class_method.get(&(ty_leaf, leaf_low.clone()))
                && cands.len() == 1
            {
                return Some(cands[0]);
            }
        }
        if let Some(qual) = &qual_opt
            && !is_self_recv
        {
            let qual_leaf = qual.rsplit(['.', ':']).next().unwrap_or(qual).to_string();
            if let Some(cands) = self.by_class_method.get(&(qual_leaf, leaf_low.clone()))
                && cands.len() == 1
            {
                return Some(cands[0]);
            }
        }

        // 5. Imported module symbol resolution
        if let Some(gid) = self.resolve_via_imports(qual_opt.as_deref(), &leaf_low, imports) {
            return Some(gid);
        }

        // 6. Unambiguous unique workspace top-level function (only for unqualified calls!)
        if qual_opt.is_none()
            && let Some(cands) = self.by_unique_fn.get(&leaf_low)
            && cands.len() == 1
        {
            return Some(cands[0]);
        }

        None
    }

    fn resolve_via_imports(
        &self,
        qual_opt: Option<&str>,
        leaf_low: &str,
        imports: &[HirImport],
    ) -> Option<u32> {
        for imp in imports {
            let mod_stem = module_stem_lower(&imp.module);
            // Case A: Explicit symbol import (`from mod import foo [as bar]`)
            if qual_opt.is_none() {
                for (orig, alias) in &imp.names {
                    let local_name = alias.as_deref().unwrap_or(orig).to_ascii_lowercase();
                    if local_name == leaf_low {
                        let target_name = orig.to_ascii_lowercase();
                        if let Some(gid) = self.find_in_module_stem(&mod_stem, &target_name) {
                            return Some(gid);
                        }
                    }
                }
            }

            // Case B: Qualified module call (`mod.foo(...)` or `alias.foo(...)`)
            if let Some(qual) = qual_opt {
                let qual_matches_mod = qual == mod_stem
                    || imp.names.iter().any(|(orig, alias)| {
                        alias.as_deref().unwrap_or(orig).eq_ignore_ascii_case(qual)
                    });
                if qual_matches_mod && let Some(gid) = self.find_in_module_stem(&mod_stem, leaf_low)
                {
                    return Some(gid);
                }
            }
        }
        None
    }

    fn find_in_module_stem(&self, mod_stem: &str, fn_name_low: &str) -> Option<u32> {
        let fids = self.stem_to_files.get(mod_stem)?;
        let mut found = Vec::new();
        for &fid in fids {
            if let Some(cands) = self.by_file_top_fn.get(&(fid, fn_name_low.to_string())) {
                found.extend(cands.iter().copied());
            }
        }
        if found.len() == 1 {
            Some(found[0])
        } else {
            None
        }
    }
}

// -----------------------------------------------------------------------------
// Inter-Procedural Summary Edge Construction
// -----------------------------------------------------------------------------

fn build_summary_edge(
    caller_idx: u32,
    callee_idx: u32,
    caller: &LoweredFunction,
    call: &PendingCallSite,
) -> MapleSummaryEdge {
    let mut arg_param_map = [MAPLE_ARG_NONE; MAPLE_MAX_PARAMS];
    let max_param_var = (caller.num_params as usize).min(MAPLE_MAX_PARAMS) as u16;

    for (j, &arg_var) in call.arg_vars.iter().take(MAPLE_MAX_PARAMS).enumerate() {
        if let Some(p) = trace_var_to_param(arg_var, max_param_var, &caller.insts) {
            arg_param_map[j] = p;
        }
    }

    let ret_reaches = u32::from(var_reaches_return(call.dst_var, &caller.insts));

    MapleSummaryEdge {
        caller_idx,
        callee_idx,
        arg_param_map,
        ret_reaches_caller_ret: ret_reaches,
        pad: 0,
        arg_sanitize_mask: 0,
    }
}

/// Lightweight backward def-use trace to identify which caller parameter `0..max_param_var`
/// flows into `target_var`.
fn trace_var_to_param(target_var: u16, max_param_var: u16, insts: &[MapleInst]) -> Option<u8> {
    if target_var < max_param_var {
        return Some(target_var as u8);
    }
    let mut worklist = vec![target_var];
    let mut visited = HashSet::new();
    visited.insert(target_var);

    while let Some(v) = worklist.pop() {
        if v < max_param_var {
            return Some(v as u8);
        }
        for inst in insts {
            if inst.dst != v {
                continue;
            }
            match inst.op {
                OP_COPY | OP_SANITIZE | OP_CHARSET_INTERSECT | OP_LOAD_KEY => {
                    if visited.insert(inst.src1) {
                        worklist.push(inst.src1);
                    }
                }
                OP_MERGE | OP_CONST_BINOP => {
                    if visited.insert(inst.src1) {
                        worklist.push(inst.src1);
                    }
                    if visited.insert(inst.src2) {
                        worklist.push(inst.src2);
                    }
                }
                _ => {}
            }
        }
    }
    None
}

/// Lightweight forward def-use trace to determine whether `start_var` flows to an `OP_RETURN`.
fn var_reaches_return(start_var: u16, insts: &[MapleInst]) -> bool {
    let mut tainted = HashSet::new();
    tainted.insert(start_var);

    let mut changed = true;
    let mut iters = 0;
    while changed && iters < 16 {
        changed = false;
        iters += 1;
        for inst in insts {
            match inst.op {
                OP_RETURN => {
                    if tainted.contains(&inst.src1) {
                        return true;
                    }
                }
                OP_COPY | OP_SANITIZE | OP_CHARSET_INTERSECT | OP_LOAD_KEY => {
                    if tainted.contains(&inst.src1) && tainted.insert(inst.dst) {
                        changed = true;
                    }
                }
                OP_MERGE | OP_CONST_BINOP
                    if (tainted.contains(&inst.src1) || tainted.contains(&inst.src2))
                        && tainted.insert(inst.dst) =>
                {
                    changed = true;
                }
                _ => {}
            }
        }
    }
    false
}

// -----------------------------------------------------------------------------
// String / Path Normalization Helpers
// -----------------------------------------------------------------------------

fn split_qualifier(callee_low: &str) -> (Option<String>, String) {
    if let Some((q, leaf)) = callee_low.rsplit_once("::") {
        return (Some(q.to_string()), leaf.to_string());
    }
    if let Some((q, leaf)) = callee_low.rsplit_once('.') {
        return (Some(q.to_string()), leaf.to_string());
    }
    (None, callee_low.to_string())
}

fn path_module_stem(path: &str) -> String {
    let fname = path.rsplit(['/', '\\']).next().unwrap_or(path);
    let stem = fname.split('.').next().unwrap_or(fname);
    stem.to_ascii_lowercase()
}

fn module_stem_lower(module: &str) -> String {
    let clean = module
        .trim()
        .trim_matches(|c| c == '"' || c == '\'')
        .trim_start_matches("./")
        .trim_start_matches("../");
    let tail = clean.rsplit(['/', '\\', '.', ':']).next().unwrap_or(clean);
    tail.to_ascii_lowercase()
}

fn type_leaf_lower(ty: &str) -> String {
    let no_gen = ty.split('<').next().unwrap_or(ty);
    let trimmed = no_gen
        .trim()
        .trim_start_matches('*')
        .trim_start_matches('&')
        .trim();
    trimmed
        .rsplit(['.', ':', '/'])
        .next()
        .unwrap_or(trimmed)
        .to_ascii_lowercase()
}
