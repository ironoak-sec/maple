//! Phase B Step 2 — Whole-Repo Compositional Bi-Abductive IPC Composer & Verifier.
//!
//! Composes compact per-file bi-abductive summaries ([`VmFileSummary`]) across an entire
//! repository in strictly bounded $O(V + E)$ time:
//!
//! - **Step A (Flat Global Function Indexing & Strict Closed-World Linking):**
//!   Indexes all non-empty functions/methods by language family and resolves call sites
//!   through 4 strict priority tiers (same-file -> explicit imports -> unique same-directory ->
//!   unique workspace-wide), returning `None` on any ambiguity so multi-testcase repositories
//!   never cross-contaminate.
//! - **Step B (Iterative Tarjan SCC + Bottom-Up Topological Transitive Composition):**
//!   Computes reverse-topological SCC order iteratively (zero recursion stack-overflow risk)
//!   and lifts `ParamEffect`, `ParamSinkSummary`, `RetEffect`, and `ParamStrTransfer` facts
//!   transitively across arbitrary N-hop call chains up to `MAX_COMPOSED_HOPS`.
//! - **Step C (Sound Cross-File Caller Verification):**
//!   Sequentially simulates each non-test function's outgoing calls with compact per-local
//!   state to emit proof-carrying cross-file [`IpcFinding`]s (with ordered multi-file traces
//!   for SARIF `codeFlows`) for UAF (`23`), Double-Free (`24`), NULL Deref (`22`),
//!   Divide-by-Zero (`28`), Buffer Overflow / OOB Read (`26`/`27`), Out-Param mutations, and
//!   Differential Noninterference injection & custom-sanitizer verification (`1..=12`, `25`).

use std::collections::{HashMap, HashSet};

use crate::oracle::{NoninterferenceWitness, SinkGrammar, check_noninterference};
use crate::summary::{
    CallArgVal, OutParamEffect, ParamEffect, ParamSinkSummary, ParamStrTransfer, RetEffect,
    VmCallSite, VmFileSummary, VmFuncSummary, VmImport,
};

// =============================================================================
// Strict Resource & Composition Caps (O(V + E) across 200K+ files / 500K+ fns)
// =============================================================================

const MAX_COMPOSED_EFFECTS: usize = 16;
const MAX_COMPOSED_SINKS: usize = 12;
const MAX_COMPOSED_TRANSFERS: usize = 8;
const MAX_COMPOSED_HOPS: u8 = 8;
const MAX_FINDINGS_PER_WORKSPACE: usize = 65_536;

// =============================================================================
// Public API Types
// =============================================================================

/// A proof-carrying cross-file finding emitted by Maple-MVM Whole-Repo Bi-Abductive IPC.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IpcFinding {
    /// File ID (matching `VmFileSummary.file_id`) where the primary finding is reported.
    pub file_id: u32,
    /// Built-in Maple SAST `rule_id` (`1..=12`, `22`, `23`, `24`, `26`, `27`, `28`).
    pub rule_id: u32,
    /// Exact UTF-8 byte span `(start, end)` in `file_id`.
    pub span: (u32, u32),
    /// Concrete cross-file witness / message.
    pub message: String,
    /// Ordered cross-file proof trace steps `(file_id, span, description)` for SARIF `codeFlows`!
    pub trace: Vec<(u32, (u32, u32), String)>,
}

/// Complete output of whole-repo bi-abductive IPC composition & verification.
#[derive(Clone, Debug, Default)]
pub struct IpcOutcome {
    pub findings: Vec<IpcFinding>,
    /// Sink sites `(file_id, rule_id, (start, end))` formally certified safe across files
    /// (e.g., cross-file custom sanitizer proven noninterferent via live Differential Noninterference!).
    pub certified_safe: Vec<(u32, u32, (u32, u32))>,
    /// Number of cross-file call edges resolved by the closed-world IPC linker.
    pub resolved_edges: usize,
}

// =============================================================================
// Public Entry Point
// =============================================================================

/// Runs whole-repo compositional bi-abductive IPC linking, bottom-up transitive
/// summary composition, and cross-file caller verification across `files`.
pub fn analyze_workspace_ipc(files: &[VmFileSummary]) -> IpcOutcome {
    if files.len() < 2 {
        return IpcOutcome::default();
    }

    // Step A: Flatten functions & build strict closed-world symbol index.
    let mut funcs: Vec<&VmFuncSummary> = Vec::new();
    let mut file_dirs: HashMap<u32, String> = HashMap::with_capacity(files.len());
    let mut file_imports: HashMap<u32, &[VmImport]> = HashMap::with_capacity(files.len());
    let mut file_langs: HashMap<u32, LangFamily> = HashMap::with_capacity(files.len());
    let mut file_paths_norm: HashMap<u32, String> = HashMap::with_capacity(files.len());

    let total_fns: usize = files.iter().map(|f| f.functions.len()).sum();
    funcs.reserve(total_fns);

    for f in files {
        let norm_path = f.path.replace('\\', "/").to_ascii_lowercase();
        let dir = path_parent_dir(&f.path);
        file_dirs.insert(f.file_id, dir);
        file_imports.insert(f.file_id, f.imports.as_slice());
        file_langs.insert(f.file_id, lang_family(f.language));
        file_paths_norm.insert(f.file_id, norm_path);
        for func in &f.functions {
            funcs.push(func);
        }
    }

    let n_funcs = funcs.len();
    if n_funcs == 0 {
        return IpcOutcome::default();
    }

    let index = IpcSymbolIndex::build(files, &funcs, &file_dirs, &file_paths_norm);

    // Resolve every outgoing call site in every function.
    let mut resolved_calls: Vec<Vec<Option<usize>>> = Vec::with_capacity(n_funcs);
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n_funcs];
    let mut resolved_edges = 0usize;

    for (caller_gid, caller) in funcs.iter().enumerate() {
        let caller_dir = file_dirs
            .get(&caller.file_id)
            .map(String::as_str)
            .unwrap_or("");
        let imports = file_imports.get(&caller.file_id).copied().unwrap_or(&[]);
        let caller_fam = lang_family(caller.language);

        let mut row = Vec::with_capacity(caller.calls.len());
        for call in &caller.calls {
            let callee_opt = index.resolve(caller, caller_dir, caller_fam, call, imports);
            if let Some(callee_gid) = callee_opt {
                if funcs[callee_gid].file_id != caller.file_id {
                    resolved_edges += 1;
                }
                if callee_gid != caller_gid {
                    adj[caller_gid].push(callee_gid);
                }
            }
            row.push(callee_opt);
        }
        resolved_calls.push(row);
    }

    if resolved_edges == 0 {
        return IpcOutcome::default();
    }

    // Step B: Iterative Tarjan SCC -> bottom-up topological transitive composition.
    let sccs = iterative_tarjan_sccs(n_funcs, &adj);
    let mut composed: Vec<ComposedSummary> = funcs
        .iter()
        .map(|f| ComposedSummary::from_local(f))
        .collect();

    for scc in &sccs {
        let passes = if scc.len() > 1 { 2 } else { 1 };
        for _ in 0..passes {
            for &caller_gid in scc {
                compose_caller_summary(
                    caller_gid,
                    funcs[caller_gid],
                    &funcs,
                    &resolved_calls[caller_gid],
                    &mut composed,
                );
            }
        }
    }

    // Step C: Sound Cross-File Caller Verification.
    let mut findings: Vec<IpcFinding> = Vec::new();
    let mut emitted_dedup: HashSet<(u32, u32, (u32, u32))> = HashSet::new();
    let mut vulnerable_sinks: HashSet<(u32, u32, (u32, u32))> = HashSet::new();
    let mut candidate_safe: Vec<(u32, u32, (u32, u32))> = Vec::new();

    for (caller_gid, caller) in funcs.iter().enumerate() {
        if caller.is_test || caller.calls.is_empty() {
            continue;
        }
        if findings.len() >= MAX_FINDINGS_PER_WORKSPACE {
            break;
        }
        verify_caller_cross_file(
            caller,
            &funcs,
            &resolved_calls[caller_gid],
            &composed,
            &mut findings,
            &mut emitted_dedup,
            &mut vulnerable_sinks,
            &mut candidate_safe,
        );
    }

    // Filter certified_safe so NO site proven vulnerable on ANY path is ever suppressed!
    let mut safe_seen: HashSet<(u32, u32, (u32, u32))> = HashSet::new();
    let mut certified_safe = Vec::new();
    for entry in candidate_safe {
        if !vulnerable_sinks.contains(&entry) && safe_seen.insert(entry) {
            certified_safe.push(entry);
        }
    }

    IpcOutcome {
        findings,
        certified_safe,
        resolved_edges,
    }
}

// =============================================================================
// Step A: Language Family & Strict Closed-World Symbol Index
// =============================================================================

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
enum LangFamily {
    CCpp,
    JsTs,
    Php,
    Exact(&'static str),
}

#[inline]
fn lang_family(lang: &'static str) -> LangFamily {
    match lang {
        "c" | "cpp" => LangFamily::CCpp,
        "javascript" | "typescript" => LangFamily::JsTs,
        "php" | "php_only" => LangFamily::Php,
        other => LangFamily::Exact(other),
    }
}

struct IpcSymbolIndex {
    /// Tier 1: `(file_id, class_lower, method_lower)` -> matching global indices in file
    by_file_class_method: HashMap<(u32, String, String), Vec<usize>>,
    /// Tier 1: `(file_id, fn_name_lower)` for top-level non-method fns -> global indices in file
    by_file_top_fn: HashMap<(u32, String), Vec<usize>>,
    /// Tier 2 helper: `(lang_fam, dir, module_stem)` -> file IDs
    dir_stem_to_files: HashMap<(LangFamily, String, String), Vec<u32>>,
    /// Tier 2 helper: `(lang_fam, module_stem)` -> file IDs across workspace
    stem_to_files: HashMap<(LangFamily, String), Vec<u32>>,
    /// Tier 2 helper: `file_id -> normalized lowercase path` for suffix matching
    file_paths_norm: HashMap<u32, String>,
    /// Tier 3: `(lang_fam, dir, class_lower, method_lower)` -> matching global indices
    by_dir_class_method: HashMap<(LangFamily, String, String, String), Vec<usize>>,
    /// Tier 3: `(lang_fam, dir, fn_name_lower)` for top-level non-method fns
    by_dir_top_fn: HashMap<(LangFamily, String, String), Vec<usize>>,
    /// Tier 4: `(lang_fam, class_lower, method_lower)` -> all matching global indices in workspace
    by_ws_class_method: HashMap<(LangFamily, String, String), Vec<usize>>,
    /// Tier 4: `(lang_fam, fn_name_lower)` for top-level non-method fns in workspace
    by_ws_top_fn: HashMap<(LangFamily, String), Vec<usize>>,
}

impl IpcSymbolIndex {
    fn build(
        files: &[VmFileSummary],
        funcs: &[&VmFuncSummary],
        file_dirs: &HashMap<u32, String>,
        file_paths_norm: &HashMap<u32, String>,
    ) -> Self {
        let mut by_file_class_method: HashMap<(u32, String, String), Vec<usize>> = HashMap::new();
        let mut by_file_top_fn: HashMap<(u32, String), Vec<usize>> = HashMap::new();
        let mut dir_stem_to_files: HashMap<(LangFamily, String, String), Vec<u32>> = HashMap::new();
        let mut stem_to_files: HashMap<(LangFamily, String), Vec<u32>> = HashMap::new();
        let mut by_dir_class_method: HashMap<(LangFamily, String, String, String), Vec<usize>> =
            HashMap::new();
        let mut by_dir_top_fn: HashMap<(LangFamily, String, String), Vec<usize>> = HashMap::new();
        let mut by_ws_class_method: HashMap<(LangFamily, String, String), Vec<usize>> =
            HashMap::new();
        let mut by_ws_top_fn: HashMap<(LangFamily, String), Vec<usize>> = HashMap::new();

        for f in files {
            let fam = lang_family(f.language);
            let dir = file_dirs.get(&f.file_id).cloned().unwrap_or_default();
            let stem = path_module_stem(&f.path);
            if !stem.is_empty() {
                dir_stem_to_files
                    .entry((fam, dir, stem.clone()))
                    .or_default()
                    .push(f.file_id);
                stem_to_files
                    .entry((fam, stem))
                    .or_default()
                    .push(f.file_id);
            }
        }

        for (gid, func) in funcs.iter().enumerate() {
            if is_unresolvable_target_name(&func.name) {
                continue;
            }
            let fam = lang_family(func.language);
            let nlow = func.name.to_ascii_lowercase();
            let dir = file_dirs.get(&func.file_id).cloned().unwrap_or_default();

            if let Some(cls) = &func.class_name {
                let clow = cls.to_ascii_lowercase();
                if clow.is_empty() {
                    continue;
                }
                by_file_class_method
                    .entry((func.file_id, clow.clone(), nlow.clone()))
                    .or_default()
                    .push(gid);
                by_dir_class_method
                    .entry((fam, dir, clow.clone(), nlow.clone()))
                    .or_default()
                    .push(gid);
                by_ws_class_method
                    .entry((fam, clow, nlow))
                    .or_default()
                    .push(gid);
            } else if !func.is_method {
                by_file_top_fn
                    .entry((func.file_id, nlow.clone()))
                    .or_default()
                    .push(gid);
                by_dir_top_fn
                    .entry((fam, dir, nlow.clone()))
                    .or_default()
                    .push(gid);
                by_ws_top_fn.entry((fam, nlow)).or_default().push(gid);
            }
        }

        Self {
            by_file_class_method,
            by_file_top_fn,
            dir_stem_to_files,
            stem_to_files,
            file_paths_norm: file_paths_norm.clone(),
            by_dir_class_method,
            by_dir_top_fn,
            by_ws_class_method,
            by_ws_top_fn,
        }
    }

    fn resolve(
        &self,
        caller: &VmFuncSummary,
        caller_dir: &str,
        caller_fam: LangFamily,
        call: &VmCallSite,
        imports: &[VmImport],
    ) -> Option<usize> {
        let leaf_low = call.callee_method.trim().to_ascii_lowercase();
        if leaf_low.is_empty() || is_unresolvable_target_name(&leaf_low) {
            return None;
        }

        let full_low = call.callee_full.trim().to_ascii_lowercase();
        let (qual_opt, _) = split_qualifier(&full_low);
        let is_self_recv = matches!(qual_opt.as_deref(), Some("this" | "self" | "$this" | "cls"));

        // Receiver class known statically (from `receiver_type` or `this`/`self` inside a class).
        let recv_class_low: Option<String> = if let Some(rty) = &call.receiver_type {
            let leaf = type_leaf_lower(rty);
            (!leaf.is_empty()).then_some(leaf)
        } else if is_self_recv {
            caller.class_name.as_deref().map(str::to_ascii_lowercase)
        } else {
            None
        };

        // Explicit non-self qualifier leaf (e.g. `UserRepo` in `UserRepo::find` or `util` in `util.helper`).
        let qual_leaf_opt: Option<String> = if let Some(q) = &qual_opt
            && !is_self_recv
        {
            let ql = q
                .rsplit(['.', ':', '\\', '/'])
                .next()
                .unwrap_or(q)
                .trim_start_matches('$')
                .to_string();
            (!ql.is_empty()).then_some(ql)
        } else {
            None
        };

        // ---------------------------------------------------------------------
        // Tier 1: Same file (strictly unique)
        // ---------------------------------------------------------------------
        if let Some(clow) = &recv_class_low
            && let Some(cands) =
                self.by_file_class_method
                    .get(&(caller.file_id, clow.clone(), leaf_low.clone()))
        {
            return unique_only(cands);
        }
        if qual_opt.is_none()
            && let Some(cls) = &caller.class_name
            && let Some(cands) = self.by_file_class_method.get(&(
                caller.file_id,
                cls.to_ascii_lowercase(),
                leaf_low.clone(),
            ))
        {
            return unique_only(cands);
        }
        if let Some(qleaf) = &qual_leaf_opt
            && let Some(cands) =
                self.by_file_class_method
                    .get(&(caller.file_id, qleaf.clone(), leaf_low.clone()))
        {
            return unique_only(cands);
        }
        if qual_opt.is_none()
            && let Some(cands) = self.by_file_top_fn.get(&(caller.file_id, leaf_low.clone()))
        {
            return unique_only(cands);
        }

        // ---------------------------------------------------------------------
        // Tier 2: Explicitly imported file(s) from `VmFileSummary.imports`
        // ---------------------------------------------------------------------
        if !imports.is_empty() {
            match self.resolve_via_imports(
                caller_dir,
                caller_fam,
                qual_opt.as_deref(),
                qual_leaf_opt.as_deref(),
                recv_class_low.as_deref(),
                &leaf_low,
                imports,
            ) {
                ImportMatch::Unique(gid) => return Some(gid),
                ImportMatch::Ambiguous => return None,
                ImportMatch::NotFound => {}
            }
        }

        // ---------------------------------------------------------------------
        // Tier 3: Same parent directory (strictly unique `len == 1`)
        // ---------------------------------------------------------------------
        if let Some(clow) = &recv_class_low
            && let Some(cands) = self.by_dir_class_method.get(&(
                caller_fam,
                caller_dir.to_string(),
                clow.clone(),
                leaf_low.clone(),
            ))
        {
            return unique_only(cands);
        }
        if let Some(qleaf) = &qual_leaf_opt
            && let Some(cands) = self.by_dir_class_method.get(&(
                caller_fam,
                caller_dir.to_string(),
                qleaf.clone(),
                leaf_low.clone(),
            ))
        {
            return unique_only(cands);
        }
        if qual_opt.is_none() {
            if let Some(cls) = &caller.class_name
                && let Some(cands) = self.by_dir_class_method.get(&(
                    caller_fam,
                    caller_dir.to_string(),
                    cls.to_ascii_lowercase(),
                    leaf_low.clone(),
                ))
            {
                return unique_only(cands);
            }
            if let Some(cands) =
                self.by_dir_top_fn
                    .get(&(caller_fam, caller_dir.to_string(), leaf_low.clone()))
            {
                return unique_only(cands);
            }
        }

        // ---------------------------------------------------------------------
        // Tier 4: Workspace-wide strictly unique (`len == 1` across entire repo)
        // ---------------------------------------------------------------------
        if let Some(clow) = &recv_class_low
            && let Some(cands) =
                self.by_ws_class_method
                    .get(&(caller_fam, clow.clone(), leaf_low.clone()))
        {
            return unique_only(cands);
        }
        if let Some(qleaf) = &qual_leaf_opt
            && let Some(cands) =
                self.by_ws_class_method
                    .get(&(caller_fam, qleaf.clone(), leaf_low.clone()))
        {
            return unique_only(cands);
        }
        if qual_opt.is_none() {
            if let Some(cls) = &caller.class_name
                && let Some(cands) = self.by_ws_class_method.get(&(
                    caller_fam,
                    cls.to_ascii_lowercase(),
                    leaf_low.clone(),
                ))
            {
                return unique_only(cands);
            }
            if let Some(cands) = self.by_ws_top_fn.get(&(caller_fam, leaf_low)) {
                return unique_only(cands);
            }
        }

        None
    }

    #[allow(clippy::too_many_arguments)]
    fn resolve_via_imports(
        &self,
        caller_dir: &str,
        caller_fam: LangFamily,
        qual_opt: Option<&str>,
        qual_leaf_opt: Option<&str>,
        recv_class_low: Option<&str>,
        leaf_low: &str,
        imports: &[VmImport],
    ) -> ImportMatch {
        let mut found: Vec<usize> = Vec::new();

        for imp in imports {
            let mod_stem = module_stem_lower(&imp.module);
            let target_dir = resolve_import_dir(caller_dir, &imp.module);

            // Case 1: Method call with known receiver class imported from module (`from db import UserRepo`)
            if let Some(clow) = recv_class_low {
                let imports_class = imp
                    .names
                    .iter()
                    .any(|n| n.eq_ignore_ascii_case(clow) || n == "*")
                    || imp
                        .alias
                        .as_deref()
                        .is_some_and(|a| a.eq_ignore_ascii_case(clow))
                    || mod_stem == clow
                    || imp.names.is_empty();
                if imports_class {
                    self.collect_class_method_in_module(
                        caller_fam,
                        &target_dir,
                        &imp.module,
                        &mod_stem,
                        clow,
                        leaf_low,
                        &mut found,
                    );
                }
            }

            // Case 2: Unqualified function call (`from mod import foo`, `require_once 'mod.php'`, `#include "mod.h"`)
            if qual_opt.is_none() {
                let explicit_match = imp.names.iter().any(|n| {
                    let nl = n.to_ascii_lowercase();
                    nl == leaf_low || nl == "*"
                }) || imp
                    .alias
                    .as_deref()
                    .is_some_and(|a| a.eq_ignore_ascii_case(leaf_low));

                if explicit_match {
                    let target_name = if imp
                        .alias
                        .as_deref()
                        .is_some_and(|a| a.eq_ignore_ascii_case(leaf_low))
                        && imp.names.len() == 1
                    {
                        imp.names[0].to_ascii_lowercase()
                    } else {
                        leaf_low.to_string()
                    };
                    self.collect_top_fn_in_module(
                        caller_fam,
                        &target_dir,
                        &imp.module,
                        &mod_stem,
                        &target_name,
                        &mut found,
                    );
                } else if imp.module.contains("::") {
                    // Rust `use crate::service::load_report;` / `use crate::service::*;`
                    let parts: Vec<&str> = imp.module.split("::").collect();
                    if parts.len() >= 2 {
                        let last = parts[parts.len() - 1].trim().to_ascii_lowercase();
                        let penult = parts[parts.len() - 2].trim().to_ascii_lowercase();
                        if last == leaf_low || last == "*" {
                            self.collect_top_fn_in_module(
                                caller_fam,
                                &target_dir,
                                &imp.module,
                                &penult,
                                leaf_low,
                                &mut found,
                            );
                        }
                    }
                } else if imp.names.is_empty() && !mod_stem.is_empty() {
                    // Include / wildcard module import (PHP `require_once`, C `#include`, etc.)
                    self.collect_top_fn_in_module(
                        caller_fam,
                        &target_dir,
                        &imp.module,
                        &mod_stem,
                        leaf_low,
                        &mut found,
                    );
                }
            }

            // Case 3: Qualified module/class call (`mod.foo(...)`, `alias.foo(...)`)
            if let Some(qleaf) = qual_leaf_opt {
                let qual_matches_mod = qleaf == mod_stem
                    || imp
                        .alias
                        .as_deref()
                        .is_some_and(|a| a.eq_ignore_ascii_case(qleaf))
                    || imp.names.iter().any(|n| n.eq_ignore_ascii_case(qleaf));
                if qual_matches_mod {
                    self.collect_top_fn_in_module(
                        caller_fam,
                        &target_dir,
                        &imp.module,
                        &mod_stem,
                        leaf_low,
                        &mut found,
                    );
                    self.collect_class_method_in_module(
                        caller_fam,
                        &target_dir,
                        &imp.module,
                        &mod_stem,
                        qleaf,
                        leaf_low,
                        &mut found,
                    );
                }
            }
        }

        found.sort_unstable();
        found.dedup();
        match found.len() {
            0 => ImportMatch::NotFound,
            1 => ImportMatch::Unique(found[0]),
            _ => ImportMatch::Ambiguous,
        }
    }

    fn candidate_files_for_module(
        &self,
        fam: LangFamily,
        prefer_dir: &str,
        raw_module: &str,
        mod_stem: &str,
    ) -> Vec<u32> {
        if mod_stem.is_empty() {
            return Vec::new();
        }
        // 1. Prefer exact directory + module stem match (never crosses into sibling testcase dirs).
        if let Some(fids) =
            self.dir_stem_to_files
                .get(&(fam, prefer_dir.to_string(), mod_stem.to_string()))
        {
            return fids.clone();
        }
        // 2. Fallback: workspace-wide module stem match, narrowed by normalized path suffix if present.
        let Some(ws_fids) = self.stem_to_files.get(&(fam, mod_stem.to_string())) else {
            return Vec::new();
        };
        let clean_suffix = normalize_import_suffix(raw_module);
        if !clean_suffix.is_empty() && clean_suffix.contains('/') {
            let narrowed: Vec<u32> = ws_fids
                .iter()
                .copied()
                .filter(|fid| {
                    self.file_paths_norm
                        .get(fid)
                        .is_some_and(|p| p.ends_with(&clean_suffix) || p.contains(&clean_suffix))
                })
                .collect();
            if !narrowed.is_empty() {
                return narrowed;
            }
        }
        ws_fids.clone()
    }

    fn collect_top_fn_in_module(
        &self,
        fam: LangFamily,
        prefer_dir: &str,
        raw_module: &str,
        mod_stem: &str,
        fn_name_low: &str,
        out: &mut Vec<usize>,
    ) {
        let fids = self.candidate_files_for_module(fam, prefer_dir, raw_module, mod_stem);
        for fid in fids {
            if let Some(cands) = self.by_file_top_fn.get(&(fid, fn_name_low.to_string())) {
                out.extend(cands.iter().copied());
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn collect_class_method_in_module(
        &self,
        fam: LangFamily,
        prefer_dir: &str,
        raw_module: &str,
        mod_stem: &str,
        class_low: &str,
        method_low: &str,
        out: &mut Vec<usize>,
    ) {
        let fids = self.candidate_files_for_module(fam, prefer_dir, raw_module, mod_stem);
        for fid in fids {
            if let Some(cands) =
                self.by_file_class_method
                    .get(&(fid, class_low.to_string(), method_low.to_string()))
            {
                out.extend(cands.iter().copied());
            }
        }
    }
}

enum ImportMatch {
    Unique(usize),
    Ambiguous,
    NotFound,
}

#[inline]
fn unique_only(cands: &[usize]) -> Option<usize> {
    if cands.len() == 1 {
        Some(cands[0])
    } else {
        None
    }
}

#[inline]
fn is_unresolvable_target_name(name: &str) -> bool {
    name.is_empty()
        || name == "<module>"
        || name.eq_ignore_ascii_case("main")
        || name.starts_with("__closure_")
}

// =============================================================================
// Step B: Iterative Tarjan SCC + Bottom-Up Topological Transitive Composition
// =============================================================================

/// Iterative Tarjan's Strongly Connected Components algorithm ($O(V + E)$, zero recursion).
/// Emits SCCs in reverse topological order: **callees BEFORE callers**!
fn iterative_tarjan_sccs(n: usize, adj: &[Vec<usize>]) -> Vec<Vec<usize>> {
    const UNVISITED: u32 = u32::MAX;
    let mut index_counter: u32 = 0;
    let mut indices = vec![UNVISITED; n];
    let mut lowlink = vec![0u32; n];
    let mut on_stack = vec![false; n];
    let mut tarjan_stack: Vec<usize> = Vec::new();
    let mut call_stack: Vec<(usize, usize)> = Vec::new();
    let mut sccs: Vec<Vec<usize>> = Vec::new();

    for start in 0..n {
        if indices[start] != UNVISITED {
            continue;
        }
        indices[start] = index_counter;
        lowlink[start] = index_counter;
        index_counter = index_counter.saturating_add(1);
        tarjan_stack.push(start);
        on_stack[start] = true;
        call_stack.push((start, 0));

        while let Some((v, next_i)) = call_stack.last_mut() {
            let u = *v;
            if *next_i < adj[u].len() {
                let w = adj[u][*next_i];
                *next_i += 1;
                if w >= n {
                    continue;
                }
                if indices[w] == UNVISITED {
                    indices[w] = index_counter;
                    lowlink[w] = index_counter;
                    index_counter = index_counter.saturating_add(1);
                    tarjan_stack.push(w);
                    on_stack[w] = true;
                    call_stack.push((w, 0));
                } else if on_stack[w] {
                    lowlink[u] = lowlink[u].min(indices[w]);
                }
            } else {
                call_stack.pop();
                if let Some(&(parent, _)) = call_stack.last() {
                    lowlink[parent] = lowlink[parent].min(lowlink[u]);
                }
                if lowlink[u] == indices[u] {
                    let mut scc = Vec::new();
                    while let Some(w) = tarjan_stack.pop() {
                        on_stack[w] = false;
                        scc.push(w);
                        if w == u {
                            break;
                        }
                    }
                    sccs.push(scc);
                }
            }
        }
    }

    sccs
}

#[derive(Clone, Debug)]
struct ComposedRet {
    effect: RetEffect,
    origin_file_id: u32,
    origin_span: (u32, u32),
    origin_name: String,
    hops: u8,
    chain: Vec<(u32, (u32, u32), String)>,
}

#[derive(Clone, Debug)]
struct ComposedParamEffect {
    effect: ParamEffect,
    origin_file_id: u32,
    origin_name: String,
    hops: u8,
    chain: Vec<(u32, (u32, u32), String)>,
}

#[derive(Clone, Debug)]
struct ComposedParamSink {
    sink: ParamSinkSummary,
    origin_file_id: u32,
    origin_name: String,
    hops: u8,
    chain: Vec<(u32, (u32, u32), String)>,
}

#[derive(Clone, Debug)]
struct ComposedStrTransfer {
    transfer: ParamStrTransfer,
    origin_file_id: u32,
    origin_span: (u32, u32),
    origin_name: String,
    hops: u8,
    chain: Vec<(u32, (u32, u32), String)>,
}

#[derive(Clone, Debug)]
struct ComposedSummary {
    ret: ComposedRet,
    param_effects: Vec<ComposedParamEffect>,
    param_sinks: Vec<ComposedParamSink>,
    str_transfers: Vec<ComposedStrTransfer>,
}

impl ComposedSummary {
    fn from_local(f: &VmFuncSummary) -> Self {
        let ret = ComposedRet {
            effect: f.ret_effect.clone(),
            origin_file_id: f.file_id,
            origin_span: f.span,
            origin_name: f.qualified_name.clone(),
            hops: 0,
            chain: Vec::new(),
        };
        let param_effects = f
            .param_effects
            .iter()
            .take(MAX_COMPOSED_EFFECTS)
            .cloned()
            .map(|effect| ComposedParamEffect {
                effect,
                origin_file_id: f.file_id,
                origin_name: f.qualified_name.clone(),
                hops: 0,
                chain: Vec::new(),
            })
            .collect();
        let param_sinks = f
            .param_sinks
            .iter()
            .take(MAX_COMPOSED_SINKS)
            .cloned()
            .map(|sink| ComposedParamSink {
                sink,
                origin_file_id: f.file_id,
                origin_name: f.qualified_name.clone(),
                hops: 0,
                chain: Vec::new(),
            })
            .collect();
        let str_transfers = f
            .str_transfers
            .iter()
            .take(MAX_COMPOSED_TRANSFERS)
            .cloned()
            .map(|transfer| ComposedStrTransfer {
                transfer,
                origin_file_id: f.file_id,
                origin_span: f.span,
                origin_name: f.qualified_name.clone(),
                hops: 0,
                chain: Vec::new(),
            })
            .collect();
        Self {
            ret,
            param_effects,
            param_sinks,
            str_transfers,
        }
    }
}

fn compose_caller_summary(
    caller_gid: usize,
    caller: &VmFuncSummary,
    funcs: &[&VmFuncSummary],
    caller_resolved: &[Option<usize>],
    composed: &mut [ComposedSummary],
) {
    if caller.calls.is_empty() {
        return;
    }

    let mut new_effects: Vec<ComposedParamEffect> = Vec::new();
    let mut new_sinks: Vec<ComposedParamSink> = Vec::new();
    let mut new_transfers: Vec<ComposedStrTransfer> = Vec::new();
    let mut new_ret: Option<ComposedRet> = None;

    let caller_ret_unknown = composed[caller_gid].ret.effect == RetEffect::Unknown;

    for (ci, call) in caller.calls.iter().enumerate() {
        let Some(callee_gid) = caller_resolved.get(ci).copied().flatten() else {
            continue;
        };
        if callee_gid == caller_gid {
            continue;
        }
        let callee_fn = funcs[callee_gid];
        let callee_sum = &composed[callee_gid];

        // 1. Transitive `CallerParam(p)` Propagation (arbitrary N-hop depth <= MAX_COMPOSED_HOPS).
        for (j, arg) in call.args.iter().enumerate() {
            let CallArgVal::CallerParam(p) = *arg else {
                continue;
            };
            let j_u8 = match u8::try_from(j) {
                Ok(v) => v,
                Err(_) => continue,
            };

            // Lift callee ParamEffects on param j -> caller param p.
            for ceff in &callee_sum.param_effects {
                if ceff.hops >= MAX_COMPOSED_HOPS || param_effect_param(&ceff.effect) != j_u8 {
                    continue;
                }
                let lifted = remap_param_effect(&ceff.effect, p);
                let mut chain = Vec::with_capacity(ceff.chain.len() + 1);
                chain.push((
                    caller.file_id,
                    call.span,
                    format!(
                        "`{}` forwards argument to `{}`",
                        caller.qualified_name, callee_fn.qualified_name
                    ),
                ));
                chain.extend(ceff.chain.iter().cloned());
                new_effects.push(ComposedParamEffect {
                    effect: lifted,
                    origin_file_id: ceff.origin_file_id,
                    origin_name: ceff.origin_name.clone(),
                    hops: ceff.hops.saturating_add(1),
                    chain,
                });
            }

            // Lift callee unsanitized ParamSinkSummary on param j -> caller param p.
            for csink in &callee_sum.param_sinks {
                if csink.hops >= MAX_COMPOSED_HOPS
                    || csink.sink.locally_sanitized
                    || csink.sink.param != j_u8
                {
                    continue;
                }
                let mut lifted = csink.sink.clone();
                lifted.param = p;
                let mut chain = Vec::with_capacity(csink.chain.len() + 1);
                chain.push((
                    caller.file_id,
                    call.span,
                    format!(
                        "`{}` forwards argument to `{}`",
                        caller.qualified_name, callee_fn.qualified_name
                    ),
                ));
                chain.extend(csink.chain.iter().cloned());
                new_sinks.push(ComposedParamSink {
                    sink: lifted,
                    origin_file_id: csink.origin_file_id,
                    origin_name: csink.origin_name.clone(),
                    hops: csink.hops.saturating_add(1),
                    chain,
                });
            }
        }

        // 2. Exact Transitive Return-Value & Sanitizer-Transfer Propagation (`returned_call`).
        if caller.returned_call == Some(call.call_idx) {
            if caller_ret_unknown && new_ret.is_none() && callee_sum.ret.hops < MAX_COMPOSED_HOPS {
                let propagated_eff = match &callee_sum.ret.effect {
                    RetEffect::TaintedSource
                    | RetEffect::TaintedInt
                    | RetEffect::MayBeNull
                    | RetEffect::ConstInt(_)
                    | RetEffect::ConstStr(_) => Some(callee_sum.ret.effect.clone()),
                    RetEffect::AllocHeap {
                        cap,
                        param_cap,
                        elem_bytes,
                    } => {
                        if let Some(j) = *param_cap {
                            match call.args.get(j as usize) {
                                Some(CallArgVal::ConstInt(n)) => Some(RetEffect::AllocHeap {
                                    cap: Some(*n),
                                    param_cap: None,
                                    elem_bytes: *elem_bytes,
                                }),
                                Some(CallArgVal::CallerParam(p)) => Some(RetEffect::AllocHeap {
                                    cap: None,
                                    param_cap: Some(*p),
                                    elem_bytes: *elem_bytes,
                                }),
                                _ => Some(RetEffect::AllocHeap {
                                    cap: *cap,
                                    param_cap: None,
                                    elem_bytes: *elem_bytes,
                                }),
                            }
                        } else {
                            Some(RetEffect::AllocHeap {
                                cap: *cap,
                                param_cap: None,
                                elem_bytes: *elem_bytes,
                            })
                        }
                    }
                    RetEffect::ParamForward(j) => match call.args.get(*j as usize) {
                        Some(CallArgVal::CallerParam(p)) => Some(RetEffect::ParamForward(*p)),
                        Some(CallArgVal::TaintedStr) => Some(RetEffect::TaintedSource),
                        Some(CallArgVal::TaintedInt) => Some(RetEffect::TaintedInt),
                        Some(CallArgVal::Null) => Some(RetEffect::MayBeNull),
                        Some(CallArgVal::ConstInt(k)) => Some(RetEffect::ConstInt(*k)),
                        Some(CallArgVal::ConstStr(s)) => Some(RetEffect::ConstStr(s.clone())),
                        Some(CallArgVal::LocalAlloc {
                            cap, elem_bytes, ..
                        }) => Some(RetEffect::AllocHeap {
                            cap: (*cap >= 0).then_some(*cap),
                            param_cap: None,
                            elem_bytes: *elem_bytes,
                        }),
                        Some(CallArgVal::PriorCallResult(prev)) => caller_resolved
                            .get(*prev as usize)
                            .copied()
                            .flatten()
                            .and_then(|pgid| {
                                let pe = &composed[pgid].ret.effect;
                                (!matches!(pe, RetEffect::Unknown | RetEffect::ParamForward(_)))
                                    .then(|| pe.clone())
                            }),
                        _ => None,
                    },
                    RetEffect::Unknown => None,
                };

                if let Some(eff) = propagated_eff {
                    let mut chain = Vec::with_capacity(callee_sum.ret.chain.len() + 1);
                    chain.extend(callee_sum.ret.chain.iter().cloned());
                    chain.push((
                        caller.file_id,
                        call.span,
                        format!(
                            "`{}` returns result of `{}`",
                            caller.qualified_name, callee_fn.qualified_name
                        ),
                    ));
                    new_ret = Some(ComposedRet {
                        effect: eff,
                        origin_file_id: callee_sum.ret.origin_file_id,
                        origin_span: callee_sum.ret.origin_span,
                        origin_name: callee_sum.ret.origin_name.clone(),
                        hops: callee_sum.ret.hops.saturating_add(1),
                        chain,
                    });
                }
            }

            // Lift ParamStrTransfer if caller returns `callee(CallerParam(p))`!
            for ctr in &callee_sum.str_transfers {
                if ctr.hops >= MAX_COMPOSED_HOPS {
                    continue;
                }
                if let Some(&CallArgVal::CallerParam(p)) =
                    call.args.get(ctr.transfer.param as usize)
                {
                    let mut lifted = ctr.transfer.clone();
                    lifted.param = p;
                    let mut chain = Vec::with_capacity(ctr.chain.len() + 1);
                    chain.push((
                        caller.file_id,
                        call.span,
                        format!(
                            "`{}` delegates string transformation to `{}`",
                            caller.qualified_name, callee_fn.qualified_name
                        ),
                    ));
                    chain.extend(ctr.chain.iter().cloned());
                    new_transfers.push(ComposedStrTransfer {
                        transfer: lifted,
                        origin_file_id: ctr.origin_file_id,
                        origin_span: ctr.origin_span,
                        origin_name: ctr.origin_name.clone(),
                        hops: ctr.hops.saturating_add(1),
                        chain,
                    });
                }
            }
        }
    }

    // Apply collected lifts with deduplication & strict caps.
    let target = &mut composed[caller_gid];
    if let Some(r) = new_ret
        && target.ret.effect == RetEffect::Unknown
    {
        target.ret = r;
    }
    for ceff in new_effects {
        if target.param_effects.len() >= MAX_COMPOSED_EFFECTS {
            break;
        }
        if !target
            .param_effects
            .iter()
            .any(|e| e.effect == ceff.effect && e.origin_file_id == ceff.origin_file_id)
        {
            target.param_effects.push(ceff);
        }
    }
    for csink in new_sinks {
        if target.param_sinks.len() >= MAX_COMPOSED_SINKS {
            break;
        }
        if !target.param_sinks.iter().any(|s| {
            s.sink.param == csink.sink.param
                && s.sink.grammar == csink.sink.grammar
                && s.sink.span == csink.sink.span
                && s.origin_file_id == csink.origin_file_id
        }) {
            target.param_sinks.push(csink);
        }
    }
    for ctr in new_transfers {
        if target.str_transfers.len() >= MAX_COMPOSED_TRANSFERS {
            break;
        }
        if !target.str_transfers.iter().any(|t| {
            t.transfer.param == ctr.transfer.param && t.origin_file_id == ctr.origin_file_id
        }) {
            target.str_transfers.push(ctr);
        }
    }
}

fn param_effect_param(eff: &ParamEffect) -> u8 {
    match *eff {
        ParamEffect::Frees { param, .. }
        | ParamEffect::UncheckedDeref { param, .. }
        | ParamEffect::UncheckedDiv { param, .. }
        | ParamEffect::UncheckedIndex { param, .. }
        | ParamEffect::UncheckedLocalBufIndex { param, .. }
        | ParamEffect::MutatesOut { param, .. } => param,
    }
}

fn remap_param_effect(eff: &ParamEffect, new_param: u8) -> ParamEffect {
    match eff {
        ParamEffect::Frees { kind, span, .. } => ParamEffect::Frees {
            param: new_param,
            kind: *kind,
            span: *span,
        },
        ParamEffect::UncheckedDeref { span, .. } => ParamEffect::UncheckedDeref {
            param: new_param,
            span: *span,
        },
        ParamEffect::UncheckedDiv { span, .. } => ParamEffect::UncheckedDiv {
            param: new_param,
            span: *span,
        },
        ParamEffect::UncheckedIndex {
            index,
            is_write,
            span,
            ..
        } => ParamEffect::UncheckedIndex {
            param: new_param,
            index: *index,
            is_write: *is_write,
            span: *span,
        },
        ParamEffect::UncheckedLocalBufIndex {
            buf_cap,
            is_write,
            span,
            ..
        } => ParamEffect::UncheckedLocalBufIndex {
            param: new_param,
            buf_cap: *buf_cap,
            is_write: *is_write,
            span: *span,
        },
        ParamEffect::MutatesOut { effect, span, .. } => ParamEffect::MutatesOut {
            param: new_param,
            effect: effect.clone(),
            span: *span,
        },
    }
}

// =============================================================================
// Step C: Sound Cross-File Caller Verification
// =============================================================================

#[derive(Clone, Debug)]
enum LocalFact {
    Alloc {
        cap: Option<i128>,
        origin_file: u32,
        origin_span: (u32, u32),
        origin_desc: String,
    },
    Freed {
        free_file: u32,
        free_span: (u32, u32),
        free_desc: String,
        chain: Vec<(u32, (u32, u32), String)>,
    },
    Null {
        src_file: u32,
        src_span: (u32, u32),
        src_desc: String,
        chain: Vec<(u32, (u32, u32), String)>,
    },
    ConstInt {
        val: i128,
        src_file: u32,
        src_span: (u32, u32),
        src_desc: String,
    },
    TaintedStr {
        src_file: u32,
        src_span: (u32, u32),
        src_desc: String,
        chain: Vec<(u32, (u32, u32), String)>,
    },
    TaintedInt {
        src_file: u32,
        src_span: (u32, u32),
        src_desc: String,
        chain: Vec<(u32, (u32, u32), String)>,
    },
    SanitizedStr {
        sanitizer_file: u32,
        sanitizer_span: (u32, u32),
        sanitizer_name: String,
        call_span: (u32, u32),
        benign_out: String,
        probe_outputs: Vec<(SinkGrammar, String)>,
        chain: Vec<(u32, (u32, u32), String)>,
    },
}

impl LocalFact {
    fn origin_file(&self) -> u32 {
        match self {
            Self::Alloc { origin_file, .. } => *origin_file,
            Self::Freed { free_file, .. } => *free_file,
            Self::Null { src_file, .. }
            | Self::ConstInt { src_file, .. }
            | Self::TaintedStr { src_file, .. }
            | Self::TaintedInt { src_file, .. } => *src_file,
            Self::SanitizedStr { sanitizer_file, .. } => *sanitizer_file,
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn verify_caller_cross_file(
    caller: &VmFuncSummary,
    funcs: &[&VmFuncSummary],
    caller_resolved: &[Option<usize>],
    composed: &[ComposedSummary],
    findings: &mut Vec<IpcFinding>,
    emitted_dedup: &mut HashSet<(u32, u32, (u32, u32))>,
    vulnerable_sinks: &mut HashSet<(u32, u32, (u32, u32))>,
    candidate_safe: &mut Vec<(u32, u32, (u32, u32))>,
) {
    let mut local_state: HashMap<u32, LocalFact> = HashMap::new();
    let mut alloc_freed: HashMap<u32, LocalFact> = HashMap::new();
    let mut call_results: Vec<Option<LocalFact>> = vec![None; caller.calls.len()];
    let mut call_assigned_local: Vec<Option<u32>> = vec![None; caller.calls.len()];

    for (ci, call) in caller.calls.iter().enumerate() {
        call_assigned_local[ci] = call.assigned_local;

        let Some(callee_gid) = caller_resolved.get(ci).copied().flatten() else {
            continue;
        };
        let callee_fn = funcs[callee_gid];
        let callee_sum = &composed[callee_gid];

        // Snapshot resolved arguments before mutating `local_state` for this call.
        let mut resolved_args: Vec<(Option<u32>, Option<LocalFact>)> =
            Vec::with_capacity(call.args.len());
        for (j, arg_val) in call.args.iter().enumerate() {
            let arg_lid = call
                .arg_locals
                .get(j)
                .copied()
                .flatten()
                .or_else(|| match *arg_val {
                    CallArgVal::LocalVarRef(lid) => Some(lid),
                    CallArgVal::PriorCallResult(prev)
                    | CallArgVal::PriorCallOnTainted { call_idx: prev, .. } => {
                        call_assigned_local.get(prev as usize).copied().flatten()
                    }
                    _ => None,
                });
            let fact = resolve_call_arg(
                caller.file_id,
                call.span,
                arg_val,
                arg_lid,
                &local_state,
                &alloc_freed,
                &call_results,
            );
            resolved_args.push((arg_lid, fact));
        }

        // ---------------------------------------------------------------------
        // Rules A, B, C1, D1, E, F: Callee `ParamEffect`s
        // ---------------------------------------------------------------------
        let mut pending_frees: Vec<(Option<u32>, Option<u32>, LocalFact)> = Vec::new();
        let mut pending_out_mutations: Vec<(u32, Option<LocalFact>)> = Vec::new();

        for ceff in &callee_sum.param_effects {
            match &ceff.effect {
                // Rule A (part 1) & Rule C1: Callee dereferences param `j` without NULL guard
                ParamEffect::UncheckedDeref { param, span: dspan } => {
                    let Some((_, Some(fact))) = resolved_args.get(*param as usize) else {
                        continue;
                    };
                    match fact {
                        LocalFact::Freed {
                            free_file,
                            free_span,
                            free_desc,
                            chain,
                            ..
                        } if is_cross_file(
                            caller.file_id,
                            callee_fn.file_id,
                            &[*free_file, ceff.origin_file_id],
                        ) =>
                        {
                            let mut trace = Vec::new();
                            trace.push((*free_file, *free_span, free_desc.clone()));
                            trace.extend(chain.iter().cloned());
                            trace.push((
                                caller.file_id,
                                call.span,
                                format!(
                                    "`{}` passes freed pointer to `{}`",
                                    caller.qualified_name, callee_fn.qualified_name
                                ),
                            ));
                            trace.extend(ceff.chain.iter().cloned());
                            trace.push((
                                ceff.origin_file_id,
                                *dspan,
                                format!("unchecked dereference in `{}`", ceff.origin_name),
                            ));
                            emit_finding(
                                findings,
                                emitted_dedup,
                                IpcFinding {
                                    file_id: caller.file_id,
                                    rule_id: 23,
                                    span: call.span,
                                    message: format!(
                                        "Cross-file Use-After-Free: pointer freed in `{}` is dereferenced via `{}`.",
                                        free_desc, ceff.origin_name
                                    ),
                                    trace,
                                },
                            );
                        }
                        LocalFact::Null {
                            src_file,
                            src_span,
                            src_desc,
                            chain,
                        } if is_cross_file(
                            caller.file_id,
                            callee_fn.file_id,
                            &[*src_file, ceff.origin_file_id],
                        ) =>
                        {
                            let mut trace = Vec::new();
                            if *src_file != caller.file_id || *src_span != call.span {
                                trace.push((*src_file, *src_span, src_desc.clone()));
                            }
                            trace.extend(chain.iter().cloned());
                            trace.push((
                                caller.file_id,
                                call.span,
                                format!(
                                    "`{}` passes NULL pointer to `{}`",
                                    caller.qualified_name, callee_fn.qualified_name
                                ),
                            ));
                            trace.extend(ceff.chain.iter().cloned());
                            trace.push((
                                ceff.origin_file_id,
                                *dspan,
                                format!("unchecked NULL dereference in `{}`", ceff.origin_name),
                            ));
                            emit_finding(
                                findings,
                                emitted_dedup,
                                IpcFinding {
                                    file_id: caller.file_id,
                                    rule_id: 22,
                                    span: call.span,
                                    message: format!(
                                        "Cross-file NULL pointer dereference: NULL passed from `{}` is dereferenced without a NULL check in `{}`.",
                                        caller.qualified_name, ceff.origin_name
                                    ),
                                    trace,
                                },
                            );
                        }
                        _ => {}
                    }
                }

                // Rule A (part 2) & Rule B: Callee frees param `j`
                ParamEffect::Frees {
                    param,
                    span: free_span,
                    ..
                } => {
                    let j = *param as usize;
                    let Some((arg_lid, arg_fact)) = resolved_args.get(j) else {
                        continue;
                    };
                    let alloc_id_opt = match call.args.get(j) {
                        Some(CallArgVal::LocalAlloc { alloc_id, .. }) => Some(*alloc_id),
                        _ => None,
                    };

                    // Rule B1: Already freed -> Cross-File Double-Free (`rule_id = 24`)!
                    if let Some(LocalFact::Freed {
                        free_file,
                        free_span: prev_span,
                        free_desc,
                        chain,
                        ..
                    }) = arg_fact
                    {
                        if is_cross_file(
                            caller.file_id,
                            callee_fn.file_id,
                            &[*free_file, ceff.origin_file_id],
                        ) {
                            let mut trace = Vec::new();
                            trace.push((*free_file, *prev_span, free_desc.clone()));
                            trace.extend(chain.iter().cloned());
                            trace.push((
                                caller.file_id,
                                call.span,
                                format!(
                                    "`{}` frees already-freed pointer again via `{}`",
                                    caller.qualified_name, callee_fn.qualified_name
                                ),
                            ));
                            trace.extend(ceff.chain.iter().cloned());
                            trace.push((
                                ceff.origin_file_id,
                                *free_span,
                                format!("second deallocation in `{}`", ceff.origin_name),
                            ));
                            emit_finding(
                                findings,
                                emitted_dedup,
                                IpcFinding {
                                    file_id: caller.file_id,
                                    rule_id: 24,
                                    span: call.span,
                                    message: format!(
                                        "Cross-file Double-Free: pointer previously freed ({free_desc}) is freed again in `{}`.",
                                        ceff.origin_name
                                    ),
                                    trace,
                                },
                            );
                        }
                        continue;
                    }

                    // Record Freed fact for subsequent calls in `caller`.
                    let freed_fact = LocalFact::Freed {
                        free_file: ceff.origin_file_id,
                        free_span: *free_span,
                        free_desc: format!("freed in `{}`", ceff.origin_name),
                        chain: ceff.chain.clone(),
                    };
                    pending_frees.push((*arg_lid, alloc_id_opt, freed_fact));

                    // Check post-call dereference (UAF, rule 23) and post-call local free (Double-Free, rule 24)!
                    if let Some(lid) = *arg_lid {
                        let alloc_origin = match arg_fact {
                            Some(LocalFact::Alloc {
                                origin_file,
                                origin_span,
                                origin_desc,
                                ..
                            }) if *origin_file != caller.file_id => {
                                Some((*origin_file, *origin_span, origin_desc.clone()))
                            }
                            _ => None,
                        };
                        let extra_fids: &[u32] = if let Some((af, _, _)) = &alloc_origin {
                            &[ceff.origin_file_id, *af]
                        } else {
                            &[ceff.origin_file_id]
                        };
                        if is_cross_file(caller.file_id, callee_fn.file_id, extra_fids) {
                            for &(post_lid, deref_span) in &call.post_deref_locals {
                                if post_lid == lid {
                                    let mut trace = Vec::new();
                                    if let Some(ao) = &alloc_origin {
                                        trace.push(ao.clone());
                                    }
                                    trace.push((
                                        caller.file_id,
                                        call.span,
                                        format!(
                                            "`{}` passes pointer to `{}`",
                                            caller.qualified_name, callee_fn.qualified_name
                                        ),
                                    ));
                                    trace.extend(ceff.chain.iter().cloned());
                                    trace.push((
                                        ceff.origin_file_id,
                                        *free_span,
                                        format!("pointer freed in `{}`", ceff.origin_name),
                                    ));
                                    trace.push((
                                        caller.file_id,
                                        deref_span,
                                        format!(
                                            "use-after-free dereference in `{}`",
                                            caller.qualified_name
                                        ),
                                    ));
                                    emit_finding(
                                        findings,
                                        emitted_dedup,
                                        IpcFinding {
                                            file_id: caller.file_id,
                                            rule_id: 23,
                                            span: deref_span,
                                            message: format!(
                                                "Cross-file Use-After-Free: pointer freed by `{}` is dereferenced in `{}`.",
                                                ceff.origin_name, caller.qualified_name
                                            ),
                                            trace,
                                        },
                                    );
                                }
                            }
                            for &(post_lid, _post_kind, df_span) in &call.post_local_free_locals {
                                if post_lid == lid {
                                    let mut trace = Vec::new();
                                    if let Some(ao) = &alloc_origin {
                                        trace.push(ao.clone());
                                    }
                                    trace.push((
                                        caller.file_id,
                                        call.span,
                                        format!(
                                            "`{}` passes pointer to `{}`",
                                            caller.qualified_name, callee_fn.qualified_name
                                        ),
                                    ));
                                    trace.extend(ceff.chain.iter().cloned());
                                    trace.push((
                                        ceff.origin_file_id,
                                        *free_span,
                                        format!("pointer freed in `{}`", ceff.origin_name),
                                    ));
                                    trace.push((
                                        caller.file_id,
                                        df_span,
                                        format!("second free in `{}`", caller.qualified_name),
                                    ));
                                    emit_finding(
                                        findings,
                                        emitted_dedup,
                                        IpcFinding {
                                            file_id: caller.file_id,
                                            rule_id: 24,
                                            span: df_span,
                                            message: format!(
                                                "Cross-file Double-Free: pointer freed by `{}` is freed again in `{}`.",
                                                ceff.origin_name, caller.qualified_name
                                            ),
                                            trace,
                                        },
                                    );
                                }
                            }
                        }
                    }
                }

                // Rule D1: Callee divides by param `j` without zero guard
                ParamEffect::UncheckedDiv { param, span: dspan } => {
                    let Some((_, Some(fact))) = resolved_args.get(*param as usize) else {
                        continue;
                    };
                    match fact {
                        LocalFact::ConstInt {
                            val: 0,
                            src_file,
                            src_span,
                            src_desc,
                        } if is_cross_file(
                            caller.file_id,
                            callee_fn.file_id,
                            &[*src_file, ceff.origin_file_id],
                        ) =>
                        {
                            let mut trace = Vec::new();
                            if *src_file != caller.file_id || *src_span != call.span {
                                trace.push((*src_file, *src_span, src_desc.clone()));
                            }
                            trace.push((
                                caller.file_id,
                                call.span,
                                format!(
                                    "`{}` passes zero divisor to `{}`",
                                    caller.qualified_name, callee_fn.qualified_name
                                ),
                            ));
                            trace.extend(ceff.chain.iter().cloned());
                            trace.push((
                                ceff.origin_file_id,
                                *dspan,
                                format!("unchecked division by zero in `{}`", ceff.origin_name),
                            ));
                            emit_finding(
                                findings,
                                emitted_dedup,
                                IpcFinding {
                                    file_id: caller.file_id,
                                    rule_id: 28,
                                    span: call.span,
                                    message: format!(
                                        "Cross-file Divide-by-Zero: constant `0` passed from `{}` reaches unchecked division in `{}`.",
                                        caller.qualified_name, ceff.origin_name
                                    ),
                                    trace,
                                },
                            );
                        }
                        LocalFact::TaintedInt {
                            src_file,
                            src_span,
                            src_desc,
                            chain,
                        } if is_cross_file(
                            caller.file_id,
                            callee_fn.file_id,
                            &[*src_file, ceff.origin_file_id],
                        ) =>
                        {
                            let mut trace = Vec::new();
                            if *src_file != caller.file_id || *src_span != call.span {
                                trace.push((*src_file, *src_span, src_desc.clone()));
                            }
                            trace.extend(chain.iter().cloned());
                            trace.push((
                                caller.file_id,
                                call.span,
                                format!(
                                    "`{}` passes untrusted integer divisor to `{}`",
                                    caller.qualified_name, callee_fn.qualified_name
                                ),
                            ));
                            trace.extend(ceff.chain.iter().cloned());
                            trace.push((
                                ceff.origin_file_id,
                                *dspan,
                                format!("unchecked division in `{}`", ceff.origin_name),
                            ));
                            emit_finding(
                                findings,
                                emitted_dedup,
                                IpcFinding {
                                    file_id: caller.file_id,
                                    rule_id: 28,
                                    span: call.span,
                                    message: format!(
                                        "Cross-file Divide-by-Zero: untrusted integer from `{}` reaches unchecked division in `{}`.",
                                        caller.qualified_name, ceff.origin_name
                                    ),
                                    trace,
                                },
                            );
                        }
                        _ => {}
                    }
                }

                // Rule E1: Callee indexes param buffer `j` at constant `index`
                ParamEffect::UncheckedIndex {
                    param,
                    index,
                    is_write,
                    span: ispan,
                } => {
                    let Some((
                        _,
                        Some(LocalFact::Alloc {
                            cap: Some(cap),
                            origin_file,
                            origin_span,
                            origin_desc,
                            ..
                        }),
                    )) = resolved_args.get(*param as usize)
                    else {
                        continue;
                    };
                    if *cap >= 0
                        && (*index < 0 || *index >= *cap)
                        && is_cross_file(
                            caller.file_id,
                            callee_fn.file_id,
                            &[*origin_file, ceff.origin_file_id],
                        )
                    {
                        let rid = if *is_write { 26 } else { 27 };
                        let mut trace = Vec::new();
                        if *origin_file != caller.file_id || *origin_span != call.span {
                            trace.push((*origin_file, *origin_span, origin_desc.clone()));
                        }
                        trace.push((
                            caller.file_id,
                            call.span,
                            format!(
                                "`{}` passes buffer of capacity {cap} to `{}`",
                                caller.qualified_name, callee_fn.qualified_name
                            ),
                        ));
                        trace.extend(ceff.chain.iter().cloned());
                        trace.push((
                            ceff.origin_file_id,
                            *ispan,
                            format!(
                                "out-of-bounds {} at index {index} in `{}`",
                                if *is_write { "write" } else { "read" },
                                ceff.origin_name
                            ),
                        ));
                        emit_finding(
                            findings,
                            emitted_dedup,
                            IpcFinding {
                                file_id: caller.file_id,
                                rule_id: rid,
                                span: call.span,
                                message: format!(
                                    "Cross-file {}: buffer of capacity {cap} passed from `{}` is indexed at out-of-bounds offset {index} in `{}`.",
                                    if *is_write {
                                        "Buffer Overflow"
                                    } else {
                                        "Out-of-Bounds Read"
                                    },
                                    caller.qualified_name,
                                    ceff.origin_name
                                ),
                                trace,
                            },
                        );
                    }
                }

                // Rule E2: Callee uses param `j` as index into local buffer of size `buf_cap`
                ParamEffect::UncheckedLocalBufIndex {
                    param,
                    buf_cap,
                    is_write,
                    span: ispan,
                } => {
                    let Some((
                        _,
                        Some(LocalFact::ConstInt {
                            val: k,
                            src_file,
                            src_span,
                            src_desc,
                        }),
                    )) = resolved_args.get(*param as usize)
                    else {
                        continue;
                    };
                    if *buf_cap > 0
                        && (*k < 0 || *k >= *buf_cap)
                        && is_cross_file(
                            caller.file_id,
                            callee_fn.file_id,
                            &[*src_file, ceff.origin_file_id],
                        )
                    {
                        let rid = if *is_write { 26 } else { 27 };
                        let mut trace = Vec::new();
                        if *src_file != caller.file_id || *src_span != call.span {
                            trace.push((*src_file, *src_span, src_desc.clone()));
                        }
                        trace.push((
                            caller.file_id,
                            call.span,
                            format!(
                                "`{}` passes out-of-bounds index {k} to `{}`",
                                caller.qualified_name, callee_fn.qualified_name
                            ),
                        ));
                        trace.extend(ceff.chain.iter().cloned());
                        trace.push((
                            ceff.origin_file_id,
                            *ispan,
                            format!(
                                "out-of-bounds {} into buffer of capacity {buf_cap} in `{}`",
                                if *is_write { "write" } else { "read" },
                                ceff.origin_name
                            ),
                        ));
                        emit_finding(
                            findings,
                            emitted_dedup,
                            IpcFinding {
                                file_id: caller.file_id,
                                rule_id: rid,
                                span: call.span,
                                message: format!(
                                    "Cross-file {}: index {k} passed from `{}` exceeds local buffer capacity {buf_cap} in `{}`.",
                                    if *is_write {
                                        "Buffer Overflow"
                                    } else {
                                        "Out-of-Bounds Read"
                                    },
                                    caller.qualified_name,
                                    ceff.origin_name
                                ),
                                trace,
                            },
                        );
                    }
                }

                // Rule F: Out-parameter mutations (`MutatesOut`)
                ParamEffect::MutatesOut {
                    param,
                    effect,
                    span: mspan,
                } => {
                    let Some((Some(lid), _)) = resolved_args.get(*param as usize) else {
                        continue;
                    };
                    let cross =
                        is_cross_file(caller.file_id, callee_fn.file_id, &[ceff.origin_file_id]);
                    match effect {
                        OutParamEffect::WritesNull => {
                            let fact = LocalFact::Null {
                                src_file: ceff.origin_file_id,
                                src_span: *mspan,
                                src_desc: format!(
                                    "`{}` writes NULL via out-parameter",
                                    ceff.origin_name
                                ),
                                chain: ceff.chain.clone(),
                            };
                            pending_out_mutations.push((*lid, Some(fact)));
                            if cross {
                                for &(post_lid, dspan) in &call.post_deref_locals {
                                    if post_lid == *lid {
                                        let mut trace = Vec::new();
                                        trace.push((
                                            caller.file_id,
                                            call.span,
                                            format!(
                                                "`{}` calls `{}` with out-parameter",
                                                caller.qualified_name, callee_fn.qualified_name
                                            ),
                                        ));
                                        trace.extend(ceff.chain.iter().cloned());
                                        trace.push((
                                            ceff.origin_file_id,
                                            *mspan,
                                            format!("writes NULL in `{}`", ceff.origin_name),
                                        ));
                                        trace.push((
                                            caller.file_id,
                                            dspan,
                                            format!(
                                                "unchecked NULL dereference in `{}`",
                                                caller.qualified_name
                                            ),
                                        ));
                                        emit_finding(
                                            findings,
                                            emitted_dedup,
                                            IpcFinding {
                                                file_id: caller.file_id,
                                                rule_id: 22,
                                                span: dspan,
                                                message: format!(
                                                    "Cross-file NULL pointer dereference: out-parameter set to NULL by `{}` is dereferenced in `{}`.",
                                                    ceff.origin_name, caller.qualified_name
                                                ),
                                                trace,
                                            },
                                        );
                                    }
                                }
                            }
                        }
                        OutParamEffect::WritesZero => {
                            let fact = LocalFact::ConstInt {
                                val: 0,
                                src_file: ceff.origin_file_id,
                                src_span: *mspan,
                                src_desc: format!(
                                    "`{}` writes `0` via out-parameter",
                                    ceff.origin_name
                                ),
                            };
                            pending_out_mutations.push((*lid, Some(fact)));
                            if cross {
                                for &(post_lid, dspan) in &call.post_div_locals {
                                    if post_lid == *lid {
                                        let mut trace = Vec::new();
                                        trace.push((
                                            caller.file_id,
                                            call.span,
                                            format!(
                                                "`{}` calls `{}` with out-parameter",
                                                caller.qualified_name, callee_fn.qualified_name
                                            ),
                                        ));
                                        trace.extend(ceff.chain.iter().cloned());
                                        trace.push((
                                            ceff.origin_file_id,
                                            *mspan,
                                            format!("writes `0` in `{}`", ceff.origin_name),
                                        ));
                                        trace.push((
                                            caller.file_id,
                                            dspan,
                                            format!(
                                                "unchecked division by zero in `{}`",
                                                caller.qualified_name
                                            ),
                                        ));
                                        emit_finding(
                                            findings,
                                            emitted_dedup,
                                            IpcFinding {
                                                file_id: caller.file_id,
                                                rule_id: 28,
                                                span: dspan,
                                                message: format!(
                                                    "Cross-file Divide-by-Zero: out-parameter set to `0` by `{}` is used as divisor in `{}`.",
                                                    ceff.origin_name, caller.qualified_name
                                                ),
                                                trace,
                                            },
                                        );
                                    }
                                }
                            }
                        }
                        OutParamEffect::WritesConstInt(k) => {
                            let fact = LocalFact::ConstInt {
                                val: *k,
                                src_file: ceff.origin_file_id,
                                src_span: *mspan,
                                src_desc: format!(
                                    "`{}` writes `{k}` via out-parameter",
                                    ceff.origin_name
                                ),
                            };
                            pending_out_mutations.push((*lid, Some(fact)));
                            if *k == 0 && cross {
                                for &(post_lid, dspan) in &call.post_div_locals {
                                    if post_lid == *lid {
                                        let mut trace = vec![
                                            (
                                                caller.file_id,
                                                call.span,
                                                format!(
                                                    "`{}` calls `{}` with out-parameter",
                                                    caller.qualified_name, callee_fn.qualified_name
                                                ),
                                            ),
                                            (
                                                ceff.origin_file_id,
                                                *mspan,
                                                format!("writes `0` in `{}`", ceff.origin_name),
                                            ),
                                            (
                                                caller.file_id,
                                                dspan,
                                                format!(
                                                    "unchecked division by zero in `{}`",
                                                    caller.qualified_name
                                                ),
                                            ),
                                        ];
                                        emit_finding(
                                            findings,
                                            emitted_dedup,
                                            IpcFinding {
                                                file_id: caller.file_id,
                                                rule_id: 28,
                                                span: dspan,
                                                message: format!(
                                                    "Cross-file Divide-by-Zero: out-parameter set to `0` by `{}` is used as divisor in `{}`.",
                                                    ceff.origin_name, caller.qualified_name
                                                ),
                                                trace: std::mem::take(&mut trace),
                                            },
                                        );
                                    }
                                }
                            }
                        }
                        OutParamEffect::WritesTainted => {
                            let fact = LocalFact::TaintedStr {
                                src_file: ceff.origin_file_id,
                                src_span: *mspan,
                                src_desc: format!(
                                    "`{}` writes untrusted input via out-parameter",
                                    ceff.origin_name
                                ),
                                chain: ceff.chain.clone(),
                            };
                            pending_out_mutations.push((*lid, Some(fact)));
                            if cross {
                                check_tainted_post_local_sinks(
                                    caller,
                                    callee_fn,
                                    call,
                                    *lid,
                                    ceff.origin_file_id,
                                    *mspan,
                                    &ceff.origin_name,
                                    &ceff.chain,
                                    findings,
                                    emitted_dedup,
                                    vulnerable_sinks,
                                );
                            }
                        }
                        OutParamEffect::WritesCleanConst => {
                            pending_out_mutations.push((*lid, None));
                        }
                        OutParamEffect::AllocatesHeap { cap } => {
                            let fact = LocalFact::Alloc {
                                cap: *cap,
                                origin_file: ceff.origin_file_id,
                                origin_span: *mspan,
                                origin_desc: format!(
                                    "`{}` allocates heap buffer via out-parameter",
                                    ceff.origin_name
                                ),
                            };
                            pending_out_mutations.push((*lid, Some(fact)));
                        }
                    }
                }
            }
        }

        // ---------------------------------------------------------------------
        // Rule G1: Caller Tainted / Cross-File Sanitized -> Callee `param_sinks`
        // ---------------------------------------------------------------------
        for csink in &callee_sum.param_sinks {
            let j = csink.sink.param as usize;
            let Some((_, Some(fact))) = resolved_args.get(j) else {
                continue;
            };
            let rid = csink.sink.grammar.rule_id();

            if csink.sink.locally_sanitized {
                if matches!(
                    fact,
                    LocalFact::TaintedStr { .. } | LocalFact::SanitizedStr { .. }
                ) && is_cross_file(
                    caller.file_id,
                    callee_fn.file_id,
                    &[fact.origin_file(), csink.origin_file_id],
                ) {
                    candidate_safe.push((caller.file_id, rid, call.span));
                }
                continue;
            }

            match fact {
                LocalFact::TaintedStr {
                    src_file,
                    src_span,
                    src_desc,
                    chain,
                } if is_cross_file(
                    caller.file_id,
                    callee_fn.file_id,
                    &[*src_file, csink.origin_file_id],
                ) =>
                {
                    if let Some(witness) = check_raw_tainted_against_sink(
                        csink.sink.grammar,
                        &csink.sink.prefix,
                        &csink.sink.suffix,
                    ) {
                        let mut trace = Vec::new();
                        if *src_file != caller.file_id || *src_span != call.span {
                            trace.push((*src_file, *src_span, src_desc.clone()));
                        }
                        trace.extend(chain.iter().cloned());
                        trace.push((
                            caller.file_id,
                            call.span,
                            format!(
                                "`{}` passes untrusted data to `{}`",
                                caller.qualified_name, callee_fn.qualified_name
                            ),
                        ));
                        trace.extend(csink.chain.iter().cloned());
                        trace.push((
                            csink.origin_file_id,
                            csink.sink.span,
                            format!(
                                "{} sink in `{}` ({})",
                                csink.sink.grammar.label(),
                                csink.origin_name,
                                witness.reason
                            ),
                        ));
                        vulnerable_sinks.insert((caller.file_id, rid, call.span));
                        vulnerable_sinks.insert((csink.origin_file_id, rid, csink.sink.span));
                        emit_finding(
                            findings,
                            emitted_dedup,
                            IpcFinding {
                                file_id: caller.file_id,
                                rule_id: rid,
                                span: call.span,
                                message: format!(
                                    "Cross-file {} injection into `{}`: {witness}.",
                                    csink.sink.grammar.label(),
                                    csink.origin_name
                                ),
                                trace,
                            },
                        );
                    }
                }
                LocalFact::SanitizedStr {
                    sanitizer_file,
                    sanitizer_span,
                    sanitizer_name,
                    call_span: san_call_span,
                    benign_out,
                    probe_outputs,
                    chain,
                } if is_cross_file(
                    caller.file_id,
                    callee_fn.file_id,
                    &[*sanitizer_file, csink.origin_file_id],
                ) =>
                {
                    match verify_sanitized_against_sink(
                        csink.sink.grammar,
                        &csink.sink.prefix,
                        &csink.sink.suffix,
                        benign_out,
                        probe_outputs,
                    ) {
                        SanitizerVerdict::Broken(witness) => {
                            let mut trace = Vec::new();
                            trace.push((
                                caller.file_id,
                                *san_call_span,
                                format!(
                                    "`{}` transforms untrusted input via `{sanitizer_name}`",
                                    caller.qualified_name
                                ),
                            ));
                            trace.extend(chain.iter().cloned());
                            trace.push((
                                *sanitizer_file,
                                *sanitizer_span,
                                format!(
                                    "`{sanitizer_name}` fails to neutralize {} breakout",
                                    csink.sink.grammar.label()
                                ),
                            ));
                            trace.push((
                                caller.file_id,
                                call.span,
                                format!(
                                    "`{}` passes insufficiently sanitized data to `{}`",
                                    caller.qualified_name, callee_fn.qualified_name
                                ),
                            ));
                            trace.extend(csink.chain.iter().cloned());
                            trace.push((
                                csink.origin_file_id,
                                csink.sink.span,
                                format!(
                                    "{} sink in `{}` ({})",
                                    csink.sink.grammar.label(),
                                    csink.origin_name,
                                    witness.reason
                                ),
                            ));
                            vulnerable_sinks.insert((caller.file_id, rid, call.span));
                            vulnerable_sinks.insert((csink.origin_file_id, rid, csink.sink.span));
                            emit_finding(
                                findings,
                                emitted_dedup,
                                IpcFinding {
                                    file_id: caller.file_id,
                                    rule_id: rid,
                                    span: call.span,
                                    message: format!(
                                        "Cross-file {} injection (broken sanitizer `{sanitizer_name}` -> `{}`): {witness}.",
                                        csink.sink.grammar.label(),
                                        csink.origin_name
                                    ),
                                    trace,
                                },
                            );
                        }
                        SanitizerVerdict::ProvenSafe => {
                            candidate_safe.push((caller.file_id, rid, call.span));
                            candidate_safe.push((csink.origin_file_id, rid, csink.sink.span));
                        }
                        SanitizerVerdict::Inconclusive => {}
                    }
                }
                _ => {}
            }
        }

        // Apply deferred frees & out-parameter mutations to `local_state`.
        for (lid_opt, aid_opt, freed_fact) in pending_frees {
            if let Some(lid) = lid_opt {
                local_state.insert(lid, freed_fact.clone());
            }
            if let Some(aid) = aid_opt {
                alloc_freed.insert(aid, freed_fact);
            }
        }
        for (lid, mut_opt) in pending_out_mutations {
            if let Some(f) = mut_opt {
                local_state.insert(lid, f);
            } else {
                local_state.remove(&lid);
            }
        }

        // ---------------------------------------------------------------------
        // Return-Value State Updates & Post-Call Local Checks (C2, D2, G2, G3)
        // ---------------------------------------------------------------------
        let mut produced_ret_fact: Option<LocalFact> = None;

        // Rule G2: Cross-File Sanitizer `str_transfers` on a tainted argument!
        for ctr in &callee_sum.str_transfers {
            let j = ctr.transfer.param as usize;
            let arg_is_tainted = matches!(
                resolved_args.get(j),
                Some((_, Some(LocalFact::TaintedStr { .. })))
            );
            if arg_is_tainted {
                let san_fact = LocalFact::SanitizedStr {
                    sanitizer_file: ctr.origin_file_id,
                    sanitizer_span: ctr.origin_span,
                    sanitizer_name: ctr.origin_name.clone(),
                    call_span: call.span,
                    benign_out: ctr.transfer.benign_out.clone(),
                    probe_outputs: ctr.transfer.probe_outputs.clone(),
                    chain: ctr.chain.clone(),
                };
                if let Some(lid) = call.assigned_local
                    && is_cross_file(caller.file_id, callee_fn.file_id, &[ctr.origin_file_id])
                {
                    for (post_lid, grammar, prefix, suffix, sink_span) in &call.post_local_sinks {
                        if *post_lid == lid {
                            let rid = grammar.rule_id();
                            match verify_sanitized_against_sink(
                                *grammar,
                                prefix,
                                suffix,
                                &ctr.transfer.benign_out,
                                &ctr.transfer.probe_outputs,
                            ) {
                                SanitizerVerdict::Broken(witness) => {
                                    let mut trace = Vec::new();
                                    trace.push((
                                        caller.file_id,
                                        call.span,
                                        format!(
                                            "`{}` transforms untrusted input via `{}`",
                                            caller.qualified_name, callee_fn.qualified_name
                                        ),
                                    ));
                                    trace.extend(ctr.chain.iter().cloned());
                                    trace.push((
                                        ctr.origin_file_id,
                                        ctr.origin_span,
                                        format!(
                                            "`{}` fails to neutralize {} breakout",
                                            ctr.origin_name,
                                            grammar.label()
                                        ),
                                    ));
                                    trace.push((
                                        caller.file_id,
                                        *sink_span,
                                        format!(
                                            "{} sink in `{}` ({})",
                                            grammar.label(),
                                            caller.qualified_name,
                                            witness.reason
                                        ),
                                    ));
                                    vulnerable_sinks.insert((caller.file_id, rid, *sink_span));
                                    emit_finding(
                                        findings,
                                        emitted_dedup,
                                        IpcFinding {
                                            file_id: caller.file_id,
                                            rule_id: rid,
                                            span: *sink_span,
                                            message: format!(
                                                "Cross-file {} injection (broken sanitizer `{}`): {witness}.",
                                                grammar.label(),
                                                ctr.origin_name
                                            ),
                                            trace,
                                        },
                                    );
                                }
                                SanitizerVerdict::ProvenSafe => {
                                    candidate_safe.push((caller.file_id, rid, *sink_span));
                                }
                                SanitizerVerdict::Inconclusive => {}
                            }
                        }
                    }
                }
                produced_ret_fact = Some(san_fact);
                break;
            }
        }

        // Return effects (when not superseded by `ParamStrTransfer`).
        if produced_ret_fact.is_none() {
            let ret_cross = is_cross_file(
                caller.file_id,
                callee_fn.file_id,
                &[callee_sum.ret.origin_file_id],
            );
            match &callee_sum.ret.effect {
                // Rule C2: Cross-File MayBeNull -> Caller post_deref_locals
                RetEffect::MayBeNull => {
                    let fact = LocalFact::Null {
                        src_file: callee_sum.ret.origin_file_id,
                        src_span: callee_sum.ret.origin_span,
                        src_desc: format!("`{}` may return NULL", callee_sum.ret.origin_name),
                        chain: callee_sum.ret.chain.clone(),
                    };
                    if ret_cross && let Some(lid) = call.assigned_local {
                        for &(post_lid, dspan) in &call.post_deref_locals {
                            if post_lid == lid {
                                let mut trace = Vec::new();
                                trace.push((
                                    callee_sum.ret.origin_file_id,
                                    callee_sum.ret.origin_span,
                                    format!("`{}` returns NULL", callee_sum.ret.origin_name),
                                ));
                                trace.extend(callee_sum.ret.chain.iter().cloned());
                                trace.push((
                                    caller.file_id,
                                    call.span,
                                    format!(
                                        "`{}` receives nullable pointer from `{}`",
                                        caller.qualified_name, callee_fn.qualified_name
                                    ),
                                ));
                                trace.push((
                                    caller.file_id,
                                    dspan,
                                    format!(
                                        "unchecked NULL dereference in `{}`",
                                        caller.qualified_name
                                    ),
                                ));
                                emit_finding(
                                    findings,
                                    emitted_dedup,
                                    IpcFinding {
                                        file_id: caller.file_id,
                                        rule_id: 22,
                                        span: dspan,
                                        message: format!(
                                            "Cross-file NULL pointer dereference: pointer returned by `{}` may be NULL and is dereferenced without a NULL check in `{}`.",
                                            callee_sum.ret.origin_name, caller.qualified_name
                                        ),
                                        trace,
                                    },
                                );
                            }
                        }
                    }
                    produced_ret_fact = Some(fact);
                }

                // Rule D2: Cross-File ConstInt(0) or TaintedInt -> Caller post_div_locals
                RetEffect::ConstInt(k) => {
                    let fact = LocalFact::ConstInt {
                        val: *k,
                        src_file: callee_sum.ret.origin_file_id,
                        src_span: callee_sum.ret.origin_span,
                        src_desc: format!(
                            "`{}` returns constant `{k}`",
                            callee_sum.ret.origin_name
                        ),
                    };
                    if *k == 0
                        && ret_cross
                        && let Some(lid) = call.assigned_local
                    {
                        for &(post_lid, dspan) in &call.post_div_locals {
                            if post_lid == lid {
                                let mut trace = Vec::new();
                                trace.push((
                                    callee_sum.ret.origin_file_id,
                                    callee_sum.ret.origin_span,
                                    format!("`{}` returns `0`", callee_sum.ret.origin_name),
                                ));
                                trace.extend(callee_sum.ret.chain.iter().cloned());
                                trace.push((
                                    caller.file_id,
                                    call.span,
                                    format!(
                                        "`{}` receives `0` from `{}`",
                                        caller.qualified_name, callee_fn.qualified_name
                                    ),
                                ));
                                trace.push((
                                    caller.file_id,
                                    dspan,
                                    format!(
                                        "unchecked division by zero in `{}`",
                                        caller.qualified_name
                                    ),
                                ));
                                emit_finding(
                                    findings,
                                    emitted_dedup,
                                    IpcFinding {
                                        file_id: caller.file_id,
                                        rule_id: 28,
                                        span: dspan,
                                        message: format!(
                                            "Cross-file Divide-by-Zero: `0` returned by `{}` is used as divisor without a zero check in `{}`.",
                                            callee_sum.ret.origin_name, caller.qualified_name
                                        ),
                                        trace,
                                    },
                                );
                            }
                        }
                    }
                    produced_ret_fact = Some(fact);
                }
                RetEffect::TaintedInt => {
                    let fact = LocalFact::TaintedInt {
                        src_file: callee_sum.ret.origin_file_id,
                        src_span: callee_sum.ret.origin_span,
                        src_desc: format!(
                            "`{}` returns untrusted integer",
                            callee_sum.ret.origin_name
                        ),
                        chain: callee_sum.ret.chain.clone(),
                    };
                    if ret_cross && let Some(lid) = call.assigned_local {
                        for &(post_lid, dspan) in &call.post_div_locals {
                            if post_lid == lid {
                                let mut trace = Vec::new();
                                trace.push((
                                    callee_sum.ret.origin_file_id,
                                    callee_sum.ret.origin_span,
                                    format!(
                                        "`{}` returns untrusted integer",
                                        callee_sum.ret.origin_name
                                    ),
                                ));
                                trace.extend(callee_sum.ret.chain.iter().cloned());
                                trace.push((
                                    caller.file_id,
                                    dspan,
                                    format!(
                                        "unchecked division by untrusted integer in `{}`",
                                        caller.qualified_name
                                    ),
                                ));
                                emit_finding(
                                    findings,
                                    emitted_dedup,
                                    IpcFinding {
                                        file_id: caller.file_id,
                                        rule_id: 28,
                                        span: dspan,
                                        message: format!(
                                            "Cross-file Divide-by-Zero: untrusted integer returned by `{}` is used as divisor without a zero check in `{}`.",
                                            callee_sum.ret.origin_name, caller.qualified_name
                                        ),
                                        trace,
                                    },
                                );
                            }
                        }
                    }
                    produced_ret_fact = Some(fact);
                }

                // Rule G3: Cross-File TaintedSource -> Caller post_local_sinks
                RetEffect::TaintedSource => {
                    let fact = LocalFact::TaintedStr {
                        src_file: callee_sum.ret.origin_file_id,
                        src_span: callee_sum.ret.origin_span,
                        src_desc: format!(
                            "`{}` returns untrusted external input",
                            callee_sum.ret.origin_name
                        ),
                        chain: callee_sum.ret.chain.clone(),
                    };
                    if ret_cross && let Some(lid) = call.assigned_local {
                        check_tainted_post_local_sinks(
                            caller,
                            callee_fn,
                            call,
                            lid,
                            callee_sum.ret.origin_file_id,
                            callee_sum.ret.origin_span,
                            &callee_sum.ret.origin_name,
                            &callee_sum.ret.chain,
                            findings,
                            emitted_dedup,
                            vulnerable_sinks,
                        );
                    }
                    produced_ret_fact = Some(fact);
                }

                // Heap allocation returned across files (`alloc_buf(10)` -> `Alloc(cap=10)`)
                RetEffect::AllocHeap { cap, param_cap, .. } => {
                    let eff_cap = if let Some(pidx) = *param_cap {
                        match resolved_args.get(pidx as usize) {
                            Some((_, Some(LocalFact::ConstInt { val, .. }))) => Some(*val),
                            _ => *cap,
                        }
                    } else {
                        *cap
                    };
                    produced_ret_fact = Some(LocalFact::Alloc {
                        cap: eff_cap,
                        origin_file: callee_sum.ret.origin_file_id,
                        origin_span: callee_sum.ret.origin_span,
                        origin_desc: format!(
                            "`{}` allocates heap memory",
                            callee_sum.ret.origin_name
                        ),
                    });
                }

                // Identity / passthrough return (`ParamForward(j)`)
                RetEffect::ParamForward(j) => {
                    if let Some((_, Some(fwd_fact))) = resolved_args.get(*j as usize) {
                        if let Some(lid) = call.assigned_local
                            && is_cross_file(
                                caller.file_id,
                                callee_fn.file_id,
                                &[fwd_fact.origin_file()],
                            )
                        {
                            match fwd_fact {
                                LocalFact::TaintedStr {
                                    src_file,
                                    src_span,
                                    src_desc,
                                    chain,
                                } => {
                                    check_tainted_post_local_sinks(
                                        caller,
                                        callee_fn,
                                        call,
                                        lid,
                                        *src_file,
                                        *src_span,
                                        src_desc,
                                        chain,
                                        findings,
                                        emitted_dedup,
                                        vulnerable_sinks,
                                    );
                                }
                                LocalFact::Null {
                                    src_file,
                                    src_span,
                                    src_desc,
                                    ..
                                } => {
                                    for &(post_lid, dspan) in &call.post_deref_locals {
                                        if post_lid == lid {
                                            emit_finding(
                                                findings,
                                                emitted_dedup,
                                                IpcFinding {
                                                    file_id: caller.file_id,
                                                    rule_id: 22,
                                                    span: dspan,
                                                    message: format!(
                                                        "Cross-file NULL pointer dereference: NULL forwarded through `{}` is dereferenced in `{}`.",
                                                        callee_fn.qualified_name,
                                                        caller.qualified_name
                                                    ),
                                                    trace: vec![
                                                        (*src_file, *src_span, src_desc.clone()),
                                                        (
                                                            caller.file_id,
                                                            call.span,
                                                            format!(
                                                                "`{}` forwards NULL via `{}`",
                                                                caller.qualified_name,
                                                                callee_fn.qualified_name
                                                            ),
                                                        ),
                                                        (
                                                            caller.file_id,
                                                            dspan,
                                                            format!(
                                                                "unchecked NULL dereference in `{}`",
                                                                caller.qualified_name
                                                            ),
                                                        ),
                                                    ],
                                                },
                                            );
                                        }
                                    }
                                }
                                _ => {}
                            }
                        }
                        produced_ret_fact = Some(fwd_fact.clone());
                    }
                }

                RetEffect::ConstStr(_) | RetEffect::Unknown => {}
            }
        }

        if let Some(fact) = produced_ret_fact {
            if let Some(lid) = call.assigned_local {
                local_state.insert(lid, fact.clone());
            }
            call_results[ci] = Some(fact);
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn check_tainted_post_local_sinks(
    caller: &VmFuncSummary,
    callee_fn: &VmFuncSummary,
    call: &VmCallSite,
    target_lid: u32,
    src_file: u32,
    src_span: (u32, u32),
    src_name: &str,
    chain: &[(u32, (u32, u32), String)],
    findings: &mut Vec<IpcFinding>,
    emitted_dedup: &mut HashSet<(u32, u32, (u32, u32))>,
    vulnerable_sinks: &mut HashSet<(u32, u32, (u32, u32))>,
) {
    for (post_lid, grammar, prefix, suffix, sink_span) in &call.post_local_sinks {
        if *post_lid != target_lid {
            continue;
        }
        if let Some(witness) = check_raw_tainted_against_sink(*grammar, prefix, suffix) {
            let rid = grammar.rule_id();
            let mut trace = Vec::new();
            trace.push((
                src_file,
                src_span,
                format!("untrusted input originates in `{src_name}`"),
            ));
            trace.extend(chain.iter().cloned());
            trace.push((
                caller.file_id,
                call.span,
                format!(
                    "`{}` receives untrusted data from `{}`",
                    caller.qualified_name, callee_fn.qualified_name
                ),
            ));
            trace.push((
                caller.file_id,
                *sink_span,
                format!(
                    "{} sink in `{}` ({})",
                    grammar.label(),
                    caller.qualified_name,
                    witness.reason
                ),
            ));
            vulnerable_sinks.insert((caller.file_id, rid, *sink_span));
            emit_finding(
                findings,
                emitted_dedup,
                IpcFinding {
                    file_id: caller.file_id,
                    rule_id: rid,
                    span: *sink_span,
                    message: format!(
                        "Cross-file {} injection from `{src_name}` into `{}`: {witness}.",
                        grammar.label(),
                        caller.qualified_name
                    ),
                    trace,
                },
            );
        }
    }
}

fn resolve_call_arg(
    caller_file: u32,
    call_span: (u32, u32),
    arg_val: &CallArgVal,
    arg_lid: Option<u32>,
    local_state: &HashMap<u32, LocalFact>,
    alloc_freed: &HashMap<u32, LocalFact>,
    call_results: &[Option<LocalFact>],
) -> Option<LocalFact> {
    // 1. Direct `LocalAlloc` checks Freed overrides first, then returns Alloc capacity!
    if let CallArgVal::LocalAlloc { alloc_id, cap, .. } = *arg_val {
        if let Some(lid) = arg_lid
            && let Some(fact @ LocalFact::Freed { .. }) = local_state.get(&lid)
        {
            return Some(fact.clone());
        }
        if let Some(fact) = alloc_freed.get(&alloc_id) {
            return Some(fact.clone());
        }
        return Some(LocalFact::Alloc {
            cap: (cap >= 0).then_some(cap),
            origin_file: caller_file,
            origin_span: call_span,
            origin_desc: "local allocation".to_string(),
        });
    }

    // 2. If the argument variable has an updated `local_state` (e.g. Freed, MutatesOut, SanitizedStr),
    //    prefer `local_state` over stale `PriorCallResult`!
    if let Some(lid) = arg_lid
        && let Some(fact) = local_state.get(&lid)
    {
        return Some(fact.clone());
    }

    // 3. Otherwise decode `CallArgVal` directly.
    match arg_val {
        CallArgVal::Null => Some(LocalFact::Null {
            src_file: caller_file,
            src_span: call_span,
            src_desc: "NULL literal".to_string(),
            chain: Vec::new(),
        }),
        CallArgVal::ConstInt(k) => Some(LocalFact::ConstInt {
            val: *k,
            src_file: caller_file,
            src_span: call_span,
            src_desc: format!("constant `{k}`"),
        }),
        CallArgVal::TaintedStr => Some(LocalFact::TaintedStr {
            src_file: caller_file,
            src_span: call_span,
            src_desc: "untrusted external input".to_string(),
            chain: Vec::new(),
        }),
        CallArgVal::TaintedInt => Some(LocalFact::TaintedInt {
            src_file: caller_file,
            src_span: call_span,
            src_desc: "untrusted integer input".to_string(),
            chain: Vec::new(),
        }),
        CallArgVal::PriorCallResult(prev)
        | CallArgVal::PriorCallOnTainted { call_idx: prev, .. } => {
            call_results.get(*prev as usize).cloned().flatten()
        }
        CallArgVal::LocalVarRef(lid) => local_state.get(lid).cloned(),
        CallArgVal::LocalAlloc { .. }
        | CallArgVal::ConstStr(_)
        | CallArgVal::CallerParam(_)
        | CallArgVal::Unknown => None,
    }
}

#[inline]
fn is_cross_file(caller_fid: u32, callee_fid: u32, extra_fids: &[u32]) -> bool {
    caller_fid != callee_fid || extra_fids.iter().any(|&f| f != caller_fid)
}

fn emit_finding(
    findings: &mut Vec<IpcFinding>,
    emitted_dedup: &mut HashSet<(u32, u32, (u32, u32))>,
    finding: IpcFinding,
) {
    if findings.len() >= MAX_FINDINGS_PER_WORKSPACE {
        return;
    }
    let key = (finding.file_id, finding.rule_id, finding.span);
    if emitted_dedup.insert(key) {
        findings.push(finding);
    }
}

// =============================================================================
// Live Differential Noninterference Helpers
// =============================================================================

fn check_raw_tainted_against_sink(
    grammar: SinkGrammar,
    prefix: &str,
    suffix: &str,
) -> Option<NoninterferenceWitness> {
    let benign_full = format!("{prefix}mapleok{suffix}");
    for &(_, probe) in grammar.adversarial_probes() {
        let attack_full = format!("{prefix}{probe}{suffix}");
        if let Some(witness) = check_noninterference(grammar, &benign_full, &attack_full) {
            return Some(witness);
        }
    }
    None
}

enum SanitizerVerdict {
    Broken(NoninterferenceWitness),
    ProvenSafe,
    Inconclusive,
}

fn verify_sanitized_against_sink(
    grammar: SinkGrammar,
    prefix: &str,
    suffix: &str,
    benign_out: &str,
    probe_outputs: &[(SinkGrammar, String)],
) -> SanitizerVerdict {
    let lookup_grammar = match grammar {
        SinkGrammar::Ssrf => SinkGrammar::UrlRedirect,
        other => other,
    };
    let Some((_, attack_out)) = probe_outputs.iter().find(|(g, _)| *g == lookup_grammar) else {
        return SanitizerVerdict::Inconclusive;
    };

    let benign_full = format!("{prefix}{benign_out}{suffix}");
    let attack_full = format!("{prefix}{attack_out}{suffix}");

    if let Some(witness) = check_noninterference(grammar, &benign_full, &attack_full) {
        return SanitizerVerdict::Broken(witness);
    }

    // 1. Constant/identical output -> zero attacker influence (mathematically noninterferent).
    if benign_full == attack_full {
        return SanitizerVerdict::ProvenSafe;
    }

    // 2. Output strictly confined to ASCII alphanumerics / `_` / `-` -> noninterferent across
    //    all quoting & unquoted contexts of SQL/HTML/XPath/LDAP/Shell/Header/Path.
    if !matches!(
        grammar,
        SinkGrammar::UrlRedirect | SinkGrammar::Ssrf | SinkGrammar::CodeEval
    ) && attack_out
        .bytes()
        .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'-'))
    {
        return SanitizerVerdict::ProvenSafe;
    }

    // 3. Sanitizer concretely transformed the adversarial probe AND Differential Noninterference
    //    holds AND no untested cross-context quote/CSS/JS/URI risk remains.
    if canonical_transfer_probe(lookup_grammar).is_some_and(|raw| attack_out.as_str() != raw)
        && !has_residual_context_risk(grammar, prefix, attack_out)
    {
        return SanitizerVerdict::ProvenSafe;
    }

    SanitizerVerdict::Inconclusive
}

fn canonical_transfer_probe(grammar: SinkGrammar) -> Option<&'static str> {
    match grammar {
        SinkGrammar::Sql => Some("' OR '1'='1"),
        SinkGrammar::Html => Some("<svg/onload=alert(1)>"),
        SinkGrammar::Shell => Some("; id"),
        SinkGrammar::FilePath => Some("../../etc/passwd"),
        SinkGrammar::XPath => Some("' or '1'='1"),
        SinkGrammar::Ldap => Some("*)(uid=*))"),
        SinkGrammar::UrlRedirect | SinkGrammar::Ssrf => Some("https://evil.example/"),
        SinkGrammar::HttpHeader => Some("ok\r\nSet-Cookie: a=b"),
        SinkGrammar::FormatString | SinkGrammar::CodeEval => None,
    }
}

fn has_residual_context_risk(grammar: SinkGrammar, prefix: &str, attack_out: &str) -> bool {
    match grammar {
        SinkGrammar::Sql | SinkGrammar::XPath => {
            // Transfer probe tests single-quote breakout; stay conservative inside double-quoted
            // slots or if a trailing backslash survives.
            let unclosed_dquote = prefix.bytes().filter(|&b| b == b'"').count() % 2 == 1;
            unclosed_dquote || attack_out.contains('\\')
        }
        SinkGrammar::Html => {
            // Transfer probe tests `<svg/onload=alert(1)>`; stay conservative inside `<style>`,
            // `<script>`, or `href=`/`src=` attributes unless output was purely alphanumeric.
            let low = prefix.to_ascii_lowercase();
            low.contains("<style")
                || low.contains("<script")
                || low.contains("href=")
                || low.contains("src=")
                || low.contains("style=")
        }
        SinkGrammar::Shell => {
            let unclosed_squote = prefix.bytes().filter(|&b| b == b'\'').count() % 2 == 1;
            let unclosed_dquote = prefix.bytes().filter(|&b| b == b'"').count() % 2 == 1;
            unclosed_squote || unclosed_dquote
        }
        _ => false,
    }
}

// =============================================================================
// String / Path Normalization Helpers (mirroring `maple-lower/src/linker.rs`)
// =============================================================================

fn split_qualifier(callee_low: &str) -> (Option<String>, String) {
    if let Some((q, leaf)) = callee_low.rsplit_once("::") {
        return (Some(q.to_string()), leaf.to_string());
    }
    if let Some((q, leaf)) = callee_low.rsplit_once("->") {
        return (Some(q.to_string()), leaf.to_string());
    }
    if let Some((q, leaf)) = callee_low.rsplit_once('.') {
        return (Some(q.to_string()), leaf.to_string());
    }
    (None, callee_low.to_string())
}

fn path_parent_dir(path: &str) -> String {
    let norm = path.replace('\\', "/");
    match norm.rsplit_once('/') {
        Some((dir, _)) => dir.to_string(),
        None => String::new(),
    }
}

fn resolve_import_dir(caller_dir: &str, module: &str) -> String {
    let clean = module.trim().trim_matches(|c| c == '"' || c == '\'');
    if !clean.contains('/') && !clean.contains('\\') {
        return caller_dir.to_string();
    }
    let norm = clean.replace('\\', "/");
    let rel_parent = match norm.rsplit_once('/') {
        Some((p, _)) => p,
        None => "",
    };
    if rel_parent.is_empty() || rel_parent == "." {
        return caller_dir.to_string();
    }
    let mut parts: Vec<&str> = caller_dir.split('/').filter(|s| !s.is_empty()).collect();
    for seg in rel_parent.split('/') {
        match seg {
            "" | "." => {}
            ".." => {
                parts.pop();
            }
            other => parts.push(other),
        }
    }
    parts.join("/")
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
    let fname = clean.rsplit(['/', '\\']).next().unwrap_or(clean);
    let no_ext = fname
        .strip_suffix(".php")
        .or_else(|| fname.strip_suffix(".py"))
        .or_else(|| fname.strip_suffix(".ts"))
        .or_else(|| fname.strip_suffix(".tsx"))
        .or_else(|| fname.strip_suffix(".js"))
        .or_else(|| fname.strip_suffix(".jsx"))
        .or_else(|| fname.strip_suffix(".rs"))
        .or_else(|| fname.strip_suffix(".go"))
        .or_else(|| fname.strip_suffix(".c"))
        .or_else(|| fname.strip_suffix(".cc"))
        .or_else(|| fname.strip_suffix(".cpp"))
        .or_else(|| fname.strip_suffix(".h"))
        .or_else(|| fname.strip_suffix(".hpp"))
        .or_else(|| fname.strip_suffix(".java"))
        .or_else(|| fname.strip_suffix(".cs"))
        .or_else(|| fname.strip_suffix(".rb"))
        .unwrap_or(fname);
    let tail = no_ext.rsplit(['.', ':']).next().unwrap_or(no_ext);
    tail.to_ascii_lowercase()
}

fn normalize_import_suffix(raw_module: &str) -> String {
    let clean = raw_module
        .trim()
        .trim_matches(|c| c == '"' || c == '\'')
        .replace('\\', "/");
    let stripped = clean.trim_start_matches("./").trim_start_matches("../");
    if stripped.contains('/') {
        stripped.to_ascii_lowercase()
    } else if stripped.contains('.') && !stripped.ends_with(".php") && !stripped.ends_with(".h") {
        stripped.replace('.', "/").to_ascii_lowercase()
    } else {
        stripped.to_ascii_lowercase()
    }
}

fn type_leaf_lower(ty: &str) -> String {
    let no_gen = ty.split('<').next().unwrap_or(ty);
    let trimmed = no_gen
        .trim()
        .trim_start_matches('*')
        .trim_start_matches('&')
        .trim();
    trimmed
        .rsplit(['.', ':', '\\', '/'])
        .next()
        .unwrap_or(trimmed)
        .to_ascii_lowercase()
}

// =============================================================================
// Unit Tests
// =============================================================================

#[cfg(test)]
mod tests {
    use ironoak::{Language, Parser};
    use ironoak_hir::lower_to_hir;

    use super::*;
    use crate::summary::extract_file_summary;

    fn run_ipc(files: &[(&str, &'static str, &str)]) -> IpcOutcome {
        let summaries: Vec<VmFileSummary> = files
            .iter()
            .enumerate()
            .map(|(idx, &(path, lang_name, src))| {
                let lang = Language::by_name(lang_name).expect("supported ironoak language");
                let mut parser = Parser::new(lang);
                let tree = parser.parse(src).expect("parse ok");
                let hir = lower_to_hir(lang_name, &tree, src);
                extract_file_summary(idx as u32, path, &hir, src, None)
            })
            .collect();
        analyze_workspace_ipc(&summaries)
    }

    #[test]
    fn test_ipc_cross_file_c_uaf_three_files() {
        let alloc_c = r#"
#include <stdlib.h>
int *alloc_buf(int n) {
    return (int *)malloc(n * sizeof(int));
}
"#;
        let free_util_c = r#"
#include <stdlib.h>
void release_buf(int *p) {
    free(p);
}
"#;
        let main_c = r#"
void entry() {
    int *p = alloc_buf(10);
    release_buf(p);
    *p = 1;
}
"#;
        let out = run_ipc(&[
            ("alloc.c", "c", alloc_c),
            ("free_util.c", "c", free_util_c),
            ("main.c", "c", main_c),
        ]);
        assert!(
            out.resolved_edges >= 2,
            "expected >= 2 resolved cross-file edges, got {}",
            out.resolved_edges
        );
        let uaf = out
            .findings
            .iter()
            .find(|f| f.rule_id == 23 && f.file_id == 2)
            .unwrap_or_else(|| {
                panic!("expected cross-file UAF (rule 23), got: {:?}", out.findings)
            });
        assert!(
            uaf.trace.iter().any(|(fid, _, _)| *fid == 0)
                && uaf.trace.iter().any(|(fid, _, _)| *fid == 1)
                && uaf.trace.iter().any(|(fid, _, _)| *fid == 2),
            "expected 3-file trace across alloc.c, free_util.c, main.c, got: {:?}",
            uaf.trace
        );
    }

    #[test]
    fn test_ipc_cross_file_c_double_free() {
        let free_util_c = r#"
#include <stdlib.h>
void release_buf(int *p) {
    free(p);
}
"#;
        let main_c = r#"
#include <stdlib.h>
void entry() {
    int pad = 0;
    int *p = (int *)malloc(10 * sizeof(int));
    release_buf(p);
    free(p);
}
"#;
        let out = run_ipc(&[("free_util.c", "c", free_util_c), ("main.c", "c", main_c)]);
        assert!(
            out.findings
                .iter()
                .any(|f| f.rule_id == 24 && f.file_id == 1),
            "expected cross-file Double-Free (rule 24), got: {:?}",
            out.findings
        );
    }

    #[test]
    fn test_ipc_cross_file_c_null_deref_and_guarded_zero_fp() {
        let prov_c = r#"
#include <stddef.h>
int *get_null(void) {
    return NULL;
}
"#;
        let use_bad_c = r#"
void bad_use(void) {
    int *p = get_null();
    *p = 1;
}
void good_use(void) {
    int *q = get_null();
    if (q != NULL) {
        *q = 1;
    }
}
"#;
        let out = run_ipc(&[("prov.c", "c", prov_c), ("use.c", "c", use_bad_c)]);
        let null_findings: Vec<_> = out.findings.iter().filter(|f| f.rule_id == 22).collect();
        assert_eq!(
            null_findings.len(),
            1,
            "expected exactly 1 NULL deref (bad_use only, 0 FP on guarded good_use), got: {null_findings:?}"
        );
        assert_eq!(null_findings[0].file_id, 1);
    }

    #[test]
    fn test_ipc_cross_file_c_div_by_zero_and_guarded_zero_fp() {
        let math_c = r#"
int div_it(int d) {
    return 100 / d;
}
int div_safe(int d) {
    if (d == 0) return 0;
    return 100 / d;
}
"#;
        let main_c = r#"
void run_bad(void) {
    div_it(0);
}
void run_good(void) {
    div_safe(0);
}
"#;
        let out = run_ipc(&[("math.c", "c", math_c), ("main.c", "c", main_c)]);
        let div_findings: Vec<_> = out.findings.iter().filter(|f| f.rule_id == 28).collect();
        assert_eq!(
            div_findings.len(),
            1,
            "expected exactly 1 cross-file div-by-zero (0 FP on div_safe), got: {div_findings:?}"
        );
    }

    #[test]
    fn test_ipc_cross_file_c_buffer_overflow_and_in_bounds_zero_fp() {
        let buf_c = r#"
void write_at_20(int *b) {
    b[20] = 1;
}
void write_at_5(int *b) {
    b[5] = 1;
}
"#;
        let main_c = r#"
#include <stdlib.h>
void run_oob(void) {
    int *p = (int *)malloc(10 * sizeof(int));
    write_at_20(p);
}
void run_ok(void) {
    int *q = (int *)malloc(10 * sizeof(int));
    write_at_5(q);
}
"#;
        let out = run_ipc(&[("buf.c", "c", buf_c), ("main.c", "c", main_c)]);
        let bof_findings: Vec<_> = out.findings.iter().filter(|f| f.rule_id == 26).collect();
        assert_eq!(
            bof_findings.len(),
            1,
            "expected exactly 1 cross-file buffer overflow (0 FP on write_at_5), got: {bof_findings:?}"
        );
    }

    #[test]
    fn test_ipc_cross_file_php_three_hop_safe_and_broken_custom_sanitizers() {
        // 1. Safe custom digits-only sanitizer across 3 files -> 0 findings AND certified_safe!
        let clean_php = r#"<?php
function clean_digits($s) {
    return preg_replace('/[^0-9]/', '', $s);
}
?>"#;
        let db_php = r#"<?php
function run_query($conn, $id) {
    return mysqli_query($conn, "SELECT * FROM users WHERE id = '" . $id . "'");
}
?>"#;
        let index_safe_php = r#"<?php
require_once 'clean.php';
require_once 'db.php';
function handle($conn) {
    $u = $_GET['id'];
    $clean = clean_digits($u);
    run_query($conn, $clean);
}
?>"#;
        let out_safe = run_ipc(&[
            ("clean.php", "php", clean_php),
            ("db.php", "php", db_php),
            ("index.php", "php", index_safe_php),
        ]);
        assert!(
            out_safe.findings.is_empty(),
            "safe cross-file custom sanitizer must emit 0 findings, got: {:?}",
            out_safe.findings
        );
        assert!(
            out_safe
                .certified_safe
                .iter()
                .any(|&(fid, rid, _)| fid == 2 && rid == 1),
            "safe cross-file custom sanitizer must certify SQLi safe, got: {:?}",
            out_safe.certified_safe
        );

        // 2. Broken cross-file sanitizer (`addslashes` in W3C XPath 1.0) across 3 files -> rule 9!
        let bad_clean_php = r#"<?php
function bad_clean($s) {
    return addslashes($s);
}
?>"#;
        let xpath_php = r#"<?php
function run_xpath($xpath, $id) {
    return $xpath->query("//u[@id='" . $id . "']");
}
?>"#;
        let index_bad_php = r#"<?php
require_once 'bad_clean.php';
require_once 'xpath.php';
function handle_bad($xpath) {
    $u = $_GET['id'];
    $clean = bad_clean($u);
    run_xpath($xpath, $clean);
}
?>"#;
        let out_bad = run_ipc(&[
            ("bad_clean.php", "php", bad_clean_php),
            ("xpath.php", "php", xpath_php),
            ("index.php", "php", index_bad_php),
        ]);
        let xpath_f = out_bad
            .findings
            .iter()
            .find(|f| f.rule_id == 9 && f.file_id == 2)
            .unwrap_or_else(|| {
                panic!(
                    "broken cross-file addslashes -> XPath must emit rule 9, got: {:?}",
                    out_bad.findings
                )
            });
        assert!(
            xpath_f.trace.iter().any(|(fid, _, _)| *fid == 0)
                && xpath_f.trace.iter().any(|(fid, _, _)| *fid == 1)
                && xpath_f.trace.iter().any(|(fid, _, _)| *fid == 2),
            "expected 3-file trace across bad_clean.php, xpath.php, index.php, got: {:?}",
            xpath_f.trace
        );
    }

    #[test]
    fn test_ipc_transitive_nhop_wrapper_and_out_param_and_cycle_safety() {
        // 4-file chain: a.c (entry) -> b.c (wrap1) -> c.c (wrap2) -> d.c (div_sink)
        let d_c = "int div_leaf(int d) { return 100 / d; }";
        let c_c = "int wrap2(int x) { return div_leaf(x); }";
        let b_c = "int wrap1(int y) { return wrap2(y); }";
        let a_c = "void run_chain() { wrap1(0); }";
        let out = run_ipc(&[
            ("d.c", "c", d_c),
            ("c.c", "c", c_c),
            ("b.c", "c", b_c),
            ("a.c", "c", a_c),
        ]);
        assert!(
            out.findings
                .iter()
                .any(|f| f.rule_id == 28 && f.file_id == 3),
            "4-file transitive wrapper chain must prove div-by-zero, got: {:?}",
            out.findings
        );

        // Cross-file out-parameter (`set_zero(&d); 100 / d;`)
        let out_c = "void set_zero(int *p) { *p = 0; }";
        let use_out_c = "void run_out() { int d = 1; set_zero(&d); int r = 100 / d; }";
        let out2 = run_ipc(&[("out.c", "c", out_c), ("use_out.c", "c", use_out_c)]);
        assert!(
            out2.findings
                .iter()
                .any(|f| f.rule_id == 28 && f.file_id == 1),
            "cross-file out-param WritesZero must prove div-by-zero, got: {:?}",
            out2.findings
        );

        // Mutual recursion across 2 files must terminate cleanly without hanging or panicking.
        let rec1 = "int ping(int n) { return pong(n); }";
        let rec2 = "int pong(int n) { return ping(n); }";
        let _ = run_ipc(&[("rec1.c", "c", rec1), ("rec2.c", "c", rec2)]);
    }

    #[test]
    fn test_ipc_strict_closed_world_isolation_no_cross_contamination() {
        // Two unrelated directories both define `helper()` -> a third directory calling `helper()`
        // MUST NOT cross-link to either one!
        let dir_a = r#"
#include <stdlib.h>
void helper(int *p) {
    free(p);
}
"#;
        let dir_b = r#"
void helper(int *p) {
    int x = 1;
}
"#;
        let dir_c = r#"
#include <stdlib.h>
void caller(void) {
    int *p = (int *)malloc(16);
    helper(p);
    *p = 42;
}
"#;
        let out = run_ipc(&[
            ("case_a/util.c", "c", dir_a),
            ("case_b/util.c", "c", dir_b),
            ("case_c/main.c", "c", dir_c),
        ]);
        assert!(
            out.findings.is_empty(),
            "ambiguous `helper()` across unrelated dirs must NEVER cross-link or emit FPs, got: {:?}",
            out.findings
        );
        assert_eq!(out.resolved_edges, 0);
    }
}
