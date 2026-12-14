//! Iterative Tarjan SCC bottom-up summary composition, resolver path helpers,
//! and zero-catalog behavioral sanitizer probing.

use std::collections::HashMap;

use maple_abi::{
    HAZ_CMDI, HAZ_CODEI, HAZ_HEADER, HAZ_LDAPI, HAZ_LOGI, HAZ_PATH, HAZ_REDIRECT, HAZ_SQLI,
    HAZ_SSRF, HAZ_SSTI, HAZ_XPATHI, HAZ_XSS, MapleCharSet128,
};
use maple_vm::oracle::{SinkGrammar, check_noninterference};

use crate::ir::MirModule;

use super::extract::extract_fn_summary;
use super::helpers::{const_operand_to_effect, effect_depends_on_param, format_field_key};
use super::{MirFnSummary, SymFnKey, ValueEffect, WorkspaceSummaries};

/// Minimum function count before spawning parallel worker threads for summary extraction.
const PARALLEL_EXTRACT_THRESHOLD: usize = 128;

/// Maximum worker threads spawned during parallel summary extraction and call-graph building.
const MAX_EXTRACT_WORKERS: usize = 16;

/// Explicit 8 MiB stack size per worker thread for deep CFG / expression traversal.
const WORKER_STACK_BYTES: usize = 8 * 1024 * 1024;

// =============================================================================
// 1. Whole-Workspace Builder (Base Extraction + Iterative Tarjan SCC Composition)
// =============================================================================

/// Extracts and composes bi-abductive MIR summaries across all functions in `modules`.
///
/// Works identically for a single file (`modules.len() == 1`) or an entire repository
/// (`modules.len() >= 2`). Runs in strictly linear $O(V + E)$ time via iterative Tarjan SCC,
/// automatically parallelizing read-only base extraction across available CPU cores when
/// `modules` contains at least 128 functions.
pub fn build_workspace_summaries(modules: &[MirModule]) -> WorkspaceSummaries {
    let workers = std::thread::available_parallelism()
        .map_or(1, |n| n.get())
        .min(MAX_EXTRACT_WORKERS);
    build_workspace_summaries_with_workers(modules, workers)
}

/// Extracts and composes bi-abductive MIR summaries across all functions in `modules`
/// using up to `max_workers` threads (clamped to `1..=16`).
///
/// Produces bit-for-bit identical summaries regardless of `max_workers`.
pub fn build_workspace_summaries_with_workers(
    modules: &[MirModule],
    max_workers: usize,
) -> WorkspaceSummaries {
    let workers = max_workers.clamp(1, MAX_EXTRACT_WORKERS);
    let mut ws = WorkspaceSummaries::default();

    // Ordered vertex table mapping dense SCC indices `0..N` to `(SymFnKey, mod_idx, fn_idx)`.
    let mut vertices: Vec<(SymFnKey, usize, usize)> = Vec::new();
    let mut key_to_vertex: HashMap<SymFnKey, usize> = HashMap::new();

    // 1. Register globals, class field initializers, and $O(1)$ lookup indices.
    for (mi, module) in modules.iter().enumerate() {
        ws.file_id_to_idx.insert(module.file_id, mi);
        let norm_path = module.path.replace('\\', "/");
        let dir = norm_path
            .rsplit_once('/')
            .map(|(d, _)| d.to_string())
            .unwrap_or_default();
        ws.file_dirs.insert(module.file_id, dir);
        let stem = file_stem(&norm_path).to_ascii_lowercase();
        if !stem.is_empty() {
            ws.by_stem_lower
                .entry(stem)
                .or_default()
                .push(module.file_id);
        }
        for g in &module.globals {
            if let Some(ref init) = g.init_const
                && let Some(eff) = const_operand_to_effect(init)
            {
                ws.global_init_effects
                    .insert((module.file_id, g.name.clone()), eff);
            }
        }
        for cls in &module.classes {
            if !cls.bases.is_empty() {
                let entry = ws.class_bases.entry(cls.name.clone()).or_default();
                for b in &cls.bases {
                    let bs = simple_type_name(b).to_string();
                    if !bs.is_empty() && !entry.contains(&bs) {
                        entry.push(bs);
                    }
                }
            }
            for (field_name, _, init_op) in &cls.fields {
                if let Some(op) = init_op
                    && let Some(eff) = const_operand_to_effect(op)
                {
                    ws.class_field_inits
                        .insert((cls.name.clone(), field_name.clone()), eff);
                }
            }
        }
        for (fi, func) in module.functions.iter().enumerate() {
            let key = SymFnKey {
                file_id: module.file_id,
                fn_id: func.id,
            };
            let v_idx = vertices.len();
            vertices.push((key, mi, fi));
            key_to_vertex.insert(key, v_idx);

            push_unique(
                ws.by_file_and_name
                    .entry((module.file_id, func.qualified_name.clone()))
                    .or_default(),
                key,
            );
            if func.name != func.qualified_name {
                push_unique(
                    ws.by_file_and_name
                        .entry((module.file_id, func.name.clone()))
                        .or_default(),
                    key,
                );
            }
            if let Some(ref cls) = func.class_name {
                push_unique(
                    ws.by_class_method
                        .entry((cls.clone(), func.name.clone()))
                        .or_default(),
                    key,
                );
                if func.is_constructor {
                    push_unique(ws.class_ctors.entry(cls.clone()).or_default(), key);
                }
            }
            push_unique(
                ws.by_qualified
                    .entry(func.qualified_name.clone())
                    .or_default(),
                key,
            );
            push_unique(ws.by_short_name.entry(func.name.clone()).or_default(), key);
        }
    }

    // 2. Base pass: extract single-function summaries without callee composition
    //    (parallelized across read-only chunks when `vertices.len() >= 128`).
    extract_base_summaries_into(&vertices, modules, workers, &mut ws.by_key);

    // Seed `class_field_inits` from base constructor field writes that don't depend on params.
    seed_class_field_inits_from_ctors(&mut ws);

    // 3. Build call graph adjacency list using the exact 4-tier resolver.
    let adj = build_call_graph(&vertices, &key_to_vertex, &ws, modules, workers);
    for edges in &adj {
        for &v in edges {
            ws.called_fns.insert(vertices[v].0);
            ws.resolved_edges += 1;
        }
    }

    // 4. Compute SCCs with iterative Tarjan (reverse topological order: callees before callers).
    let sccs = compute_sccs_iterative(&adj);

    // 5. Bottom-up composition over SCCs (1 pass for acyclic SCCs, bounded 2 passes for cycles).
    for scc in &sccs {
        // Trivial leaf / unresolved-only singleton SCC: its Step 2 base summary is already exact.
        if scc.len() == 1 && adj[scc[0]].is_empty() {
            continue;
        }
        let is_cyclic = scc.len() > 1 || (scc.len() == 1 && adj[scc[0]].contains(&scc[0]));
        let has_any_callee = scc.iter().any(|&u| !adj[u].is_empty());
        if !has_any_callee {
            continue;
        }
        let max_rounds = if is_cyclic { 2 } else { 1 };
        let mut updated_ctors: Vec<SymFnKey> = Vec::new();
        for _round in 0..max_rounds {
            let mut changed = false;
            for &u in scc {
                if adj[u].is_empty() {
                    continue;
                }
                let (key, mi, fi) = vertices[u];
                let module = &modules[mi];
                let func = &module.functions[fi];
                let composed = extract_fn_summary(module, func, Some(&ws), modules);
                if ws.by_key.get(&key) != Some(&composed) {
                    ws.by_key.insert(key, composed);
                    changed = true;
                    if func.is_constructor && !updated_ctors.contains(&key) {
                        updated_ctors.push(key);
                    }
                }
            }
            if !changed {
                break;
            }
        }
        for ctor_key in updated_ctors {
            seed_single_ctor_field_inits(&mut ws, ctor_key);
        }
    }

    ws
}

fn extract_base_summaries_into(
    vertices: &[(SymFnKey, usize, usize)],
    modules: &[MirModule],
    workers: usize,
    by_key: &mut HashMap<SymFnKey, MirFnSummary>,
) {
    by_key.reserve(vertices.len());
    if vertices.len() < PARALLEL_EXTRACT_THRESHOLD || workers <= 1 {
        for &(key, mi, fi) in vertices {
            let module = &modules[mi];
            let func = &module.functions[fi];
            by_key.insert(key, extract_fn_summary(module, func, None, modules));
        }
        return;
    }

    let worker_count = workers.min(vertices.len());
    let chunk_size = vertices.len().div_ceil(worker_count);

    let chunk_results: Vec<Vec<(SymFnKey, MirFnSummary)>> = std::thread::scope(|scope| {
        let mut handles = Vec::with_capacity(worker_count);
        for chunk in vertices.chunks(chunk_size) {
            let spawned = std::thread::Builder::new()
                .name("maple-mir-summary".to_string())
                .stack_size(WORKER_STACK_BYTES)
                .spawn_scoped(scope, move || extract_base_chunk(chunk, modules));
            match spawned {
                Ok(handle) => handles.push(Ok(handle)),
                Err(_) => handles.push(Err(extract_base_chunk(chunk, modules))),
            }
        }
        let mut out = Vec::with_capacity(handles.len());
        for entry in handles {
            match entry {
                Ok(handle) => out.push(handle.join().expect("maple-mir summary worker panicked")),
                Err(local) => out.push(local),
            }
        }
        out
    });

    for chunk_out in chunk_results {
        for (key, summary) in chunk_out {
            by_key.insert(key, summary);
        }
    }
}

fn extract_base_chunk(
    chunk: &[(SymFnKey, usize, usize)],
    modules: &[MirModule],
) -> Vec<(SymFnKey, MirFnSummary)> {
    let mut local = Vec::with_capacity(chunk.len());
    for &(key, mi, fi) in chunk {
        let module = &modules[mi];
        let func = &module.functions[fi];
        local.push((key, extract_fn_summary(module, func, None, modules)));
    }
    local
}

fn build_call_graph(
    vertices: &[(SymFnKey, usize, usize)],
    key_to_vertex: &HashMap<SymFnKey, usize>,
    ws: &WorkspaceSummaries,
    modules: &[MirModule],
    workers: usize,
) -> Vec<Vec<usize>> {
    if vertices.len() < PARALLEL_EXTRACT_THRESHOLD || workers <= 1 {
        return resolve_adj_chunk(vertices, key_to_vertex, ws, modules);
    }

    let worker_count = workers.min(vertices.len());
    let chunk_size = vertices.len().div_ceil(worker_count);

    let chunk_results: Vec<Vec<Vec<usize>>> = std::thread::scope(|scope| {
        let mut handles = Vec::with_capacity(worker_count);
        for chunk in vertices.chunks(chunk_size) {
            let spawned = std::thread::Builder::new()
                .name("maple-mir-callgraph".to_string())
                .stack_size(WORKER_STACK_BYTES)
                .spawn_scoped(scope, move || {
                    resolve_adj_chunk(chunk, key_to_vertex, ws, modules)
                });
            match spawned {
                Ok(handle) => handles.push(Ok(handle)),
                Err(_) => handles.push(Err(resolve_adj_chunk(chunk, key_to_vertex, ws, modules))),
            }
        }
        let mut out = Vec::with_capacity(handles.len());
        for entry in handles {
            match entry {
                Ok(handle) => out.push(handle.join().expect("maple-mir callgraph worker panicked")),
                Err(local) => out.push(local),
            }
        }
        out
    });

    let mut adj = Vec::with_capacity(vertices.len());
    for chunk_adj in chunk_results {
        adj.extend(chunk_adj);
    }
    adj
}

fn resolve_adj_chunk(
    chunk: &[(SymFnKey, usize, usize)],
    key_to_vertex: &HashMap<SymFnKey, usize>,
    ws: &WorkspaceSummaries,
    modules: &[MirModule],
) -> Vec<Vec<usize>> {
    let mut adj_chunk = Vec::with_capacity(chunk.len());
    for &(key, mi, fi) in chunk {
        let caller_file = modules[mi].file_id;
        let caller_class = modules[mi].functions[fi].class_name.as_deref();
        let mut edges = Vec::new();
        if let Some(summary) = ws.by_key.get(&key) {
            for (callee_name, recv_hint) in &summary.direct_callees {
                if let Some(target_key) = ws.resolve_call(
                    caller_file,
                    caller_class,
                    recv_hint.as_deref(),
                    callee_name,
                    modules,
                ) && let Some(&v) = key_to_vertex.get(&target_key)
                    && !edges.contains(&v)
                {
                    edges.push(v);
                }
            }
        }
        adj_chunk.push(edges);
    }
    adj_chunk
}

fn push_unique(vec: &mut Vec<SymFnKey>, key: SymFnKey) {
    if !vec.contains(&key) {
        vec.push(key);
    }
}

fn seed_class_field_inits_from_ctors(ws: &mut WorkspaceSummaries) {
    let mut updates: Vec<((String, String), ValueEffect)> = Vec::new();
    for (cls, ctor_keys) in &ws.class_ctors {
        for key in ctor_keys {
            if let Some(summary) = ws.by_key.get(key) {
                for fw in &summary.this_field_writes {
                    if !effect_depends_on_param(&fw.effect) {
                        let fkey = format_field_key(&fw.field, fw.index);
                        updates.push(((cls.clone(), fkey), fw.effect.clone()));
                    }
                }
            }
        }
    }
    for (k, eff) in updates {
        ws.class_field_inits
            .entry(k)
            .and_modify(|existing| *existing = existing.join(&eff))
            .or_insert(eff);
    }
}

fn seed_single_ctor_field_inits(ws: &mut WorkspaceSummaries, key: SymFnKey) {
    let Some(summary) = ws.by_key.get(&key) else {
        return;
    };
    let Some(ref cls) = summary.class_name else {
        return;
    };
    let updates: Vec<((String, String), ValueEffect)> = summary
        .this_field_writes
        .iter()
        .filter(|fw| !effect_depends_on_param(&fw.effect))
        .map(|fw| {
            (
                (cls.clone(), format_field_key(&fw.field, fw.index)),
                fw.effect.clone(),
            )
        })
        .collect();
    for (k, eff) in updates {
        ws.class_field_inits
            .entry(k)
            .and_modify(|existing| *existing = existing.join(&eff))
            .or_insert(eff);
    }
}

/// Iterative Tarjan SCC algorithm returning SCCs in reverse topological order
/// (callees strictly before callers). Zero recursion stack usage.
fn compute_sccs_iterative(adj: &[Vec<usize>]) -> Vec<Vec<usize>> {
    let n = adj.len();
    let mut index_counter = 0usize;
    let mut indices = vec![usize::MAX; n];
    let mut lowlink = vec![0usize; n];
    let mut on_stack = vec![false; n];
    let mut tarjan_stack: Vec<usize> = Vec::with_capacity(n);
    let mut dfs_stack: Vec<(usize, usize)> = Vec::new();
    let mut sccs: Vec<Vec<usize>> = Vec::new();

    for start in 0..n {
        if indices[start] != usize::MAX {
            continue;
        }
        indices[start] = index_counter;
        lowlink[start] = index_counter;
        index_counter += 1;
        tarjan_stack.push(start);
        on_stack[start] = true;
        dfs_stack.push((start, 0));

        while let Some(&mut (v, ref mut edge_idx)) = dfs_stack.last_mut() {
            if *edge_idx < adj[v].len() {
                let w = adj[v][*edge_idx];
                *edge_idx += 1;
                if indices[w] == usize::MAX {
                    indices[w] = index_counter;
                    lowlink[w] = index_counter;
                    index_counter += 1;
                    tarjan_stack.push(w);
                    on_stack[w] = true;
                    dfs_stack.push((w, 0));
                } else if on_stack[w] && indices[w] < lowlink[v] {
                    lowlink[v] = indices[w];
                }
            } else {
                dfs_stack.pop();
                if lowlink[v] == indices[v] {
                    let mut comp = Vec::new();
                    while let Some(w) = tarjan_stack.pop() {
                        on_stack[w] = false;
                        comp.push(w);
                        if w == v {
                            break;
                        }
                    }
                    sccs.push(comp);
                }
                if let Some(&(parent, _)) = dfs_stack.last()
                    && lowlink[v] < lowlink[parent]
                {
                    lowlink[parent] = lowlink[v];
                }
            }
        }
    }

    sccs
}

// =============================================================================
// 2. Resolver Path & Symbol Helpers
// =============================================================================

pub(super) fn import_candidate_stems(imp_module: &str) -> Vec<String> {
    let imp_clean = imp_module
        .trim()
        .trim_matches(|c| matches!(c, '"' | '\'' | '<' | '>'));
    if imp_clean.is_empty() {
        return Vec::new();
    }
    let imp_norm = imp_clean.replace('\\', "/").replace("::", "/");
    let mut stems = Vec::with_capacity(3);
    let s1 = file_stem(&imp_norm).to_ascii_lowercase();
    if !s1.is_empty() {
        stems.push(s1);
    }
    if let Some((parent, _)) = imp_norm.rsplit_once('/') {
        let s2 = file_stem(parent).to_ascii_lowercase();
        if !s2.is_empty() && !stems.contains(&s2) {
            stems.push(s2);
        }
    }
    if let Some(last_dot) = imp_clean.rsplit('.').next() {
        let s3 = last_dot.to_ascii_lowercase();
        if !s3.is_empty() && !stems.contains(&s3) {
            stems.push(s3);
        }
    }
    stems
}

pub(super) fn simple_type_name(raw: &str) -> &str {
    let base = raw.split('<').next().unwrap_or(raw).trim();
    base.rsplit([':', '.', '\\', '/'])
        .next()
        .unwrap_or(base)
        .trim()
}

pub(super) fn split_qualified_callee(callee: &str) -> (Option<&str>, &str) {
    if let Some((prefix, tail)) = callee.rsplit_once("::") {
        let cls = simple_type_name(prefix);
        return ((!cls.is_empty()).then_some(cls), tail.trim());
    }
    if let Some((prefix, tail)) = callee.rsplit_once('.') {
        let cls = simple_type_name(prefix);
        return ((!cls.is_empty()).then_some(cls), tail.trim());
    }
    (None, callee)
}

pub(super) fn is_ctor_method_name(method: &str, cls: &str) -> bool {
    method == cls || matches!(method, "__construct" | "__init__" | "constructor")
}

pub(super) fn unique_in_file(cands: &[SymFnKey], file_id: u32) -> Option<SymFnKey> {
    let mut found: Option<SymFnKey> = None;
    for &k in cands {
        if k.file_id == file_id {
            if found.is_some() {
                return None;
            }
            found = Some(k);
        }
    }
    found
}

pub(super) fn file_stem(path: &str) -> &str {
    let base = path.rsplit(['/', '\\']).next().unwrap_or(path);
    base.rsplit_once('.').map_or(base, |(s, _)| s)
}

pub(super) fn module_matches_import(target: &MirModule, imp_module: &str) -> bool {
    let imp_clean = imp_module
        .trim()
        .trim_matches(|c| matches!(c, '"' | '\'' | '<' | '>'));
    if imp_clean.is_empty() {
        return false;
    }
    let target_norm = target.path.replace('\\', "/");
    let imp_norm = imp_clean.replace('\\', "/").replace("::", "/");
    if target_norm == imp_norm || target_norm.ends_with(&format!("/{imp_norm}")) {
        return true;
    }
    let target_stem = file_stem(&target_norm);
    let imp_stem = file_stem(&imp_norm);
    if !target_stem.is_empty() && target_stem.eq_ignore_ascii_case(imp_stem) {
        return true;
    }
    if let Some((parent, _)) = imp_norm.rsplit_once('/') {
        let parent_stem = file_stem(parent);
        if !target_stem.is_empty() && target_stem.eq_ignore_ascii_case(parent_stem) {
            return true;
        }
    }
    if let Some(last_dot) = imp_clean.rsplit('.').next()
        && !last_dot.is_empty()
        && target_stem.eq_ignore_ascii_case(last_dot)
    {
        return true;
    }
    false
}

// =============================================================================
// 3. Behavioral Sanitizer Probing (Zero-Catalog Differential Oracle)
// =============================================================================

/// Concrete string transformation recorded for zero-catalog behavioral sanitizer verification.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum StringTransform {
    ReplaceLiteral { needle: String, replacement: String },
    StripCharset(MapleCharSet128),
}

impl StringTransform {
    fn apply(&self, input: &str) -> String {
        match self {
            Self::ReplaceLiteral {
                needle,
                replacement,
            } => {
                if needle.is_empty() {
                    input.to_string()
                } else {
                    input.replace(needle.as_str(), replacement.as_str())
                }
            }
            Self::StripCharset(allowed) => input
                .bytes()
                .filter(|&b| b >= 128 || allowed.contains_byte(b))
                .map(char::from)
                .collect(),
        }
    }
}

/// Tests a concrete sequence of string transforms extracted from a user-defined function
/// against all core injection grammars using [`maple_vm::oracle::check_noninterference`].
///
/// A hazard bit is cleared ONLY when EVERY adversarial probe across ALL canonical contexts
/// for that grammar produces zero structural AST/token divergence from the benign baseline.
pub(super) fn probe_behavioral_sanitizer(transforms: &[StringTransform]) -> u64 {
    if transforms.is_empty() {
        return 0;
    }

    let apply_all = |sample: &str| -> String {
        let mut cur = sample.to_string();
        for t in transforms {
            cur = t.apply(&cur);
        }
        cur
    };

    const BENIGN: &str = "mapleval";
    let benign_t = apply_all(BENIGN);
    let mut cleared = 0u64;

    if grammar_noninterfering(
        SinkGrammar::Sql,
        &benign_t,
        &apply_all,
        &[
            ("SELECT * FROM t WHERE a = '", "'"),
            ("SELECT * FROM t WHERE id = ", ""),
        ],
    ) {
        cleared |= HAZ_SQLI;
    }

    if html_escape_noninterfering(&benign_t, &apply_all) {
        cleared |= HAZ_XSS;
    }

    if grammar_noninterfering(
        SinkGrammar::XPath,
        &benign_t,
        &apply_all,
        &[("//user[name='", "']"), ("//user[id=", "]")],
    ) {
        cleared |= HAZ_XPATHI;
    }

    if grammar_noninterfering(
        SinkGrammar::Ldap,
        &benign_t,
        &apply_all,
        &[("(uid=", ")"), ("cn=", ",dc=example")],
    ) {
        cleared |= HAZ_LDAPI;
    }

    if grammar_noninterfering(
        SinkGrammar::Shell,
        &benign_t,
        &apply_all,
        &[("echo ", ""), ("echo \"", "\""), ("echo '", "'")],
    ) {
        cleared |= HAZ_CMDI;
    }

    if grammar_noninterfering(
        SinkGrammar::HttpHeader,
        &benign_t,
        &apply_all,
        &[("X-Val: ", "\r\n")],
    ) {
        cleared |= HAZ_HEADER | HAZ_LOGI;
    }

    if grammar_noninterfering(
        SinkGrammar::FilePath,
        &benign_t,
        &apply_all,
        &[("/var/data/", "")],
    ) {
        cleared |= HAZ_PATH;
    }

    if grammar_noninterfering(
        SinkGrammar::UrlRedirect,
        &benign_t,
        &apply_all,
        &[("https://app.example/", ""), ("", "")],
    ) {
        cleared |= HAZ_REDIRECT | HAZ_SSRF;
    }

    if grammar_noninterfering(SinkGrammar::CodeEval, &benign_t, &apply_all, &[("", "")]) {
        cleared |= HAZ_CODEI | HAZ_SSTI;
    }

    cleared
}

fn grammar_noninterfering(
    grammar: SinkGrammar,
    benign_t: &str,
    apply_all: &dyn Fn(&str) -> String,
    contexts: &[(&str, &str)],
) -> bool {
    for &(_label, probe) in grammar.adversarial_probes() {
        let attack_t = apply_all(probe);
        for &(pre, suf) in contexts {
            let b_out = format!("{pre}{benign_t}{suf}");
            let a_out = format!("{pre}{attack_t}{suf}");
            if check_noninterference(grammar, &b_out, &a_out).is_some() {
                return false;
            }
        }
    }
    true
}

fn html_escape_noninterfering(benign_t: &str, apply_all: &dyn Fn(&str) -> String) -> bool {
    let probes = ["'\"<svg onload=alert(1)>", "a\" onmouseover=alert(1) x=\""];
    let contexts = [
        ("<div>", "</div>"),
        ("<div title=\"", "\"></div>"),
        ("<div title='", "'></div>"),
    ];
    for probe in probes {
        let attack_t = apply_all(probe);
        for (pre, suf) in contexts {
            let b_out = format!("{pre}{benign_t}{suf}");
            let a_out = format!("{pre}{attack_t}{suf}");
            if check_noninterference(SinkGrammar::Html, &b_out, &a_out).is_some() {
                return false;
            }
        }
    }
    true
}
