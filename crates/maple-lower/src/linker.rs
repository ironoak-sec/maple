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
    /// `(package_or_dir, func_name) -> global func_ids`
    by_pkg_name: HashMap<(String, String), Vec<u32>>,
    /// `(class_name, method_name) -> global func_ids`
    by_class_method: HashMap<(String, String), Vec<u32>>,
    /// `func_name -> global func_ids` (excluding `<top_level>`)
    by_global_name: HashMap<String, Vec<u32>>,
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
    let mut by_pkg_name: HashMap<(String, String), Vec<u32>> = HashMap::new();
    let mut by_class_method: HashMap<(String, String), Vec<u32>> = HashMap::new();
    let mut by_global_name: HashMap<String, Vec<u32>> = HashMap::new();

    for (file_idx, file) in files.iter_mut().enumerate() {
        let dir = file_directory(&file.path);
        let pkg_key = file
            .package_or_module
            .clone()
            .unwrap_or_else(|| dir.clone());
        file_dirs.push(dir.clone());
        file_packages.push(file.package_or_module.clone());
        file_languages.push(file.language);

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

            if func.name == "<top_level>" {
                continue;
            }

            by_file_name
                .entry((file_idx, func.name.clone()))
                .or_default()
                .push(gid);

            if let Some(ref cls) = func.class_name {
                by_file_class_method.insert((file_idx, cls.clone(), func.name.clone()), gid);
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
        by_pkg_name,
        by_class_method,
        by_global_name,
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

            let mut nop_sink_insts: HashSet<u32> = HashSet::new();
            for cs in &func.call_sites {
                if let Some(target_gid) =
                    resolve_call_site(&index, file_idx, caller_gid, caller_class, &imports, cs)
                {
                    resolved_calls += 1;
                    if let Some(inst) = func.insts.get_mut(cs.inst_idx as usize)
                        && inst.op == OP_CALL_SUMMARY
                    {
                        inst.imm = target_gid as u64;
                    }
                    // Resolved workspace calls rely on true inter-procedural summaries rather than
                    // speculative external secondary-sink templates.
                    for &sink_idx in &cs.speculative_sink_insts {
                        if let Some(sinst) = func.insts.get_mut(sink_idx as usize) {
                            sinst.op = OP_NOP;
                            sinst.dst = 0;
                            sinst.src1 = 0;
                            sinst.src2 = 0;
                            sinst.imm = 0;
                            nop_sink_insts.insert(sink_idx);
                        }
                    }
                    summary_edges.push(MapleSummaryEdge {
                        caller_idx: caller_gid,
                        callee_idx: target_gid,
                        arg_param_map: cs.arg_param_map,
                        ret_reaches_caller_ret: u32::from(cs.ret_reaches_caller_ret),
                        pad: 0,
                        arg_sanitize_mask: cs.arg_sanitize_mask,
                    });
                    if seen_edges.insert((caller_gid, target_gid)) {
                        adj[caller_gid as usize].push(target_gid as usize);
                    }
                } else {
                    unresolved_calls += 1;
                }
            }
            if !nop_sink_insts.is_empty() {
                func.sink_templates
                    .retain(|t| !nop_sink_insts.contains(&t.inst_idx));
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
        // Static / qualified class call in same file (`MyClass.helper()`)
        if let Some(&gid) =
            index
                .by_file_class_method
                .get(&(file_idx, r.to_string(), method.to_string()))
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
    } else if let Some(cands) = index.by_file_name.get(&(file_idx, method.to_string())) {
        if cands.len() == 1 {
            return Some(cands[0]);
        }
        // Prefer same-file constructor `Class.Class` for `new Class(...)`
        if let Some(&gid) =
            index
                .by_file_class_method
                .get(&(file_idx, method.to_string(), method.to_string()))
        {
            return Some(gid);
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
        let class_leaf = r.rsplit(['.', ':', '>']).next().unwrap_or(r);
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

    // Constructor call across workspace (`new Foo(arg)` -> `Foo.Foo`)
    if let Some(cands) = index
        .by_class_method
        .get(&(method.to_string(), method.to_string()))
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
