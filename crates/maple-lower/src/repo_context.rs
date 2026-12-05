//! Whole-repository Pass 1.5 Graph + Structural + Lattice + Distributional context extractor
//! feeding Maple's `MNET0003` assembly INT8 micro-classifiers.
//!
//! Computes completely general program-analysis signals (call-graph degrees, HTTP-source
//! reachability, CFG branch/loop/noreturn structure, C/C++ `#define` macro guard structure,
//! caller return-value null-check belief ratios, Pass 1 `MapleFuncSummary` charset/typestate
//! reductions, and repository-wide config key entropy distributions) with zero hardcoded
//! framework or benchmark identifiers.

use std::collections::{HashMap, HashSet, VecDeque};

use maple_abi::{
    ALL_INJECTION_HAZ, ALL_SOURCE_BITS, BIN_AND, BIN_EQ, BIN_GE, BIN_GT, BIN_LE, BIN_LT, BIN_NE,
    BIN_OR, MAPLE_MAX_PARAMS, MAPLE_NO_BLOCK, MapleCharSet128, MapleFuncSummary, MapleInst,
    OP_BRANCH_CONST, OP_CALL_SUMMARY, OP_CHARSET_GUARD, OP_CHARSET_INTERSECT, OP_CHARSET_SINK,
    OP_CONST_BINOP, OP_COPY, OP_KILL, OP_LOAD_KEY, OP_MERGE, OP_RETURN, OP_SANITIZE, OP_SINK,
    OP_SOURCE, OP_STORE_KEY, OP_TYPESTATE, TS_ALLOCATED, TS_MAYBE_NULL, TS_OP_CLEAR, TS_OP_SET,
    pack_const_int, param_tag_bit,
};

use crate::linker::LinkedWorkspace;
use crate::lower::{LoweredFile, LoweredFunction, PendingCallSite};
use crate::mnet::{ConfigSecretFeatures, GraphContextFeatures, shannon_entropy};

/// Structural & call-site graph information extracted for a C/C++ `#define` function-like macro.
#[derive(Clone, Debug, Default)]
pub struct MacroGraphInfo {
    pub name: String,
    pub file_idx: usize,
    pub params: Vec<String>,
    pub body: String,
    pub features: GraphContextFeatures,
}

/// Whole-repository Pass 1.5 graph, CFG, belief-ratio, and lattice context.
#[derive(Clone, Debug, Default)]
pub struct RepoGraphContext {
    /// Per-function features indexed by global `func_id` (`0..linked.total_functions`).
    pub func_features: Vec<GraphContextFeatures>,
    /// Discovered C/C++ `#define` function-like macros keyed by macro name.
    pub macro_features: HashMap<String, MacroGraphInfo>,
    /// Aggregate call-site belief features for unresolved external callees keyed by method name.
    pub external_callee_features: HashMap<String, GraphContextFeatures>,
}

impl RepoGraphContext {
    /// Returns extracted graph/structural features for workspace function `gid`.
    pub fn features_for_func(&self, gid: u32) -> Option<&GraphContextFeatures> {
        self.func_features.get(gid as usize)
    }

    /// Returns extracted graph/structural features for a workspace C/C++ macro `name`.
    pub fn features_for_macro(&self, name: &str) -> Option<&GraphContextFeatures> {
        self.macro_features.get(name).map(|m| &m.features)
    }

    /// Returns aggregate call-site belief features for an unresolved external callee `name`.
    pub fn features_for_external(&self, name: &str) -> Option<&GraphContextFeatures> {
        self.external_callee_features.get(name)
    }

    /// Looks up graph features by resolved `gid`, falling back to macro name and external callee.
    pub fn lookup(&self, gid: Option<u32>, callee_name: &str) -> Option<&GraphContextFeatures> {
        if let Some(id) = gid
            && let Some(f) = self.features_for_func(id)
        {
            return Some(f);
        }
        if let Some(f) = self.features_for_macro(callee_name) {
            return Some(f);
        }
        self.features_for_external(callee_name)
    }
}

#[derive(Clone, Copy, Debug, Default)]
struct SiteCounters {
    total_sites: u32,
    ret_used_sites: u32,
    null_checked_sites: u32,
    in_condition_sites: u32,
    const_arg_sites: u32,
    args_present_sites: u32,
    tainted_arg_sites: u32,
    null_cmp_arg_sites: u32,
}

impl SiteCounters {
    fn apply_to(&self, f: &mut GraphContextFeatures) {
        f.ret_used_sites = self.ret_used_sites;
        f.null_checked_sites = self.null_checked_sites;
        if self.total_sites > 0 {
            let denom = self.total_sites as f32;
            f.in_condition_ratio = (self.in_condition_sites as f32) / denom;
            f.tainted_arg_ratio = (self.tainted_arg_sites as f32) / denom;
            f.call_has_null_cmp_arg =
                (f64::from(self.null_cmp_arg_sites) / f64::from(self.total_sites)) >= 0.40;
        }
        if self.args_present_sites > 0 {
            f.const_arg_ratio = (self.const_arg_sites as f32) / (self.args_present_sites as f32);
        }
    }
}

/// Standard language/POSIX/stdlib noreturn termination primitives (zero framework names).
const STANDARD_NORETURN_IDENTS: &[&str] = &[
    "abort",
    "exit",
    "_exit",
    "_Exit",
    "quick_exit",
    "thrd_exit",
    "panic",
    "unreachable",
    "__builtin_unreachable",
    "__builtin_trap",
    "longjmp",
    "siglongjmp",
    "die",
    "terminate",
    "__assert_fail",
    "__assert_rtn",
    "_wassert",
    "__assert",
    "Exit",
    "halt",
];

/// General language/stdlib regex or character-replacement method names.
const REGEX_OR_REPLACE_NAMES: &[&str] = &[
    "replace",
    "replaceall",
    "replacefirst",
    "sub",
    "gsub",
    "preg_replace",
    "str_replace",
    "tr",
    "translate",
    "regex",
    "regexp",
    "match",
    "fullmatch",
    "matches",
    "escape",
    "quote",
    "urlencode",
    "htmlspecialchars",
    "htmlentities",
    "strip_tags",
];

/// General heap-allocation primitive names.
const ALLOC_PRIMITIVE_NAMES: &[&str] = &[
    "malloc",
    "calloc",
    "realloc",
    "strdup",
    "strndup",
    "aligned_alloc",
    "posix_memalign",
    "memalign",
    "valloc",
];

/// Computes Pass 1.5 whole-repository Graph + Structural + Belief + Lattice features for
/// every function GID (`0..linked.total_functions`), every C/C++ `#define` function-like macro,
/// and unresolved external callees across `files`.
pub fn analyze_repo_graph_context(
    files: &[LoweredFile],
    linked: &LinkedWorkspace,
    summaries: &[MapleFuncSummary],
    sources: &[&str],
) -> RepoGraphContext {
    let total = linked.total_functions;
    let mut func_features = vec![GraphContextFeatures::default(); total];

    // 1. Build call graph adjacency & degrees from linked summary edges.
    let mut adj_fwd: Vec<Vec<usize>> = vec![Vec::new(); total];
    let mut callers: Vec<Vec<usize>> = vec![Vec::new(); total];
    let mut in_degree = vec![0u32; total];
    let mut out_degree = vec![0u32; total];
    let mut is_recursive = vec![false; total];

    for edge in &linked.summary_edges {
        let caller = edge.caller_idx as usize;
        let callee = edge.callee_idx as usize;
        if caller >= total || callee >= total {
            continue;
        }
        in_degree[callee] = in_degree[callee].saturating_add(1);
        out_degree[caller] = out_degree[caller].saturating_add(1);
        if caller == callee {
            is_recursive[caller] = true;
        }
        if !adj_fwd[caller].contains(&callee) {
            adj_fwd[caller].push(callee);
        }
        if !callers[callee].contains(&caller) {
            callers[callee].push(caller);
        }
    }

    // Mark mutual recursion via iterative Tarjan SCC.
    mark_mutual_recursion(&adj_fwd, &mut is_recursive);

    // 2. Identify HTTP / external-source roots and direct noreturn helper functions.
    let mut is_http_root = vec![false; total];
    let mut is_noreturn_fn = vec![false; total];
    let mut noreturn_fn_names: HashSet<String> = HashSet::new();

    for (gid, &(file_idx, local_idx)) in linked.func_locations.iter().enumerate() {
        let Some(func) = files.get(file_idx).and_then(|f| f.functions.get(local_idx)) else {
            continue;
        };
        let src = sources.get(file_idx).copied().unwrap_or("");
        let func_src = slice_span(src, func.start_byte, func.end_byte);
        let summary = summaries.get(gid);

        let has_ext_source = func.is_entrypoint
            || func
                .insts
                .iter()
                .any(|i| i.op == OP_SOURCE && (i.imm & ALL_SOURCE_BITS) != 0)
            || summary.is_some_and(|s| (s.ret_sources & ALL_SOURCE_BITS) != 0);
        is_http_root[gid] = has_ext_source;

        if func_calls_noreturn_primitive(func, func_src, &HashSet::new())
            && !func_has_branch_or_cond(func, func_src)
        {
            is_noreturn_fn[gid] = true;
            if func.name != "<top_level>" {
                noreturn_fn_names.insert(func.name.clone());
            }
        }
    }

    // Propagate HTTP / external-source reachability forward along call graph.
    let mut has_http_caller = vec![false; total];
    let mut queue = VecDeque::new();
    for (gid, &root) in is_http_root.iter().enumerate() {
        if root {
            queue.push_back(gid);
        }
    }
    while let Some(curr) = queue.pop_front() {
        for &callee in &adj_fwd[curr] {
            if !has_http_caller[callee] {
                has_http_caller[callee] = true;
                queue.push_back(callee);
            }
        }
    }

    // 3. Populate per-function structural, CFG, and Pass 1 summary lattice semantics.
    for (gid, &(file_idx, local_idx)) in linked.func_locations.iter().enumerate() {
        let Some(func) = files.get(file_idx).and_then(|f| f.functions.get(local_idx)) else {
            continue;
        };
        let src = sources.get(file_idx).copied().unwrap_or("");
        let func_src = slice_span(src, func.start_byte, func.end_byte);
        let summary = summaries.get(gid);

        let has_internal_caller = callers[gid].iter().any(|&c| c != gid && !is_http_root[c]);

        let body_has_branch = func_has_branch_or_cond(func, func_src);
        let body_has_loop = func.blocks.iter().enumerate().any(|(idx, b)| {
            (b.succ_true != MAPLE_NO_BLOCK && (b.succ_true as usize) <= idx)
                || (b.succ_false != MAPLE_NO_BLOCK && (b.succ_false as usize) <= idx)
        });
        let body_has_direct_sink = func
            .insts
            .iter()
            .any(|i| i.op == OP_SINK || i.op == OP_CHARSET_SINK)
            || summary.is_some_and(|s| s.param_to_sink.iter().any(|&m| m != 0));
        let body_has_external_source = is_http_root[gid];
        let calls_noreturn = func_calls_noreturn_primitive(func, func_src, &noreturn_fn_names)
            || adj_fwd[gid].iter().any(|&callee| is_noreturn_fn[callee]);
        let body_has_noreturn_on_param_guard =
            func.has_body && func.num_params >= 1 && body_has_branch && calls_noreturn;

        let returns_bool_or_void = compute_returns_bool_or_void(func, summary);
        let body_has_regex_or_replace = compute_has_regex_or_replace(func);
        let body_has_alloc_ret = compute_has_alloc_ret(func, func_src);

        let mut f = GraphContextFeatures {
            in_degree: in_degree[gid],
            out_degree: out_degree[gid],
            has_body: func.has_body,
            is_macro_def: false,
            body_has_noreturn_on_param_guard,
            body_has_direct_sink,
            body_has_external_source,
            body_has_loop,
            body_has_branch,
            body_inst_count: func.insts.len() as u32,
            is_recursive: is_recursive[gid],
            has_http_caller: has_http_caller[gid],
            has_internal_caller,
            is_method_on_class: func.class_name.is_some(),
            returns_bool_or_void,
            body_has_regex_or_replace,
            body_has_alloc_ret,
            ..Default::default()
        };

        if let Some(sum) = summary {
            apply_summary_lattice_semantics(func, sum, &mut f);
        }

        func_features[gid] = f;
    }

    // 4. Discover C/C++ `#define` function-like macros and scan their invocations across workspace.
    let mut macro_features = discover_c_macros(files, sources, &noreturn_fn_names);
    if !macro_features.is_empty() {
        scan_c_macro_invocations(files, sources, &mut macro_features);
    }

    // 5. Compute caller belief & call-site context ratios across every function's call sites.
    let mut func_site_counters = vec![SiteCounters::default(); total];
    let mut ext_site_counters: HashMap<String, SiteCounters> = HashMap::new();

    for (file_idx, file) in files.iter().enumerate() {
        let src = sources.get(file_idx).copied().unwrap_or("");
        for caller_fn in &file.functions {
            let caller_gid = caller_fn.func_id as usize;
            let caller_is_tainted_ctx =
                caller_gid < total && (is_http_root[caller_gid] || has_http_caller[caller_gid]);
            let caller_facts = analyze_caller_var_facts(caller_fn, caller_is_tainted_ctx);
            let fn_end = (caller_fn.end_byte as usize).min(src.len());

            for cs in &caller_fn.call_sites {
                let resolved_gid = caller_fn
                    .insts
                    .get(cs.inst_idx as usize)
                    .filter(|inst| inst.op == OP_CALL_SUMMARY && (inst.imm as usize) < total)
                    .map(|inst| inst.imm as usize);

                // Avoid double-counting C/C++ macros already counted by the macro scanner.
                if resolved_gid.is_none()
                    && (macro_features.contains_key(&cs.method_name)
                        || macro_features.contains_key(&cs.callee_raw))
                {
                    continue;
                }

                let target_is_noreturn_guard =
                    resolved_gid.is_some_and(|g| func_features[g].body_has_noreturn_on_param_guard);

                let (ret_used, ret_null_checked) =
                    check_call_ret_usage_and_null_check(caller_fn, cs, src, fn_end);
                let in_cond = check_call_in_condition(caller_fn, cs, &caller_facts, src);
                let has_args = !cs.arg_vars.is_empty();
                let all_const_args = has_args
                    && cs
                        .arg_vars
                        .iter()
                        .all(|v| caller_facts.const_vars.contains(v));
                let has_tainted_arg = cs
                    .arg_vars
                    .iter()
                    .any(|v| caller_facts.tainted_vars.contains(v));
                let has_null_cmp_arg =
                    check_call_null_cmp_arg0(cs, &caller_facts, src, target_is_noreturn_guard);

                let counters = if let Some(gid) = resolved_gid {
                    &mut func_site_counters[gid]
                } else {
                    ext_site_counters.entry(cs.method_name.clone()).or_default()
                };

                counters.total_sites = counters.total_sites.saturating_add(1);
                if ret_used {
                    counters.ret_used_sites = counters.ret_used_sites.saturating_add(1);
                    if ret_null_checked {
                        counters.null_checked_sites = counters.null_checked_sites.saturating_add(1);
                    }
                }
                if in_cond {
                    counters.in_condition_sites = counters.in_condition_sites.saturating_add(1);
                }
                if has_args {
                    counters.args_present_sites = counters.args_present_sites.saturating_add(1);
                    if all_const_args {
                        counters.const_arg_sites = counters.const_arg_sites.saturating_add(1);
                    }
                }
                if has_tainted_arg {
                    counters.tainted_arg_sites = counters.tainted_arg_sites.saturating_add(1);
                }
                if has_null_cmp_arg {
                    counters.null_cmp_arg_sites = counters.null_cmp_arg_sites.saturating_add(1);
                }
            }
        }
    }

    for (gid, counters) in func_site_counters.iter().enumerate() {
        counters.apply_to(&mut func_features[gid]);
    }

    let mut external_callee_features = HashMap::with_capacity(ext_site_counters.len());
    for (name, counters) in ext_site_counters {
        let mut f = GraphContextFeatures {
            in_degree: counters.total_sites,
            has_body: false,
            ..Default::default()
        };
        counters.apply_to(&mut f);
        external_callee_features.insert(name, f);
    }

    RepoGraphContext {
        func_features,
        macro_features,
        external_callee_features,
    }
}

fn mark_mutual_recursion(adj: &[Vec<usize>], is_recursive: &mut [bool]) {
    let n = adj.len();
    let mut index_counter = 0u32;
    let mut indices = vec![u32::MAX; n];
    let mut lowlink = vec![0u32; n];
    let mut on_stack = vec![false; n];
    let mut tarjan_stack: Vec<usize> = Vec::new();
    let mut call_stack: Vec<(usize, usize)> = Vec::new();

    for start in 0..n {
        if indices[start] != u32::MAX {
            continue;
        }
        indices[start] = index_counter;
        lowlink[start] = index_counter;
        index_counter += 1;
        tarjan_stack.push(start);
        on_stack[start] = true;
        call_stack.push((start, 0));

        while let Some((v, next_i)) = call_stack.last_mut() {
            let v_node = *v;
            if *next_i < adj[v_node].len() {
                let w = adj[v_node][*next_i];
                *next_i += 1;
                if indices[w] == u32::MAX {
                    indices[w] = index_counter;
                    lowlink[w] = index_counter;
                    index_counter += 1;
                    tarjan_stack.push(w);
                    on_stack[w] = true;
                    call_stack.push((w, 0));
                } else if on_stack[w] && indices[w] < lowlink[v_node] {
                    lowlink[v_node] = indices[w];
                }
            } else {
                call_stack.pop();
                if let Some(&(parent, _)) = call_stack.last()
                    && lowlink[v_node] < lowlink[parent]
                {
                    lowlink[parent] = lowlink[v_node];
                }
                if lowlink[v_node] == indices[v_node] {
                    let mut scc = Vec::new();
                    while let Some(w) = tarjan_stack.pop() {
                        on_stack[w] = false;
                        scc.push(w);
                        if w == v_node {
                            break;
                        }
                    }
                    if scc.len() >= 2 {
                        for node in scc {
                            is_recursive[node] = true;
                        }
                    }
                }
            }
        }
    }
}

fn slice_span(src: &str, start: u32, end: u32) -> &str {
    let s = (start as usize).min(src.len());
    let e = (end as usize).min(src.len());
    if s <= e && src.is_char_boundary(s) && src.is_char_boundary(e) {
        &src[s..e]
    } else {
        ""
    }
}

fn func_has_branch_or_cond(func: &LoweredFunction, func_src: &str) -> bool {
    if func.blocks.len() > 1
        || func
            .blocks
            .iter()
            .any(|b| b.succ_true != MAPLE_NO_BLOCK && b.succ_false != MAPLE_NO_BLOCK)
        || func.insts.iter().any(|i| i.op == OP_BRANCH_CONST)
    {
        return true;
    }
    text_has_conditional_syntax(func_src)
}

fn text_has_conditional_syntax(text: &str) -> bool {
    if text.contains('?') && text.contains(':') {
        return true;
    }
    if text.contains("&&") || text.contains("||") {
        return true;
    }
    contains_ident(text, "if") || contains_ident(text, "unless") || contains_ident(text, "match")
}

fn func_calls_noreturn_primitive(
    func: &LoweredFunction,
    func_src: &str,
    workspace_noreturn: &HashSet<String>,
) -> bool {
    for cs in &func.call_sites {
        if STANDARD_NORETURN_IDENTS.contains(&cs.method_name.as_str())
            || workspace_noreturn.contains(&cs.method_name)
            || workspace_noreturn.contains(&cs.callee_raw)
        {
            return true;
        }
    }
    text_invokes_noreturn(func_src, workspace_noreturn)
}

fn text_invokes_noreturn(text: &str, workspace_noreturn: &HashSet<String>) -> bool {
    if contains_ident(text, "throw") || contains_ident(text, "raise") {
        return true;
    }
    if text.contains("panic!")
        || text.contains("unreachable!")
        || text.contains("todo!")
        || text.contains("unimplemented!")
    {
        return true;
    }
    for &prim in STANDARD_NORETURN_IDENTS {
        if contains_call_ident(text, prim) {
            return true;
        }
    }
    for name in workspace_noreturn {
        if contains_call_ident(text, name) {
            return true;
        }
    }
    false
}

fn is_ident_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

fn contains_ident(haystack: &str, needle: &str) -> bool {
    if needle.is_empty() || haystack.len() < needle.len() {
        return false;
    }
    let hb = haystack.as_bytes();
    let nlen = needle.len();
    let mut start = 0usize;
    while let Some(pos) = haystack[start..].find(needle) {
        let abs = start + pos;
        let before_ok = abs == 0 || !is_ident_byte(hb[abs - 1]);
        let after_ok = abs + nlen == hb.len() || !is_ident_byte(hb[abs + nlen]);
        if before_ok && after_ok {
            return true;
        }
        start = abs + nlen;
    }
    false
}

fn contains_call_ident(haystack: &str, needle: &str) -> bool {
    if needle.is_empty() || haystack.len() < needle.len() + 2 {
        return false;
    }
    let hb = haystack.as_bytes();
    let nlen = needle.len();
    let mut start = 0usize;
    while let Some(pos) = haystack[start..].find(needle) {
        let abs = start + pos;
        let before_ok = abs == 0 || !is_ident_byte(hb[abs - 1]);
        if before_ok {
            let mut after = abs + nlen;
            while after < hb.len() && hb[after].is_ascii_whitespace() {
                after += 1;
            }
            if after < hb.len() && hb[after] == b'(' {
                return true;
            }
        }
        start = abs + nlen;
    }
    false
}

fn compute_returns_bool_or_void(
    func: &LoweredFunction,
    summary: Option<&MapleFuncSummary>,
) -> bool {
    let return_vars: Vec<u16> = func
        .insts
        .iter()
        .filter(|i| i.op == OP_RETURN)
        .map(|i| i.src1)
        .collect();
    if return_vars.is_empty() {
        return true;
    }
    if let Some(sum) = summary
        && (sum.ret_sources != 0 || sum.param_to_ret.iter().any(|&m| m != 0))
    {
        return false;
    }
    // Check if every returned variable is defined by a comparison or constant kill.
    let mut non_bool_defs = HashSet::new();
    let mut bool_or_const_defs = HashSet::new();
    for inst in &func.insts {
        match inst.op {
            OP_CONST_BINOP
                if matches!(
                    inst.aux,
                    BIN_EQ | BIN_NE | BIN_LT | BIN_LE | BIN_GT | BIN_GE | BIN_AND | BIN_OR
                ) =>
            {
                bool_or_const_defs.insert(inst.dst);
            }
            OP_KILL => {
                bool_or_const_defs.insert(inst.dst);
            }
            OP_SOURCE | OP_CALL_SUMMARY | OP_MERGE | OP_LOAD_KEY => {
                non_bool_defs.insert(inst.dst);
            }
            _ => {}
        }
    }
    return_vars
        .iter()
        .all(|v| bool_or_const_defs.contains(v) && !non_bool_defs.contains(v))
}

fn compute_has_regex_or_replace(func: &LoweredFunction) -> bool {
    if func
        .insts
        .iter()
        .any(|i| matches!(i.op, OP_CHARSET_INTERSECT | OP_CHARSET_GUARD))
    {
        return true;
    }
    for cs in &func.call_sites {
        let lower = cs.method_name.to_ascii_lowercase();
        if REGEX_OR_REPLACE_NAMES.contains(&lower.as_str()) {
            return true;
        }
    }
    false
}

fn compute_has_alloc_ret(func: &LoweredFunction, func_src: &str) -> bool {
    let has_return = func.insts.iter().any(|i| i.op == OP_RETURN);
    if !has_return {
        return false;
    }
    if func
        .insts
        .iter()
        .any(|i| i.op == OP_TYPESTATE && i.aux == TS_OP_SET && (i.imm & TS_ALLOCATED) != 0)
    {
        return true;
    }
    for cs in &func.call_sites {
        if ALLOC_PRIMITIVE_NAMES.contains(&cs.method_name.as_str()) {
            return true;
        }
    }
    ALLOC_PRIMITIVE_NAMES
        .iter()
        .any(|&name| contains_call_ident(func_src, name))
}

fn apply_summary_lattice_semantics(
    func: &LoweredFunction,
    summary: &MapleFuncSummary,
    f: &mut GraphContextFeatures,
) {
    let mut has_param_ret_flow = false;
    let mut any_taint_preserved = false;
    let mut any_sanitized = false;
    let mut union_cs = MapleCharSet128::EMPTY;

    for p in 0..MAPLE_MAX_PARAMS {
        let p_ret = summary.param_to_ret[p];
        let p_cs = summary.param_charset_out[p];
        if p_ret != 0 || !p_cs.is_empty() {
            has_param_ret_flow = true;
            if p_ret != 0 {
                any_taint_preserved = true;
            }
            if (p_ret & ALL_INJECTION_HAZ) != ALL_INJECTION_HAZ
                || (!p_cs.is_empty() && p_cs != MapleCharSet128::ALL)
            {
                any_sanitized = true;
            }
            union_cs = union_cs.union(p_cs);
        }
    }

    if !any_sanitized
        && func.insts.iter().any(|i| i.op == OP_RETURN)
        && func
            .insts
            .iter()
            .any(|i| matches!(i.op, OP_SANITIZE | OP_CHARSET_INTERSECT | OP_CHARSET_GUARD))
    {
        any_sanitized = true;
    }

    f.param_to_ret_taint_preserved = any_taint_preserved;
    f.param_to_ret_sanitized = any_sanitized;
    f.param_typestate_out_set = summary.param_typestate_out.iter().any(|&ts| ts != 0);

    if has_param_ret_flow && union_cs != MapleCharSet128::ALL {
        f.clears_single_quote = !union_cs.contains_byte(b'\'');
        f.clears_double_quote = !union_cs.contains_byte(b'"');
        f.clears_angle_brackets = !union_cs.contains_byte(b'<') && !union_cs.contains_byte(b'>');
        f.clears_shell_meta = !union_cs.contains_byte(b';')
            && !union_cs.contains_byte(b'|')
            && !union_cs.contains_byte(b'&')
            && !union_cs.contains_byte(b'$')
            && !union_cs.contains_byte(b'`');
        f.clears_path_sep = !union_cs.contains_byte(b'/') && !union_cs.contains_byte(b'\\');
        f.clears_crlf = !union_cs.contains_byte(b'\r') && !union_cs.contains_byte(b'\n');
        f.clears_non_alnum = union_cs.difference(MapleCharSet128::word()).is_empty();
    }
}

// -----------------------------------------------------------------------------
// Caller-Side Belief & Context Analysis
// -----------------------------------------------------------------------------

struct CallerVarFacts {
    const_vars: HashSet<u16>,
    tainted_vars: HashSet<u16>,
    cmp_vars: HashSet<u16>,
    branch_cond_vars: HashSet<u16>,
}

fn analyze_caller_var_facts(func: &LoweredFunction, caller_is_tainted_ctx: bool) -> CallerVarFacts {
    let mut const_vars = HashSet::new();
    let mut non_const_vars = HashSet::new();
    let mut tainted_vars = HashSet::new();
    let mut cmp_vars = HashSet::new();
    let mut branch_cond_vars = HashSet::new();

    for inst in &func.insts {
        match inst.op {
            OP_KILL => {
                if !non_const_vars.contains(&inst.dst) {
                    const_vars.insert(inst.dst);
                }
            }
            OP_SOURCE => {
                const_vars.remove(&inst.dst);
                non_const_vars.insert(inst.dst);
                let is_ext = (inst.imm & ALL_SOURCE_BITS) != 0;
                let is_param_in_http_ctx = caller_is_tainted_ctx
                    && (0..MAPLE_MAX_PARAMS).any(|p| (inst.imm & param_tag_bit(p as u8)) != 0);
                if is_ext || is_param_in_http_ctx {
                    tainted_vars.insert(inst.dst);
                }
            }
            OP_COPY => {
                if const_vars.contains(&inst.src1) && !non_const_vars.contains(&inst.dst) {
                    const_vars.insert(inst.dst);
                } else {
                    const_vars.remove(&inst.dst);
                    non_const_vars.insert(inst.dst);
                }
                if tainted_vars.contains(&inst.src1) {
                    tainted_vars.insert(inst.dst);
                }
                if cmp_vars.contains(&inst.src1) {
                    cmp_vars.insert(inst.dst);
                }
            }
            OP_MERGE => {
                const_vars.remove(&inst.dst);
                non_const_vars.insert(inst.dst);
                if tainted_vars.contains(&inst.src1) || tainted_vars.contains(&inst.src2) {
                    tainted_vars.insert(inst.dst);
                }
            }
            OP_CONST_BINOP => {
                if matches!(
                    inst.aux,
                    BIN_EQ | BIN_NE | BIN_LT | BIN_LE | BIN_GT | BIN_GE | BIN_AND | BIN_OR
                ) {
                    cmp_vars.insert(inst.dst);
                }
                if !const_vars.contains(&inst.src1) || !const_vars.contains(&inst.src2) {
                    const_vars.remove(&inst.dst);
                    non_const_vars.insert(inst.dst);
                } else if !non_const_vars.contains(&inst.dst) {
                    const_vars.insert(inst.dst);
                }
                if tainted_vars.contains(&inst.src1) || tainted_vars.contains(&inst.src2) {
                    tainted_vars.insert(inst.dst);
                }
            }
            OP_CALL_SUMMARY | OP_LOAD_KEY => {
                const_vars.remove(&inst.dst);
                non_const_vars.insert(inst.dst);
            }
            OP_BRANCH_CONST => {
                branch_cond_vars.insert(inst.src1);
            }
            _ => {}
        }
    }

    // Back-propagate branch condition variables one step through comparisons and copies.
    let mut expanded = branch_cond_vars.clone();
    for inst in &func.insts {
        if branch_cond_vars.contains(&inst.dst) {
            match inst.op {
                OP_COPY => {
                    expanded.insert(inst.src1);
                }
                OP_CONST_BINOP
                    if matches!(
                        inst.aux,
                        BIN_EQ | BIN_NE | BIN_LT | BIN_LE | BIN_GT | BIN_GE | BIN_AND | BIN_OR
                    ) =>
                {
                    expanded.insert(inst.src1);
                    expanded.insert(inst.src2);
                }
                _ => {}
            }
        }
    }

    CallerVarFacts {
        const_vars,
        tainted_vars,
        cmp_vars,
        branch_cond_vars: expanded,
    }
}

fn check_call_ret_usage_and_null_check(
    caller_fn: &LoweredFunction,
    cs: &PendingCallSite,
    src: &str,
    fn_end: usize,
) -> (bool, bool) {
    let zero_packed = pack_const_int(0) as u64;
    let mut zero_or_null_vars: HashSet<u16> = HashSet::new();
    for inst in &caller_fn.insts {
        if (inst.op == OP_KILL && inst.imm == zero_packed)
            || (inst.op == OP_TYPESTATE && inst.aux == TS_OP_SET && (inst.imm & TS_MAYBE_NULL) != 0)
        {
            zero_or_null_vars.insert(inst.dst);
        }
    }

    // Track `cs.ret_var` and its forward copy aliases until overwritten.
    let mut tracked_vars: HashSet<u16> = HashSet::new();
    tracked_vars.insert(cs.ret_var);
    let mut cmp_against_null_vars: HashSet<u16> = HashSet::new();
    let mut ret_used = false;
    let mut null_checked = false;

    let start_idx = (cs.inst_idx as usize).saturating_add(1);
    for (offset, inst) in caller_fn
        .insts
        .get(start_idx..)
        .unwrap_or(&[])
        .iter()
        .enumerate()
    {
        let abs_idx = start_idx + offset;
        match inst.op {
            OP_COPY => {
                if tracked_vars.contains(&inst.src1) {
                    ret_used = true;
                    tracked_vars.insert(inst.dst);
                } else {
                    tracked_vars.remove(&inst.dst);
                }
            }
            OP_TYPESTATE => {
                if inst.aux == TS_OP_CLEAR
                    && (inst.imm & TS_MAYBE_NULL) != 0
                    && tracked_vars.contains(&inst.dst)
                {
                    let is_deref_post_clear = abs_idx > 0
                        && caller_fn.insts.get(abs_idx - 1).is_some_and(|prev| {
                            prev.op == OP_TYPESTATE
                                && prev.aux == maple_abi::TS_OP_CHECK
                                && prev.dst == 22
                                && prev.src1 == inst.dst
                                && (prev.imm & TS_MAYBE_NULL) != 0
                        });
                    ret_used = true;
                    if !is_deref_post_clear {
                        null_checked = true;
                    }
                } else if tracked_vars.contains(&inst.src1) {
                    ret_used = true;
                }
            }
            OP_CONST_BINOP if matches!(inst.aux, BIN_EQ | BIN_NE) => {
                let s1_tracked = tracked_vars.contains(&inst.src1);
                let s2_tracked = tracked_vars.contains(&inst.src2);
                if s1_tracked || s2_tracked {
                    ret_used = true;
                    let other = if s1_tracked { inst.src2 } else { inst.src1 };
                    if zero_or_null_vars.contains(&other) {
                        cmp_against_null_vars.insert(inst.dst);
                    }
                }
                tracked_vars.remove(&inst.dst);
            }
            OP_BRANCH_CONST => {
                if tracked_vars.contains(&inst.src1) || cmp_against_null_vars.contains(&inst.src1) {
                    ret_used = true;
                    null_checked = true;
                }
            }
            OP_CALL_SUMMARY | OP_SOURCE | OP_KILL => {
                if inst.op == OP_CALL_SUMMARY && tracked_vars.contains(&inst.src1) {
                    ret_used = true;
                }
                tracked_vars.remove(&inst.dst);
            }
            OP_STORE_KEY => {
                if tracked_vars.contains(&inst.dst)
                    || tracked_vars.contains(&inst.src1)
                    || tracked_vars.contains(&inst.src2)
                {
                    ret_used = true;
                }
            }
            _ => {
                if inst_reads_any(inst, &tracked_vars) {
                    ret_used = true;
                }
            }
        }
    }

    // Source-level verification for assigned LHS variable (`p = call(...); if (p != NULL) ...`).
    if let Some((lhs_ident, in_inline_cond)) = extract_call_lhs_and_inline_cond(src, cs) {
        ret_used = true;
        if in_inline_cond {
            null_checked = true;
        } else if let Some(ident) = lhs_ident
            && !null_checked
        {
            let after_start = (cs.end_byte as usize).min(fn_end);
            let window_end = (after_start + 420).min(fn_end);
            if src.is_char_boundary(after_start) && src.is_char_boundary(window_end) {
                let after = &src[after_start..window_end];
                if source_window_null_checks_var(after, ident) {
                    null_checked = true;
                }
            }
        }
    }

    (ret_used, null_checked)
}

fn inst_reads_any(inst: &MapleInst, vars: &HashSet<u16>) -> bool {
    match inst.op {
        OP_RETURN | OP_SINK | OP_CHARSET_SINK | OP_SANITIZE | OP_CHARSET_INTERSECT
        | OP_CHARSET_GUARD | OP_BRANCH_CONST | OP_LOAD_KEY => vars.contains(&inst.src1),
        OP_MERGE | OP_CONST_BINOP => vars.contains(&inst.src1) || vars.contains(&inst.src2),
        maple_abi::OP_ARG => vars.contains(&inst.src1),
        maple_abi::OP_INT_CHECK => vars.contains(&inst.src1) || vars.contains(&inst.src2),
        _ => false,
    }
}

fn extract_call_lhs_and_inline_cond<'a>(
    src: &'a str,
    cs: &PendingCallSite,
) -> Option<(Option<&'a str>, bool)> {
    let call_start = (cs.start_byte as usize).min(src.len());
    let call_end = (cs.end_byte as usize).min(src.len());
    if !src.is_char_boundary(call_start) || !src.is_char_boundary(call_end) {
        return None;
    }

    let lookback_start = call_start.saturating_sub(96);
    let mut lb = lookback_start;
    while lb < call_start && !src.is_char_boundary(lb) {
        lb += 1;
    }
    let before = &src[lb..call_start];
    let stmt_before = before
        .rsplit([';', '{', '}'])
        .next()
        .unwrap_or(before)
        .trim();

    let after_end = (call_end + 40).min(src.len());
    let mut ae = after_end;
    while ae > call_end && !src.is_char_boundary(ae) {
        ae -= 1;
    }
    let after = src[call_end..ae].trim_start();

    let inline_cond = (stmt_before.starts_with("if")
        || stmt_before.starts_with("while")
        || stmt_before.starts_with("elif"))
        && (stmt_before.contains('(')
            || stmt_before.ends_with('!')
            || stmt_before.ends_with("not"));
    let inline_null_cmp = after.starts_with("==")
        || after.starts_with("!=")
        || after.starts_with("is None")
        || after.starts_with("is not None")
        || after.starts_with('?');
    if inline_cond || inline_null_cmp {
        return Some((None, true));
    }

    // Check assignment LHS: `Type *p = call(...)` or `p := call(...)` or `p = call(...)`.
    let assign_lhs = stmt_before
        .strip_suffix(":=")
        .or_else(|| {
            if stmt_before.ends_with('=')
                && !stmt_before.ends_with("==")
                && !stmt_before.ends_with("!=")
                && !stmt_before.ends_with("<=")
                && !stmt_before.ends_with(">=")
            {
                stmt_before.strip_suffix('=')
            } else {
                None
            }
        })
        .map(str::trim);

    if let Some(lhs) = assign_lhs {
        let ident = extract_trailing_ident(lhs);
        if let Some(id) = ident {
            return Some((Some(id), false));
        }
    }

    None
}

fn extract_trailing_ident(s: &str) -> Option<&str> {
    let trimmed = s.trim_end_matches(|c: char| c.is_ascii_whitespace() || c == ')');
    let bytes = trimmed.as_bytes();
    let mut end = bytes.len();
    while end > 0 && !is_ident_byte(bytes[end - 1]) {
        if bytes[end - 1] == b'*' || bytes[end - 1] == b'&' {
            end -= 1;
        } else {
            return None;
        }
    }
    let mut start = end;
    while start > 0 && is_ident_byte(bytes[start - 1]) {
        start -= 1;
    }
    if start < end && !bytes[start].is_ascii_digit() {
        Some(&trimmed[start..end])
    } else {
        None
    }
}

fn source_window_null_checks_var(after: &str, var: &str) -> bool {
    // Stop scanning if `var` is reassigned (`var = ...` or `var := ...`).
    let mut check_slice = after;
    let mut pos = 0usize;
    while let Some(rel) = after[pos..].find(var) {
        let abs = pos + rel;
        let ab = after.as_bytes();
        let before_ok = abs == 0 || !is_ident_byte(ab[abs - 1]);
        let after_idx = abs + var.len();
        let after_ok = after_idx == ab.len() || !is_ident_byte(ab[after_idx]);
        if before_ok && after_ok {
            let tail = after[after_idx..].trim_start();
            if (tail.starts_with('=') && !tail.starts_with("==")) || tail.starts_with(":=") {
                check_slice = &after[..abs];
                break;
            }
        }
        pos = after_idx;
    }

    let patterns = [
        format!("{var} == NULL"),
        format!("{var} != NULL"),
        format!("{var}==NULL"),
        format!("{var}!=NULL"),
        format!("NULL == {var}"),
        format!("NULL != {var}"),
        format!("{var} == nullptr"),
        format!("{var} != nullptr"),
        format!("{var} == 0"),
        format!("{var} != 0"),
        format!("{var} == nil"),
        format!("{var} != nil"),
        format!("{var} == null"),
        format!("{var} != null"),
        format!("{var} is None"),
        format!("{var} is not None"),
        format!("if (!{var})"),
        format!("if(!{var})"),
        format!("if ({var})"),
        format!("if({var})"),
        format!("if (!{var} "),
        format!("if ({var} &&"),
        format!("if (!{var} ||"),
        format!("if {var}:"),
        format!("if not {var}:"),
        format!("{var} ?"),
        format!("assert({var}"),
    ];
    patterns.iter().any(|p| check_slice.contains(p.as_str()))
}

fn check_call_in_condition(
    caller_fn: &LoweredFunction,
    cs: &PendingCallSite,
    facts: &CallerVarFacts,
    src: &str,
) -> bool {
    if facts.branch_cond_vars.contains(&cs.ret_var) {
        return true;
    }
    for inst in caller_fn
        .insts
        .get((cs.inst_idx as usize).saturating_add(1)..)
        .unwrap_or(&[])
    {
        if inst.op == OP_COPY
            && inst.src1 == cs.ret_var
            && facts.branch_cond_vars.contains(&inst.dst)
        {
            return true;
        }
    }
    let call_start = (cs.start_byte as usize).min(src.len());
    if src.is_char_boundary(call_start) {
        let mut lb = call_start.saturating_sub(48);
        while lb < call_start && !src.is_char_boundary(lb) {
            lb += 1;
        }
        let before = src[lb..call_start]
            .rsplit([';', '{', '}'])
            .next()
            .unwrap_or("")
            .trim();
        if before.starts_with("if")
            || before.starts_with("while")
            || before.starts_with("elif")
            || before.starts_with("unless")
        {
            return true;
        }
    }
    false
}

fn check_call_null_cmp_arg0(
    cs: &PendingCallSite,
    facts: &CallerVarFacts,
    src: &str,
    allow_bare_ident: bool,
) -> bool {
    if let Some(&arg0) = cs.arg_vars.first()
        && facts.cmp_vars.contains(&arg0)
    {
        return true;
    }
    let call_txt = slice_span(src, cs.start_byte, cs.end_byte);
    if let Some(arg0_txt) = extract_first_call_arg(call_txt) {
        return is_null_cmp_or_pred_arg(arg0_txt, allow_bare_ident);
    }
    false
}

fn extract_first_call_arg(call_txt: &str) -> Option<&str> {
    let lp = call_txt.find('(')?;
    let inner = &call_txt[lp + 1..];
    let mut depth = 0i32;
    let mut in_str: Option<u8> = None;
    let mut escape = false;
    let bytes = inner.as_bytes();
    for (i, &b) in bytes.iter().enumerate() {
        if let Some(q) = in_str {
            if escape {
                escape = false;
            } else if b == b'\\' {
                escape = true;
            } else if b == q {
                in_str = None;
            }
            continue;
        }
        match b {
            b'"' | b'\'' => in_str = Some(b),
            b'(' | b'[' | b'{' => depth += 1,
            b')' => {
                if depth == 0 {
                    let arg = inner[..i].trim();
                    return (!arg.is_empty()).then_some(arg);
                }
                depth -= 1;
            }
            b']' | b'}' => depth -= 1,
            b',' if depth == 0 => {
                let arg = inner[..i].trim();
                return (!arg.is_empty()).then_some(arg);
            }
            _ => {}
        }
    }
    None
}

fn is_null_cmp_or_pred_arg(arg0: &str, allow_bare_ident: bool) -> bool {
    let s = strip_outer_parens(arg0.trim());
    if s.is_empty() {
        return false;
    }
    if s.starts_with('!') || s.starts_with("not ") {
        return true;
    }
    // Check comparison / boolean operators outside string literals (ignoring `->`).
    let bytes = s.as_bytes();
    let mut in_str: Option<u8> = None;
    let mut esc = false;
    let mut i = 0usize;
    while i < bytes.len() {
        let b = bytes[i];
        if let Some(q) = in_str {
            if esc {
                esc = false;
            } else if b == b'\\' {
                esc = true;
            } else if b == q {
                in_str = None;
            }
            i += 1;
            continue;
        }
        if b == b'"' || b == b'\'' {
            in_str = Some(b);
            i += 1;
            continue;
        }
        if b == b'-' && i + 1 < bytes.len() && bytes[i + 1] == b'>' {
            i += 2;
            continue;
        }
        if i + 1 < bytes.len() {
            let pair = [b, bytes[i + 1]];
            if matches!(
                pair,
                [b'!', b'=']
                    | [b'=', b'=']
                    | [b'<', b'=']
                    | [b'>', b'=']
                    | [b'&', b'&']
                    | [b'|', b'|']
            ) {
                return true;
            }
        }
        if b == b'<' || b == b'>' {
            return true;
        }
        i += 1;
    }
    if allow_bare_ident && is_simple_ident_or_deref(s) {
        return true;
    }
    false
}

fn strip_outer_parens(mut s: &str) -> &str {
    while s.starts_with('(') && s.ends_with(')') && s.len() >= 2 {
        let inner = &s[1..s.len() - 1];
        let mut depth = 0i32;
        let mut balanced = true;
        for b in inner.bytes() {
            if b == b'(' {
                depth += 1;
            } else if b == b')' {
                depth -= 1;
                if depth < 0 {
                    balanced = false;
                    break;
                }
            }
        }
        if balanced && depth == 0 {
            s = inner.trim();
        } else {
            break;
        }
    }
    s
}

fn is_simple_ident_or_deref(s: &str) -> bool {
    let bytes = s.as_bytes();
    if bytes.is_empty() || !bytes[0].is_ascii_alphabetic() && bytes[0] != b'_' {
        return false;
    }
    bytes
        .iter()
        .all(|&b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'.' | b'-' | b'>'))
}

// -----------------------------------------------------------------------------
// C/C++ `#define` Macro Discovery & Invocation Scanning
// -----------------------------------------------------------------------------

fn is_c_or_cpp_file(file: &LoweredFile) -> bool {
    if matches!(file.language, "c" | "cpp") {
        return true;
    }
    let lower = file.path.to_ascii_lowercase();
    lower.ends_with(".c")
        || lower.ends_with(".h")
        || lower.ends_with(".cc")
        || lower.ends_with(".cpp")
        || lower.ends_with(".cxx")
        || lower.ends_with(".hpp")
        || lower.ends_with(".hh")
}

fn discover_c_macros(
    files: &[LoweredFile],
    sources: &[&str],
    noreturn_fn_names: &HashSet<String>,
) -> HashMap<String, MacroGraphInfo> {
    let mut macros = HashMap::new();

    for (file_idx, file) in files.iter().enumerate() {
        if !is_c_or_cpp_file(file) {
            continue;
        }
        let Some(&src) = sources.get(file_idx) else {
            continue;
        };
        let lines: Vec<&str> = src.lines().collect();
        let mut i = 0usize;
        while i < lines.len() {
            let trimmed = lines[i].trim_start();
            let Some(after_hash) = trimmed.strip_prefix('#') else {
                i += 1;
                continue;
            };
            let after_hash = after_hash.trim_start();
            let Some(after_def) = after_hash.strip_prefix("define") else {
                i += 1;
                continue;
            };
            if !after_def.starts_with(|c: char| c.is_ascii_whitespace()) {
                i += 1;
                continue;
            }

            // Join backslash-continued lines into a single logical preprocessor directive.
            let mut logical = after_def.trim_start().to_string();
            while logical.trim_end().ends_with('\\') && i + 1 < lines.len() {
                let end_len = logical.trim_end().len();
                logical.truncate(end_len - 1);
                logical.push(' ');
                i += 1;
                logical.push_str(lines[i].trim());
            }
            i += 1;

            let name_end = logical
                .find(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
                .unwrap_or(logical.len());
            if name_end == 0 {
                continue;
            }
            let name = &logical[..name_end];
            if !name.as_bytes()[0].is_ascii_alphabetic() && name.as_bytes()[0] != b'_' {
                continue;
            }
            let tail = &logical[name_end..];
            // C preprocessor rule: function-like macro MUST have `(` immediately after name.
            let Some(after_lp) = tail.strip_prefix('(') else {
                continue;
            };
            let Some(rp) = after_lp.find(')') else {
                continue;
            };
            let params: Vec<String> = after_lp[..rp]
                .split(',')
                .map(|p| p.trim().to_string())
                .filter(|p| !p.is_empty())
                .collect();
            let body = strip_c_comments(&after_lp[rp + 1..]).trim().to_string();
            if body.is_empty() {
                continue;
            }

            let body_has_branch = text_has_conditional_syntax(&body);
            let body_has_loop = macro_body_has_real_loop(&body);
            let calls_noreturn = text_invokes_noreturn(&body, noreturn_fn_names);
            let body_has_noreturn_on_param_guard = body_has_branch && calls_noreturn;
            let returns_bool_or_void = body.contains("(void)0")
                || body.contains("(void) 0")
                || body.starts_with("do")
                || body.starts_with("if")
                || body_has_noreturn_on_param_guard;
            let est_insts = estimate_macro_inst_count(&body);

            let features = GraphContextFeatures {
                has_body: true,
                is_macro_def: true,
                body_has_noreturn_on_param_guard,
                body_has_loop,
                body_has_branch,
                body_inst_count: est_insts,
                returns_bool_or_void,
                ..Default::default()
            };

            macros.insert(
                name.to_string(),
                MacroGraphInfo {
                    name: name.to_string(),
                    file_idx,
                    params,
                    body,
                    features,
                },
            );
        }
    }

    macros
}

fn strip_c_comments(s: &str) -> String {
    let bytes = s.as_bytes();
    let mut out = String::with_capacity(s.len());
    let mut i = 0usize;
    let mut in_str: Option<u8> = None;
    let mut esc = false;
    while i < bytes.len() {
        let b = bytes[i];
        if let Some(q) = in_str {
            out.push(b as char);
            if esc {
                esc = false;
            } else if b == b'\\' {
                esc = true;
            } else if b == q {
                in_str = None;
            }
            i += 1;
            continue;
        }
        if b == b'"' || b == b'\'' {
            in_str = Some(b);
            out.push(b as char);
            i += 1;
            continue;
        }
        if b == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'/' {
            break;
        }
        if b == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'*' {
            i += 2;
            while i + 1 < bytes.len() && !(bytes[i] == b'*' && bytes[i + 1] == b'/') {
                i += 1;
            }
            i = (i + 2).min(bytes.len());
            out.push(' ');
            continue;
        }
        out.push(b as char);
        i += 1;
    }
    out
}

fn macro_body_has_real_loop(body: &str) -> bool {
    if contains_ident(body, "for") {
        return true;
    }
    if contains_ident(body, "while") {
        // Ignore the standard C `do { ... } while (0)` statement wrapper idiom.
        let compact: String = body.chars().filter(|c| !c.is_ascii_whitespace()).collect();
        if compact.starts_with("do{") && compact.ends_with("while(0)") {
            let without_tail = &compact[..compact.len() - "while(0)".len()];
            return without_tail.contains("while(");
        }
        return true;
    }
    false
}

fn estimate_macro_inst_count(body: &str) -> u32 {
    let ops = body
        .bytes()
        .filter(|&b| matches!(b, b';' | b'?' | b',' | b'('))
        .count();
    (ops as u32).clamp(1, 64)
}

fn scan_c_macro_invocations(
    files: &[LoweredFile],
    sources: &[&str],
    macros: &mut HashMap<String, MacroGraphInfo>,
) {
    let mut counters: HashMap<String, SiteCounters> = HashMap::new();

    for (file_idx, file) in files.iter().enumerate() {
        if !is_c_or_cpp_file(file) {
            continue;
        }
        let Some(&src) = sources.get(file_idx) else {
            continue;
        };
        let bytes = src.as_bytes();
        let len = bytes.len();
        let mut i = 0usize;
        let mut in_str: Option<u8> = None;
        let mut esc = false;
        let mut in_line_comment = false;
        let mut in_block_comment = false;
        let mut line_start = true;
        let mut in_define_line = false;

        while i < len {
            let b = bytes[i];
            if in_line_comment {
                if b == b'\n' {
                    in_line_comment = false;
                    line_start = true;
                    in_define_line = false;
                }
                i += 1;
                continue;
            }
            if in_block_comment {
                if b == b'*' && i + 1 < len && bytes[i + 1] == b'/' {
                    in_block_comment = false;
                    i += 2;
                } else {
                    if b == b'\n' {
                        line_start = true;
                    }
                    i += 1;
                }
                continue;
            }
            if let Some(q) = in_str {
                if esc {
                    esc = false;
                } else if b == b'\\' {
                    esc = true;
                } else if b == q {
                    in_str = None;
                }
                i += 1;
                continue;
            }

            if b == b'\n' {
                let continued = i > 0 && bytes[i - 1] == b'\\';
                line_start = !continued;
                if !continued {
                    in_define_line = false;
                }
                i += 1;
                continue;
            }

            if line_start && b == b'#' {
                let rest = src[i + 1..].trim_start();
                if rest.starts_with("define") {
                    in_define_line = true;
                }
                line_start = false;
                i += 1;
                continue;
            }
            if !b.is_ascii_whitespace() {
                line_start = false;
            }

            if b == b'/' && i + 1 < len && bytes[i + 1] == b'/' {
                in_line_comment = true;
                i += 2;
                continue;
            }
            if b == b'/' && i + 1 < len && bytes[i + 1] == b'*' {
                in_block_comment = true;
                i += 2;
                continue;
            }
            if b == b'"' || b == b'\'' {
                in_str = Some(b);
                i += 1;
                continue;
            }

            if in_define_line {
                i += 1;
                continue;
            }

            if b.is_ascii_alphabetic() || b == b'_' {
                let ident_start = i;
                while i < len && is_ident_byte(bytes[i]) {
                    i += 1;
                }
                let ident = &src[ident_start..i];
                if macros.contains_key(ident) {
                    let mut k = i;
                    while k < len && bytes[k].is_ascii_whitespace() {
                        k += 1;
                    }
                    if k < len
                        && bytes[k] == b'('
                        && let Some(call_end) = find_matching_paren(src, k)
                    {
                        let call_txt = &src[ident_start..=call_end];
                        let entry = counters.entry(ident.to_string()).or_default();
                        entry.total_sites = entry.total_sites.saturating_add(1);
                        if let Some(arg0) = extract_first_call_arg(call_txt) {
                            entry.args_present_sites = entry.args_present_sites.saturating_add(1);
                            if is_null_cmp_or_pred_arg(arg0, true) {
                                entry.null_cmp_arg_sites =
                                    entry.null_cmp_arg_sites.saturating_add(1);
                            }
                            if is_literal_arg(arg0) {
                                entry.const_arg_sites = entry.const_arg_sites.saturating_add(1);
                            }
                        }
                        // Check if preceded by `if` / `while`
                        let mut lb = ident_start.saturating_sub(32);
                        while lb < ident_start && !src.is_char_boundary(lb) {
                            lb += 1;
                        }
                        let before = src[lb..ident_start]
                            .rsplit([';', '{', '}'])
                            .next()
                            .unwrap_or("")
                            .trim();
                        if before.starts_with("if") || before.starts_with("while") {
                            entry.in_condition_sites = entry.in_condition_sites.saturating_add(1);
                        }
                    }
                }
                continue;
            }
            i += 1;
        }
    }

    for (name, c) in counters {
        if let Some(info) = macros.get_mut(&name) {
            info.features.in_degree = c.total_sites;
            info.features.has_internal_caller = c.total_sites >= 1;
            c.apply_to(&mut info.features);
        }
    }
}

fn find_matching_paren(src: &str, open_idx: usize) -> Option<usize> {
    let bytes = src.as_bytes();
    let mut depth = 0i32;
    let mut in_str: Option<u8> = None;
    let mut esc = false;
    for (idx, &b) in bytes.iter().enumerate().skip(open_idx) {
        if let Some(q) = in_str {
            if esc {
                esc = false;
            } else if b == b'\\' {
                esc = true;
            } else if b == q {
                in_str = None;
            }
            continue;
        }
        match b {
            b'"' | b'\'' => in_str = Some(b),
            b'(' => depth += 1,
            b')' => {
                depth -= 1;
                if depth == 0 {
                    return Some(idx);
                }
            }
            _ => {}
        }
    }
    None
}

fn is_literal_arg(arg: &str) -> bool {
    let s = arg.trim();
    if s.is_empty() {
        return false;
    }
    (s.starts_with('"') && s.ends_with('"'))
        || (s.starts_with('\'') && s.ends_with('\''))
        || s.bytes().all(|b| b.is_ascii_digit())
        || matches!(s, "true" | "false" | "NULL" | "nullptr")
}

// -----------------------------------------------------------------------------
// Whole-Repository Distributional Config/Secret Statistics
// -----------------------------------------------------------------------------

#[derive(Clone, Debug, Default)]
struct KeyDistBucket {
    count: u32,
    all_upper_count: u32,
    sum_entropy: f64,
    sum_sq_entropy: f64,
    unique_values: HashSet<String>,
}

/// Aggregates repository-wide key-value entropy, uppercase-enum ratios, and uniqueness
/// statistics across configuration files (`YAML`, `TOML`, `JSON`, `HCL`, `.properties`, etc.)
/// to feed Maple's `MNET0003` Distributional Config/Secret Anomaly Model.
#[derive(Clone, Debug, Default)]
pub struct RepoConfigDistribution {
    by_key: HashMap<String, KeyDistBucket>,
    total_obs: usize,
}

impl RepoConfigDistribution {
    /// Creates an empty repository configuration distribution tracker.
    pub fn new() -> Self {
        Self::default()
    }

    /// Records one `(key, value)` observation from a repository configuration or code file.
    pub fn add_observation(&mut self, key: &str, value: &str) {
        let norm_key = key.trim().to_ascii_lowercase();
        if norm_key.is_empty() {
            return;
        }
        let ent = shannon_entropy(value);
        let bytes = value.as_bytes();
        let is_all_upper = !value.is_empty()
            && bytes.iter().any(|b| b.is_ascii_uppercase())
            && bytes.iter().all(|b| b.is_ascii_uppercase() || *b == b'_');

        let bucket = self.by_key.entry(norm_key).or_default();
        bucket.count = bucket.count.saturating_add(1);
        if is_all_upper {
            bucket.all_upper_count = bucket.all_upper_count.saturating_add(1);
        }
        bucket.sum_entropy += ent;
        bucket.sum_sq_entropy += ent * ent;
        if bucket.unique_values.len() < 16_384 {
            bucket.unique_values.insert(value.to_string());
        }
        self.total_obs = self.total_obs.saturating_add(1);
    }

    /// Returns total observations recorded across all keys.
    pub fn total_observations(&self) -> usize {
        self.total_obs
    }

    /// Returns observation count for normalized `key`.
    pub fn key_count(&self, key: &str) -> u32 {
        let norm_key = key.trim().to_ascii_lowercase();
        self.by_key.get(&norm_key).map_or(0, |b| b.count)
    }

    /// Computes exact frequency, mean entropy, standard deviation, z-score, uppercase ratio,
    /// and uniqueness ratio for `(key, value)` against the observed repository distribution.
    pub fn stats_for(&self, key: &str, value: &str) -> ConfigSecretFeatures {
        let norm_key = key.trim().to_ascii_lowercase();
        let Some(bucket) = self.by_key.get(&norm_key) else {
            return ConfigSecretFeatures::default();
        };
        if bucket.count == 0 {
            return ConfigSecretFeatures::default();
        }

        let n = f64::from(bucket.count);
        let mean = bucket.sum_entropy / n;
        let variance = (bucket.sum_sq_entropy / n - mean * mean).max(0.0);
        let std = variance.sqrt();
        let ent = shannon_entropy(value);

        let zscore = if bucket.count < 2 {
            0.0
        } else if std > 1e-6 {
            (ent - mean) / std
        } else if (ent - mean).abs() > 1e-6 {
            (ent - mean) / 0.25
        } else {
            0.0
        };

        ConfigSecretFeatures {
            repo_key_freq: bucket.count,
            repo_all_upper_ratio: f64::from(bucket.all_upper_count) / n,
            repo_mean_entropy: mean,
            repo_std_entropy: std,
            entropy_zscore: zscore,
            repo_unique_ratio: (bucket.unique_values.len() as f64) / n,
        }
    }
}
