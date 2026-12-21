//! Normalized Post-HIR Control-Flow Graph (CFG) & Bounded Backward Slicer.
//!
//! Lowers any `&[HirStmt]` function body into a compact basic-block graph
//! (`ProverCfg`) with forward reachability pruning and bounded backward slicing
//! to synthesize program-derived concrete branch/switch hints for Hard Gate 1.
//!
//! Contains **zero** third-party framework names, **zero** stdlib shims, and
//! **zero** hardcoded identifier matching.

use std::collections::{HashMap, HashSet, VecDeque};

use ironoak_hir::{
    AssignOp, BinOp, HirArg, HirExpr, HirLiteral, HirStmt, HirTarget, HirTemplatePart, Span,
    UnaryOp, classify_type, parse_c_fixed_array_len, parse_type,
};
use maple_core::CodeGraph;
use maple_core::axioms::{self, LangLitToken};
use maple_core::preproc::PpConstraint;

use crate::solver::{
    self, AffineExpr, ConstraintSet, LinearConstraint, MAX_SOLVED_MODELS, RelOp, SolveResult,
    SolverGoal,
};

const MAX_AST_WALK_DEPTH: usize = 64;
const MAX_CFG_BLOCKS: usize = 4_096;
const MAX_SLICE_VISITS: usize = 128;
const MAX_SLICE_PATHS: usize = 8;
const MAX_HINTS_PER_VAR: usize = 6;
const MAX_ALIAS_HOPS: usize = 8;
const MAX_EXT_GLOBALS: usize = 4;
const MAX_DISJUNCTS: usize = 4;
const MAX_SITE_GOALS_PER_SITE: usize = 4;

/// Index into [`ProverCfg::blocks`]. `BlockId(0)` is always the function entry.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct BlockId(pub usize);

/// Compact summary of the right-hand side of a local assignment or declaration.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DefRhs {
    Copy(String),
    LitInt(i128),
    LitStr(String),
    LitBool(bool),
    LitNull,
    Affine(AffineExpr),
    Other,
}

/// Control-flow terminator of a [`BasicBlock`].
#[derive(Clone, Debug)]
pub enum Terminator {
    Goto(BlockId),
    Branch {
        cond: HirExpr,
        then_bb: BlockId,
        else_bb: BlockId,
    },
    Switch {
        scrutinee: HirExpr,
        arms: Vec<(Vec<HirExpr>, BlockId)>,
        default_bb: BlockId,
    },
    Return,
    Throw,
    Exit,
}

/// A single basic block in [`ProverCfg`].
#[derive(Clone, Debug)]
pub struct BasicBlock {
    pub id: BlockId,
    pub defs: Vec<(String, DefRhs)>,
    pub preds: Vec<BlockId>,
    pub term: Terminator,
}

/// Classification of a candidate hazard site discovered during CFG construction.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum HazardKind {
    IndexWrite,
    IndexRead,
    Deref,
    Free,
    Arith,
    Div,
    UninitRead,
    ExtCall,
    Redirect,
}

/// A candidate hazard site anchored to its enclosing [`BasicBlock`] and 1-based line.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct HazardSite {
    pub bb: BlockId,
    pub line: u32,
    pub kind: HazardKind,
}

/// Program-derived concrete parameter hints extracted by backward slicing from a target block.
#[derive(Clone, Debug, Default)]
pub struct PathHints {
    pub int_hints: HashMap<String, Vec<i128>>,
    pub bool_hints: HashMap<String, Vec<bool>>,
    pub str_hints: HashMap<String, Vec<String>>,
    pub null_params: HashSet<String>,
    pub non_null_params: HashSet<String>,
}

impl PathHints {
    fn push_int(&mut self, name: &str, val: i128) {
        let vec = self.int_hints.entry(name.to_string()).or_default();
        if vec.len() < MAX_HINTS_PER_VAR && !vec.contains(&val) {
            vec.push(val);
        }
    }

    fn push_bool(&mut self, name: &str, val: bool) {
        let vec = self.bool_hints.entry(name.to_string()).or_default();
        if vec.len() < MAX_HINTS_PER_VAR && !vec.contains(&val) {
            vec.push(val);
        }
    }

    fn push_str(&mut self, name: &str, val: &str) {
        let vec = self.str_hints.entry(name.to_string()).or_default();
        if vec.len() < MAX_HINTS_PER_VAR && !vec.iter().any(|s| s == val) {
            vec.push(val.to_string());
        }
    }

    fn mark_null(&mut self, name: &str) {
        self.null_params.insert(name.to_string());
    }

    fn mark_non_null(&mut self, name: &str) {
        self.non_null_params.insert(name.to_string());
    }

    pub fn is_empty(&self) -> bool {
        self.int_hints.is_empty()
            && self.bool_hints.is_empty()
            && self.str_hints.is_empty()
            && self.null_params.is_empty()
            && self.non_null_params.is_empty()
    }
}

/// Concrete affine expression metadata attached to a [`HazardSite`] for solver goals.
#[derive(Clone, Debug)]
pub enum SiteGoalHint {
    Index {
        index: AffineExpr,
        cap_hint: Option<usize>,
        def_limit: usize,
    },
    Div {
        denom: AffineExpr,
        def_limit: usize,
    },
    Arith {
        op: BinOp,
        lhs: AffineExpr,
        rhs: AffineExpr,
        def_limit: usize,
    },
}

/// Outcome of bounded path-sensitive constraint solving for a target block or site.
#[derive(Clone, Debug, Default)]
pub struct PathSolveOutcome {
    pub models: Vec<HashMap<String, i128>>,
    /// True iff every explored path to the target block is provably infeasible (UNSAT)
    /// without loop back-edge, address-taken, or search-budget uncertainty.
    pub all_paths_unsat: bool,
}

/// Normalized post-HIR control-flow graph for a single entry body.
#[derive(Clone, Debug)]
pub struct ProverCfg {
    pub blocks: Vec<BasicBlock>,
    pub reachable: Vec<bool>,
    pub sites: Vec<HazardSite>,
    pub alloc_count: usize,
    pub array_caps: Vec<usize>,
    pub has_uninit_decl: bool,
    /// True iff any reachable block (or resolved callee at `call_depth < 2`) assigns `NULL`.
    pub has_null_def: bool,
    /// Undeclared scripting superglobals / externally-imported objects referenced in entry body.
    pub external_globals: Vec<String>,
    /// Fixed-length array capacities indexed by declared variable name.
    pub var_array_caps: HashMap<String, usize>,
    /// Target affine goal expressions keyed by [`HazardSite`].
    pub site_goals: HashMap<HazardSite, Vec<SiteGoalHint>>,
    dist_from_entry: Vec<u32>,
    loop_blocks: Vec<bool>,
    addr_taken_vars: HashSet<String>,
    capped: bool,
}

impl ProverCfg {
    /// Lowers `stmts` (from `file_id` in `graph`) into a [`ProverCfg`], computing
    /// reachability from entry `BlockId(0)` and pruning dead hazard sites.
    pub fn build(graph: &CodeGraph, file_id: usize, stmts: &[HirStmt]) -> Self {
        Self::build_with_params(graph, file_id, &[], stmts)
    }

    /// Lowers `stmts` into a [`ProverCfg`] while also collecting undeclared/external
    /// global identifiers (excluding `params`) for scripting/web entry points.
    pub fn build_with_params(
        graph: &CodeGraph,
        file_id: usize,
        params: &[String],
        stmts: &[HirStmt],
    ) -> Self {
        let mut b = CfgBuilder::new(graph, file_id);
        let entry = BlockId(0);
        let end = b.lower_stmts(stmts, Some(entry), 0);
        if let Some(end_bb) = end {
            b.terminate(end_bb, Terminator::Return);
        }
        let external_globals = collect_external_globals(graph, file_id, params, stmts);
        b.finish(external_globals)
    }

    /// Returns `true` iff `bb` is reachable from `BlockId(0)`.
    pub fn is_reachable(&self, bb: BlockId) -> bool {
        self.reachable.get(bb.0).copied().unwrap_or(false)
    }

    /// Returns deduplicated reachable hazard sites of `kind`, ordered by `(line, bb)`.
    pub fn reachable_sites(&self, kind: HazardKind) -> Vec<HazardSite> {
        let mut out: Vec<HazardSite> = self
            .sites
            .iter()
            .copied()
            .filter(|s| s.kind == kind && self.is_reachable(s.bb))
            .collect();
        out.sort_unstable_by_key(|s| (s.line, s.bb));
        out.dedup();
        out
    }

    /// Bounded backward slice from `target_bb` back to `BlockId(0)`, collecting
    /// branch/switch path-condition hints and resolving local copy aliases.
    pub fn extract_path_hints(&self, target_bb: BlockId) -> PathHints {
        let mut hints = PathHints::default();
        if !self.is_reachable(target_bb) || target_bb == BlockId(0) {
            return hints;
        }

        let (paths, _) = self.collect_backward_paths(target_bb);
        for path in &paths {
            self.extract_hints_along_path(path, &mut hints);
        }
        hints
    }

    /// Walks bounded backward paths from `BlockId(0)` to `target_bb`, tracks symbolic
    /// affine substitutions forward along each path, collects branch/switch linear
    /// constraints, conjoins optional `goal`, and returns up to [`MAX_SOLVED_MODELS`]
    /// concrete satisfying models.
    pub fn solve_target_models(
        &self,
        target_bb: BlockId,
        goal: Option<SolverGoal>,
    ) -> Vec<HashMap<String, i128>> {
        self.solve_target(target_bb, goal.as_ref(), None, true)
            .models
    }

    /// Path-sensitive constraint solver with UNSAT-pruning tracking for `target_bb`.
    pub fn solve_target(
        &self,
        target_bb: BlockId,
        goal: Option<&SolverGoal>,
        def_limit: Option<usize>,
        clamp_i32: bool,
    ) -> PathSolveOutcome {
        if !self.is_reachable(target_bb) {
            return PathSolveOutcome {
                models: Vec::new(),
                all_paths_unsat: true,
            };
        }

        let (paths, complete) = self.collect_backward_paths(target_bb);
        if paths.is_empty() {
            return PathSolveOutcome::default();
        }

        let mut models: Vec<HashMap<String, i128>> = Vec::with_capacity(MAX_SOLVED_MODELS);
        let mut all_paths_provably_unsat = !self.capped && complete;

        for path in &paths {
            let has_loop = path
                .iter()
                .any(|bb| self.loop_blocks.get(bb.0).copied().unwrap_or(false));
            let (path_disjuncts, sym_env, path_has_addr_taken) =
                self.collect_path_constraints(path, def_limit);
            let can_trust_unsat = !has_loop && !path_has_addr_taken;

            let subst_goal = goal.and_then(|g| substitute_goal(g, &sym_env));
            let mut this_path_all_disjuncts_unsat = can_trust_unsat && !path_disjuncts.is_empty();

            for path_cs in &path_disjuncts {
                // First check pure path feasibility (without goal) for sound UNSAT pruning.
                let path_only_unsat = match solver::solve(path_cs) {
                    SolveResult::Unsat => true,
                    SolveResult::Sat(_) | SolveResult::Unknown => false,
                };
                if path_only_unsat {
                    continue;
                }
                this_path_all_disjuncts_unsat = false;

                // Skip invoking the solver when there are neither path constraints nor a goal.
                if path_cs.is_empty() && subst_goal.is_none() {
                    continue;
                }

                if let SolveResult::Sat(ms) =
                    solver::solve_with_goal(path_cs, subst_goal.as_ref(), clamp_i32)
                {
                    for m in ms {
                        let filtered = strip_fresh_vars(&m);
                        if !filtered.is_empty()
                            && models.len() < MAX_SOLVED_MODELS
                            && !models.contains(&filtered)
                        {
                            models.push(filtered);
                        }
                    }
                }
            }

            if !this_path_all_disjuncts_unsat {
                all_paths_provably_unsat = false;
            }
            if models.len() >= MAX_SOLVED_MODELS {
                all_paths_provably_unsat = false;
                break;
            }
        }

        let all_paths_unsat = all_paths_provably_unsat && models.is_empty();
        PathSolveOutcome {
            models,
            all_paths_unsat,
        }
    }

    /// Solves path + target hazard constraints for a specific [`HazardSite`].
    pub fn solve_site(
        &self,
        site: HazardSite,
        fallback_cap: Option<usize>,
        clamp_i32: bool,
    ) -> PathSolveOutcome {
        let Some(goal_hints) = self.site_goals.get(&site) else {
            return self.solve_target(site.bb, None, None, clamp_i32);
        };
        if goal_hints.is_empty() {
            return self.solve_target(site.bb, None, None, clamp_i32);
        }

        let mut models: Vec<HashMap<String, i128>> = Vec::with_capacity(MAX_SOLVED_MODELS);
        let mut all_unsat = true;

        for hint in goal_hints {
            let (goal, def_limit) = match hint {
                SiteGoalHint::Index {
                    index,
                    cap_hint,
                    def_limit,
                } => (
                    SolverGoal::IndexOob {
                        index: index.clone(),
                        cap: cap_hint.or(fallback_cap).map(|c| c as i128),
                    },
                    *def_limit,
                ),
                SiteGoalHint::Div { denom, def_limit } => (
                    SolverGoal::DivZero {
                        denom: denom.clone(),
                    },
                    *def_limit,
                ),
                SiteGoalHint::Arith {
                    op,
                    lhs,
                    rhs,
                    def_limit,
                } => (
                    SolverGoal::SignedOverflow {
                        op: *op,
                        lhs: lhs.clone(),
                        rhs: rhs.clone(),
                    },
                    *def_limit,
                ),
            };

            let res = self.solve_target(site.bb, Some(&goal), Some(def_limit), clamp_i32);
            if !res.all_paths_unsat {
                all_unsat = false;
            }
            for m in res.models {
                if models.len() < MAX_SOLVED_MODELS && !models.contains(&m) {
                    models.push(m);
                }
            }
            if models.len() >= MAX_SOLVED_MODELS {
                break;
            }
        }

        let all_paths_unsat = all_unsat && models.is_empty();
        PathSolveOutcome {
            models,
            all_paths_unsat,
        }
    }

    fn collect_backward_paths(&self, target_bb: BlockId) -> (Vec<Vec<BlockId>>, bool) {
        let mut paths = Vec::new();
        let mut in_path = vec![false; self.blocks.len()];
        let mut cur_path = Vec::with_capacity(16);
        let mut visits = 0usize;
        let mut truncated = false;

        in_path[target_bb.0] = true;
        cur_path.push(target_bb);
        self.dfs_backward(
            target_bb,
            &mut in_path,
            &mut cur_path,
            &mut visits,
            &mut paths,
            &mut truncated,
        );
        (paths, !truncated)
    }

    fn dfs_backward(
        &self,
        cur: BlockId,
        in_path: &mut [bool],
        cur_path: &mut Vec<BlockId>,
        visits: &mut usize,
        paths: &mut Vec<Vec<BlockId>>,
        truncated: &mut bool,
    ) {
        if *visits >= MAX_SLICE_VISITS || paths.len() >= MAX_SLICE_PATHS {
            *truncated = true;
            return;
        }
        *visits += 1;

        if cur == BlockId(0) {
            let mut forward = cur_path.clone();
            forward.reverse();
            paths.push(forward);
            return;
        }

        let mut preds: Vec<BlockId> = self.blocks[cur.0]
            .preds
            .iter()
            .copied()
            .filter(|p| self.is_reachable(*p) && !in_path[p.0])
            .collect();
        // Visit predecessors closest to entry first so the budget always discovers
        // a valid shortest path before exploring longer detours.
        preds.sort_unstable_by_key(|p| (self.dist_from_entry[p.0], p.0));

        for pred in preds {
            if *visits >= MAX_SLICE_VISITS || paths.len() >= MAX_SLICE_PATHS {
                *truncated = true;
                break;
            }
            in_path[pred.0] = true;
            cur_path.push(pred);
            self.dfs_backward(pred, in_path, cur_path, visits, paths, truncated);
            cur_path.pop();
            in_path[pred.0] = false;
        }
    }

    fn collect_path_constraints(
        &self,
        path: &[BlockId],
        def_limit: Option<usize>,
    ) -> (Vec<ConstraintSet>, HashMap<String, AffineExpr>, bool) {
        let mut sym_env: HashMap<String, AffineExpr> = HashMap::new();
        let mut fresh_counter = 0usize;
        let mut disjuncts = vec![ConstraintSet::new()];
        let mut touches_addr_taken = false;

        for (step_idx, &bb) in path.iter().enumerate() {
            let is_last = step_idx + 1 == path.len();
            let defs_slice = if is_last {
                let lim = def_limit.unwrap_or(self.blocks[bb.0].defs.len());
                &self.blocks[bb.0].defs[..lim.min(self.blocks[bb.0].defs.len())]
            } else {
                &self.blocks[bb.0].defs[..]
            };

            for (var, rhs) in defs_slice {
                apply_def_to_sym_env(&mut sym_env, var, rhs, &mut fresh_counter);
            }

            if is_last {
                break;
            }
            let next_bb = path[step_idx + 1];
            match &self.blocks[bb.0].term {
                Terminator::Branch {
                    cond,
                    then_bb,
                    else_bb,
                } => {
                    if then_bb == else_bb {
                        continue;
                    }
                    let want_true = if next_bb == *then_bb {
                        true
                    } else if next_bb == *else_bb {
                        false
                    } else {
                        continue;
                    };
                    extract_linear_cond(cond, want_true, &sym_env, &mut disjuncts, 0);
                }
                Terminator::Switch {
                    scrutinee,
                    arms,
                    default_bb,
                } => {
                    let Some(scrut_aff) =
                        AffineExpr::from_hir_expr(scrutinee).and_then(|e| e.substitute(&sym_env))
                    else {
                        continue;
                    };
                    let mut matched_arm = false;
                    let mut matched_pats: Vec<&HirExpr> = Vec::new();
                    let mut all_pats: Vec<&HirExpr> = Vec::new();
                    for (pats, arm_bb) in arms {
                        for pat in pats {
                            all_pats.push(pat);
                            if *arm_bb == next_bb {
                                matched_arm = true;
                                matched_pats.push(pat);
                            }
                        }
                    }
                    if matched_arm {
                        apply_switch_match(&scrut_aff, &matched_pats, &sym_env, &mut disjuncts);
                    } else if next_bb == *default_bb {
                        for pat in all_pats {
                            if let Some(p_aff) =
                                AffineExpr::from_hir_expr(pat).and_then(|e| e.substitute(&sym_env))
                                && let Some(c) =
                                    LinearConstraint::from_exprs(&scrut_aff, RelOp::Ne, &p_aff)
                            {
                                for cs in &mut disjuncts {
                                    cs.push(c.clone());
                                }
                            }
                        }
                    }
                }
                Terminator::Goto(_) | Terminator::Return | Terminator::Throw | Terminator::Exit => {
                }
            }
        }

        if !self.addr_taken_vars.is_empty() {
            for cs in &disjuncts {
                if cs
                    .vars()
                    .iter()
                    .any(|v| self.addr_taken_vars.contains(v.as_str()))
                {
                    touches_addr_taken = true;
                    break;
                }
            }
        }

        (disjuncts, sym_env, touches_addr_taken)
    }

    fn extract_hints_along_path(&self, path: &[BlockId], hints: &mut PathHints) {
        if path.len() < 2 {
            return;
        }
        // Build per-step copy-alias environments forward from entry, then extract
        // edge constraints backward (closest-to-target first) so immediately
        // enclosing guards take priority over distant upstream diamonds.
        let mut alias_envs: Vec<HashMap<String, String>> = Vec::with_capacity(path.len() - 1);
        let mut alias_env: HashMap<String, String> = HashMap::new();
        for &pred_bb in &path[..path.len() - 1] {
            for (var, rhs) in &self.blocks[pred_bb.0].defs {
                match rhs {
                    DefRhs::Copy(src) => {
                        let root = resolve_alias(&alias_env, src);
                        if root != var {
                            alias_env.insert(var.clone(), root.to_string());
                        } else {
                            alias_env.remove(var);
                        }
                    }
                    DefRhs::LitInt(_)
                    | DefRhs::LitStr(_)
                    | DefRhs::LitBool(_)
                    | DefRhs::LitNull
                    | DefRhs::Affine(_)
                    | DefRhs::Other => {
                        alias_env.remove(var);
                    }
                }
            }
            alias_envs.push(alias_env.clone());
        }

        for (step_idx, pair) in path.windows(2).enumerate().rev() {
            let pred_bb = pair[0];
            let next_bb = pair[1];
            let env = &alias_envs[step_idx];
            let block = &self.blocks[pred_bb.0];

            match &block.term {
                Terminator::Branch {
                    cond,
                    then_bb,
                    else_bb,
                } => {
                    if then_bb == else_bb {
                        continue;
                    }
                    let want_true = if next_bb == *then_bb {
                        true
                    } else if next_bb == *else_bb {
                        false
                    } else {
                        continue;
                    };
                    extract_cond_hints(cond, want_true, env, hints, 0);
                }
                Terminator::Switch {
                    scrutinee,
                    arms,
                    default_bb,
                } => {
                    let Some(var_name) = extract_ident(scrutinee) else {
                        continue;
                    };
                    let mut matched_arm = false;
                    let mut max_int_case: Option<i128> = None;
                    for (pats, arm_bb) in arms {
                        for pat in pats {
                            if let Some(k) = extract_int_lit(pat) {
                                max_int_case = Some(match max_int_case {
                                    Some(prev) => prev.max(k),
                                    None => k,
                                });
                            }
                            if *arm_bb == next_bb {
                                matched_arm = true;
                                extract_switch_pattern_hint(var_name, pat, env, hints);
                            }
                        }
                    }
                    if !matched_arm
                        && next_bb == *default_bb
                        && let Some(max_k) = max_int_case
                        && let Some(miss) = max_k.checked_add(1)
                    {
                        record_int_hint(var_name, miss, env, hints);
                    }
                }
                Terminator::Goto(_) | Terminator::Return | Terminator::Throw | Terminator::Exit => {
                }
            }
        }
    }
}

struct AssignTargetCtx<'a> {
    file_id: usize,
    target: &'a HirTarget,
    op: AssignOp,
    value: &'a HirExpr,
    span: Span,
    bb: BlockId,
    line: u32,
    record_defs: bool,
    call_depth: usize,
    ast_depth: usize,
}

struct LoopTarget {
    label: Option<String>,
    break_bb: BlockId,
    continue_bb: Option<BlockId>,
}

struct CfgBuilder<'a> {
    graph: &'a CodeGraph,
    file_id: usize,
    blocks: Vec<BasicBlock>,
    terminated: Vec<bool>,
    block_allocs: Vec<usize>,
    block_caps: Vec<Vec<usize>>,
    block_uninit: Vec<bool>,
    block_has_null_def: Vec<bool>,
    loop_blocks: Vec<bool>,
    var_array_caps: HashMap<String, usize>,
    site_goals: HashMap<HazardSite, Vec<SiteGoalHint>>,
    addr_taken_vars: HashSet<String>,
    callee_arg_stack: Vec<HashMap<String, AffineExpr>>,
    sites: Vec<HazardSite>,
    labels: HashMap<String, BlockId>,
    loop_stack: Vec<LoopTarget>,
    uninit_vars: HashSet<String>,
    capped: bool,
}

impl<'a> CfgBuilder<'a> {
    fn new(graph: &'a CodeGraph, file_id: usize) -> Self {
        let mut b = Self {
            graph,
            file_id,
            blocks: Vec::with_capacity(16),
            terminated: Vec::with_capacity(16),
            block_allocs: Vec::with_capacity(16),
            block_caps: Vec::with_capacity(16),
            block_uninit: Vec::with_capacity(16),
            block_has_null_def: Vec::with_capacity(16),
            loop_blocks: Vec::with_capacity(16),
            var_array_caps: HashMap::new(),
            site_goals: HashMap::new(),
            addr_taken_vars: HashSet::new(),
            callee_arg_stack: Vec::new(),
            sites: Vec::new(),
            labels: HashMap::new(),
            loop_stack: Vec::new(),
            uninit_vars: HashSet::new(),
            capped: false,
        };
        let _entry = b.new_block();
        b
    }

    fn new_block(&mut self) -> BlockId {
        if self.blocks.len() >= MAX_CFG_BLOCKS {
            self.capped = true;
            return BlockId(self.blocks.len() - 1);
        }
        let id = BlockId(self.blocks.len());
        self.blocks.push(BasicBlock {
            id,
            defs: Vec::new(),
            preds: Vec::new(),
            term: Terminator::Return,
        });
        self.terminated.push(false);
        self.block_allocs.push(0);
        self.block_caps.push(Vec::new());
        self.block_uninit.push(false);
        self.block_has_null_def.push(false);
        self.loop_blocks.push(false);
        id
    }

    fn ensure_block(&mut self, cur: Option<BlockId>) -> BlockId {
        match cur {
            Some(bb) => bb,
            None => self.new_block(),
        }
    }

    fn get_or_create_label(&mut self, name: &str) -> BlockId {
        if let Some(&bb) = self.labels.get(name) {
            return bb;
        }
        let bb = self.new_block();
        self.labels.insert(name.to_string(), bb);
        bb
    }

    fn terminate(&mut self, bb: BlockId, term: Terminator) {
        if !self.terminated[bb.0] {
            self.blocks[bb.0].term = term;
            self.terminated[bb.0] = true;
        }
    }

    fn record_def(&mut self, bb: BlockId, var: String, rhs: DefRhs) {
        if matches!(rhs, DefRhs::LitNull) {
            self.block_has_null_def[bb.0] = true;
        }
        if !self.capped {
            self.blocks[bb.0].defs.push((var, rhs));
        }
    }

    fn push_site(&mut self, bb: BlockId, line: u32, kind: HazardKind) {
        self.sites.push(HazardSite { bb, line, kind });
    }

    fn push_site_goal(&mut self, bb: BlockId, line: u32, kind: HazardKind, hint: SiteGoalHint) {
        let site = HazardSite { bb, line, kind };
        let entry = self.site_goals.entry(site).or_default();
        if entry.len() < MAX_SITE_GOALS_PER_SITE {
            entry.push(hint);
        }
    }

    fn affine_in_current_scope(&self, expr: &HirExpr) -> Option<AffineExpr> {
        let raw = AffineExpr::from_hir_expr(expr)?;
        match self.callee_arg_stack.last() {
            Some(map) => raw.substitute(map),
            None => Some(raw),
        }
    }

    fn stmt_pp(&self, stmt: &HirStmt) -> &[PpConstraint] {
        let gf = &self.graph.files[self.file_id];
        gf.pp_constraints(gf.line_of(stmt.span().start))
    }

    /// Returns `true` when a terminator inside an `#ifdef`/`#else` block is followed
    /// by a sibling preprocessor arm or post-`#endif` code in `remaining`, meaning
    /// the terminator is conditional on preprocessor selection rather than unconditional.
    fn is_pp_conditional_terminator(&self, stmt: &HirStmt, remaining: &[HirStmt]) -> bool {
        let cur_pp = self.stmt_pp(stmt);
        if cur_pp.is_empty() || remaining.is_empty() {
            return false;
        }
        remaining.iter().any(|next| {
            let next_pp = self.stmt_pp(next);
            !pp_contains_all(next_pp, cur_pp)
        })
    }

    fn terminate_maybe_pp(
        &mut self,
        bb: BlockId,
        term: Terminator,
        stmt: &HirStmt,
        remaining: &[HirStmt],
    ) -> Option<BlockId> {
        if self.is_pp_conditional_terminator(stmt, remaining) {
            let term_bb = self.new_block();
            let cont_bb = self.new_block();
            self.terminate(
                bb,
                Terminator::Branch {
                    cond: neutral_cond(stmt.span()),
                    then_bb: term_bb,
                    else_bb: cont_bb,
                },
            );
            self.terminate(term_bb, term);
            Some(cont_bb)
        } else {
            self.terminate(bb, term);
            None
        }
    }

    fn lower_stmts(
        &mut self,
        stmts: &[HirStmt],
        mut cur: Option<BlockId>,
        ast_depth: usize,
    ) -> Option<BlockId> {
        if ast_depth >= MAX_AST_WALK_DEPTH || self.capped {
            return cur;
        }
        for (idx, stmt) in stmts.iter().enumerate() {
            let remaining = &stmts[idx + 1..];
            cur = self.lower_stmt(stmt, remaining, cur, None, ast_depth);
            if self.capped {
                return cur;
            }
        }
        cur
    }

    fn lower_stmt(
        &mut self,
        stmt: &HirStmt,
        remaining: &[HirStmt],
        mut cur: Option<BlockId>,
        pending_label: Option<&str>,
        ast_depth: usize,
    ) -> Option<BlockId> {
        if ast_depth >= MAX_AST_WALK_DEPTH || self.capped {
            return cur;
        }
        let line = self.graph.files[self.file_id].line_of(stmt.span().start);
        match stmt {
            HirStmt::VarDecl {
                target, ty, init, ..
            } => {
                let bb = self.ensure_block(cur);
                let live = cur.is_some();
                if let HirTarget::Ident(var) = target {
                    let gf = &self.graph.files[self.file_id];
                    if let Some(cap) =
                        parse_c_fixed_array_len(gf.line_text(line), var).or_else(|| {
                            ty.as_deref()
                                .and_then(|t| parse_type(gf.language, t).fixed_array_len())
                        })
                    {
                        self.block_caps[bb.0].push(cap);
                        self.var_array_caps.insert(var.clone(), cap);
                    }
                    if init.is_none()
                        && ty
                            .as_deref()
                            .is_some_and(|t| classify_type(gf.language, t).is_primitive_scalar())
                        && !gf.line_text(line).contains('[')
                    {
                        self.block_uninit[bb.0] = true;
                        if live {
                            self.uninit_vars.insert(var.clone());
                        }
                    }
                }
                if let Some(expr) = init {
                    self.collect_expr_sites(self.file_id, expr, bb, line, 0, ast_depth + 1);
                    if let HirTarget::Ident(var) = target {
                        self.record_def(bb, var.clone(), classify_def_rhs(expr));
                    }
                } else if let HirTarget::Ident(var) = target {
                    self.record_def(bb, var.clone(), DefRhs::Other);
                }
                cur = Some(bb);
                cur
            }
            HirStmt::Assign {
                target,
                op,
                value,
                span,
            } => {
                let bb = self.ensure_block(cur);
                self.collect_expr_sites(self.file_id, value, bb, line, 0, ast_depth + 1);
                self.record_assign_target(AssignTargetCtx {
                    file_id: self.file_id,
                    target,
                    op: *op,
                    value,
                    span: *span,
                    bb,
                    line,
                    record_defs: true,
                    call_depth: 0,
                    ast_depth: ast_depth + 1,
                });
                Some(bb)
            }
            HirStmt::Expr { expr, .. } => {
                let bb = self.ensure_block(cur);
                self.collect_expr_sites(self.file_id, expr, bb, line, 0, ast_depth + 1);
                if let HirExpr::AssignExpr {
                    target: HirTarget::Ident(var),
                    op,
                    value,
                    ..
                } = expr
                {
                    let rhs = classify_compound_def_rhs(var, *op, value);
                    self.record_def(bb, var.clone(), rhs);
                }
                if is_c_exit_expr(expr) {
                    return self.terminate_maybe_pp(bb, Terminator::Exit, stmt, remaining);
                }
                Some(bb)
            }
            HirStmt::Return { value, .. } => {
                let bb = self.ensure_block(cur);
                if let Some(expr) = value {
                    self.collect_expr_sites(self.file_id, expr, bb, line, 0, ast_depth + 1);
                }
                self.terminate_maybe_pp(bb, Terminator::Return, stmt, remaining)
            }
            HirStmt::Throw { value, .. } => {
                let bb = self.ensure_block(cur);
                if let Some(expr) = value {
                    self.collect_expr_sites(self.file_id, expr, bb, line, 0, ast_depth + 1);
                }
                self.terminate_maybe_pp(bb, Terminator::Throw, stmt, remaining)
            }
            HirStmt::Break { label, .. } => {
                let bb = self.ensure_block(cur);
                if let Some(target_bb) = self.find_break_target(label.as_deref()) {
                    return self.terminate_maybe_pp(
                        bb,
                        Terminator::Goto(target_bb),
                        stmt,
                        remaining,
                    );
                }
                Some(bb)
            }
            HirStmt::Continue { label, .. } => {
                let bb = self.ensure_block(cur);
                if let Some(target_bb) = self.find_continue_target(label.as_deref()) {
                    return self.terminate_maybe_pp(
                        bb,
                        Terminator::Goto(target_bb),
                        stmt,
                        remaining,
                    );
                }
                Some(bb)
            }
            HirStmt::Goto { label, .. } => {
                let bb = self.ensure_block(cur);
                let target_bb = self.get_or_create_label(label);
                self.terminate_maybe_pp(bb, Terminator::Goto(target_bb), stmt, remaining)
            }
            HirStmt::Label {
                name, stmt: inner, ..
            } => {
                let label_bb = self.get_or_create_label(name);
                if let Some(prev) = cur {
                    self.terminate(prev, Terminator::Goto(label_bb));
                }
                let next_cur = Some(label_bb);
                if let Some(inner_stmt) = inner {
                    self.lower_stmt(
                        inner_stmt,
                        remaining,
                        next_cur,
                        Some(name.as_str()),
                        ast_depth + 1,
                    )
                } else {
                    next_cur
                }
            }
            HirStmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                let bb = self.ensure_block(cur);
                self.collect_expr_sites(self.file_id, cond, bb, line, 0, ast_depth + 1);

                let then_bb = self.new_block();
                let after_bb = self.new_block();
                let else_bb = if else_body.is_empty() {
                    after_bb
                } else {
                    self.new_block()
                };

                self.terminate(
                    bb,
                    Terminator::Branch {
                        cond: cond.clone(),
                        then_bb,
                        else_bb,
                    },
                );

                let then_end = self.lower_stmts(then_body, Some(then_bb), ast_depth + 1);
                if let Some(end) = then_end {
                    self.terminate(end, Terminator::Goto(after_bb));
                }

                if !else_body.is_empty() {
                    let else_end = self.lower_stmts(else_body, Some(else_bb), ast_depth + 1);
                    if let Some(end) = else_end {
                        self.terminate(end, Terminator::Goto(after_bb));
                    }
                }
                Some(after_bb)
            }
            HirStmt::Switch {
                scrutinee,
                arms,
                default,
                ..
            } => {
                let bb = self.ensure_block(cur);
                self.collect_expr_sites(self.file_id, scrutinee, bb, line, 0, ast_depth + 1);

                let after_bb = self.new_block();
                let arm_bbs: Vec<BlockId> = arms.iter().map(|_| self.new_block()).collect();
                let default_bb = if default.is_empty() {
                    after_bb
                } else {
                    self.new_block()
                };

                let arm_edges: Vec<(Vec<HirExpr>, BlockId)> = arms
                    .iter()
                    .zip(arm_bbs.iter().copied())
                    .map(|(arm, abb)| (arm.patterns.clone(), abb))
                    .collect();

                self.terminate(
                    bb,
                    Terminator::Switch {
                        scrutinee: scrutinee.clone(),
                        arms: arm_edges,
                        default_bb,
                    },
                );

                self.loop_stack.push(LoopTarget {
                    label: pending_label.map(str::to_string),
                    break_bb: after_bb,
                    continue_bb: None,
                });

                for (i, arm) in arms.iter().enumerate() {
                    let arm_end = self.lower_stmts(&arm.body, Some(arm_bbs[i]), ast_depth + 1);
                    if let Some(end) = arm_end {
                        let next_target = if arm.falls_through {
                            arm_bbs.get(i + 1).copied().unwrap_or(default_bb)
                        } else {
                            after_bb
                        };
                        self.terminate(end, Terminator::Goto(next_target));
                    }
                }

                if !default.is_empty() {
                    let def_end = self.lower_stmts(default, Some(default_bb), ast_depth + 1);
                    if let Some(end) = def_end {
                        self.terminate(end, Terminator::Goto(after_bb));
                    }
                }

                self.loop_stack.pop();
                Some(after_bb)
            }
            HirStmt::Loop {
                init,
                cond,
                update,
                iter_var,
                iter_expr,
                body,
                is_do_while,
                span,
            } => {
                let mut cur_opt = Some(self.ensure_block(cur));
                if let Some(init_stmt) = init {
                    cur_opt = self.lower_stmts(
                        std::slice::from_ref(init_stmt.as_ref()),
                        cur_opt,
                        ast_depth + 1,
                    );
                }
                if let Some(ie) = iter_expr
                    && let Some(bb) = cur_opt
                {
                    let ie_line = self.graph.files[self.file_id].line_of(ie.span().start);
                    self.collect_expr_sites(self.file_id, ie, bb, ie_line, 0, ast_depth + 1);
                }

                let header_bb = self.new_block();
                let body_bb = self.new_block();
                let after_bb = self.new_block();
                let update_bb = if update.is_some() {
                    self.new_block()
                } else {
                    header_bb
                };
                self.loop_blocks[header_bb.0] = true;
                self.loop_blocks[body_bb.0] = true;
                self.loop_blocks[update_bb.0] = true;

                if let Some(HirTarget::Ident(iv)) = iter_var {
                    self.record_def(body_bb, iv.clone(), DefRhs::Other);
                }

                if *is_do_while {
                    if let Some(bb) = cur_opt {
                        self.terminate(bb, Terminator::Goto(body_bb));
                    }
                    self.loop_stack.push(LoopTarget {
                        label: pending_label.map(str::to_string),
                        break_bb: after_bb,
                        continue_bb: Some(update_bb),
                    });
                    let body_end = self.lower_stmts(body, Some(body_bb), ast_depth + 1);
                    self.loop_stack.pop();
                    if let Some(end) = body_end {
                        self.terminate(end, Terminator::Goto(update_bb));
                    }
                    if let Some(upd) = update {
                        let upd_end = self.lower_stmts(
                            std::slice::from_ref(upd.as_ref()),
                            Some(update_bb),
                            ast_depth + 1,
                        );
                        if let Some(uend) = upd_end {
                            self.terminate(uend, Terminator::Goto(header_bb));
                        }
                    }
                    if let Some(c) = cond {
                        let c_line = self.graph.files[self.file_id].line_of(c.span().start);
                        self.collect_expr_sites(
                            self.file_id,
                            c,
                            header_bb,
                            c_line,
                            0,
                            ast_depth + 1,
                        );
                        self.terminate(
                            header_bb,
                            Terminator::Branch {
                                cond: c.clone(),
                                then_bb: body_bb,
                                else_bb: after_bb,
                            },
                        );
                    } else {
                        self.terminate(header_bb, Terminator::Goto(body_bb));
                    }
                } else {
                    if let Some(bb) = cur_opt {
                        self.terminate(bb, Terminator::Goto(header_bb));
                    }
                    if let Some(c) = cond {
                        let c_line = self.graph.files[self.file_id].line_of(c.span().start);
                        self.collect_expr_sites(
                            self.file_id,
                            c,
                            header_bb,
                            c_line,
                            0,
                            ast_depth + 1,
                        );
                        self.terminate(
                            header_bb,
                            Terminator::Branch {
                                cond: c.clone(),
                                then_bb: body_bb,
                                else_bb: after_bb,
                            },
                        );
                    } else if iter_expr.is_some() {
                        // Iterator loops may run 0 or more times before falling through.
                        self.terminate(
                            header_bb,
                            Terminator::Branch {
                                cond: neutral_cond(*span),
                                then_bb: body_bb,
                                else_bb: after_bb,
                            },
                        );
                    } else {
                        self.terminate(header_bb, Terminator::Goto(body_bb));
                    }

                    self.loop_stack.push(LoopTarget {
                        label: pending_label.map(str::to_string),
                        break_bb: after_bb,
                        continue_bb: Some(update_bb),
                    });
                    let body_end = self.lower_stmts(body, Some(body_bb), ast_depth + 1);
                    self.loop_stack.pop();
                    if let Some(end) = body_end {
                        self.terminate(end, Terminator::Goto(update_bb));
                    }
                    if let Some(upd) = update {
                        let upd_end = self.lower_stmts(
                            std::slice::from_ref(upd.as_ref()),
                            Some(update_bb),
                            ast_depth + 1,
                        );
                        if let Some(uend) = upd_end {
                            self.terminate(uend, Terminator::Goto(header_bb));
                        }
                    }
                }
                Some(after_bb)
            }
            HirStmt::Try {
                resources,
                body,
                catches,
                finally,
                span,
            } => {
                let mut cur_opt = self.lower_stmts(resources, cur, ast_depth + 1);
                if catches.is_empty() && finally.is_empty() {
                    return self.lower_stmts(body, cur_opt, ast_depth + 1);
                }

                let entry_bb = self.ensure_block(cur_opt);
                let body_bb = self.new_block();
                let join_bb = self.new_block();

                if catches.is_empty() {
                    self.terminate(entry_bb, Terminator::Goto(body_bb));
                } else {
                    let catch_dispatch = self.new_block();
                    self.terminate(
                        entry_bb,
                        Terminator::Branch {
                            cond: neutral_cond(*span),
                            then_bb: body_bb,
                            else_bb: catch_dispatch,
                        },
                    );
                    let mut dispatch_cur = catch_dispatch;
                    for (i, c) in catches.iter().enumerate() {
                        let catch_bb = self.new_block();
                        if i + 1 < catches.len() {
                            let next_dispatch = self.new_block();
                            self.terminate(
                                dispatch_cur,
                                Terminator::Branch {
                                    cond: neutral_cond(c.span),
                                    then_bb: catch_bb,
                                    else_bb: next_dispatch,
                                },
                            );
                            dispatch_cur = next_dispatch;
                        } else {
                            self.terminate(dispatch_cur, Terminator::Goto(catch_bb));
                        }
                        let catch_end = self.lower_stmts(&c.body, Some(catch_bb), ast_depth + 1);
                        if let Some(cend) = catch_end {
                            self.terminate(cend, Terminator::Goto(join_bb));
                        }
                    }
                }

                let body_end = self.lower_stmts(body, Some(body_bb), ast_depth + 1);
                if let Some(bend) = body_end {
                    self.terminate(bend, Terminator::Goto(join_bb));
                }

                cur_opt = Some(join_bb);
                if !finally.is_empty() {
                    cur_opt = self.lower_stmts(finally, cur_opt, ast_depth + 1);
                }
                cur_opt
            }
            HirStmt::ScopedResource {
                resources, body, ..
            } => {
                let next = self.lower_stmts(resources, cur, ast_depth + 1);
                self.lower_stmts(body, next, ast_depth + 1)
            }
            HirStmt::Defer { body, .. } => self.lower_stmts(body, cur, ast_depth + 1),
            HirStmt::Spawn { expr, .. } => {
                let bb = self.ensure_block(cur);
                self.collect_expr_sites(self.file_id, expr, bb, line, 0, ast_depth + 1);
                Some(bb)
            }
            HirStmt::Block { stmts: inner, .. } => self.lower_stmts(inner, cur, ast_depth + 1),
            HirStmt::LocalFn(_) => cur,
        }
    }

    fn find_break_target(&self, label: Option<&str>) -> Option<BlockId> {
        match label {
            Some(l) => self
                .loop_stack
                .iter()
                .rev()
                .find(|t| t.label.as_deref() == Some(l))
                .map(|t| t.break_bb),
            None => self.loop_stack.last().map(|t| t.break_bb),
        }
    }

    fn find_continue_target(&self, label: Option<&str>) -> Option<BlockId> {
        match label {
            Some(l) => self
                .loop_stack
                .iter()
                .rev()
                .find(|t| t.label.as_deref() == Some(l) && t.continue_bb.is_some())
                .and_then(|t| t.continue_bb),
            None => self.loop_stack.iter().rev().find_map(|t| t.continue_bb),
        }
    }

    fn record_assign_target(&mut self, ctx: AssignTargetCtx<'_>) {
        let AssignTargetCtx {
            file_id,
            target,
            op,
            value,
            span,
            bb,
            line,
            record_defs,
            call_depth,
            ast_depth,
        } = ctx;
        match target {
            HirTarget::Ident(var) => {
                let gf = &self.graph.files[file_id];
                let span_txt = gf
                    .source
                    .get(span.start as usize..(span.end as usize).min(gf.source.len()))
                    .unwrap_or("")
                    .trim_start();
                if span_txt.starts_with('*') || gf.line_text(line).trim_start().starts_with('*') {
                    self.push_site(bb, line, HazardKind::Deref);
                } else if record_defs {
                    let rhs = classify_compound_def_rhs(var, op, value);
                    self.record_def(bb, var.clone(), rhs);
                } else if matches!(classify_def_rhs(value), DefRhs::LitNull) {
                    self.block_has_null_def[bb.0] = true;
                }
            }
            HirTarget::Field { base, .. } => {
                self.push_site(bb, line, HazardKind::Deref);
                self.collect_expr_sites(file_id, base, bb, line, call_depth, ast_depth + 1);
            }
            HirTarget::Index { base, index } => {
                if let HirExpr::Lit {
                    value: HirLiteral::Str(k),
                    ..
                } = index.as_ref()
                    && axioms::is_rfc9110_location_header(k)
                {
                    self.push_site(bb, line, HazardKind::Redirect);
                }
                self.push_site(bb, line, HazardKind::IndexWrite);
                if let Some(idx_aff) = self.affine_in_current_scope(index) {
                    let cap_hint =
                        extract_ident(base).and_then(|n| self.var_array_caps.get(n).copied());
                    let def_limit = self.blocks[bb.0].defs.len();
                    self.push_site_goal(
                        bb,
                        line,
                        HazardKind::IndexWrite,
                        SiteGoalHint::Index {
                            index: idx_aff,
                            cap_hint,
                            def_limit,
                        },
                    );
                }
                self.push_site(bb, line, HazardKind::Deref);
                self.collect_expr_sites(file_id, base, bb, line, call_depth, ast_depth + 1);
                self.collect_expr_sites(file_id, index, bb, line, call_depth, ast_depth + 1);
            }
            HirTarget::Destructure(_) | HirTarget::Wildcard => {}
        }
    }

    /// Collects hazard sites inside a resolved callee body and attaches them to
    /// `caller_bb` so backward slicing from the call-site works seamlessly.
    fn collect_callee_stmts(
        &mut self,
        file_id: usize,
        stmts: &[HirStmt],
        caller_bb: BlockId,
        call_depth: usize,
        ast_depth: usize,
    ) {
        if ast_depth >= MAX_AST_WALK_DEPTH {
            return;
        }
        for (idx, stmt) in stmts.iter().enumerate() {
            let line = self.graph.files[file_id].line_of(stmt.span().start);
            match stmt {
                HirStmt::VarDecl {
                    target, ty, init, ..
                } => {
                    if let HirTarget::Ident(var) = target {
                        let gf = &self.graph.files[file_id];
                        if let Some(cap) =
                            parse_c_fixed_array_len(gf.line_text(line), var).or_else(|| {
                                ty.as_deref()
                                    .and_then(|t| parse_type(gf.language, t).fixed_array_len())
                            })
                        {
                            self.block_caps[caller_bb.0].push(cap);
                            self.var_array_caps.insert(var.clone(), cap);
                        }
                        if init.is_none()
                            && ty.as_deref().is_some_and(|t| {
                                classify_type(gf.language, t).is_primitive_scalar()
                            })
                            && !gf.line_text(line).contains('[')
                        {
                            self.block_uninit[caller_bb.0] = true;
                            self.uninit_vars.insert(var.clone());
                        }
                    }
                    if let Some(expr) = init {
                        if matches!(classify_def_rhs(expr), DefRhs::LitNull) {
                            self.block_has_null_def[caller_bb.0] = true;
                        }
                        self.collect_expr_sites(
                            file_id,
                            expr,
                            caller_bb,
                            line,
                            call_depth,
                            ast_depth + 1,
                        );
                    }
                }
                HirStmt::Assign {
                    target,
                    op,
                    value,
                    span,
                } => {
                    self.collect_expr_sites(
                        file_id,
                        value,
                        caller_bb,
                        line,
                        call_depth,
                        ast_depth + 1,
                    );
                    self.record_assign_target(AssignTargetCtx {
                        file_id,
                        target,
                        op: *op,
                        value,
                        span: *span,
                        bb: caller_bb,
                        line,
                        record_defs: false,
                        call_depth,
                        ast_depth: ast_depth + 1,
                    });
                }
                HirStmt::Expr { expr, .. } => {
                    if let HirExpr::AssignExpr { value, .. } = expr
                        && matches!(classify_def_rhs(value), DefRhs::LitNull)
                    {
                        self.block_has_null_def[caller_bb.0] = true;
                    }
                    self.collect_expr_sites(
                        file_id,
                        expr,
                        caller_bb,
                        line,
                        call_depth,
                        ast_depth + 1,
                    );
                    if is_c_exit_expr(expr)
                        && !self.callee_has_pp_sibling(file_id, stmt, &stmts[idx + 1..])
                    {
                        break;
                    }
                }
                HirStmt::Return { value, .. } | HirStmt::Throw { value, .. } => {
                    if let Some(e) = value {
                        self.collect_expr_sites(
                            file_id,
                            e,
                            caller_bb,
                            line,
                            call_depth,
                            ast_depth + 1,
                        );
                    }
                    if !self.callee_has_pp_sibling(file_id, stmt, &stmts[idx + 1..]) {
                        break;
                    }
                }
                HirStmt::If {
                    cond,
                    then_body,
                    else_body,
                    ..
                } => {
                    self.collect_expr_sites(
                        file_id,
                        cond,
                        caller_bb,
                        line,
                        call_depth,
                        ast_depth + 1,
                    );
                    self.collect_callee_stmts(
                        file_id,
                        then_body,
                        caller_bb,
                        call_depth,
                        ast_depth + 1,
                    );
                    self.collect_callee_stmts(
                        file_id,
                        else_body,
                        caller_bb,
                        call_depth,
                        ast_depth + 1,
                    );
                }
                HirStmt::Switch {
                    scrutinee,
                    arms,
                    default,
                    ..
                } => {
                    self.collect_expr_sites(
                        file_id,
                        scrutinee,
                        caller_bb,
                        line,
                        call_depth,
                        ast_depth + 1,
                    );
                    for arm in arms {
                        self.collect_callee_stmts(
                            file_id,
                            &arm.body,
                            caller_bb,
                            call_depth,
                            ast_depth + 1,
                        );
                    }
                    self.collect_callee_stmts(
                        file_id,
                        default,
                        caller_bb,
                        call_depth,
                        ast_depth + 1,
                    );
                }
                HirStmt::Loop {
                    init,
                    cond,
                    update,
                    iter_expr,
                    body,
                    ..
                } => {
                    if let Some(i) = init {
                        self.collect_callee_stmts(
                            file_id,
                            std::slice::from_ref(i.as_ref()),
                            caller_bb,
                            call_depth,
                            ast_depth + 1,
                        );
                    }
                    if let Some(c) = cond {
                        self.collect_expr_sites(
                            file_id,
                            c,
                            caller_bb,
                            line,
                            call_depth,
                            ast_depth + 1,
                        );
                    }
                    if let Some(ie) = iter_expr {
                        self.collect_expr_sites(
                            file_id,
                            ie,
                            caller_bb,
                            line,
                            call_depth,
                            ast_depth + 1,
                        );
                    }
                    if let Some(u) = update {
                        self.collect_callee_stmts(
                            file_id,
                            std::slice::from_ref(u.as_ref()),
                            caller_bb,
                            call_depth,
                            ast_depth + 1,
                        );
                    }
                    self.collect_callee_stmts(file_id, body, caller_bb, call_depth, ast_depth + 1);
                }
                HirStmt::Try {
                    resources,
                    body,
                    catches,
                    finally,
                    ..
                } => {
                    self.collect_callee_stmts(
                        file_id,
                        resources,
                        caller_bb,
                        call_depth,
                        ast_depth + 1,
                    );
                    self.collect_callee_stmts(file_id, body, caller_bb, call_depth, ast_depth + 1);
                    for c in catches {
                        self.collect_callee_stmts(
                            file_id,
                            &c.body,
                            caller_bb,
                            call_depth,
                            ast_depth + 1,
                        );
                    }
                    self.collect_callee_stmts(
                        file_id,
                        finally,
                        caller_bb,
                        call_depth,
                        ast_depth + 1,
                    );
                }
                HirStmt::ScopedResource {
                    resources, body, ..
                } => {
                    self.collect_callee_stmts(
                        file_id,
                        resources,
                        caller_bb,
                        call_depth,
                        ast_depth + 1,
                    );
                    self.collect_callee_stmts(file_id, body, caller_bb, call_depth, ast_depth + 1);
                }
                HirStmt::Defer { body, .. } | HirStmt::Block { stmts: body, .. } => {
                    self.collect_callee_stmts(file_id, body, caller_bb, call_depth, ast_depth + 1);
                }
                HirStmt::Spawn { expr, .. } => {
                    self.collect_expr_sites(
                        file_id,
                        expr,
                        caller_bb,
                        line,
                        call_depth,
                        ast_depth + 1,
                    );
                }
                HirStmt::Label {
                    stmt: Some(inner), ..
                } => {
                    self.collect_callee_stmts(
                        file_id,
                        std::slice::from_ref(inner.as_ref()),
                        caller_bb,
                        call_depth,
                        ast_depth + 1,
                    );
                }
                HirStmt::Label { stmt: None, .. }
                | HirStmt::Goto { .. }
                | HirStmt::Break { .. }
                | HirStmt::Continue { .. }
                | HirStmt::LocalFn(_) => {}
            }
        }
    }

    fn callee_has_pp_sibling(&self, file_id: usize, stmt: &HirStmt, remaining: &[HirStmt]) -> bool {
        let gf = &self.graph.files[file_id];
        let cur_pp = gf.pp_constraints(gf.line_of(stmt.span().start));
        if cur_pp.is_empty() || remaining.is_empty() {
            return false;
        }
        remaining.iter().any(|next| {
            let next_pp = gf.pp_constraints(gf.line_of(next.span().start));
            !pp_contains_all(next_pp, cur_pp)
        })
    }

    fn collect_expr_sites(
        &mut self,
        file_id: usize,
        expr: &HirExpr,
        bb: BlockId,
        line: u32,
        call_depth: usize,
        ast_depth: usize,
    ) {
        if ast_depth >= MAX_AST_WALK_DEPTH {
            return;
        }
        match expr {
            HirExpr::Ident { name, .. } => {
                if self.uninit_vars.contains(name) {
                    self.push_site(bb, line, HazardKind::UninitRead);
                }
            }
            HirExpr::Deref { expr: inner, .. } => {
                self.push_site(bb, line, HazardKind::Deref);
                self.collect_expr_sites(file_id, inner, bb, line, call_depth, ast_depth + 1);
            }
            HirExpr::Field { base, .. } => {
                self.push_site(bb, line, HazardKind::Deref);
                self.collect_expr_sites(file_id, base, bb, line, call_depth, ast_depth + 1);
            }
            HirExpr::Index { base, index, .. } => {
                self.push_site(bb, line, HazardKind::IndexRead);
                if let Some(idx_aff) = self.affine_in_current_scope(index) {
                    let cap_hint =
                        extract_ident(base).and_then(|n| self.var_array_caps.get(n).copied());
                    let def_limit = self.blocks[bb.0].defs.len();
                    self.push_site_goal(
                        bb,
                        line,
                        HazardKind::IndexRead,
                        SiteGoalHint::Index {
                            index: idx_aff,
                            cap_hint,
                            def_limit,
                        },
                    );
                }
                self.push_site(bb, line, HazardKind::Deref);
                self.collect_expr_sites(file_id, base, bb, line, call_depth, ast_depth + 1);
                self.collect_expr_sites(file_id, index, bb, line, call_depth, ast_depth + 1);
            }
            HirExpr::Slice {
                base,
                start,
                end,
                step,
                ..
            } => {
                self.collect_expr_sites(file_id, base, bb, line, call_depth, ast_depth + 1);
                if let Some(s) = start {
                    self.collect_expr_sites(file_id, s, bb, line, call_depth, ast_depth + 1);
                }
                if let Some(e) = end {
                    self.collect_expr_sites(file_id, e, bb, line, call_depth, ast_depth + 1);
                }
                if let Some(st) = step {
                    self.collect_expr_sites(file_id, st, bb, line, call_depth, ast_depth + 1);
                }
            }
            HirExpr::Range { start, end, .. } => {
                if let Some(s) = start {
                    self.collect_expr_sites(file_id, s, bb, line, call_depth, ast_depth + 1);
                }
                if let Some(e) = end {
                    self.collect_expr_sites(file_id, e, bb, line, call_depth, ast_depth + 1);
                }
            }
            HirExpr::Binary {
                op, left, right, ..
            } => {
                if matches!(op, BinOp::Div | BinOp::Mod) {
                    self.push_site(bb, line, HazardKind::Div);
                    if let Some(denom) = self.affine_in_current_scope(right) {
                        let def_limit = self.blocks[bb.0].defs.len();
                        self.push_site_goal(
                            bb,
                            line,
                            HazardKind::Div,
                            SiteGoalHint::Div { denom, def_limit },
                        );
                    }
                }
                if matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul) {
                    self.push_site(bb, line, HazardKind::Arith);
                    if let (Some(l_aff), Some(r_aff)) = (
                        self.affine_in_current_scope(left),
                        self.affine_in_current_scope(right),
                    ) {
                        let def_limit = self.blocks[bb.0].defs.len();
                        self.push_site_goal(
                            bb,
                            line,
                            HazardKind::Arith,
                            SiteGoalHint::Arith {
                                op: *op,
                                lhs: l_aff,
                                rhs: r_aff,
                                def_limit,
                            },
                        );
                    }
                }
                self.collect_expr_sites(file_id, left, bb, line, call_depth, ast_depth + 1);
                self.collect_expr_sites(file_id, right, bb, line, call_depth, ast_depth + 1);
            }
            HirExpr::Unary { operand, .. }
            | HirExpr::Cast { expr: operand, .. }
            | HirExpr::Await { expr: operand, .. } => {
                self.collect_expr_sites(file_id, operand, bb, line, call_depth, ast_depth + 1);
            }
            HirExpr::AssignExpr {
                target,
                op,
                value,
                span,
            } => {
                self.collect_expr_sites(file_id, value, bb, line, call_depth, ast_depth + 1);
                self.record_assign_target(AssignTargetCtx {
                    file_id,
                    target,
                    op: *op,
                    value,
                    span: *span,
                    bb,
                    line,
                    record_defs: false,
                    call_depth,
                    ast_depth: ast_depth + 1,
                });
            }
            HirExpr::Delete { expr: inner, .. } => {
                self.push_site(bb, line, HazardKind::Free);
                self.collect_expr_sites(file_id, inner, bb, line, call_depth, ast_depth + 1);
            }
            HirExpr::Comma { exprs, .. }
            | HirExpr::List {
                elements: exprs, ..
            } => {
                for e in exprs {
                    self.collect_expr_sites(file_id, e, bb, line, call_depth, ast_depth + 1);
                }
            }
            HirExpr::Map { entries, .. } => {
                for (k, v) in entries {
                    if let Some(ke) = k {
                        self.collect_expr_sites(file_id, ke, bb, line, call_depth, ast_depth + 1);
                    }
                    self.collect_expr_sites(file_id, v, bb, line, call_depth, ast_depth + 1);
                }
            }
            HirExpr::Template { parts, .. } => {
                for p in parts {
                    if let HirTemplatePart::Expr(e) = p {
                        self.collect_expr_sites(file_id, e, bb, line, call_depth, ast_depth + 1);
                    }
                }
            }
            // Compile-time `sizeof`/`alignof` does not evaluate its operand.
            HirExpr::SizeOf { .. } => {}
            HirExpr::AddressOf { expr: inner, .. } => {
                if call_depth == 0
                    && let Some(name) = extract_ident(inner)
                {
                    self.addr_taken_vars.insert(name.to_string());
                }
                if let HirExpr::Index { index, .. } = inner.as_ref() {
                    self.collect_expr_sites(file_id, index, bb, line, call_depth, ast_depth + 1);
                }
            }
            HirExpr::Ternary {
                cond,
                then_expr,
                else_expr,
                ..
            } => {
                self.collect_expr_sites(file_id, cond, bb, line, call_depth, ast_depth + 1);
                self.collect_expr_sites(file_id, then_expr, bb, line, call_depth, ast_depth + 1);
                self.collect_expr_sites(file_id, else_expr, bb, line, call_depth, ast_depth + 1);
            }
            HirExpr::Call {
                callee,
                args,
                is_new,
                ..
            } => {
                for a in args {
                    self.collect_expr_sites(file_id, &a.value, bb, line, call_depth, ast_depth + 1);
                }
                if let HirExpr::Field { base, .. } = callee.as_ref() {
                    self.collect_expr_sites(file_id, base, bb, line, call_depth, ast_depth + 1);
                }
                let leaf = callee_leaf(callee);
                let is_method = !*is_new && matches!(callee.as_ref(), HirExpr::Field { .. });

                if axioms::is_c_malloc(leaf) {
                    self.block_allocs[bb.0] += 1;
                } else if axioms::is_c_free(leaf) {
                    self.push_site(bb, line, HazardKind::Free);
                } else if call_depth < 2
                    && let HirExpr::Ident { name, .. } = callee.as_ref()
                    && let Some((cfid, cfn)) = self.graph.resolve_fn(file_id, name)
                {
                    let arg_map = self.build_callee_arg_map(&cfn.params, args);
                    self.callee_arg_stack.push(arg_map);
                    self.collect_callee_stmts(cfid, &cfn.body, bb, call_depth + 1, ast_depth + 1);
                    self.callee_arg_stack.pop();
                } else if call_depth < 2
                    && is_method
                    && let Some((cfid, _, cm)) = self.graph.resolve_method(file_id, None, leaf)
                {
                    let arg_map = self.build_callee_arg_map(&cm.params, args);
                    self.callee_arg_stack.push(arg_map);
                    self.collect_callee_stmts(cfid, &cm.body, bb, call_depth + 1, ast_depth + 1);
                    self.callee_arg_stack.pop();
                } else if !args.is_empty() {
                    self.push_site(bb, line, HazardKind::ExtCall);
                    if args.first().is_some_and(|a| {
                        matches!(
                            &a.value,
                            HirExpr::Lit {
                                value: HirLiteral::Str(s),
                                ..
                            } if axioms::is_rfc9110_location_header(s)
                        )
                    }) {
                        self.push_site(bb, line, HazardKind::Redirect);
                    }
                }
            }
            HirExpr::Lit { .. } | HirExpr::Closure { .. } | HirExpr::Raw { .. } => {}
        }
    }

    fn build_callee_arg_map(
        &self,
        params: &[ironoak_hir::HirParam],
        args: &[HirArg],
    ) -> HashMap<String, AffineExpr> {
        let mut map = HashMap::new();
        let non_recv = params
            .iter()
            .filter(|p| !axioms::is_receiver_ident(&p.name));
        for (p, a) in non_recv.zip(args.iter()) {
            if let Some(ae) = self.affine_in_current_scope(&a.value) {
                map.insert(p.name.clone(), ae);
            }
        }
        map
    }

    fn finish(mut self, external_globals: Vec<String>) -> ProverCfg {
        let n = self.blocks.len();
        let mut edges: Vec<Vec<BlockId>> = vec![Vec::new(); n];
        for (idx, block) in self.blocks.iter().enumerate() {
            let mut succs = Vec::new();
            match &block.term {
                Terminator::Goto(t) => succs.push(*t),
                Terminator::Branch {
                    then_bb, else_bb, ..
                } => {
                    succs.push(*then_bb);
                    if else_bb != then_bb {
                        succs.push(*else_bb);
                    }
                }
                Terminator::Switch {
                    arms, default_bb, ..
                } => {
                    for (_, abb) in arms {
                        if !succs.contains(abb) {
                            succs.push(*abb);
                        }
                    }
                    if !succs.contains(default_bb) {
                        succs.push(*default_bb);
                    }
                }
                Terminator::Return | Terminator::Throw | Terminator::Exit => {}
            }
            edges[idx] = succs;
        }

        for (src_idx, succs) in edges.iter().enumerate() {
            let src = BlockId(src_idx);
            for &dst in succs {
                if !self.blocks[dst.0].preds.contains(&src) {
                    self.blocks[dst.0].preds.push(src);
                }
            }
        }

        let mut reachable = vec![false; n];
        let mut dist_from_entry = vec![u32::MAX; n];
        let mut queue = VecDeque::new();
        if n > 0 {
            reachable[0] = true;
            dist_from_entry[0] = 0;
            queue.push_back(BlockId(0));
        }
        while let Some(bb) = queue.pop_front() {
            let next_dist = dist_from_entry[bb.0].saturating_add(1);
            for &succ in &edges[bb.0] {
                if !reachable[succ.0] {
                    reachable[succ.0] = true;
                    dist_from_entry[succ.0] = next_dist;
                    queue.push_back(succ);
                }
            }
        }

        let mut alloc_count = 0usize;
        let mut array_caps = Vec::new();
        let mut has_uninit_decl = false;
        let mut has_null_def = false;
        for (idx, &is_reach) in reachable.iter().enumerate() {
            if is_reach {
                alloc_count += self.block_allocs[idx];
                array_caps.extend_from_slice(&self.block_caps[idx]);
                has_uninit_decl |= self.block_uninit[idx];
                has_null_def |= self.block_has_null_def[idx];
            }
        }

        let sites: Vec<HazardSite> = self
            .sites
            .into_iter()
            .filter(|s| reachable.get(s.bb.0).copied().unwrap_or(false))
            .collect();

        self.site_goals
            .retain(|s, _| reachable.get(s.bb.0).copied().unwrap_or(false));

        ProverCfg {
            blocks: self.blocks,
            reachable,
            sites,
            alloc_count,
            array_caps,
            has_uninit_decl,
            has_null_def,
            external_globals,
            var_array_caps: self.var_array_caps,
            site_goals: self.site_goals,
            dist_from_entry,
            loop_blocks: self.loop_blocks,
            addr_taken_vars: self.addr_taken_vars,
            capped: self.capped,
        }
    }
}

fn pp_contains_all(haystack: &[PpConstraint], needle: &[PpConstraint]) -> bool {
    needle.iter().all(|c| haystack.contains(c))
}

fn neutral_cond(span: Span) -> HirExpr {
    HirExpr::Lit {
        value: HirLiteral::Bool(true),
        span,
    }
}

fn is_c_exit_expr(expr: &HirExpr) -> bool {
    matches!(
        expr,
        HirExpr::Call { callee, .. } if axioms::is_c_exit(callee_leaf(callee))
    )
}

fn callee_leaf(expr: &HirExpr) -> &str {
    match expr {
        HirExpr::Ident { name, .. } => name.as_str(),
        HirExpr::Field { field, .. } => field.as_str(),
        _ => "",
    }
}

fn classify_def_rhs(expr: &HirExpr) -> DefRhs {
    classify_def_rhs_inner(expr, 0)
}

fn classify_def_rhs_inner(expr: &HirExpr, depth: usize) -> DefRhs {
    if depth >= MAX_AST_WALK_DEPTH {
        return DefRhs::Other;
    }
    match expr {
        HirExpr::Cast { expr: inner, .. } => classify_def_rhs_inner(inner, depth + 1),
        HirExpr::Ident { name, .. } => match axioms::parse_lang_literal_ident(name) {
            Some(LangLitToken::Null) => DefRhs::LitNull,
            Some(LangLitToken::Bool(b)) => DefRhs::LitBool(b),
            None => DefRhs::Copy(name.clone()),
        },
        HirExpr::Lit { value, .. } => match value {
            HirLiteral::Int(k) => DefRhs::LitInt(i128::from(*k)),
            HirLiteral::Str(s) => DefRhs::LitStr(s.clone()),
            HirLiteral::Bool(b) => DefRhs::LitBool(*b),
            HirLiteral::Null => DefRhs::LitNull,
            _ => DefRhs::Other,
        },
        HirExpr::Unary {
            op: UnaryOp::Neg,
            operand,
            ..
        } => {
            if let Some(k) = extract_int_lit(operand).and_then(i128::checked_neg) {
                DefRhs::LitInt(k)
            } else if let Some(ae) = AffineExpr::from_hir_expr(expr) {
                DefRhs::Affine(ae)
            } else {
                DefRhs::Other
            }
        }
        HirExpr::Unary {
            op: UnaryOp::Plus,
            operand,
            ..
        } => {
            if let Some(k) = extract_int_lit(operand) {
                DefRhs::LitInt(k)
            } else if let Some(ae) = AffineExpr::from_hir_expr(expr) {
                DefRhs::Affine(ae)
            } else {
                DefRhs::Other
            }
        }
        HirExpr::Binary { .. } => match AffineExpr::from_hir_expr(expr) {
            Some(ae) => match ae.is_const() {
                Some(c) => DefRhs::LitInt(c),
                None => DefRhs::Affine(ae),
            },
            None => DefRhs::Other,
        },
        _ => DefRhs::Other,
    }
}

fn classify_compound_def_rhs(var: &str, op: AssignOp, value: &HirExpr) -> DefRhs {
    match op {
        AssignOp::Assign => classify_def_rhs(value),
        AssignOp::AddAssign => AffineExpr::from_hir_expr(value)
            .and_then(|r| AffineExpr::var(var).add(&r))
            .map_or(DefRhs::Other, DefRhs::Affine),
        AssignOp::SubAssign => AffineExpr::from_hir_expr(value)
            .and_then(|r| AffineExpr::var(var).sub(&r))
            .map_or(DefRhs::Other, DefRhs::Affine),
        AssignOp::MulAssign => AffineExpr::from_hir_expr(value)
            .and_then(|r| r.is_const().and_then(|k| AffineExpr::var(var).scale(k)))
            .map_or(DefRhs::Other, DefRhs::Affine),
        _ => DefRhs::Other,
    }
}

fn resolve_alias<'a>(alias_env: &'a HashMap<String, String>, mut name: &'a str) -> &'a str {
    for _ in 0..MAX_ALIAS_HOPS {
        match alias_env.get(name) {
            Some(next) if next != name => name = next.as_str(),
            _ => break,
        }
    }
    name
}

fn record_int_hint(
    raw_name: &str,
    val: i128,
    alias_env: &HashMap<String, String>,
    hints: &mut PathHints,
) {
    let root = resolve_alias(alias_env, raw_name);
    hints.push_int(root, val);
    if root != raw_name {
        hints.push_int(raw_name, val);
    }
}

fn record_bool_hint(
    raw_name: &str,
    val: bool,
    alias_env: &HashMap<String, String>,
    hints: &mut PathHints,
) {
    let root = resolve_alias(alias_env, raw_name);
    hints.push_bool(root, val);
    if root != raw_name {
        hints.push_bool(raw_name, val);
    }
}

fn record_str_hint(
    raw_name: &str,
    val: &str,
    alias_env: &HashMap<String, String>,
    hints: &mut PathHints,
) {
    let root = resolve_alias(alias_env, raw_name);
    hints.push_str(root, val);
    if root != raw_name {
        hints.push_str(raw_name, val);
    }
}

fn record_null_hint(
    raw_name: &str,
    want_null: bool,
    alias_env: &HashMap<String, String>,
    hints: &mut PathHints,
) {
    let root = resolve_alias(alias_env, raw_name);
    if want_null {
        hints.mark_null(root);
        if root != raw_name {
            hints.mark_null(raw_name);
        }
    } else {
        hints.mark_non_null(root);
        if root != raw_name {
            hints.mark_non_null(raw_name);
        }
    }
}

fn extract_ident(expr: &HirExpr) -> Option<&str> {
    match expr {
        HirExpr::Ident { name, .. } if axioms::parse_lang_literal_ident(name).is_none() => {
            Some(name.as_str())
        }
        HirExpr::Cast { expr: inner, .. } => extract_ident(inner),
        _ => None,
    }
}

fn extract_int_lit(expr: &HirExpr) -> Option<i128> {
    match expr {
        HirExpr::Lit {
            value: HirLiteral::Int(k),
            ..
        } => Some(i128::from(*k)),
        HirExpr::Unary {
            op: UnaryOp::Neg,
            operand,
            ..
        } => extract_int_lit(operand).and_then(i128::checked_neg),
        HirExpr::Unary {
            op: UnaryOp::Plus,
            operand,
            ..
        } => extract_int_lit(operand),
        HirExpr::Cast { expr: inner, .. } => extract_int_lit(inner),
        _ => None,
    }
}

fn extract_str_lit(expr: &HirExpr) -> Option<&str> {
    match expr {
        HirExpr::Lit {
            value: HirLiteral::Str(s),
            ..
        } => Some(s.as_str()),
        HirExpr::Cast { expr: inner, .. } => extract_str_lit(inner),
        _ => None,
    }
}

fn extract_bool_lit(expr: &HirExpr) -> Option<bool> {
    match expr {
        HirExpr::Lit {
            value: HirLiteral::Bool(b),
            ..
        } => Some(*b),
        HirExpr::Ident { name, .. } => match axioms::parse_lang_literal_ident(name) {
            Some(LangLitToken::Bool(b)) => Some(b),
            _ => None,
        },
        HirExpr::Cast { expr: inner, .. } => extract_bool_lit(inner),
        _ => None,
    }
}

fn is_null_lit(expr: &HirExpr) -> bool {
    match expr {
        HirExpr::Lit {
            value: HirLiteral::Null,
            ..
        } => true,
        HirExpr::Ident { name, .. } => {
            axioms::parse_lang_literal_ident(name) == Some(LangLitToken::Null)
        }
        HirExpr::Cast { expr: inner, .. } => is_null_lit(inner),
        _ => false,
    }
}

fn flip_cmp_op(op: BinOp) -> Option<BinOp> {
    match op {
        BinOp::Eq => Some(BinOp::Eq),
        BinOp::Ne => Some(BinOp::Ne),
        BinOp::Lt => Some(BinOp::Gt),
        BinOp::Le => Some(BinOp::Ge),
        BinOp::Gt => Some(BinOp::Lt),
        BinOp::Ge => Some(BinOp::Le),
        BinOp::Is => Some(BinOp::Is),
        BinOp::IsNot => Some(BinOp::IsNot),
        _ => None,
    }
}

fn negate_cmp_op(op: BinOp) -> Option<BinOp> {
    match op {
        BinOp::Eq => Some(BinOp::Ne),
        BinOp::Ne => Some(BinOp::Eq),
        BinOp::Lt => Some(BinOp::Ge),
        BinOp::Ge => Some(BinOp::Lt),
        BinOp::Le => Some(BinOp::Gt),
        BinOp::Gt => Some(BinOp::Le),
        BinOp::Is => Some(BinOp::IsNot),
        BinOp::IsNot => Some(BinOp::Is),
        _ => None,
    }
}

fn extract_switch_pattern_hint(
    var_name: &str,
    pat: &HirExpr,
    alias_env: &HashMap<String, String>,
    hints: &mut PathHints,
) {
    if let Some(k) = extract_int_lit(pat) {
        record_int_hint(var_name, k, alias_env, hints);
    } else if let Some(s) = extract_str_lit(pat) {
        record_str_hint(var_name, s, alias_env, hints);
    } else if let Some(b) = extract_bool_lit(pat) {
        record_bool_hint(var_name, b, alias_env, hints);
        record_int_hint(var_name, i128::from(b), alias_env, hints);
    } else if is_null_lit(pat) {
        record_null_hint(var_name, true, alias_env, hints);
    } else if let HirExpr::Range {
        start: Some(start_expr),
        ..
    } = pat
        && let Some(k) = extract_int_lit(start_expr)
    {
        record_int_hint(var_name, k, alias_env, hints);
    }
}

fn extract_cond_hints(
    cond: &HirExpr,
    want_true: bool,
    alias_env: &HashMap<String, String>,
    hints: &mut PathHints,
    depth: usize,
) {
    if depth >= MAX_AST_WALK_DEPTH {
        return;
    }
    match cond {
        HirExpr::Unary {
            op: UnaryOp::Not,
            operand,
            ..
        } => {
            extract_cond_hints(operand, !want_true, alias_env, hints, depth + 1);
        }
        HirExpr::Cast { expr: inner, .. } => {
            extract_cond_hints(inner, want_true, alias_env, hints, depth + 1);
        }
        HirExpr::Binary {
            op: BinOp::And | BinOp::Or,
            left,
            right,
            ..
        } => {
            // Under both (&&, true) / (||, false) [conjunctive] and (||, true) / (&&, false)
            // [disjunctive], atomic constraints from both sides yield candidate satisfying values.
            extract_cond_hints(left, want_true, alias_env, hints, depth + 1);
            extract_cond_hints(right, want_true, alias_env, hints, depth + 1);
        }
        HirExpr::Binary {
            op, left, right, ..
        } => {
            if let Some(name) = extract_ident(left) {
                extract_atomic_cmp(name, *op, right, want_true, alias_env, hints);
            } else if let Some(name) = extract_ident(right)
                && let Some(flipped) = flip_cmp_op(*op)
            {
                extract_atomic_cmp(name, flipped, left, want_true, alias_env, hints);
            }
        }
        _ => {
            if let Some(name) = extract_ident(cond) {
                record_bool_hint(name, want_true, alias_env, hints);
                record_int_hint(name, i128::from(want_true), alias_env, hints);
                record_null_hint(name, !want_true, alias_env, hints);
            }
        }
    }
}

fn extract_atomic_cmp(
    var_name: &str,
    op: BinOp,
    rhs: &HirExpr,
    want_true: bool,
    alias_env: &HashMap<String, String>,
    hints: &mut PathHints,
) {
    let eff_op = if want_true {
        op
    } else {
        let Some(neg) = negate_cmp_op(op) else {
            return;
        };
        neg
    };

    if is_null_lit(rhs) {
        match eff_op {
            BinOp::Eq | BinOp::Is => record_null_hint(var_name, true, alias_env, hints),
            BinOp::Ne | BinOp::IsNot => record_null_hint(var_name, false, alias_env, hints),
            _ => {}
        }
        return;
    }

    if let Some(b) = extract_bool_lit(rhs) {
        match eff_op {
            BinOp::Eq | BinOp::Is => {
                record_bool_hint(var_name, b, alias_env, hints);
                record_int_hint(var_name, i128::from(b), alias_env, hints);
            }
            BinOp::Ne | BinOp::IsNot => {
                record_bool_hint(var_name, !b, alias_env, hints);
                record_int_hint(var_name, i128::from(!b), alias_env, hints);
            }
            _ => {}
        }
        return;
    }

    if let Some(k) = extract_int_lit(rhs) {
        match eff_op {
            BinOp::Eq | BinOp::Ge | BinOp::Le => {
                record_int_hint(var_name, k, alias_env, hints);
            }
            BinOp::Gt => {
                if let Some(v) = k.checked_add(1) {
                    record_int_hint(var_name, v, alias_env, hints);
                }
            }
            BinOp::Lt => {
                if let Some(v) = k.checked_sub(1) {
                    record_int_hint(var_name, v, alias_env, hints);
                }
            }
            BinOp::Ne => {
                if let Some(v) = k.checked_add(1) {
                    record_int_hint(var_name, v, alias_env, hints);
                }
                if let Some(v) = k.checked_sub(1) {
                    record_int_hint(var_name, v, alias_env, hints);
                }
            }
            _ => {}
        }
        return;
    }

    if let Some(s) = extract_str_lit(rhs)
        && matches!(eff_op, BinOp::Eq | BinOp::Is)
    {
        record_str_hint(var_name, s, alias_env, hints);
    }
}

fn fresh_var(counter: &mut usize) -> AffineExpr {
    let id = *counter;
    *counter += 1;
    AffineExpr::var(format!("#{id}"))
}

fn strip_fresh_vars(model: &HashMap<String, i128>) -> HashMap<String, i128> {
    model
        .iter()
        .filter(|(k, _)| !k.starts_with('#'))
        .map(|(k, &v)| (k.clone(), v))
        .collect()
}

fn apply_def_to_sym_env(
    sym_env: &mut HashMap<String, AffineExpr>,
    var: &str,
    rhs: &DefRhs,
    fresh_counter: &mut usize,
) {
    let resolved = match rhs {
        DefRhs::Copy(src) => sym_env
            .get(src)
            .cloned()
            .unwrap_or_else(|| AffineExpr::var(src.clone())),
        DefRhs::LitInt(k) => AffineExpr::constant(*k),
        DefRhs::LitBool(b) => AffineExpr::constant(i128::from(*b)),
        DefRhs::Affine(ae) => ae
            .substitute(sym_env)
            .unwrap_or_else(|| fresh_var(fresh_counter)),
        DefRhs::LitStr(_) | DefRhs::LitNull | DefRhs::Other => fresh_var(fresh_counter),
    };
    sym_env.insert(var.to_string(), resolved);
}

fn substitute_goal(goal: &SolverGoal, sym_env: &HashMap<String, AffineExpr>) -> Option<SolverGoal> {
    match goal {
        SolverGoal::IndexOob { index, cap } => Some(SolverGoal::IndexOob {
            index: index.substitute(sym_env)?,
            cap: *cap,
        }),
        SolverGoal::DivZero { denom } => Some(SolverGoal::DivZero {
            denom: denom.substitute(sym_env)?,
        }),
        SolverGoal::SignedOverflow { op, lhs, rhs } => Some(SolverGoal::SignedOverflow {
            op: *op,
            lhs: lhs.substitute(sym_env)?,
            rhs: rhs.substitute(sym_env)?,
        }),
    }
}

fn extract_linear_cond(
    cond: &HirExpr,
    want_true: bool,
    sym_env: &HashMap<String, AffineExpr>,
    disjuncts: &mut Vec<ConstraintSet>,
    depth: usize,
) {
    if depth >= MAX_AST_WALK_DEPTH {
        return;
    }
    match cond {
        HirExpr::Unary {
            op: UnaryOp::Not,
            operand,
            ..
        } => {
            extract_linear_cond(operand, !want_true, sym_env, disjuncts, depth + 1);
        }
        HirExpr::Cast { expr: inner, .. } => {
            extract_linear_cond(inner, want_true, sym_env, disjuncts, depth + 1);
        }
        HirExpr::Binary {
            op: BinOp::And,
            left,
            right,
            ..
        } => {
            if want_true {
                extract_linear_cond(left, true, sym_env, disjuncts, depth + 1);
                extract_linear_cond(right, true, sym_env, disjuncts, depth + 1);
            } else {
                split_disjunct_cond(left, false, right, false, sym_env, disjuncts, depth + 1);
            }
        }
        HirExpr::Binary {
            op: BinOp::Or,
            left,
            right,
            ..
        } => {
            if !want_true {
                extract_linear_cond(left, false, sym_env, disjuncts, depth + 1);
                extract_linear_cond(right, false, sym_env, disjuncts, depth + 1);
            } else {
                split_disjunct_cond(left, true, right, true, sym_env, disjuncts, depth + 1);
            }
        }
        HirExpr::Binary {
            op, left, right, ..
        } => {
            let Some(raw_rel) = RelOp::from_binop(*op) else {
                return;
            };
            let rel = if want_true { raw_rel } else { raw_rel.negate() };
            let (Some(l_aff), Some(r_aff)) = (
                AffineExpr::from_hir_expr(left).and_then(|e| e.substitute(sym_env)),
                AffineExpr::from_hir_expr(right).and_then(|e| e.substitute(sym_env)),
            ) else {
                return;
            };
            if let Some(c) = LinearConstraint::from_exprs(&l_aff, rel, &r_aff) {
                for cs in disjuncts.iter_mut() {
                    cs.push(c.clone());
                }
            }
        }
        _ => {
            if let Some(name) = extract_ident(cond)
                && let Some(aff) = AffineExpr::var(name).substitute(sym_env)
            {
                let rel = if want_true { RelOp::Ne } else { RelOp::Eq };
                let c = LinearConstraint::new(aff, rel, 0);
                for cs in disjuncts.iter_mut() {
                    cs.push(c.clone());
                }
            }
        }
    }
}

fn split_disjunct_cond(
    left: &HirExpr,
    left_true: bool,
    right: &HirExpr,
    right_true: bool,
    sym_env: &HashMap<String, AffineExpr>,
    disjuncts: &mut Vec<ConstraintSet>,
    depth: usize,
) {
    if disjuncts.len() * 2 > MAX_DISJUNCTS {
        // Sound over-approximation when disjunct budget is full: leave unconstrained.
        return;
    }
    let mut left_branch = disjuncts.clone();
    let mut right_branch = std::mem::take(disjuncts);
    extract_linear_cond(left, left_true, sym_env, &mut left_branch, depth);
    extract_linear_cond(right, right_true, sym_env, &mut right_branch, depth);
    disjuncts.extend(left_branch);
    disjuncts.extend(right_branch);
    disjuncts.truncate(MAX_DISJUNCTS);
}

fn apply_switch_match(
    scrut_aff: &AffineExpr,
    matched_pats: &[&HirExpr],
    sym_env: &HashMap<String, AffineExpr>,
    disjuncts: &mut Vec<ConstraintSet>,
) {
    let mut pat_constraints: Vec<Vec<LinearConstraint>> = Vec::new();
    for pat in matched_pats {
        if let HirExpr::Range {
            start,
            end,
            inclusive,
            ..
        } = pat
        {
            let mut cs_list = Vec::new();
            if let Some(s) = start
                && let Some(sa) = AffineExpr::from_hir_expr(s).and_then(|e| e.substitute(sym_env))
                && let Some(c) = LinearConstraint::from_exprs(scrut_aff, RelOp::Ge, &sa)
            {
                cs_list.push(c);
            }
            if let Some(e) = end
                && let Some(ea) = AffineExpr::from_hir_expr(e).and_then(|e| e.substitute(sym_env))
            {
                let op = if *inclusive { RelOp::Le } else { RelOp::Lt };
                if let Some(c) = LinearConstraint::from_exprs(scrut_aff, op, &ea) {
                    cs_list.push(c);
                }
            }
            if !cs_list.is_empty() {
                pat_constraints.push(cs_list);
            }
        } else if let Some(pa) = AffineExpr::from_hir_expr(pat).and_then(|e| e.substitute(sym_env))
            && let Some(c) = LinearConstraint::from_exprs(scrut_aff, RelOp::Eq, &pa)
        {
            pat_constraints.push(vec![c]);
        }
    }

    if pat_constraints.is_empty() {
        return;
    }
    if pat_constraints.len() == 1 {
        for cs in disjuncts.iter_mut() {
            for c in &pat_constraints[0] {
                cs.push(c.clone());
            }
        }
        return;
    }
    if disjuncts.len() * pat_constraints.len() <= MAX_DISJUNCTS {
        let base = std::mem::take(disjuncts);
        for pcs in &pat_constraints {
            for b in &base {
                let mut next = b.clone();
                for c in pcs {
                    next.push(c.clone());
                }
                disjuncts.push(next);
            }
        }
        disjuncts.truncate(MAX_DISJUNCTS);
    }
}

struct ExtGlobalCollector<'a> {
    graph: &'a CodeGraph,
    file_id: usize,
    is_scripting: bool,
    named_ext_imports: HashSet<String>,
    all_ext_imports: HashSet<String>,
    out: Vec<String>,
}

impl<'a> ExtGlobalCollector<'a> {
    fn is_eligible(&self, name: &str, defined: &HashSet<String>) -> bool {
        if name.is_empty()
            || defined.contains(name)
            || axioms::is_receiver_ident(name)
            || axioms::parse_lang_literal_ident(name).is_some()
            || self.graph.resolve_fn(self.file_id, name).is_some()
            || self.graph.resolve_class(self.file_id, name).is_some()
            || !self.graph.workspace.definitions(name).is_empty()
        {
            return false;
        }
        self.all_ext_imports.contains(name) || self.is_scripting
    }

    fn record(&mut self, name: &str, defined: &HashSet<String>) {
        if self.out.len() >= MAX_EXT_GLOBALS {
            return;
        }
        if self.is_eligible(name, defined) && !self.out.iter().any(|s| s == name) {
            self.out.push(name.to_string());
        }
    }

    fn walk_stmts(
        &mut self,
        file_id: usize,
        stmts: &[HirStmt],
        defined: &mut HashSet<String>,
        call_depth: usize,
        ast_depth: usize,
    ) {
        if ast_depth >= MAX_AST_WALK_DEPTH || self.out.len() >= MAX_EXT_GLOBALS {
            return;
        }
        for stmt in stmts {
            if self.out.len() >= MAX_EXT_GLOBALS {
                break;
            }
            match stmt {
                HirStmt::VarDecl { target, init, .. } => {
                    if let Some(e) = init {
                        self.walk_expr(file_id, e, defined, true, call_depth, ast_depth + 1);
                    }
                    collect_target_defs(target, defined);
                }
                HirStmt::Assign { target, value, .. } => {
                    self.walk_expr(file_id, value, defined, true, call_depth, ast_depth + 1);
                    self.walk_assign_target_exprs(file_id, target, defined, call_depth, ast_depth);
                    if let HirTarget::Ident(v) = target {
                        defined.insert(v.clone());
                    }
                }
                HirStmt::Expr { expr, .. } => {
                    self.walk_expr(file_id, expr, defined, false, call_depth, ast_depth + 1);
                    if let HirExpr::AssignExpr {
                        target: HirTarget::Ident(v),
                        ..
                    } = expr
                    {
                        defined.insert(v.clone());
                    }
                }
                HirStmt::Return { value: Some(e), .. }
                | HirStmt::Throw { value: Some(e), .. }
                | HirStmt::Spawn { expr: e, .. } => {
                    self.walk_expr(file_id, e, defined, true, call_depth, ast_depth + 1);
                }
                HirStmt::If {
                    cond,
                    then_body,
                    else_body,
                    ..
                } => {
                    self.walk_expr(file_id, cond, defined, true, call_depth, ast_depth + 1);
                    let mut then_def = defined.clone();
                    self.walk_stmts(file_id, then_body, &mut then_def, call_depth, ast_depth + 1);
                    let mut else_def = defined.clone();
                    self.walk_stmts(file_id, else_body, &mut else_def, call_depth, ast_depth + 1);
                }
                HirStmt::Switch {
                    scrutinee,
                    arms,
                    default,
                    ..
                } => {
                    self.walk_expr(file_id, scrutinee, defined, true, call_depth, ast_depth + 1);
                    for arm in arms {
                        let mut arm_def = defined.clone();
                        self.walk_stmts(
                            file_id,
                            &arm.body,
                            &mut arm_def,
                            call_depth,
                            ast_depth + 1,
                        );
                    }
                    let mut def_def = defined.clone();
                    self.walk_stmts(file_id, default, &mut def_def, call_depth, ast_depth + 1);
                }
                HirStmt::Loop {
                    init,
                    cond,
                    update,
                    iter_var,
                    iter_expr,
                    body,
                    ..
                } => {
                    let mut loop_def = defined.clone();
                    if let Some(i) = init {
                        self.walk_stmts(
                            file_id,
                            std::slice::from_ref(i.as_ref()),
                            &mut loop_def,
                            call_depth,
                            ast_depth + 1,
                        );
                    }
                    if let Some(ie) = iter_expr {
                        self.walk_expr(file_id, ie, &mut loop_def, true, call_depth, ast_depth + 1);
                    }
                    if let Some(c) = cond {
                        self.walk_expr(file_id, c, &mut loop_def, true, call_depth, ast_depth + 1);
                    }
                    if let Some(iv) = iter_var {
                        collect_target_defs(iv, &mut loop_def);
                    }
                    self.walk_stmts(file_id, body, &mut loop_def, call_depth, ast_depth + 1);
                    if let Some(u) = update {
                        self.walk_stmts(
                            file_id,
                            std::slice::from_ref(u.as_ref()),
                            &mut loop_def,
                            call_depth,
                            ast_depth + 1,
                        );
                    }
                }
                HirStmt::Try {
                    resources,
                    body,
                    catches,
                    finally,
                    ..
                } => {
                    self.walk_stmts(file_id, resources, defined, call_depth, ast_depth + 1);
                    self.walk_stmts(file_id, body, defined, call_depth, ast_depth + 1);
                    for c in catches {
                        let mut catch_def = defined.clone();
                        if let Some(var) = &c.var_name {
                            catch_def.insert(var.clone());
                        }
                        self.walk_stmts(
                            file_id,
                            &c.body,
                            &mut catch_def,
                            call_depth,
                            ast_depth + 1,
                        );
                    }
                    self.walk_stmts(file_id, finally, defined, call_depth, ast_depth + 1);
                }
                HirStmt::ScopedResource {
                    resources, body, ..
                } => {
                    self.walk_stmts(file_id, resources, defined, call_depth, ast_depth + 1);
                    self.walk_stmts(file_id, body, defined, call_depth, ast_depth + 1);
                }
                HirStmt::Defer { body, .. } | HirStmt::Block { stmts: body, .. } => {
                    self.walk_stmts(file_id, body, defined, call_depth, ast_depth + 1);
                }
                HirStmt::Label {
                    stmt: Some(inner), ..
                } => {
                    self.walk_stmts(
                        file_id,
                        std::slice::from_ref(inner.as_ref()),
                        defined,
                        call_depth,
                        ast_depth + 1,
                    );
                }
                HirStmt::LocalFn(f) => {
                    defined.insert(f.name.clone());
                }
                HirStmt::Return { value: None, .. }
                | HirStmt::Throw { value: None, .. }
                | HirStmt::Label { stmt: None, .. }
                | HirStmt::Goto { .. }
                | HirStmt::Break { .. }
                | HirStmt::Continue { .. } => {}
            }
        }
    }

    fn walk_assign_target_exprs(
        &mut self,
        file_id: usize,
        target: &HirTarget,
        defined: &mut HashSet<String>,
        call_depth: usize,
        ast_depth: usize,
    ) {
        match target {
            HirTarget::Field { base, .. } => {
                self.walk_expr(file_id, base, defined, true, call_depth, ast_depth + 1);
            }
            HirTarget::Index { base, index } => {
                self.walk_expr(file_id, base, defined, true, call_depth, ast_depth + 1);
                self.walk_expr(file_id, index, defined, true, call_depth, ast_depth + 1);
            }
            HirTarget::Ident(_) | HirTarget::Destructure(_) | HirTarget::Wildcard => {}
        }
    }

    fn walk_expr(
        &mut self,
        file_id: usize,
        expr: &HirExpr,
        defined: &mut HashSet<String>,
        in_value_pos: bool,
        call_depth: usize,
        ast_depth: usize,
    ) {
        if ast_depth >= MAX_AST_WALK_DEPTH || self.out.len() >= MAX_EXT_GLOBALS {
            return;
        }
        match expr {
            HirExpr::Ident { name, .. } => {
                if in_value_pos && self.named_ext_imports.contains(name) {
                    self.record(name, defined);
                }
            }
            HirExpr::Index { base, index, .. } => {
                if let Some(root) = root_chain_ident(base) {
                    self.record(root, defined);
                }
                self.walk_expr(file_id, base, defined, true, call_depth, ast_depth + 1);
                self.walk_expr(file_id, index, defined, true, call_depth, ast_depth + 1);
            }
            HirExpr::Field { base, .. } => {
                // Non-call field access (e.g. `request.data`, `request.cookies`) always
                // reads from an external object rather than invoking a utility module function.
                if in_value_pos && let Some(root) = root_chain_ident(base) {
                    self.record(root, defined);
                }
                self.walk_expr(
                    file_id,
                    base,
                    defined,
                    in_value_pos,
                    call_depth,
                    ast_depth + 1,
                );
            }
            HirExpr::Call {
                callee,
                args,
                is_new,
                ..
            } => {
                for a in args {
                    self.walk_expr(file_id, &a.value, defined, true, call_depth, ast_depth + 1);
                }
                if let HirExpr::Field { base, .. } = callee.as_ref() {
                    let chained =
                        matches!(base.as_ref(), HirExpr::Field { .. } | HirExpr::Index { .. });
                    let lit_args = args.iter().all(|a| is_literal_like(&a.value));
                    if in_value_pos
                        && let Some(root) = root_chain_ident(base)
                        && ((lit_args && (self.named_ext_imports.contains(root) || chained))
                            || (chained && self.named_ext_imports.contains(root)))
                    {
                        self.record(root, defined);
                    }
                    // Also inspect sub-expressions inside indexed receivers (e.g. `objs[k].m()`).
                    if chained {
                        self.walk_expr(file_id, base, defined, false, call_depth, ast_depth + 1);
                    }
                } else if !*is_new
                    && call_depth < 1
                    && let HirExpr::Ident { name, .. } = callee.as_ref()
                    && let Some((cfid, cfn)) = self.graph.resolve_fn(file_id, name)
                {
                    let mut callee_def: HashSet<String> =
                        cfn.params.iter().map(|p| p.name.clone()).collect();
                    if let Some(cgf) = self.graph.files.get(cfid) {
                        for (cname, _) in &cgf.hir.consts {
                            callee_def.insert(cname.clone());
                        }
                    }
                    self.walk_stmts(
                        cfid,
                        &cfn.body,
                        &mut callee_def,
                        call_depth + 1,
                        ast_depth + 1,
                    );
                }
            }
            HirExpr::Binary { left, right, .. } => {
                self.walk_expr(file_id, left, defined, true, call_depth, ast_depth + 1);
                self.walk_expr(file_id, right, defined, true, call_depth, ast_depth + 1);
            }
            HirExpr::Unary { operand, .. }
            | HirExpr::Cast { expr: operand, .. }
            | HirExpr::Deref { expr: operand, .. }
            | HirExpr::AddressOf { expr: operand, .. }
            | HirExpr::Await { expr: operand, .. }
            | HirExpr::Delete { expr: operand, .. } => {
                self.walk_expr(file_id, operand, defined, true, call_depth, ast_depth + 1);
            }
            HirExpr::Slice {
                base,
                start,
                end,
                step,
                ..
            } => {
                if let Some(root) = root_chain_ident(base) {
                    self.record(root, defined);
                }
                self.walk_expr(file_id, base, defined, true, call_depth, ast_depth + 1);
                if let Some(s) = start {
                    self.walk_expr(file_id, s, defined, true, call_depth, ast_depth + 1);
                }
                if let Some(e) = end {
                    self.walk_expr(file_id, e, defined, true, call_depth, ast_depth + 1);
                }
                if let Some(st) = step {
                    self.walk_expr(file_id, st, defined, true, call_depth, ast_depth + 1);
                }
            }
            HirExpr::Range { start, end, .. } => {
                if let Some(s) = start {
                    self.walk_expr(file_id, s, defined, true, call_depth, ast_depth + 1);
                }
                if let Some(e) = end {
                    self.walk_expr(file_id, e, defined, true, call_depth, ast_depth + 1);
                }
            }
            HirExpr::Ternary {
                cond,
                then_expr,
                else_expr,
                ..
            } => {
                self.walk_expr(file_id, cond, defined, true, call_depth, ast_depth + 1);
                self.walk_expr(file_id, then_expr, defined, true, call_depth, ast_depth + 1);
                self.walk_expr(file_id, else_expr, defined, true, call_depth, ast_depth + 1);
            }
            HirExpr::Template { parts, .. } => {
                for p in parts {
                    if let HirTemplatePart::Expr(e) = p {
                        self.walk_expr(file_id, e, defined, true, call_depth, ast_depth + 1);
                    }
                }
            }
            HirExpr::Comma { exprs, .. }
            | HirExpr::List {
                elements: exprs, ..
            } => {
                for e in exprs {
                    self.walk_expr(file_id, e, defined, true, call_depth, ast_depth + 1);
                }
            }
            HirExpr::Map { entries, .. } => {
                for (k, v) in entries {
                    if let Some(ke) = k {
                        self.walk_expr(file_id, ke, defined, true, call_depth, ast_depth + 1);
                    }
                    self.walk_expr(file_id, v, defined, true, call_depth, ast_depth + 1);
                }
            }
            HirExpr::AssignExpr { target, value, .. } => {
                self.walk_expr(file_id, value, defined, true, call_depth, ast_depth + 1);
                self.walk_assign_target_exprs(file_id, target, defined, call_depth, ast_depth);
            }
            HirExpr::Lit { .. }
            | HirExpr::SizeOf { .. }
            | HirExpr::Closure { .. }
            | HirExpr::Raw { .. } => {}
        }
    }
}

fn collect_external_globals(
    graph: &CodeGraph,
    file_id: usize,
    params: &[String],
    stmts: &[HirStmt],
) -> Vec<String> {
    let Some(gf) = graph.files.get(file_id) else {
        return Vec::new();
    };
    if matches!(gf.language, "c" | "cpp") {
        return Vec::new();
    }

    let is_scripting = matches!(
        gf.language,
        "php" | "php_only" | "python" | "javascript" | "typescript" | "ruby"
    );

    let mut named_ext_imports: HashSet<String> = HashSet::new();
    let mut all_ext_imports: HashSet<String> = HashSet::new();
    let mut internal_import_mods: HashSet<&str> = HashSet::new();

    if let Some(ir_file) = graph.workspace.files.get(file_id) {
        let ext_ids = graph.workspace.external_imports(ir_file.file);
        for imp in &ir_file.imports {
            if ext_ids.contains(&imp.id) {
                for imported in &imp.names {
                    let local = imported.alias.as_deref().unwrap_or(imported.name.as_str());
                    if !imported.is_wildcard && !local.is_empty() {
                        named_ext_imports.insert(local.to_string());
                        all_ext_imports.insert(local.to_string());
                    }
                }
                if imp.names.is_empty()
                    && let Some(head) = imp.module.split(['.', '/', ':']).next()
                    && !head.is_empty()
                {
                    all_ext_imports.insert(head.to_string());
                }
            } else {
                internal_import_mods.insert(imp.module.as_str());
            }
        }
    }

    for imp in &gf.hir.imports {
        if internal_import_mods.contains(imp.module.as_str()) {
            continue;
        }
        for (orig, alias) in &imp.names {
            let local = alias.as_deref().unwrap_or(orig.as_str());
            if !local.is_empty() && local != "*" && graph.workspace.definitions(local).is_empty() {
                named_ext_imports.insert(local.to_string());
                all_ext_imports.insert(local.to_string());
            }
        }
        if imp.names.is_empty()
            && let Some(head) = imp.module.split(['.', '/', ':']).next()
            && !head.is_empty()
            && graph.workspace.definitions(head).is_empty()
        {
            all_ext_imports.insert(head.to_string());
        }
    }

    if !is_scripting && all_ext_imports.is_empty() {
        return Vec::new();
    }

    let mut defined: HashSet<String> = params.iter().cloned().collect();
    for (cname, _) in &gf.hir.consts {
        defined.insert(cname.clone());
    }

    let mut collector = ExtGlobalCollector {
        graph,
        file_id,
        is_scripting,
        named_ext_imports,
        all_ext_imports,
        out: Vec::with_capacity(MAX_EXT_GLOBALS),
    };
    collector.walk_stmts(file_id, stmts, &mut defined, 0, 0);
    collector.out
}

fn collect_target_defs(target: &HirTarget, defined: &mut HashSet<String>) {
    match target {
        HirTarget::Ident(v) => {
            defined.insert(v.clone());
        }
        HirTarget::Destructure(items) => {
            for item in items {
                collect_target_defs(item, defined);
            }
        }
        HirTarget::Field { .. } | HirTarget::Index { .. } | HirTarget::Wildcard => {}
    }
}

fn root_chain_ident(expr: &HirExpr) -> Option<&str> {
    let mut cur = expr;
    for _ in 0..MAX_AST_WALK_DEPTH {
        match cur {
            HirExpr::Ident { name, .. } => return Some(name.as_str()),
            HirExpr::Field { base, .. }
            | HirExpr::Index { base, .. }
            | HirExpr::Slice { base, .. }
            | HirExpr::Cast { expr: base, .. } => cur = base,
            _ => return None,
        }
    }
    None
}

fn is_literal_like(expr: &HirExpr) -> bool {
    match expr {
        HirExpr::Lit { .. } => true,
        HirExpr::Unary {
            op: UnaryOp::Neg | UnaryOp::Plus,
            operand,
            ..
        }
        | HirExpr::Cast { expr: operand, .. } => is_literal_like(operand),
        HirExpr::Ident { name, .. } => axioms::parse_lang_literal_ident(name).is_some(),
        _ => false,
    }
}
