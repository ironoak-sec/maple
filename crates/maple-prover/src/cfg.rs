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
    AssignOp, BinOp, HirExpr, HirLiteral, HirStmt, HirTarget, HirTemplatePart, Span, UnaryOp,
    classify_type, parse_c_fixed_array_len, parse_type,
};
use maple_core::CodeGraph;
use maple_core::axioms::{self, LangLitToken};
use maple_core::preproc::PpConstraint;

const MAX_AST_WALK_DEPTH: usize = 64;
const MAX_CFG_BLOCKS: usize = 4_096;
const MAX_SLICE_VISITS: usize = 128;
const MAX_SLICE_PATHS: usize = 8;
const MAX_HINTS_PER_VAR: usize = 6;
const MAX_ALIAS_HOPS: usize = 8;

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

/// Normalized post-HIR control-flow graph for a single entry body.
#[derive(Clone, Debug)]
pub struct ProverCfg {
    pub blocks: Vec<BasicBlock>,
    pub reachable: Vec<bool>,
    pub sites: Vec<HazardSite>,
    pub alloc_count: usize,
    pub array_caps: Vec<usize>,
    pub has_uninit_decl: bool,
    dist_from_entry: Vec<u32>,
}

impl ProverCfg {
    /// Lowers `stmts` (from `file_id` in `graph`) into a [`ProverCfg`], computing
    /// reachability from entry `BlockId(0)` and pruning dead hazard sites.
    pub fn build(graph: &CodeGraph, file_id: usize, stmts: &[HirStmt]) -> Self {
        let mut b = CfgBuilder::new(graph, file_id);
        let entry = BlockId(0);
        let end = b.lower_stmts(stmts, Some(entry), 0);
        if let Some(end_bb) = end {
            b.terminate(end_bb, Terminator::Return);
        }
        b.finish()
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

        let paths = self.collect_backward_paths(target_bb);
        for path in &paths {
            self.extract_hints_along_path(path, &mut hints);
        }
        hints
    }

    fn collect_backward_paths(&self, target_bb: BlockId) -> Vec<Vec<BlockId>> {
        let mut paths = Vec::new();
        let mut in_path = vec![false; self.blocks.len()];
        let mut cur_path = Vec::with_capacity(16);
        let mut visits = 0usize;

        in_path[target_bb.0] = true;
        cur_path.push(target_bb);
        self.dfs_backward(
            target_bb,
            &mut in_path,
            &mut cur_path,
            &mut visits,
            &mut paths,
        );
        paths
    }

    fn dfs_backward(
        &self,
        cur: BlockId,
        in_path: &mut [bool],
        cur_path: &mut Vec<BlockId>,
        visits: &mut usize,
        paths: &mut Vec<Vec<BlockId>>,
    ) {
        if *visits >= MAX_SLICE_VISITS || paths.len() >= MAX_SLICE_PATHS {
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
                break;
            }
            in_path[pred.0] = true;
            cur_path.push(pred);
            self.dfs_backward(pred, in_path, cur_path, visits, paths);
            cur_path.pop();
            in_path[pred.0] = false;
        }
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
        if !self.capped {
            self.blocks[bb.0].defs.push((var, rhs));
        }
    }

    fn push_site(&mut self, bb: BlockId, line: u32, kind: HazardKind) {
        self.sites.push(HazardSite { bb, line, kind });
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
                    let rhs = if *op == AssignOp::Assign {
                        classify_def_rhs(value)
                    } else {
                        DefRhs::Other
                    };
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
                    let rhs = if op == AssignOp::Assign {
                        classify_def_rhs(value)
                    } else {
                        DefRhs::Other
                    };
                    self.record_def(bb, var.clone(), rhs);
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
                }
                if matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul) {
                    self.push_site(bb, line, HazardKind::Arith);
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
                    self.collect_callee_stmts(cfid, &cfn.body, bb, call_depth + 1, ast_depth + 1);
                } else if call_depth < 2
                    && is_method
                    && let Some((cfid, _, cm)) = self.graph.resolve_method(file_id, None, leaf)
                {
                    self.collect_callee_stmts(cfid, &cm.body, bb, call_depth + 1, ast_depth + 1);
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

    fn finish(mut self) -> ProverCfg {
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
        for (idx, &is_reach) in reachable.iter().enumerate() {
            if is_reach {
                alloc_count += self.block_allocs[idx];
                array_caps.extend_from_slice(&self.block_caps[idx]);
                has_uninit_decl |= self.block_uninit[idx];
            }
        }

        let sites: Vec<HazardSite> = self
            .sites
            .into_iter()
            .filter(|s| reachable.get(s.bb.0).copied().unwrap_or(false))
            .collect();

        ProverCfg {
            blocks: self.blocks,
            reachable,
            sites,
            alloc_count,
            array_caps,
            has_uninit_decl,
            dist_from_entry,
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
        } => extract_int_lit(operand)
            .and_then(i128::checked_neg)
            .map_or(DefRhs::Other, DefRhs::LitInt),
        HirExpr::Unary {
            op: UnaryOp::Plus,
            operand,
            ..
        } => extract_int_lit(operand).map_or(DefRhs::Other, DefRhs::LitInt),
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
