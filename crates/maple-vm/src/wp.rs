//! **Phase A — Backward-Demand Weakest-Precondition (WP) Slicing & Bidirectional SMT Verifier**.
//!
//! Zero third-party dependencies, `#![forbid(unsafe_code)]`, strictly bounded symbolic
//! path exploration over [`ironoak_hir`] coupled directly with [`crate::smt`].
//!
//! Produces two formally grounded outputs per analyzed unit ([`WpOutcome`]):
//! 1. **`replay_plans` (SAT Witness Synthesis)**:
//!    Synthesizes concrete [`WorldPlan`] overrides for Forward Maple-MVM replay when a
//!    feasible multi-branch path admits either:
//!    - a **Zero-FP Must-Fault** or **source-controllable fault** (`Div`/`Mod` by zero,
//!      `Index` out of bounds, `Deref`/`Field` on NULL), or
//!    - a **multi-branch guarded injection sink** (pinning all guard variables from the
//!      verified SMT model while leaving the sink-bound tainted variable free for
//!      Forward MVM Differential Noninterference probes).
//! 2. **`refuted_safe` (Formal UNSAT Refutation)**:
//!    Strictly sound — emitted **only** when `complete_exploration == true` (no budget cap
//!    exhaustion and no unmodeled mutation uncertainty affecting the site):
//!    - **Rule 1 (Dead/Unreachable Site)**: 0 feasible paths reach the AST site.
//!    - **Rule 2 (Correlated Untainted-Only Injection Sink)**: every feasible reaching path
//!      has a provably clean/constant sink argument with zero uncertainty.
//!    - **Rule 3 (Guarded Arithmetic / Bounds / Null Safety)**: every feasible reaching path
//!      proves the fault condition (`divisor == 0`, `idx < 0 || idx >= cap`, `IsNull(ptr)`)
//!      mathematically `SmtResult::Unsat`.

use std::collections::{BTreeSet, HashMap, HashSet};

use ironoak_hir::{
    AssignOp, BinOp, HirArg, HirExpr, HirFn, HirLiteral, HirStmt, HirTarget, HirTemplatePart, Span,
    UnaryOp,
};

use crate::oracle::SinkGrammar;
use crate::smt::{self, CmpOp, LinearExpr, SmtAtom, SmtModel, SmtResult, SmtVar};
use crate::solver::{NumericStrategy, WorldPlan};
use crate::stdlib::{
    is_external_source_call, is_source_ident_or_base, lookup_sink_spec, numeric_parse_target,
};
use crate::value::NumType;
use crate::vm::{
    FileIndex, RunUnit, canonical_expr_key, collect_assigned_and_macro_args,
    eval_well_known_static_field, exact_primitive_sizeof, extract_callee_info,
    extract_sizeof_factor, is_route_handler, is_source_field, parse_stack_array_decl,
};

/// Maximum concurrent symbolic paths explored per unit.
pub const MAX_WP_PATHS: usize = 24;
/// Maximum control-flow nesting depth explored per unit.
pub const MAX_WP_DEPTH: usize = 16;
/// Maximum symbolic statements executed across all paths in a unit.
pub const MAX_WP_STMTS: usize = 512;
/// Maximum SMT atoms accumulated along any single path.
pub const MAX_WP_ATOMS: usize = 48;
/// Maximum SAT witness replay plans synthesized per unit.
pub const MAX_REPLAY_PLANS: usize = 8;
/// Maximum expression recursion depth (prevents stack overflow on adversarial ASTs).
const MAX_WP_EXPR_DEPTH: usize = 48;

/// Bidirectional WP + SMT verification outcome for a single function or top-level unit.
#[derive(Clone, Debug, Default)]
pub struct WpOutcome {
    /// Concrete [`WorldPlan`] seeds synthesized from SAT multi-branch witnesses for
    /// Forward Maple-MVM replay.
    pub replay_plans: Vec<WorldPlan>,
    /// Formally UNSAT-refuted `(rule_id, (start, end))` sites (strictly sound — only emitted
    /// when `complete_exploration == true` and every offending path was proved `SmtResult::Unsat`).
    pub refuted_safe: Vec<(u32, (u32, u32))>,
}

/// Symbolic string value along an explored path.
#[derive(Clone, Debug)]
enum StrSym {
    Const(String),
    Sym { var: SmtVar, tainted: bool },
}

/// Symbolic pointer/reference nullability along an explored path.
#[derive(Clone, Debug)]
enum NullSym {
    Null,
    NonNull,
    Sym(SmtVar),
}

/// Taint precision classification for a sink argument expression along one feasible path.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
enum TaintStatus {
    /// Provably composed solely of concrete literals / compile-time constants / locally
    /// assigned clean values with zero unmodeled mutation uncertainty.
    ProvablyClean,
    /// Derived from an explicit external source or route-handler input.
    Tainted,
    /// Depends on an unmodeled source (non-route function parameter, unknown global/field,
    /// unknown call return, or loop/try-mutated variable). Never falsely refuted!
    Uncertain,
}

impl TaintStatus {
    #[inline]
    fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::Tainted, _) | (_, Self::Tainted) => Self::Tainted,
            (Self::Uncertain, _) | (_, Self::Uncertain) => Self::Uncertain,
            (Self::ProvablyClean, Self::ProvablyClean) => Self::ProvablyClean,
        }
    }
}

/// Control-flow termination status for a symbolic path.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
enum FlowTerm {
    Active,
    Break,
    Continue,
    Exit,
}

/// Per-path symbolic execution state.
#[derive(Clone, Debug)]
struct WpState {
    path_conds: Vec<SmtAtom>,
    env_lin: HashMap<String, LinearExpr>,
    env_str: HashMap<String, StrSym>,
    env_null: HashMap<String, NullSym>,
    env_buf_cap: HashMap<String, LinearExpr>,
    env_tainted: HashMap<String, bool>,
    env_uncertain: HashSet<String>,
    source_vars: HashSet<SmtVar>,
    env_alias: HashMap<String, SmtVar>,
    ptr_vars: HashSet<String>,
    /// Monotonic per-variable mutation version counter so opaque call predicates
    /// like `check(x)` never conflate before/after a mutation to `x`.
    var_versions: HashMap<String, u32>,
    term: FlowTerm,
}

impl WpState {
    fn new() -> Self {
        Self {
            path_conds: Vec::new(),
            env_lin: HashMap::new(),
            env_str: HashMap::new(),
            env_null: HashMap::new(),
            env_buf_cap: HashMap::new(),
            env_tainted: HashMap::new(),
            env_uncertain: HashSet::new(),
            source_vars: HashSet::new(),
            env_alias: HashMap::new(),
            ptr_vars: HashSet::new(),
            var_versions: HashMap::new(),
            term: FlowTerm::Active,
        }
    }

    #[inline]
    fn bump_version(&mut self, name: &str) {
        let e = self.var_versions.entry(name.to_string()).or_insert(0);
        *e = e.saturating_add(1);
    }

    /// Soundly havocs variable `name` when mutated by a loop, `try-catch`, `&var` out-param,
    /// or mutating method call.
    fn havoc_var(&mut self, name: &str, fresh_lin: SmtVar, fresh_str: SmtVar, fresh_null: SmtVar) {
        self.bump_version(name);
        self.env_lin
            .insert(name.to_string(), LinearExpr::from_var(fresh_lin));
        self.env_str.insert(
            name.to_string(),
            StrSym::Sym {
                var: fresh_str,
                tainted: false,
            },
        );
        self.env_null
            .insert(name.to_string(), NullSym::Sym(fresh_null.clone()));
        self.env_alias.insert(name.to_string(), fresh_null);
        self.env_buf_cap.remove(name);
        self.env_tainted.remove(name);
        self.env_uncertain.insert(name.to_string());
    }
}

/// Aggregated reachability and proof status for one AST site across all feasible paths.
#[derive(Clone, Debug)]
struct SiteStats {
    feasible_reaches: usize,
    all_untainted_and_certain: bool,
    all_fault_unsat: bool,
}

impl SiteStats {
    fn new() -> Self {
        Self {
            feasible_reaches: 0,
            all_untainted_and_certain: true,
            all_fault_unsat: true,
        }
    }
}

/// Pre-scan summary for fast-skipping and AST site discovery.
#[derive(Default)]
struct PrescanInfo {
    has_conditional: bool,
    has_fault_or_sink: bool,
    ptr_vars: HashSet<String>,
    ast_sites: BTreeSet<(u32, (u32, u32))>,
}

/// Main entrypoint: runs bounded WP slicing and bidirectional SMT verification on `unit`.
pub(crate) fn analyze_unit_wp(index: &FileIndex<'_>, unit: &RunUnit<'_>) -> WpOutcome {
    let (stmts, func_opt) = match unit {
        RunUnit::TopStmts(s) => (*s, None),
        RunUnit::Func(f) => (f.body.as_slice(), Some(*f)),
    };
    if stmts.is_empty() {
        return WpOutcome::default();
    }

    // Fast linear AST pre-scan: skip immediately when there is no fault/sink candidate
    // (or neither conditionals nor fault/sink candidates).
    let mut pre = PrescanInfo::default();
    if let Some(func) = func_opt {
        for p in &func.params {
            if p.ty.as_deref().is_some_and(|t| t.contains('*')) {
                pre.ptr_vars.insert(p.name.clone());
            }
        }
    }
    collect_prescan_ptrs(stmts, &mut pre.ptr_vars, 0);
    prescan_stmts(index, stmts, &mut pre, 0);

    if (!pre.has_conditional && !pre.has_fault_or_sink) || !pre.has_fault_or_sink {
        return WpOutcome::default();
    }

    let mut analyzer = WpAnalyzer::new(index, func_opt, pre.has_conditional, pre.ast_sites);
    let init_state = analyzer.build_initial_state(func_opt, &pre.ptr_vars);
    let _ = analyzer.exec_stmts(stmts, vec![init_state], 0);
    analyzer.finish()
}

struct WpAnalyzer<'a> {
    index: &'a FileIndex<'a>,
    lang: &'static str,
    is_route_handler: bool,
    has_conditional: bool,
    local_vars: HashSet<String>,
    complete_exploration: bool,
    stmts_executed: usize,
    fresh_counter: u32,
    ast_sites: BTreeSet<(u32, (u32, u32))>,
    site_stats: HashMap<(u32, (u32, u32)), SiteStats>,
    replay_plans: Vec<WorldPlan>,
    seen_replay_keys: HashSet<String>,
}

impl<'a> WpAnalyzer<'a> {
    fn new(
        index: &'a FileIndex<'a>,
        func_opt: Option<&HirFn>,
        has_conditional: bool,
        ast_sites: BTreeSet<(u32, (u32, u32))>,
    ) -> Self {
        let mut local_vars = HashSet::new();
        let route = if let Some(func) = func_opt {
            for p in &func.params {
                local_vars.insert(p.name.clone());
            }
            is_route_handler(func)
        } else {
            false
        };
        Self {
            index,
            lang: index.lang,
            is_route_handler: route,
            has_conditional,
            local_vars,
            complete_exploration: true,
            stmts_executed: 0,
            fresh_counter: 1,
            ast_sites,
            site_stats: HashMap::new(),
            replay_plans: Vec::new(),
            seen_replay_keys: HashSet::new(),
        }
    }

    fn fresh_var(&mut self, prefix: &str) -> SmtVar {
        let id = self.fresh_counter;
        self.fresh_counter = self.fresh_counter.saturating_add(1);
        SmtVar(format!("__wp_{prefix}_{id}"))
    }

    fn build_initial_state(&self, func_opt: Option<&HirFn>, ptr_vars: &HashSet<String>) -> WpState {
        let mut st = WpState::new();
        st.ptr_vars = ptr_vars.clone();

        // Seed language constants & immutable globals
        st.env_lin
            .insert("INT_MAX".into(), LinearExpr::from_const(i32::MAX as i128));
        st.env_lin
            .insert("INT_MIN".into(), LinearExpr::from_const(i32::MIN as i128));
        st.env_lin
            .insert("SHRT_MAX".into(), LinearExpr::from_const(i16::MAX as i128));
        st.env_lin
            .insert("SHRT_MIN".into(), LinearExpr::from_const(i16::MIN as i128));
        st.env_lin
            .insert("CHAR_MAX".into(), LinearExpr::from_const(i8::MAX as i128));
        st.env_lin
            .insert("CHAR_MIN".into(), LinearExpr::from_const(i8::MIN as i128));
        st.env_lin
            .insert("LLONG_MAX".into(), LinearExpr::from_const(i64::MAX as i128));
        st.env_lin
            .insert("LLONG_MIN".into(), LinearExpr::from_const(i64::MIN as i128));
        st.env_lin
            .insert("UINT_MAX".into(), LinearExpr::from_const(u32::MAX as i128));
        st.env_lin
            .insert("ULONG_MAX".into(), LinearExpr::from_const(u64::MAX as i128));
        st.env_lin.insert("true".into(), LinearExpr::from_const(1));
        st.env_lin.insert("false".into(), LinearExpr::from_const(0));
        st.env_null.insert("NULL".into(), NullSym::Null);
        st.env_null.insert("nullptr".into(), NullSym::Null);
        st.env_null.insert("null".into(), NullSym::Null);
        st.env_null.insert("None".into(), NullSym::Null);

        for (k, cv) in &self.index.immutable_globals {
            if let Some((n, _)) = cv.as_int() {
                st.env_lin.insert(k.clone(), LinearExpr::from_const(n));
                st.env_tainted.insert(k.clone(), false);
            } else if let Some(s) = cv.as_str() {
                st.env_str.insert(k.clone(), StrSym::Const(s.to_string()));
                st.env_tainted.insert(k.clone(), false);
            } else if matches!(cv.concrete, crate::value::Concrete::Null) {
                st.env_null.insert(k.clone(), NullSym::Null);
                st.env_tainted.insert(k.clone(), false);
            }
        }

        // Seed function parameters
        if let Some(func) = func_opt {
            for p in &func.params {
                let var = SmtVar(p.name.clone());
                let is_ptr =
                    p.ty.as_deref().is_some_and(|t| t.contains('*')) || ptr_vars.contains(&p.name);
                let parsed_num = p.ty.as_deref().and_then(|s| NumType::parse(s, self.lang));

                if is_ptr {
                    st.ptr_vars.insert(p.name.clone());
                    st.env_alias.insert(p.name.clone(), var.clone());
                    st.env_null
                        .insert(p.name.clone(), NullSym::Sym(var.clone()));
                    if self.is_route_handler {
                        st.source_vars.insert(var);
                        st.env_tainted.insert(p.name.clone(), true);
                    } else {
                        st.env_uncertain.insert(p.name.clone());
                    }
                } else if parsed_num.is_some() {
                    st.env_lin
                        .insert(p.name.clone(), LinearExpr::from_var(var.clone()));
                    if self.is_route_handler {
                        st.source_vars.insert(var);
                        st.env_tainted.insert(p.name.clone(), true);
                    } else {
                        st.env_uncertain.insert(p.name.clone());
                    }
                } else {
                    let tainted = self.is_route_handler;
                    st.env_str.insert(
                        p.name.clone(),
                        StrSym::Sym {
                            var: var.clone(),
                            tainted,
                        },
                    );
                    if p.ty.is_none() {
                        st.env_lin
                            .insert(p.name.clone(), LinearExpr::from_var(var.clone()));
                    }
                    st.env_alias.insert(p.name.clone(), var.clone());
                    st.env_null
                        .insert(p.name.clone(), NullSym::Sym(var.clone()));
                    if tainted {
                        st.source_vars.insert(var);
                        st.env_tainted.insert(p.name.clone(), true);
                    } else {
                        st.env_uncertain.insert(p.name.clone());
                    }
                }
            }
        }

        st
    }

    fn finish(self) -> WpOutcome {
        let mut refuted_safe = Vec::new();
        if self.complete_exploration {
            for &(rule_id, span) in &self.ast_sites {
                let stats = self.site_stats.get(&(rule_id, span));
                match stats {
                    // Rule 1: Dead/Unreachable Sink or Fault (0 feasible paths reached it).
                    None => {
                        refuted_safe.push((rule_id, span));
                    }
                    Some(st) if st.feasible_reaches == 0 => {
                        refuted_safe.push((rule_id, span));
                    }
                    Some(st) => {
                        // Rule 2: Correlated Untainted-Only Injection Sink (rules 1..=12).
                        // Only emit when conditional control flow was actually resolved by SMT!
                        if self.has_conditional
                            && matches!(rule_id, 1..=12)
                            && st.all_untainted_and_certain
                        {
                            refuted_safe.push((rule_id, span));
                        }
                        // Rule 3: Guarded Arithmetic / Bounds / Null Safety (rules 22, 26, 27, 28).
                        if matches!(rule_id, 22 | 26 | 27 | 28) && st.all_fault_unsat {
                            refuted_safe.push((rule_id, span));
                        }
                    }
                }
            }
        }

        WpOutcome {
            replay_plans: self.replay_plans,
            refuted_safe,
        }
    }

    // -------------------------------------------------------------------------
    // Statement Execution over Bounded Symbolic Path Sets
    // -------------------------------------------------------------------------

    fn exec_stmts(
        &mut self,
        stmts: &[HirStmt],
        mut paths: Vec<WpState>,
        depth: usize,
    ) -> Vec<WpState> {
        if depth > MAX_WP_DEPTH {
            self.complete_exploration = false;
            return Vec::new();
        }
        let mut exited: Vec<WpState> = Vec::new();
        for stmt in stmts {
            if paths.is_empty() {
                break;
            }
            let mut next_active = Vec::new();
            for st in paths {
                if st.term != FlowTerm::Active {
                    exited.push(st);
                    continue;
                }
                if self.stmts_executed >= MAX_WP_STMTS {
                    self.complete_exploration = false;
                    return Vec::new();
                }
                self.stmts_executed += 1;
                let produced = self.exec_stmt(stmt, st, depth);
                for out in produced {
                    if out.term != FlowTerm::Active {
                        exited.push(out);
                    } else if next_active.len() < MAX_WP_PATHS {
                        next_active.push(out);
                    } else {
                        self.complete_exploration = false;
                    }
                }
            }
            paths = next_active;
        }
        paths.extend(exited);
        paths
    }

    fn exec_stmt(&mut self, stmt: &HirStmt, mut st: WpState, depth: usize) -> Vec<WpState> {
        if depth > MAX_WP_DEPTH {
            self.complete_exploration = false;
            return Vec::new();
        }
        match stmt {
            HirStmt::VarDecl {
                target,
                ty,
                init,
                span,
                ..
            } => {
                if let HirTarget::Ident(name) = target {
                    self.local_vars.insert(name.clone());
                    if ty.as_deref().is_some_and(|t| t.contains('*')) {
                        st.ptr_vars.insert(name.clone());
                    }
                }
                // Handle stack array declarations `int buf[10]`
                let decl_array_cap = ty
                    .as_deref()
                    .and_then(|t| parse_stack_array_decl(t, self.index));

                if let Some(expr) = init {
                    let states = self.split_on_ternary_assign(
                        target,
                        AssignOp::Assign,
                        expr,
                        *span,
                        st,
                        depth,
                    );
                    if let (HirTarget::Ident(name), Some(cap)) = (target, decl_array_cap) {
                        return states
                            .into_iter()
                            .map(|mut s| {
                                s.env_buf_cap
                                    .insert(name.clone(), LinearExpr::from_const(cap));
                                s.env_null.insert(name.clone(), NullSym::NonNull);
                                s.ptr_vars.insert(name.clone());
                                let av = self.fresh_var(name);
                                s.env_alias.entry(name.clone()).or_insert(av);
                                s
                            })
                            .collect();
                    }
                    states
                } else {
                    if let HirTarget::Ident(name) = target {
                        st.bump_version(name);
                        if let Some(cap) = decl_array_cap {
                            st.env_buf_cap
                                .insert(name.clone(), LinearExpr::from_const(cap));
                            st.env_null.insert(name.clone(), NullSym::NonNull);
                            st.ptr_vars.insert(name.clone());
                            let av = self.fresh_var(name);
                            st.env_alias.insert(name.clone(), av);
                            st.env_tainted.insert(name.clone(), false);
                            st.env_uncertain.remove(name);
                        } else {
                            let fv = self.fresh_var(name);
                            st.env_lin
                                .insert(name.clone(), LinearExpr::from_var(fv.clone()));
                            st.env_null.insert(name.clone(), NullSym::Sym(fv.clone()));
                            st.env_alias.insert(name.clone(), fv);
                        }
                    }
                    vec![st]
                }
            }

            HirStmt::Assign {
                target,
                op,
                value,
                span,
            } => self.split_on_ternary_assign(target, *op, value, *span, st, depth),

            HirStmt::Expr { expr, .. } => {
                // Handle ternary expression statement or call with ternary argument
                let states = self.eval_expr_with_ternary_split(expr, st, depth);
                let mut out = Vec::with_capacity(states.len());
                for mut s in states {
                    self.visit_expr_effects(expr, &mut s, 0);
                    if is_terminating_call(expr) {
                        s.term = FlowTerm::Exit;
                    }
                    out.push(s);
                }
                out
            }

            HirStmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                self.visit_expr_effects(cond, &mut st, 0);
                let mut out = Vec::new();

                let then_states = self.refine_state_on_cond(&st, cond, true);
                if !then_states.is_empty() {
                    out.extend(self.exec_stmts(then_body, then_states, depth + 1));
                }

                let else_states = self.refine_state_on_cond(&st, cond, false);
                if !else_states.is_empty() {
                    out.extend(self.exec_stmts(else_body, else_states, depth + 1));
                }

                if out.len() > MAX_WP_PATHS {
                    self.complete_exploration = false;
                    out.truncate(MAX_WP_PATHS);
                }
                out
            }

            HirStmt::Switch {
                scrutinee,
                arms,
                default,
                ..
            } => {
                let scr = match scrutinee {
                    HirExpr::List { elements, .. } if elements.len() == 1 => &elements[0],
                    other => other,
                };
                self.visit_expr_effects(scr, &mut st, 0);

                let mut all_out = Vec::new();
                let mut prior_pats: Vec<&HirExpr> = Vec::new();

                for (arm_idx, arm) in arms.iter().enumerate() {
                    let mut arm_entry_states = Vec::new();
                    for pat in &arm.patterns {
                        let eq_expr = HirExpr::Binary {
                            op: BinOp::Eq,
                            left: Box::new(scr.clone()),
                            right: Box::new(pat.clone()),
                            span: arm.span,
                        };
                        let mut refined = self.refine_state_on_cond(&st, &eq_expr, true);
                        for prev in &prior_pats {
                            let ne_expr = HirExpr::Binary {
                                op: BinOp::Ne,
                                left: Box::new(scr.clone()),
                                right: Box::new((*prev).clone()),
                                span: arm.span,
                            };
                            let mut next_r = Vec::new();
                            for rs in refined {
                                next_r.extend(self.refine_state_on_cond(&rs, &ne_expr, true));
                            }
                            refined = next_r;
                            if refined.is_empty() {
                                break;
                            }
                        }
                        arm_entry_states.extend(refined);
                        prior_pats.push(pat);
                    }

                    if !arm_entry_states.is_empty() {
                        // Execute arm body + any fallthrough arms until break/exit
                        let mut cur = arm_entry_states;
                        for f_arm in &arms[arm_idx..] {
                            cur = self.exec_stmts(&f_arm.body, cur, depth + 1);
                            let mut falling = Vec::new();
                            for mut s in cur {
                                match s.term {
                                    FlowTerm::Break => {
                                        s.term = FlowTerm::Active;
                                        all_out.push(s);
                                    }
                                    FlowTerm::Active => {
                                        if f_arm.falls_through {
                                            falling.push(s);
                                        } else {
                                            all_out.push(s);
                                        }
                                    }
                                    other => {
                                        s.term = other;
                                        all_out.push(s);
                                    }
                                }
                            }
                            cur = falling;
                            if cur.is_empty() {
                                break;
                            }
                        }
                        if !cur.is_empty() {
                            // Fell through all arms into default
                            let def_res = self.exec_stmts(default, cur, depth + 1);
                            for mut s in def_res {
                                if s.term == FlowTerm::Break {
                                    s.term = FlowTerm::Active;
                                }
                                all_out.push(s);
                            }
                        }
                    }
                }

                // Default arm: scrutinee != every prior pattern
                let mut def_states = vec![st];
                for prev in &prior_pats {
                    let ne_expr = HirExpr::Binary {
                        op: BinOp::Ne,
                        left: Box::new(scr.clone()),
                        right: Box::new((*prev).clone()),
                        span: scr.span(),
                    };
                    let mut next_r = Vec::new();
                    for rs in def_states {
                        next_r.extend(self.refine_state_on_cond(&rs, &ne_expr, true));
                    }
                    def_states = next_r;
                    if def_states.is_empty() {
                        break;
                    }
                }
                if !def_states.is_empty() {
                    let def_res = self.exec_stmts(default, def_states, depth + 1);
                    for mut s in def_res {
                        if s.term == FlowTerm::Break {
                            s.term = FlowTerm::Active;
                        }
                        all_out.push(s);
                    }
                }

                if all_out.len() > MAX_WP_PATHS {
                    self.complete_exploration = false;
                    all_out.truncate(MAX_WP_PATHS);
                }
                all_out
            }

            HirStmt::Loop {
                init,
                cond,
                update,
                iter_var,
                iter_expr,
                body,
                is_do_while,
                ..
            } => {
                // 1. Run loop initializer if present
                let mut cur_states = if let Some(init_stmt) = init {
                    self.exec_stmt(init_stmt, st, depth + 1)
                } else {
                    vec![st]
                };

                // 1b. Exact ISO C/C++ semantics for single-execution `do { ... } while (0)`:
                // executes body exactly once; `break`/`continue` jump directly to loop exit.
                if *is_do_while && cond.as_ref().is_some_and(is_const_false_expr) {
                    let body_out = self.exec_stmts(body, cur_states, depth + 1);
                    let mut post = Vec::with_capacity(body_out.len());
                    for mut s in body_out {
                        if matches!(s.term, FlowTerm::Break | FlowTerm::Continue) {
                            s.term = FlowTerm::Active;
                        }
                        post.push(s);
                    }
                    if post.len() > MAX_WP_PATHS {
                        self.complete_exploration = false;
                        post.truncate(MAX_WP_PATHS);
                    }
                    return post;
                }

                // 2. Collect EVERY variable mutated anywhere inside the loop (assignments,
                //    index/field writes, `&var`, pointer/buffer call args, and mutating receivers).
                let mut mutated = HashSet::new();
                if let Some(u) = update {
                    collect_assigned_and_macro_args(std::slice::from_ref(u.as_ref()), &mut mutated);
                    collect_deep_mutated_vars(std::slice::from_ref(u.as_ref()), &mut mutated, 0);
                }
                if let Some(iv) = iter_var {
                    crate::vm::collect_target_names(iv, &mut mutated);
                }
                collect_assigned_and_macro_args(body, &mut mutated);
                collect_deep_mutated_vars(body, &mut mutated, 0);

                // Soundness guard: havoc all loop-mutated variables (and their pointer aliases!)
                // BEFORE entering the loop body AND for post-loop continuation so we NEVER
                // falsely over-constrain or refute any site depending on a loop-mutated variable!
                let mut post_states = Vec::new();
                for mut s in cur_states.drain(..) {
                    if s.term != FlowTerm::Active {
                        post_states.push(s);
                        continue;
                    }
                    if let Some(ie) = iter_expr {
                        self.visit_expr_effects(ie, &mut s, 0);
                    }
                    for v in &mutated {
                        self.havoc_var_and_aliases(v, &mut s);
                    }

                    // Explore loop body once (unless non-do-while cond is provably UNSAT even after havoc)
                    let enter_states = if !*is_do_while {
                        if let Some(c) = cond {
                            self.visit_expr_effects(c, &mut s, 0);
                            self.refine_state_on_cond(&s, c, true)
                        } else {
                            vec![s.clone()]
                        }
                    } else {
                        vec![s.clone()]
                    };

                    if !enter_states.is_empty() {
                        let body_out = self.exec_stmts(body, enter_states, depth + 1);
                        if let Some(u) = update {
                            for bs in body_out {
                                if bs.term == FlowTerm::Active || bs.term == FlowTerm::Continue {
                                    let mut cont_s = bs;
                                    cont_s.term = FlowTerm::Active;
                                    let _ = self.exec_stmt(u, cont_s, depth + 1);
                                }
                            }
                        }
                    }

                    // Post-loop state: always soundly retain havoced state so post-loop sites
                    // are NEVER falsely marked unreachable or over-constrained.
                    if let Some(c) = cond {
                        let exit_states = self.refine_state_on_cond(&s, c, false);
                        if !exit_states.is_empty() {
                            post_states.extend(exit_states);
                        } else {
                            // Even if exit condition looks UNSAT (e.g. `while (true) { if (...) break; }`),
                            // keep havoced state so code after loop is not falsely marked dead!
                            post_states.push(s);
                        }
                    } else {
                        post_states.push(s);
                    }
                }
                if post_states.len() > MAX_WP_PATHS {
                    self.complete_exploration = false;
                    post_states.truncate(MAX_WP_PATHS);
                }
                post_states
            }

            HirStmt::Try {
                body,
                catches,
                finally,
                ..
            } => {
                // Collect variables mutated inside `try` or any `catch` block
                let mut mutated = HashSet::new();
                collect_assigned_and_macro_args(body, &mut mutated);
                for c in catches {
                    collect_assigned_and_macro_args(&c.body, &mut mutated);
                }

                // Normal try execution
                let mut combined = self.exec_stmts(body, vec![st.clone()], depth + 1);

                // Sound exception edges: each catch can be entered at any point in `body`,
                // so havoc all `body`-mutated vars before running each catch handler.
                if !catches.is_empty() {
                    let mut body_mutated = HashSet::new();
                    collect_assigned_and_macro_args(body, &mut body_mutated);
                    let mut catch_base = st;
                    for v in &body_mutated {
                        let fl = self.fresh_var(v);
                        let fs = self.fresh_var(v);
                        let fnul = self.fresh_var(v);
                        catch_base.havoc_var(v, fl, fs, fnul);
                    }
                    for c in catches {
                        let mut cs = catch_base.clone();
                        if let Some(ref vn) = c.var_name {
                            let fv = self.fresh_var(vn);
                            cs.env_uncertain.insert(vn.clone());
                            cs.env_alias.insert(vn.clone(), fv.clone());
                            cs.env_null.insert(vn.clone(), NullSym::NonNull);
                        }
                        let catch_out = self.exec_stmts(&c.body, vec![cs], depth + 1);
                        combined.extend(catch_out);
                    }
                }

                // Convert caught throws to Active if catches exist
                if !catches.is_empty() {
                    for s in &mut combined {
                        if s.term == FlowTerm::Exit {
                            // Keep Return/Throw exits terminated; catch path was explored separately.
                        }
                    }
                }

                if combined.len() > MAX_WP_PATHS {
                    self.complete_exploration = false;
                    combined.truncate(MAX_WP_PATHS);
                }

                // Execute `finally` on all active paths
                if !finally.is_empty() {
                    self.exec_stmts(finally, combined, depth + 1)
                } else {
                    combined
                }
            }

            HirStmt::Return { value, .. } | HirStmt::Throw { value, .. } => {
                if let Some(e) = value {
                    let states = self.eval_expr_with_ternary_split(e, st, depth);
                    return states
                        .into_iter()
                        .map(|mut s| {
                            self.visit_expr_effects(e, &mut s, 0);
                            s.term = FlowTerm::Exit;
                            s
                        })
                        .collect();
                }
                st.term = FlowTerm::Exit;
                vec![st]
            }

            HirStmt::Break { .. } => {
                st.term = FlowTerm::Break;
                vec![st]
            }
            HirStmt::Continue { .. } => {
                st.term = FlowTerm::Continue;
                vec![st]
            }
            HirStmt::Block { stmts, .. } => self.exec_stmts(stmts, vec![st], depth + 1),
            HirStmt::LocalFn(_) => vec![st],
        }
    }

    /// Handles assignment/declaration RHS, splitting paths cleanly when RHS is a `Ternary`
    /// (`cond ? then_e : else_e`) and immediately pruning UNSAT arms!
    fn split_on_ternary_assign(
        &mut self,
        target: &HirTarget,
        op: AssignOp,
        value: &HirExpr,
        span: Span,
        mut st: WpState,
        depth: usize,
    ) -> Vec<WpState> {
        if let HirExpr::Ternary {
            cond,
            then_expr,
            else_expr,
            ..
        } = value
        {
            if depth >= MAX_WP_DEPTH {
                self.complete_exploration = false;
                return Vec::new();
            }
            self.visit_expr_effects(cond, &mut st, 0);
            let mut out = Vec::new();
            for ts in self.refine_state_on_cond(&st, cond, true) {
                out.extend(self.split_on_ternary_assign(
                    target,
                    op,
                    then_expr,
                    span,
                    ts,
                    depth + 1,
                ));
            }
            for fs in self.refine_state_on_cond(&st, cond, false) {
                out.extend(self.split_on_ternary_assign(
                    target,
                    op,
                    else_expr,
                    span,
                    fs,
                    depth + 1,
                ));
            }
            if out.len() > MAX_WP_PATHS {
                self.complete_exploration = false;
                out.truncate(MAX_WP_PATHS);
            }
            return out;
        }

        self.visit_expr_effects(value, &mut st, 0);
        self.apply_assign_target(target, op, value, span, &mut st);
        vec![st]
    }

    /// Splits a top-level expression if it is a `Ternary` (or directly passes a `Ternary`
    /// to a sink call, e.g. `stmt.execute(cond ? "safe" : param)`).
    fn eval_expr_with_ternary_split(
        &mut self,
        expr: &HirExpr,
        st: WpState,
        depth: usize,
    ) -> Vec<WpState> {
        if depth >= MAX_WP_DEPTH {
            return vec![st];
        }
        if let HirExpr::Ternary { cond, .. } = expr {
            let mut out = self.refine_state_on_cond(&st, cond, true);
            out.extend(self.refine_state_on_cond(&st, cond, false));
            return out;
        }
        vec![st]
    }

    fn apply_assign_target(
        &mut self,
        target: &HirTarget,
        op: AssignOp,
        value: &HirExpr,
        span: Span,
        st: &mut WpState,
    ) {
        match target {
            HirTarget::Ident(name) => {
                // C/C++ `*p = scalar` lowers to `Assign { target: Ident("p"), value: scalar }`.
                if op == AssignOp::Assign
                    && st.ptr_vars.contains(name)
                    && self.is_scalar_non_ptr_expr(value, st)
                {
                    let ptr_expr = HirExpr::Ident {
                        name: name.clone(),
                        span,
                    };
                    self.check_null_deref(&ptr_expr, span, st);
                    return;
                }

                // Compute new symbolic representations BEFORE mutating `st`
                let new_lin = self.compute_assigned_linear(name, op, value, st);
                let new_str = if op == AssignOp::Assign {
                    self.eval_str(value, st, 0)
                } else if matches!(op, AssignOp::ConcatAssign | AssignOp::AddAssign) {
                    let prev_str = st.env_str.get(name).cloned();
                    let rhs_str = self.eval_str(value, st, 0);
                    match (prev_str, rhs_str) {
                        (Some(StrSym::Const(a)), Some(StrSym::Const(b))) => {
                            let mut combined = a;
                            if combined.len() + b.len() <= 4096 {
                                combined.push_str(&b);
                            }
                            Some(StrSym::Const(combined))
                        }
                        _ => None,
                    }
                } else {
                    None
                };
                let new_null = if op == AssignOp::Assign {
                    self.eval_null_rhs(value, st)
                } else {
                    None
                };
                let new_cap = if op == AssignOp::Assign {
                    self.eval_alloc_cap(value, st)
                } else {
                    None
                };
                let mut rhs_sink_vars = HashSet::new();
                let mut rhs_taint = self.eval_taint_and_vars(value, st, &mut rhs_sink_vars, 0);
                if op != AssignOp::Assign {
                    let prev_taint = self.var_taint_status(name, st);
                    rhs_taint = prev_taint.join(rhs_taint);
                }

                st.bump_version(name);

                // Bind linear expression
                if let Some(lin) = new_lin {
                    st.env_lin.insert(name.clone(), lin);
                } else {
                    let fv = self.fresh_var(name);
                    st.env_lin.insert(name.clone(), LinearExpr::from_var(fv));
                }

                // Bind string expression
                if let Some(ss) = new_str {
                    if let StrSym::Sym { ref var, tainted } = ss
                        && tainted
                    {
                        st.source_vars.insert(var.clone());
                    }
                    st.env_str.insert(name.clone(), ss);
                } else {
                    let fv = self.fresh_var(name);
                    let tainted = rhs_taint == TaintStatus::Tainted;
                    if tainted {
                        // Preserve first source var if present so overrides stay linked
                        if let Some(sv) = rhs_sink_vars.iter().next() {
                            st.env_str.insert(
                                name.clone(),
                                StrSym::Sym {
                                    var: sv.clone(),
                                    tainted: true,
                                },
                            );
                        } else {
                            st.env_str.insert(
                                name.clone(),
                                StrSym::Sym {
                                    var: fv,
                                    tainted: true,
                                },
                            );
                        }
                    } else {
                        st.env_str.insert(
                            name.clone(),
                            StrSym::Sym {
                                var: fv,
                                tainted: false,
                            },
                        );
                    }
                }

                // Bind nullability & pointer/buffer aliasing
                if let Some(ns) = new_null {
                    if let NullSym::Sym(ref v) = ns {
                        st.env_alias.insert(name.clone(), v.clone());
                    }
                    st.env_null.insert(name.clone(), ns);
                } else {
                    st.env_null.remove(name);
                }
                if op == AssignOp::Assign
                    && let Some(rhs_root) = extract_ptr_root(value)
                    && rhs_root != *name
                {
                    let alias_id = if let Some(existing) = st.env_alias.get(&rhs_root).cloned() {
                        existing
                    } else {
                        let fv = self.fresh_var(&rhs_root);
                        st.env_alias.insert(rhs_root.clone(), fv.clone());
                        fv
                    };
                    st.env_alias.insert(name.clone(), alias_id);
                    if st.ptr_vars.contains(&rhs_root) || st.env_buf_cap.contains_key(&rhs_root) {
                        st.ptr_vars.insert(name.clone());
                    }
                }

                // Bind buffer capacity
                if let Some(cap) = new_cap {
                    st.env_buf_cap.insert(name.clone(), cap);
                } else {
                    st.env_buf_cap.remove(name);
                }

                // Bind taint & uncertainty
                match rhs_taint {
                    TaintStatus::ProvablyClean => {
                        st.env_tainted.insert(name.clone(), false);
                        st.env_uncertain.remove(name);
                    }
                    TaintStatus::Tainted => {
                        st.env_tainted.insert(name.clone(), true);
                        st.env_uncertain.remove(name);
                    }
                    TaintStatus::Uncertain => {
                        st.env_tainted.remove(name);
                        st.env_uncertain.insert(name.clone());
                    }
                }
            }

            HirTarget::Index { base, index } => {
                self.visit_expr_effects(base, st, 0);
                self.visit_expr_effects(index, st, 0);
                if !is_source_index_expr(self.lang, base, index) {
                    self.check_index_bounds(base, index, span, st);
                }
                // Writing into an array/buffer/map element (`data[i] = val`) mutates its
                // contents (preserve known static capacity & non-nullness of the buffer itself!).
                if let Some(root) = extract_ptr_root(base) {
                    self.havoc_contents_and_aliases(&root, st);
                }
            }

            HirTarget::Field { base, field } => {
                self.visit_expr_effects(base, st, 0);
                if !is_static_or_self_base(base) {
                    self.check_null_deref(base, span, st);
                }
                if field.eq_ignore_ascii_case("CommandText") {
                    self.check_injection_sink(SinkGrammar::Sql, value, span, st);
                }
                if let Some(root) = extract_ptr_root(base) {
                    self.havoc_contents_and_aliases(&root, st);
                }
            }

            HirTarget::Destructure(items) => {
                for t in items {
                    self.apply_assign_target(t, op, value, span, st);
                }
            }

            HirTarget::Wildcard => {}
        }
    }

    fn is_scalar_non_ptr_expr(&self, expr: &HirExpr, st: &WpState) -> bool {
        match expr {
            HirExpr::Lit {
                value: HirLiteral::Int(_) | HirLiteral::Float(_) | HirLiteral::Bool(_),
                ..
            } => true,
            HirExpr::Unary {
                op: UnaryOp::Neg | UnaryOp::Plus | UnaryOp::Not | UnaryOp::BitNot,
                operand,
                ..
            } => self.is_scalar_non_ptr_expr(operand, st),
            HirExpr::Binary {
                op: BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Mod,
                left,
                right,
                ..
            } => !self.is_ptr_like_expr(left, st) && !self.is_ptr_like_expr(right, st),
            _ => false,
        }
    }

    fn is_ptr_like_expr(&self, expr: &HirExpr, st: &WpState) -> bool {
        match expr {
            HirExpr::Lit {
                value: HirLiteral::Null,
                ..
            }
            | HirExpr::AddressOf { .. } => true,
            HirExpr::Ident { name, .. } => {
                matches!(name.as_str(), "NULL" | "nullptr" | "null")
                    || st.ptr_vars.contains(name)
                    || st.env_buf_cap.contains_key(name)
            }
            HirExpr::Cast {
                ty, expr: inner, ..
            } => ty.contains('*') || self.is_ptr_like_expr(inner, st),
            HirExpr::Call { callee, is_new, .. } => {
                if *is_new {
                    return true;
                }
                let (_, m, _) = extract_callee_info(callee);
                matches!(
                    m.to_ascii_lowercase().as_str(),
                    "malloc" | "calloc" | "realloc" | "alloca" | "_alloca"
                )
            }
            _ => false,
        }
    }

    fn compute_assigned_linear(
        &mut self,
        name: &str,
        op: AssignOp,
        value: &HirExpr,
        st: &mut WpState,
    ) -> Option<LinearExpr> {
        let rhs_lin = self.eval_linear_with_calls(value, st, 0);
        if op == AssignOp::Assign {
            return rhs_lin;
        }
        let prev = st.env_lin.get(name)?.clone();
        let r = rhs_lin?;
        match op {
            AssignOp::AddAssign => prev.add(&r),
            AssignOp::SubAssign => prev.sub(&r),
            AssignOp::MulAssign => {
                if r.terms.is_empty() {
                    prev.scale(r.constant)
                } else if prev.terms.is_empty() {
                    r.scale(prev.constant)
                } else {
                    None
                }
            }
            AssignOp::DivAssign => {
                if prev.terms.is_empty() && r.terms.is_empty() && r.constant != 0 {
                    prev.constant
                        .checked_div(r.constant)
                        .map(LinearExpr::from_const)
                } else {
                    None
                }
            }
            AssignOp::ModAssign => {
                if prev.terms.is_empty() && r.terms.is_empty() && r.constant != 0 {
                    prev.constant
                        .checked_rem(r.constant)
                        .map(LinearExpr::from_const)
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    // -------------------------------------------------------------------------
    // Expression Effects, Fault Checking & Sink Verification
    // -------------------------------------------------------------------------

    fn visit_expr_effects(&mut self, expr: &HirExpr, st: &mut WpState, depth: usize) {
        if depth >= MAX_WP_EXPR_DEPTH {
            self.complete_exploration = false;
            return;
        }
        match expr {
            HirExpr::Lit { .. } | HirExpr::Ident { .. } | HirExpr::Raw { .. } => {}

            HirExpr::Unary { operand, .. } | HirExpr::Cast { expr: operand, .. } => {
                self.visit_expr_effects(operand, st, depth + 1);
            }

            HirExpr::AddressOf { expr: inner, .. } => {
                self.visit_expr_effects(inner, st, depth + 1);
            }

            HirExpr::Deref { expr: inner, span } => {
                self.visit_expr_effects(inner, st, depth + 1);
                self.check_null_deref(inner, *span, st);
            }

            HirExpr::Field {
                base,
                optional,
                span,
                ..
            } => {
                self.visit_expr_effects(base, st, depth + 1);
                if !*optional && !is_static_or_self_base(base) {
                    self.check_null_deref(base, *span, st);
                }
            }

            HirExpr::Index {
                base,
                index,
                optional,
                span,
            } => {
                self.visit_expr_effects(base, st, depth + 1);
                self.visit_expr_effects(index, st, depth + 1);
                if !*optional && !is_source_index_expr(self.lang, base, index) {
                    self.check_index_bounds(base, index, *span, st);
                }
            }

            HirExpr::Binary {
                op,
                left,
                right,
                span,
            } => {
                self.visit_expr_effects(left, st, depth + 1);
                self.visit_expr_effects(right, st, depth + 1);
                if matches!(op, BinOp::Div | BinOp::Mod) {
                    self.check_div_zero(right, *span, st);
                }
            }

            HirExpr::Ternary {
                cond,
                then_expr,
                else_expr,
                ..
            } => {
                self.visit_expr_effects(cond, st, depth + 1);
                for mut ts in self.refine_state_on_cond(st, cond, true) {
                    self.visit_expr_effects(then_expr, &mut ts, depth + 1);
                }
                for mut fs in self.refine_state_on_cond(st, cond, false) {
                    self.visit_expr_effects(else_expr, &mut fs, depth + 1);
                }
            }

            HirExpr::Template { parts, .. } => {
                for p in parts {
                    if let HirTemplatePart::Expr(e) = p {
                        self.visit_expr_effects(e, st, depth + 1);
                    }
                }
            }

            HirExpr::List { elements, .. } => {
                for e in elements {
                    self.visit_expr_effects(e, st, depth + 1);
                }
            }

            HirExpr::Map { entries, .. } => {
                for (k, v) in entries {
                    if let Some(ke) = k {
                        self.visit_expr_effects(ke, st, depth + 1);
                    }
                    self.visit_expr_effects(v, st, depth + 1);
                }
            }

            HirExpr::AssignExpr {
                target,
                op,
                value,
                span,
            } => {
                self.visit_expr_effects(value, st, depth + 1);
                self.apply_assign_target(target, *op, value, *span, st);
            }

            HirExpr::Call {
                callee, args, span, ..
            } => {
                self.visit_call_effects(callee, args, *span, st, depth + 1);
            }

            HirExpr::Closure { .. } => {}
        }
    }

    fn visit_call_effects(
        &mut self,
        callee: &HirExpr,
        args: &[HirArg],
        span: Span,
        st: &mut WpState,
        depth: usize,
    ) {
        let (raw_full, raw_method, recv_expr) = extract_callee_info(callee);
        let resolved_method = self.index.resolve_define(&raw_method).to_string();
        let resolved_full = if resolved_method != raw_method && !raw_full.contains('.') {
            resolved_method.clone()
        } else {
            raw_full
        };
        let mlow = resolved_method.to_ascii_lowercase();

        if let Some(r) = recv_expr {
            self.visit_expr_effects(r, st, depth);
        }
        for a in args {
            self.visit_expr_effects(&a.value, st, depth);
        }

        // 1. Check sink boundary
        if let Some(sink_spec) =
            lookup_sink_spec(self.lang, &resolved_full, &resolved_method, args.len())
            && let Some(sink_arg) = args.get(sink_spec.arg_index)
        {
            let is_param_bound = sink_spec.allow_param_bind_second_arg
                && args.len() >= 2
                && args.first().is_some_and(|a0| {
                    let mut sv = HashSet::new();
                    self.eval_taint_and_vars(&a0.value, st, &mut sv, 0)
                        == TaintStatus::ProvablyClean
                });
            if !is_param_bound {
                self.check_injection_sink(sink_spec.grammar, &sink_arg.value, span, st);
                // Soundness guard for multi-arg sinks like `render_template_string(tpl, name=tainted)`
                // or `echo("prefix", $tainted)`: if any trailing argument is tainted or uncertain,
                // NEVER falsely certify the sink untainted-only!
                if !sink_spec.allow_param_bind_second_arg && args.len() > sink_spec.arg_index + 1 {
                    let mut extra_vars = HashSet::new();
                    let any_extra_unsafe = args[sink_spec.arg_index + 1..].iter().any(|a| {
                        self.eval_taint_and_vars(&a.value, st, &mut extra_vars, 0)
                            != TaintStatus::ProvablyClean
                    });
                    if any_extra_unsafe
                        && let Some(e) = self
                            .site_stats
                            .get_mut(&(sink_spec.grammar.rule_id(), (span.start, span.end)))
                    {
                        e.all_untainted_and_certain = false;
                    }
                }
                if sink_spec.grammar == SinkGrammar::HttpHeader
                    && let Some(StrSym::Const(hdr)) = self.eval_str(&sink_arg.value, st, 0)
                    && hdr
                        .trim_start()
                        .to_ascii_lowercase()
                        .starts_with("location:")
                {
                    self.check_injection_sink(SinkGrammar::UrlRedirect, &sink_arg.value, span, st);
                }
            } else {
                // Parameterized query with clean SQL template is provably clean
                let entry = self
                    .site_stats
                    .entry((sink_spec.grammar.rule_id(), (span.start, span.end)))
                    .or_insert_with(SiteStats::new);
                entry.feasible_reaches += 1;
            }
        }
        if matches!(
            mlow.as_str(),
            "snprintf" | "_snprintf" | "snwprintf" | "_snwprintf"
        ) && let Some(fmt_arg) = args.get(2)
        {
            self.check_injection_sink(SinkGrammar::FormatString, &fmt_arg.value, span, st);
        }

        // 2. C I/O out-buffer sources (`fgets`, `recv`, `read`, `scanf`)
        if let Some(src_kind) = is_external_source_call(self.lang, &resolved_full, &resolved_method)
            && (src_kind == "c-io-input" || matches!(mlow.as_str(), "fgets" | "fgetws" | "gets"))
        {
            let buf_arg_idx = match mlow.as_str() {
                "fgets" | "fgetws" | "gets" => Some(0),
                "recv" | "recvfrom" | "read" => Some(1),
                "scanf" | "wscanf" => Some(1),
                "fscanf" | "sscanf" | "fwscanf" => Some(2),
                _ => None,
            };
            if let Some(idx) = buf_arg_idx
                && let Some(arg) = args.get(idx)
                && let Some(vname) = extract_ptr_root(&arg.value)
            {
                let targets = collect_alias_group(&vname, st);
                let sv = SmtVar(resolved_full.clone());
                st.source_vars.insert(sv.clone());
                for tname in targets {
                    st.bump_version(&tname);
                    st.env_lin
                        .insert(tname.clone(), LinearExpr::from_var(sv.clone()));
                    st.env_str.insert(
                        tname.clone(),
                        StrSym::Sym {
                            var: sv.clone(),
                            tainted: true,
                        },
                    );
                    st.env_tainted.insert(tname.clone(), true);
                    st.env_uncertain.remove(&tname);
                }
            }
            return;
        }

        // 3. C# `TryParse(raw, out var)`
        if mlow == "tryparse"
            && numeric_parse_target(&resolved_full, &resolved_method).is_some()
            && let Some(arg1) = args.get(1)
            && let HirExpr::Ident { name, .. } = &arg1.value
        {
            let mut sv = HashSet::new();
            let t0 = args
                .first()
                .map(|a| self.eval_taint_and_vars(&a.value, st, &mut sv, 0))
                .unwrap_or(TaintStatus::Uncertain);
            let var = SmtVar(resolved_full.clone());
            st.bump_version(name);
            st.env_lin
                .insert(name.clone(), LinearExpr::from_var(var.clone()));
            if t0 == TaintStatus::Tainted {
                st.source_vars.insert(var);
                st.env_tainted.insert(name.clone(), true);
                st.env_uncertain.remove(name);
            } else {
                st.env_uncertain.insert(name.clone());
            }
            return;
        }

        // 4. Sound havoc for `&var` out-parameters AND pointer/buffer/mutable arguments passed
        //    to any non-pure call (e.g., `strcpy(data, ...)`, `strcat(data, ...)`, `badSource(data)`,
        //    `fgets(data + len, ...)`, `MultiByteToWideChar(..., data, ...)`), propagating across
        //    buffer alias classes (`char dataBuffer[100]; char *data = dataBuffer;`).
        let is_known_pure_fn = is_pure_readonly_method(&mlow)
            || lookup_sink_spec(self.lang, &resolved_full, &resolved_method, args.len()).is_some()
            || is_external_source_call(self.lang, &resolved_full, &resolved_method).is_some()
            || numeric_parse_target(&resolved_full, &resolved_method).is_some();
        for a in args {
            if let HirExpr::AddressOf { expr, .. } = &a.value
                && let Some(name) = extract_ptr_root(expr)
            {
                self.havoc_var_and_aliases(&name, st);
                continue;
            }
            if !is_known_pure_fn && let Some(name) = extract_ptr_root(&a.value) {
                let is_ptr_or_buf = st.ptr_vars.contains(&name)
                    || st.env_buf_cap.contains_key(&name)
                    || matches!(
                        a.value,
                        HirExpr::Binary {
                            op: BinOp::Add | BinOp::Sub,
                            ..
                        }
                    )
                    || (matches!(self.lang, "c" | "cpp") && st.env_str.contains_key(&name));
                if is_ptr_or_buf {
                    self.havoc_contents_and_aliases(&name, st);
                }
            }
        }

        // 5. Sound havoc for potentially mutating receiver calls (`sb.append(x)`, `list.add(x)`, etc.)
        if let Some(HirExpr::Ident { name, .. }) = recv_expr
            && !is_pure_readonly_method(&mlow)
        {
            let mut arg_tainted = false;
            let mut sink_vars = HashSet::new();
            for a in args {
                if self.eval_taint_and_vars(&a.value, st, &mut sink_vars, 0) == TaintStatus::Tainted
                {
                    arg_tainted = true;
                }
            }
            self.havoc_var_and_aliases(name, st);
            if arg_tainted {
                st.env_tainted.insert(name.clone(), true);
            }
        }

        // 6. Sound havoc for non-local mutable globals on unknown external/intra calls
        if !is_known_pure_fn {
            let globals_to_havoc: Vec<String> = st
                .env_lin
                .keys()
                .chain(st.env_str.keys())
                .filter(|k| {
                    !self.local_vars.contains(*k)
                        && !self.index.immutable_globals.contains_key(*k)
                        && !is_builtin_constant(k)
                })
                .cloned()
                .collect::<HashSet<_>>()
                .into_iter()
                .collect();
            for g in globals_to_havoc {
                let fl = self.fresh_var(&g);
                let fs = self.fresh_var(&g);
                let fnul = self.fresh_var(&g);
                st.havoc_var(&g, fl, fs, fnul);
            }
        }
    }

    // -------------------------------------------------------------------------
    // Fault & Sink Checks (UNSAT Refutation + SAT Witness Synthesis)
    // -------------------------------------------------------------------------

    fn check_div_zero(&mut self, divisor: &HirExpr, span: Span, st: &WpState) {
        let key = (28u32, (span.start, span.end));
        let div_lin_opt = self.eval_linear(divisor, st, 0);

        let entry = self.site_stats.entry(key).or_insert_with(SiteStats::new);
        entry.feasible_reaches += 1;

        let Some(div_lin) = div_lin_opt else {
            entry.all_fault_unsat = false;
            return;
        };

        // Check fault condition: path_conds /\ (divisor == 0)
        let mut fault_atoms = st.path_conds.clone();
        if fault_atoms.len() >= MAX_WP_ATOMS {
            entry.all_fault_unsat = false;
            self.complete_exploration = false;
            return;
        }
        fault_atoms.push(SmtAtom::LinearCmp {
            lhs: div_lin.clone(),
            op: CmpOp::Eq,
            rhs: 0,
        });

        match smt::solve_conjunction(&fault_atoms) {
            SmtResult::Unsat(_) => {
                // Provably non-zero on this feasible path!
            }
            SmtResult::Sat(model) => {
                entry.all_fault_unsat = false;
                let source_ctrl = div_lin.terms.keys().any(|v| st.source_vars.contains(v));
                let must_fault = if source_ctrl {
                    false
                } else {
                    let mut safe_atoms = st.path_conds.clone();
                    safe_atoms.push(SmtAtom::LinearCmp {
                        lhs: div_lin,
                        op: CmpOp::Ne,
                        rhs: 0,
                    });
                    smt::is_unsat(&safe_atoms)
                };
                if source_ctrl || must_fault {
                    let kind = if must_fault { "must-div0" } else { "src-div0" };
                    self.push_replay_plan(
                        &model,
                        &HashSet::new(),
                        format!("wp-{kind}@{}", span.start),
                    );
                }
            }
            SmtResult::Unknown => {
                entry.all_fault_unsat = false;
            }
        }
    }

    fn check_index_bounds(&mut self, base: &HirExpr, index: &HirExpr, span: Span, st: &WpState) {
        let k_write = (26u32, (span.start, span.end));
        let k_read = (27u32, (span.start, span.end));
        for k in [k_write, k_read] {
            let e = self.site_stats.entry(k).or_insert_with(SiteStats::new);
            e.feasible_reaches += 1;
        }

        let cap_opt = self.lookup_buf_cap(base, st);
        let idx_opt = self.eval_linear(index, st, 0);
        let (Some(cap_lin), Some(idx_lin)) = (cap_opt, idx_opt) else {
            for k in [k_write, k_read] {
                if let Some(e) = self.site_stats.get_mut(&k) {
                    e.all_fault_unsat = false;
                }
            }
            return;
        };

        if st.path_conds.len() >= MAX_WP_ATOMS {
            self.complete_exploration = false;
            for k in [k_write, k_read] {
                if let Some(e) = self.site_stats.get_mut(&k) {
                    e.all_fault_unsat = false;
                }
            }
            return;
        }

        let mut both_unsat = true;

        // 1. Check underflow: idx < 0
        let mut neg_atoms = st.path_conds.clone();
        neg_atoms.push(SmtAtom::LinearCmp {
            lhs: idx_lin.clone(),
            op: CmpOp::Lt,
            rhs: 0,
        });
        match smt::solve_conjunction(&neg_atoms) {
            SmtResult::Unsat(_) => {}
            SmtResult::Sat(model) => {
                both_unsat = false;
                let source_ctrl = idx_lin.terms.keys().any(|v| st.source_vars.contains(v));
                let must_fault = if source_ctrl {
                    false
                } else {
                    let mut safe_atoms = st.path_conds.clone();
                    safe_atoms.push(SmtAtom::LinearCmp {
                        lhs: idx_lin.clone(),
                        op: CmpOp::Ge,
                        rhs: 0,
                    });
                    smt::is_unsat(&safe_atoms)
                };
                if source_ctrl || must_fault {
                    self.push_replay_plan(
                        &model,
                        &HashSet::new(),
                        format!("wp-oob-neg@{}", span.start),
                    );
                }
            }
            SmtResult::Unknown => {
                both_unsat = false;
            }
        }

        // 2. Check overflow: idx - cap >= 0
        if let Some(diff) = idx_lin.sub(&cap_lin) {
            let mut hi_atoms = st.path_conds.clone();
            hi_atoms.push(SmtAtom::LinearCmp {
                lhs: diff.clone(),
                op: CmpOp::Ge,
                rhs: 0,
            });
            match smt::solve_conjunction(&hi_atoms) {
                SmtResult::Unsat(_) => {}
                SmtResult::Sat(model) => {
                    both_unsat = false;
                    let source_ctrl = diff.terms.keys().any(|v| st.source_vars.contains(v));
                    let must_fault = if source_ctrl {
                        false
                    } else {
                        let mut safe_atoms = st.path_conds.clone();
                        safe_atoms.push(SmtAtom::LinearCmp {
                            lhs: diff,
                            op: CmpOp::Lt,
                            rhs: 0,
                        });
                        smt::is_unsat(&safe_atoms)
                    };
                    if source_ctrl || must_fault {
                        self.push_replay_plan(
                            &model,
                            &HashSet::new(),
                            format!("wp-oob-hi@{}", span.start),
                        );
                    }
                }
                SmtResult::Unknown => {
                    both_unsat = false;
                }
            }
        } else {
            both_unsat = false;
        }

        if !both_unsat {
            for k in [k_write, k_read] {
                if let Some(e) = self.site_stats.get_mut(&k) {
                    e.all_fault_unsat = false;
                }
            }
        }
    }

    fn check_null_deref(&mut self, ptr_expr: &HirExpr, span: Span, st: &WpState) {
        let key = (22u32, (span.start, span.end));
        let null_sym = self.eval_null(ptr_expr, st);

        let entry = self.site_stats.entry(key).or_insert_with(SiteStats::new);
        entry.feasible_reaches += 1;

        match null_sym {
            Some(NullSym::NonNull) => {
                // Provably non-null on this path!
            }
            Some(NullSym::Null) => {
                entry.all_fault_unsat = false;
                if let SmtResult::Sat(model) = smt::solve_conjunction(&st.path_conds) {
                    self.push_replay_plan(
                        &model,
                        &HashSet::new(),
                        format!("wp-must-null@{}", span.start),
                    );
                }
            }
            Some(NullSym::Sym(var)) => {
                if st.path_conds.len() >= MAX_WP_ATOMS {
                    entry.all_fault_unsat = false;
                    self.complete_exploration = false;
                    return;
                }
                let mut fault_atoms = st.path_conds.clone();
                fault_atoms.push(SmtAtom::IsNull {
                    var: var.clone(),
                    is_null: true,
                });
                match smt::solve_conjunction(&fault_atoms) {
                    SmtResult::Unsat(_) => {
                        // Provably non-null on this path!
                    }
                    SmtResult::Sat(model) => {
                        entry.all_fault_unsat = false;
                        let source_ctrl = st.source_vars.contains(&var);
                        let must_fault = if source_ctrl {
                            false
                        } else {
                            let mut safe_atoms = st.path_conds.clone();
                            safe_atoms.push(SmtAtom::IsNull {
                                var,
                                is_null: false,
                            });
                            smt::is_unsat(&safe_atoms)
                        };
                        if source_ctrl || must_fault {
                            self.push_replay_plan(
                                &model,
                                &HashSet::new(),
                                format!("wp-null@{}", span.start),
                            );
                        }
                    }
                    SmtResult::Unknown => {
                        entry.all_fault_unsat = false;
                    }
                }
            }
            None => {
                entry.all_fault_unsat = false;
            }
        }
    }

    fn check_injection_sink(
        &mut self,
        grammar: SinkGrammar,
        sink_arg: &HirExpr,
        span: Span,
        st: &WpState,
    ) {
        let key = (grammar.rule_id(), (span.start, span.end));
        let mut sink_vars = HashSet::new();
        let taint = self.eval_taint_and_vars(sink_arg, st, &mut sink_vars, 0);

        let entry = self.site_stats.entry(key).or_insert_with(SiteStats::new);
        entry.feasible_reaches += 1;

        match taint {
            TaintStatus::ProvablyClean => {
                // Provably clean/constant on this feasible path!
            }
            TaintStatus::Uncertain => {
                entry.all_untainted_and_certain = false;
            }
            TaintStatus::Tainted => {
                entry.all_untainted_and_certain = false;
                // Multi-Branch Guarded Injection Witness:
                // When path_conds is non-empty, solve `path_conds` and synthesize a replay
                // plan pinning all guard vars while leaving `sink_vars` free for attack probes!
                if !st.path_conds.is_empty()
                    && let SmtResult::Sat(model) = smt::solve_conjunction(&st.path_conds)
                {
                    self.push_replay_plan(
                        &model,
                        &sink_vars,
                        format!("wp-inj-r{}@{}", grammar.rule_id(), span.start),
                    );
                }
            }
        }
    }

    fn push_replay_plan(
        &mut self,
        model: &SmtModel,
        exclude_str_vars: &HashSet<SmtVar>,
        label: String,
    ) {
        if self.replay_plans.len() >= MAX_REPLAY_PLANS {
            return;
        }
        let mut plan = WorldPlan::numeric_world(NumericStrategy::Benign, true);
        plan.probe_label = label;

        let mut sig_parts: Vec<String> = Vec::new();
        let mut int_entries: Vec<(&String, i128)> = model
            .ints
            .iter()
            .filter(|(v, _)| !v.0.starts_with("__len__") && !v.0.starts_with("__wp_"))
            .map(|(v, &n)| (&v.0, n))
            .collect();
        int_entries.sort_by(|a, b| a.0.cmp(b.0));
        for (k, v) in int_entries {
            plan.int_name_overrides.insert(k.clone(), v);
            sig_parts.push(format!("i:{k}={v}"));
        }

        let mut str_entries: Vec<(&String, &String)> = model
            .strs
            .iter()
            .filter(|(v, _)| !v.0.starts_with("__wp_") && !exclude_str_vars.contains(*v))
            .map(|(v, s)| (&v.0, s))
            .collect();
        str_entries.sort_by(|a, b| a.0.cmp(b.0));
        for (k, v) in str_entries {
            plan.str_name_overrides.insert(k.clone(), v.clone());
            sig_parts.push(format!("s:{k}={v}"));
        }

        let mut bool_entries: Vec<(&String, bool)> =
            model.bools.iter().map(|(k, &b)| (k, b)).collect();
        bool_entries.sort_by(|a, b| a.0.cmp(b.0));
        for (k, v) in bool_entries {
            plan.branch_truths.insert(k.clone(), v);
            sig_parts.push(format!("b:{k}={v}"));
        }

        if sig_parts.is_empty() {
            return;
        }
        let sig = sig_parts.join(";");
        if self.seen_replay_keys.insert(sig) {
            self.replay_plans.push(plan);
        }
    }

    // -------------------------------------------------------------------------
    // Condition Lowering (Exact DNF + Immediate UNSAT Pruning)
    // -------------------------------------------------------------------------

    fn refine_state_on_cond(
        &mut self,
        base: &WpState,
        cond: &HirExpr,
        want_true: bool,
    ) -> Vec<WpState> {
        let clauses = self.lower_cond_dnf(cond, want_true, base, 0);
        let mut feasible = Vec::new();
        for atoms in clauses {
            if feasible.len() >= MAX_WP_PATHS {
                self.complete_exploration = false;
                break;
            }
            let mut next = base.clone();
            let mut added_any = false;
            for atom in atoms {
                if next.path_conds.len() >= MAX_WP_ATOMS {
                    self.complete_exploration = false;
                    break;
                }
                if !next.path_conds.contains(&atom) {
                    next.path_conds.push(atom);
                    added_any = true;
                }
            }
            if !added_any || !smt::is_unsat(&next.path_conds) {
                feasible.push(next);
            }
        }
        feasible
    }

    /// Lowers a branch condition into a disjunction of atom conjunctions (DNF).
    /// Returns `vec![]` when provably UNSAT, `vec![vec![]]` when tautologically true or unconstrained.
    fn lower_cond_dnf(
        &mut self,
        cond: &HirExpr,
        want_true: bool,
        st: &WpState,
        depth: usize,
    ) -> Vec<Vec<SmtAtom>> {
        if depth >= MAX_WP_EXPR_DEPTH {
            self.complete_exploration = false;
            return vec![vec![]];
        }
        match cond {
            HirExpr::Lit { value, .. } => match value {
                HirLiteral::Bool(b) => {
                    if *b == want_true {
                        vec![vec![]]
                    } else {
                        vec![]
                    }
                }
                HirLiteral::Int(n) => {
                    if (*n != 0) == want_true {
                        vec![vec![]]
                    } else {
                        vec![]
                    }
                }
                HirLiteral::Null => {
                    if !want_true {
                        vec![vec![]]
                    } else {
                        vec![]
                    }
                }
                HirLiteral::Str(s) => {
                    let truth = !s.is_empty() && s != "0";
                    if truth == want_true {
                        vec![vec![]]
                    } else {
                        vec![]
                    }
                }
                _ => vec![vec![]],
            },

            HirExpr::Unary {
                op: UnaryOp::Not,
                operand,
                ..
            } => self.lower_cond_dnf(operand, !want_true, st, depth + 1),

            HirExpr::Binary {
                op: BinOp::And,
                left,
                right,
                ..
            } => {
                if want_true {
                    // A && B: combine both
                    let l_dnf = self.lower_cond_dnf(left, true, st, depth + 1);
                    if l_dnf.is_empty() {
                        return vec![];
                    }
                    let r_dnf = self.lower_cond_dnf(right, true, st, depth + 1);
                    self.cartesian_conj(l_dnf, r_dnf)
                } else {
                    // !(A && B) == (!A) || (A && !B)
                    let mut out = self.lower_cond_dnf(left, false, st, depth + 1);
                    let l_true = self.lower_cond_dnf(left, true, st, depth + 1);
                    if !l_true.is_empty() {
                        let r_false = self.lower_cond_dnf(right, false, st, depth + 1);
                        out.extend(self.cartesian_conj(l_true, r_false));
                    }
                    if out.len() > MAX_WP_PATHS {
                        self.complete_exploration = false;
                        out.truncate(MAX_WP_PATHS);
                    }
                    out
                }
            }

            HirExpr::Binary {
                op: BinOp::Or,
                left,
                right,
                ..
            } => {
                if want_true {
                    // A || B == A || (!A && B)
                    let mut out = self.lower_cond_dnf(left, true, st, depth + 1);
                    let l_false = self.lower_cond_dnf(left, false, st, depth + 1);
                    if !l_false.is_empty() {
                        let r_true = self.lower_cond_dnf(right, true, st, depth + 1);
                        out.extend(self.cartesian_conj(l_false, r_true));
                    }
                    if out.len() > MAX_WP_PATHS {
                        self.complete_exploration = false;
                        out.truncate(MAX_WP_PATHS);
                    }
                    out
                } else {
                    // !(A || B) == !A && !B
                    let l_false = self.lower_cond_dnf(left, false, st, depth + 1);
                    if l_false.is_empty() {
                        return vec![];
                    }
                    let r_false = self.lower_cond_dnf(right, false, st, depth + 1);
                    self.cartesian_conj(l_false, r_false)
                }
            }

            HirExpr::Binary {
                op,
                left,
                right,
                span,
            } if matches!(
                op,
                BinOp::Eq
                    | BinOp::Ne
                    | BinOp::Lt
                    | BinOp::Le
                    | BinOp::Gt
                    | BinOp::Ge
                    | BinOp::Is
                    | BinOp::IsNot
            ) =>
            {
                let base_op = match op {
                    BinOp::Eq | BinOp::Is => CmpOp::Eq,
                    BinOp::Ne | BinOp::IsNot => CmpOp::Ne,
                    BinOp::Lt => CmpOp::Lt,
                    BinOp::Le => CmpOp::Le,
                    BinOp::Gt => CmpOp::Gt,
                    BinOp::Ge => CmpOp::Ge,
                    _ => unreachable!(),
                };
                let eff_op = if want_true { base_op } else { base_op.negate() };

                // 1. Nullability comparison (`p == NULL`, `p != nullptr`, `p is None`, `p == 0` for ptrs)
                if matches!(eff_op, CmpOp::Eq | CmpOp::Ne) {
                    let l_is_null = is_null_literal_expr(left)
                        || (is_zero_literal_expr(left) && self.is_ptr_like_expr(right, st));
                    let r_is_null = is_null_literal_expr(right)
                        || (is_zero_literal_expr(right) && self.is_ptr_like_expr(left, st));
                    if l_is_null ^ r_is_null {
                        let ptr_side = if r_is_null { left } else { right };
                        let expect_null = eff_op == CmpOp::Eq;
                        if let Some(ns) = self.eval_null(ptr_side, st) {
                            return match ns {
                                NullSym::Null => {
                                    if expect_null {
                                        vec![vec![]]
                                    } else {
                                        vec![]
                                    }
                                }
                                NullSym::NonNull => {
                                    if expect_null {
                                        vec![]
                                    } else {
                                        vec![vec![]]
                                    }
                                }
                                NullSym::Sym(var) => vec![vec![SmtAtom::IsNull {
                                    var,
                                    is_null: expect_null,
                                }]],
                            };
                        }
                    }
                }

                // 2. String comparison (`s == "admin"`, `a != b`)
                if matches!(eff_op, CmpOp::Eq | CmpOp::Ne) {
                    let ls = self.eval_str(left, st, 0);
                    let rs = self.eval_str(right, st, 0);
                    let ls_eff = ls.or_else(|| {
                        if rs.is_some() {
                            self.ident_as_str_sym(left, st)
                        } else {
                            None
                        }
                    });
                    let rs_eff = rs.or_else(|| {
                        if ls_eff.is_some() {
                            self.ident_as_str_sym(right, st)
                        } else {
                            None
                        }
                    });
                    if let (Some(l_str), Some(r_str)) = (ls_eff, rs_eff) {
                        return lower_str_eq_cmp(l_str, r_str, eff_op == CmpOp::Eq);
                    }
                }

                // 3. Linear integer & string-length comparison
                if let (Some(l_lin), Some(r_lin)) = (
                    self.eval_linear(left, st, 0),
                    self.eval_linear(right, st, 0),
                ) {
                    if let Some(atom) = build_linear_or_strlen_cmp(&l_lin, eff_op, &r_lin) {
                        return match atom {
                            FoldedAtom::Tautology => vec![vec![]],
                            FoldedAtom::Contradiction => vec![],
                            FoldedAtom::Atom(a) => vec![vec![a]],
                        };
                    }
                    // Overflow: sound over-approximation
                    return vec![vec![]];
                }

                // 4. Fallback opaque boolean comparison (normalized for complement consistency)
                if matches!(
                    op,
                    BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge
                ) {
                    let (norm_op, invert) = match op {
                        BinOp::Ne => (BinOp::Eq, true),
                        BinOp::Ge => (BinOp::Lt, true),
                        BinOp::Gt => (BinOp::Le, true),
                        other => (*other, false),
                    };
                    let norm_expr = HirExpr::Binary {
                        op: norm_op,
                        left: left.clone(),
                        right: right.clone(),
                        span: *span,
                    };
                    if let Some(key) = self.safe_bool_pred_key(&norm_expr, st) {
                        let val = if invert { !want_true } else { want_true };
                        return vec![vec![SmtAtom::BoolPred { key, val }]];
                    }
                }
                vec![vec![]]
            }

            HirExpr::Call { callee, args, .. } => {
                let (raw_full, raw_method, recv_expr) = extract_callee_info(callee);
                let mlow = self.index.resolve_define(&raw_method).to_ascii_lowercase();

                // String predicate methods (`startsWith`, `endsWith`, `contains`, `equals`)
                if let Some(recv) = recv_expr
                    && let Some(arg0) = args.first()
                {
                    let rs = self
                        .eval_str(recv, st, 0)
                        .or_else(|| self.ident_as_str_sym(recv, st));
                    let as0 = self
                        .eval_str(&arg0.value, st, 0)
                        .or_else(|| self.ident_as_str_sym(&arg0.value, st));
                    if let (Some(r_str), Some(a_str)) = (rs, as0) {
                        match mlow.as_str() {
                            "equals" => {
                                return lower_str_eq_cmp(r_str, a_str, want_true);
                            }
                            "startswith" => {
                                return self.lower_str_pred(
                                    cond,
                                    r_str,
                                    a_str,
                                    want_true,
                                    st,
                                    StrPredKind::Prefix,
                                );
                            }
                            "endswith" => {
                                return self.lower_str_pred(
                                    cond,
                                    r_str,
                                    a_str,
                                    want_true,
                                    st,
                                    StrPredKind::Suffix,
                                );
                            }
                            "contains" | "includes" => {
                                return self.lower_str_pred(
                                    cond,
                                    r_str,
                                    a_str,
                                    want_true,
                                    st,
                                    StrPredKind::Contains,
                                );
                            }
                            _ => {}
                        }
                    }
                }

                // Opaque deterministic call predicate (e.g., `IO.staticReturnsTrue()`)
                let _ = raw_full;
                if let Some(key) = self.safe_bool_pred_key(cond, st) {
                    vec![vec![SmtAtom::BoolPred {
                        key,
                        val: want_true,
                    }]]
                } else {
                    vec![vec![]]
                }
            }

            HirExpr::Ident { name, .. } => {
                let resolved = self.index.resolve_define(name);
                if let Some(ns) = st.env_null.get(resolved)
                    && st.ptr_vars.contains(resolved)
                {
                    return match ns {
                        NullSym::Null => {
                            if !want_true {
                                vec![vec![]]
                            } else {
                                vec![]
                            }
                        }
                        NullSym::NonNull => {
                            if want_true {
                                vec![vec![]]
                            } else {
                                vec![]
                            }
                        }
                        NullSym::Sym(var) => vec![vec![SmtAtom::IsNull {
                            var: var.clone(),
                            is_null: !want_true,
                        }]],
                    };
                }
                if let Some(lin) = st.env_lin.get(resolved) {
                    if lin.terms.is_empty() {
                        let truth = lin.constant != 0;
                        return if truth == want_true {
                            vec![vec![]]
                        } else {
                            vec![]
                        };
                    }
                    let op = if want_true { CmpOp::Ne } else { CmpOp::Eq };
                    return vec![vec![SmtAtom::LinearCmp {
                        lhs: lin.clone(),
                        op,
                        rhs: 0,
                    }]];
                }
                if let Some(key) = self.safe_bool_pred_key(cond, st) {
                    vec![vec![SmtAtom::BoolPred {
                        key,
                        val: want_true,
                    }]]
                } else {
                    vec![vec![]]
                }
            }

            _ => {
                if let Some(key) = self.safe_bool_pred_key(cond, st) {
                    vec![vec![SmtAtom::BoolPred {
                        key,
                        val: want_true,
                    }]]
                } else {
                    vec![vec![]]
                }
            }
        }
    }

    fn lower_str_pred(
        &self,
        cond: &HirExpr,
        recv: StrSym,
        needle: StrSym,
        want_true: bool,
        st: &WpState,
        kind: StrPredKind,
    ) -> Vec<Vec<SmtAtom>> {
        match (recv, needle) {
            (StrSym::Const(r), StrSym::Const(n)) => {
                let matched = match kind {
                    StrPredKind::Prefix => r.starts_with(&n),
                    StrPredKind::Suffix => r.ends_with(&n),
                    StrPredKind::Contains => r.contains(&n),
                };
                if matched == want_true {
                    vec![vec![]]
                } else {
                    vec![]
                }
            }
            (StrSym::Sym { var, .. }, StrSym::Const(n)) => {
                let mut atoms = Vec::new();
                if want_true {
                    let atom = match kind {
                        StrPredKind::Prefix => SmtAtom::StrPrefix(var, n),
                        StrPredKind::Suffix => SmtAtom::StrSuffix(var, n),
                        StrPredKind::Contains => SmtAtom::StrContains(var, n),
                    };
                    atoms.push(atom);
                }
                if let Some(key) = self.safe_bool_pred_key(cond, st) {
                    atoms.push(SmtAtom::BoolPred {
                        key,
                        val: want_true,
                    });
                }
                vec![atoms]
            }
            _ => vec![vec![]],
        }
    }

    fn cartesian_conj(
        &mut self,
        lhs: Vec<Vec<SmtAtom>>,
        rhs: Vec<Vec<SmtAtom>>,
    ) -> Vec<Vec<SmtAtom>> {
        if lhs.is_empty() || rhs.is_empty() {
            return vec![];
        }
        let mut out = Vec::new();
        for l in &lhs {
            for r in &rhs {
                if out.len() >= MAX_WP_PATHS {
                    self.complete_exploration = false;
                    return out;
                }
                let mut merged = l.clone();
                for a in r {
                    if merged.len() < MAX_WP_ATOMS && !merged.contains(a) {
                        merged.push(a.clone());
                    }
                }
                out.push(merged);
            }
        }
        out
    }

    /// Computes a sound canonical key for `BoolPred` so mutated variables or distinct call
    /// arguments never cause false contradictions, while 0-arg pure predicates match `vm.rs`.
    fn havoc_var_and_aliases(&mut self, root: &str, st: &mut WpState) {
        let targets = collect_alias_group(root, st);
        for name in targets {
            let fl = self.fresh_var(&name);
            let fs = self.fresh_var(&name);
            let fnul = self.fresh_var(&name);
            st.havoc_var(&name, fl, fs, fnul);
        }
    }

    /// Havocs the string/taint/value contents of `root` and all its pointer aliases while
    /// preserving immutable allocation metadata (`env_buf_cap` and `NullSym::NonNull`) so
    /// array/pointer writes like `buf[i] = 1` or `strcpy(buf, ...)` never break bounds proofs.
    fn havoc_contents_and_aliases(&mut self, root: &str, st: &mut WpState) {
        let targets = collect_alias_group(root, st);
        for name in targets {
            st.bump_version(&name);
            let fs = self.fresh_var(&name);
            st.env_str.insert(
                name.clone(),
                StrSym::Sym {
                    var: fs,
                    tainted: false,
                },
            );
            st.env_tainted.remove(&name);
            st.env_uncertain.insert(name);
        }
    }

    fn safe_bool_pred_key(&self, expr: &HirExpr, st: &WpState) -> Option<String> {
        if contains_impure_call(expr) {
            return None;
        }
        let mut key = String::new();
        build_versioned_key(expr, st, &mut key, 0)?;
        if key.is_empty() || key.len() > 256 {
            None
        } else {
            Some(key)
        }
    }

    // -------------------------------------------------------------------------
    // Exact Expression Evaluators (Linear, String, Null, Capacity, Taint)
    // -------------------------------------------------------------------------

    fn eval_linear_with_calls(
        &mut self,
        expr: &HirExpr,
        st: &mut WpState,
        depth: usize,
    ) -> Option<LinearExpr> {
        if let HirExpr::Call { callee, args, .. } = expr {
            let (raw_full, raw_method, _) = extract_callee_info(callee);
            let resolved_method = self.index.resolve_define(&raw_method).to_string();
            let resolved_full = if resolved_method != raw_method && !raw_full.contains('.') {
                resolved_method.clone()
            } else {
                raw_full
            };
            if numeric_parse_target(&resolved_full, &resolved_method).is_some()
                && let Some(a0) = args.first()
            {
                let mut sv = HashSet::new();
                if self.eval_taint_and_vars(&a0.value, st, &mut sv, 0) == TaintStatus::Tainted {
                    let var = SmtVar(resolved_full);
                    st.source_vars.insert(var.clone());
                    return Some(LinearExpr::from_var(var));
                }
                if let Some(StrSym::Const(s)) = self.eval_str(&a0.value, st, 0)
                    && let Ok(n) = s.trim().parse::<i128>()
                {
                    return Some(LinearExpr::from_const(n));
                }
            }
        }
        self.eval_linear(expr, st, depth)
    }

    fn eval_linear(&self, expr: &HirExpr, st: &WpState, depth: usize) -> Option<LinearExpr> {
        if depth >= MAX_WP_EXPR_DEPTH {
            return None;
        }
        match expr {
            HirExpr::Lit { value, .. } => match value {
                HirLiteral::Int(n) => Some(LinearExpr::from_const(i128::from(*n))),
                HirLiteral::Bool(b) => Some(LinearExpr::from_const(i128::from(*b))),
                _ => None,
            },

            HirExpr::Ident { name, .. } => {
                let resolved = self.index.resolve_define(name);
                if resolved != name
                    && let Ok(n) = resolved.parse::<i128>()
                {
                    return Some(LinearExpr::from_const(n));
                }
                if let Some(lin) = st.env_lin.get(resolved) {
                    return Some(lin.clone());
                }
                if let Some(cv) = self.index.immutable_globals.get(resolved)
                    && let Some((n, _)) = cv.as_int()
                {
                    return Some(LinearExpr::from_const(n));
                }
                if is_source_ident_or_base(self.lang, resolved)
                    || matches!(st.env_str.get(resolved), Some(StrSym::Const(_)))
                    || matches!(st.env_null.get(resolved), Some(NullSym::Null))
                {
                    return None;
                }
                Some(LinearExpr::from_var(SmtVar(resolved.to_string())))
            }

            HirExpr::Field { base, field, .. } => {
                if let HirExpr::Ident { name: bname, .. } = base.as_ref() {
                    if let Some(cv) = eval_well_known_static_field(bname, field)
                        && let Some((n, _)) = cv.as_int()
                    {
                        return Some(LinearExpr::from_const(n));
                    }
                    let qualified = format!("{bname}.{field}");
                    if let Some(cv) = self.index.immutable_globals.get(&qualified)
                        && let Some((n, _)) = cv.as_int()
                    {
                        return Some(LinearExpr::from_const(n));
                    }
                }
                if matches!(
                    field.as_str(),
                    "length" | "Length" | "len" | "size" | "Count"
                ) {
                    if let Some(cap) = self.lookup_buf_cap(base, st) {
                        return Some(cap);
                    }
                    if let Some(ss) = self
                        .eval_str(base, st, depth + 1)
                        .or_else(|| self.ident_as_str_sym(base, st))
                    {
                        return Some(str_len_linear(&ss));
                    }
                }
                None
            }

            HirExpr::Call { callee, args, .. } => {
                let (_, raw_method, recv_expr) = extract_callee_info(callee);
                let mlow = self.index.resolve_define(&raw_method).to_ascii_lowercase();
                if mlow == "sizeof" {
                    let a0 = args.first()?;
                    let key = canonical_expr_key(&a0.value);
                    let sz = exact_primitive_sizeof(&key, self.lang)?;
                    return Some(LinearExpr::from_const(sz));
                }
                if matches!(mlow.as_str(), "strlen" | "wcslen" | "mb_strlen") {
                    // Per ISO C99 §7.21.6.3, `strlen(buf)` returns the NUL-terminated string
                    // length (0..cap-1), NEVER the allocated buffer capacity `cap`!
                    let target = recv_expr.or_else(|| args.first().map(|a| &a.value))?;
                    let ss = self
                        .eval_str(target, st, depth + 1)
                        .or_else(|| self.ident_as_str_sym(target, st))?;
                    return Some(str_len_linear(&ss));
                }
                if matches!(mlow.as_str(), "len" | "length") {
                    let target = recv_expr.or_else(|| args.first().map(|a| &a.value))?;
                    if let Some(cap) = self.lookup_buf_cap(target, st) {
                        return Some(cap);
                    }
                    let ss = self
                        .eval_str(target, st, depth + 1)
                        .or_else(|| self.ident_as_str_sym(target, st))?;
                    return Some(str_len_linear(&ss));
                }
                None
            }

            HirExpr::Unary { op, operand, .. } => {
                let inner = self.eval_linear(operand, st, depth + 1)?;
                match op {
                    UnaryOp::Neg => inner.negate(),
                    UnaryOp::Plus => Some(inner),
                    _ => None,
                }
            }

            HirExpr::Binary {
                op, left, right, ..
            } => {
                let l = self.eval_linear(left, st, depth + 1)?;
                let r = self.eval_linear(right, st, depth + 1)?;
                match op {
                    BinOp::Add => l.add(&r),
                    BinOp::Sub => l.sub(&r),
                    BinOp::Mul => {
                        if l.terms.is_empty() {
                            r.scale(l.constant)
                        } else if r.terms.is_empty() {
                            l.scale(r.constant)
                        } else {
                            None
                        }
                    }
                    BinOp::Div => {
                        if l.terms.is_empty() && r.terms.is_empty() && r.constant != 0 {
                            l.constant
                                .checked_div(r.constant)
                                .map(LinearExpr::from_const)
                        } else {
                            None
                        }
                    }
                    BinOp::Mod => {
                        if l.terms.is_empty() && r.terms.is_empty() && r.constant != 0 {
                            l.constant
                                .checked_rem(r.constant)
                                .map(LinearExpr::from_const)
                        } else {
                            None
                        }
                    }
                    _ => None,
                }
            }

            HirExpr::Cast {
                expr: inner, ty, ..
            } => {
                if NumType::parse(ty, self.lang).is_some() {
                    self.eval_linear(inner, st, depth + 1)
                } else {
                    None
                }
            }

            HirExpr::Raw { text, .. } => {
                text.trim().parse::<i128>().ok().map(LinearExpr::from_const)
            }
            _ => None,
        }
    }

    fn eval_str(&self, expr: &HirExpr, st: &WpState, depth: usize) -> Option<StrSym> {
        if depth >= MAX_WP_EXPR_DEPTH {
            return None;
        }
        match expr {
            HirExpr::Lit {
                value: HirLiteral::Str(s),
                ..
            } => Some(StrSym::Const(s.clone())),

            HirExpr::Ident { name, .. } => {
                let resolved = self.index.resolve_define(name);
                if is_source_ident_or_base(self.lang, resolved) {
                    return Some(StrSym::Sym {
                        var: SmtVar(resolved.to_string()),
                        tainted: true,
                    });
                }
                if let Some(ss) = st.env_str.get(resolved) {
                    return Some(ss.clone());
                }
                if let Some(cv) = self.index.immutable_globals.get(resolved)
                    && let Some(s) = cv.as_str()
                {
                    return Some(StrSym::Const(s.to_string()));
                }
                None
            }

            HirExpr::Index { base, index, .. } => {
                if let Some(src_key) = self.extract_source_index_key(base, index) {
                    return Some(StrSym::Sym {
                        var: SmtVar(src_key),
                        tainted: true,
                    });
                }
                None
            }

            HirExpr::Field { base, field, .. } => {
                if let HirExpr::Ident { name: bname, .. } = base.as_ref() {
                    let qualified = format!("{bname}.{field}");
                    if is_source_ident_or_base(self.lang, &qualified)
                        || is_source_field(bname, field)
                    {
                        return Some(StrSym::Sym {
                            var: SmtVar(qualified),
                            tainted: true,
                        });
                    }
                }
                if let Some(StrSym::Sym { var, tainted: true }) = self.eval_str(base, st, depth + 1)
                {
                    return Some(StrSym::Sym {
                        var: SmtVar(format!("{}.{field}", var.0)),
                        tainted: true,
                    });
                }
                None
            }

            HirExpr::Call { callee, args, .. } => {
                let (raw_full, raw_method, _) = extract_callee_info(callee);
                let resolved_method = self.index.resolve_define(&raw_method).to_string();
                let resolved_full = if resolved_method != raw_method && !raw_full.contains('.') {
                    resolved_method.clone()
                } else {
                    raw_full
                };
                if is_external_source_call(self.lang, &resolved_full, &resolved_method).is_some() {
                    let key = if let Some(a0) = args.first()
                        && let HirExpr::Lit {
                            value: HirLiteral::Str(k),
                            ..
                        } = &a0.value
                    {
                        format!("{resolved_full}({k})")
                    } else {
                        resolved_full
                    };
                    return Some(StrSym::Sym {
                        var: SmtVar(key),
                        tainted: true,
                    });
                }
                None
            }

            HirExpr::Binary {
                op, left, right, ..
            } if *op == BinOp::Concat
                || (*op == BinOp::Add && !matches!(self.lang, "php" | "php_only")) =>
            {
                let ls = self.eval_str(left, st, depth + 1)?;
                let rs = self.eval_str(right, st, depth + 1)?;
                if let (StrSym::Const(a), StrSym::Const(b)) = (ls, rs)
                    && a.len() + b.len() <= 4096
                {
                    return Some(StrSym::Const(format!("{a}{b}")));
                }
                None
            }

            HirExpr::Template { parts, .. } => {
                let mut acc = String::new();
                for p in parts {
                    match p {
                        HirTemplatePart::Literal(s) => acc.push_str(s),
                        HirTemplatePart::Expr(e) => {
                            if let Some(StrSym::Const(s)) = self.eval_str(e, st, depth + 1) {
                                acc.push_str(&s);
                            } else {
                                return None;
                            }
                        }
                    }
                    if acc.len() > 4096 {
                        return None;
                    }
                }
                Some(StrSym::Const(acc))
            }

            _ => None,
        }
    }

    fn ident_as_str_sym(&self, expr: &HirExpr, st: &WpState) -> Option<StrSym> {
        if let HirExpr::Ident { name, .. } = expr {
            let resolved = self.index.resolve_define(name);
            if let Some(ss) = st.env_str.get(resolved) {
                return Some(ss.clone());
            }
            if !is_builtin_constant(resolved) {
                return Some(StrSym::Sym {
                    var: SmtVar(resolved.to_string()),
                    tainted: st.env_tainted.get(resolved).copied().unwrap_or(false),
                });
            }
        }
        None
    }

    fn extract_source_index_key(&self, base: &HirExpr, index: &HirExpr) -> Option<String> {
        let key_lit = match index {
            HirExpr::Lit {
                value: HirLiteral::Str(k),
                ..
            } => Some(k.as_str()),
            _ => None,
        };
        match base {
            HirExpr::Ident { name, .. } if is_source_ident_or_base(self.lang, name) => {
                Some(match key_lit {
                    Some(k) => format!("{name}[{k}]"),
                    None => name.clone(),
                })
            }
            HirExpr::Field {
                base: b2, field, ..
            } => {
                if let HirExpr::Ident { name: bname, .. } = b2.as_ref() {
                    let qual = format!("{bname}.{field}");
                    if is_source_ident_or_base(self.lang, &qual) || is_source_field(bname, field) {
                        return Some(match key_lit {
                            Some(k) => format!("{qual}[{k}]"),
                            None => qual,
                        });
                    }
                }
                None
            }
            _ => None,
        }
    }

    fn eval_null(&self, expr: &HirExpr, st: &WpState) -> Option<NullSym> {
        match expr {
            HirExpr::Lit {
                value: HirLiteral::Null,
                ..
            } => Some(NullSym::Null),
            HirExpr::AddressOf { .. }
            | HirExpr::List { .. }
            | HirExpr::Map { .. }
            | HirExpr::Lit {
                value: HirLiteral::Str(_),
                ..
            } => Some(NullSym::NonNull),
            HirExpr::Ident { name, .. } => {
                let resolved = self.index.resolve_define(name);
                if matches!(resolved, "NULL" | "nullptr" | "null" | "None" | "nil") {
                    return Some(NullSym::Null);
                }
                if matches!(resolved, "this" | "self" | "super") {
                    return Some(NullSym::NonNull);
                }
                if let Some(ns) = st.env_null.get(resolved) {
                    return Some(ns.clone());
                }
                if st.env_buf_cap.contains_key(resolved) {
                    return Some(NullSym::NonNull);
                }
                if let Some(alias) = st.env_alias.get(resolved) {
                    return Some(NullSym::Sym(alias.clone()));
                }
                Some(NullSym::Sym(SmtVar(resolved.to_string())))
            }
            HirExpr::Cast { expr: inner, .. } => self.eval_null(inner, st),
            _ => None,
        }
    }

    fn eval_null_rhs(&mut self, expr: &HirExpr, st: &WpState) -> Option<NullSym> {
        match expr {
            HirExpr::Call { callee, is_new, .. } => {
                let (_, m, _) = extract_callee_info(callee);
                let mlow = self.index.resolve_define(&m).to_ascii_lowercase();
                if *is_new {
                    if matches!(
                        self.lang,
                        "java" | "csharp" | "python" | "javascript" | "typescript"
                    ) {
                        return Some(NullSym::NonNull);
                    }
                    return Some(NullSym::Sym(self.fresh_var("new")));
                }
                if matches!(
                    mlow.as_str(),
                    "malloc" | "calloc" | "realloc" | "alloca" | "_alloca"
                ) {
                    return Some(NullSym::Sym(self.fresh_var(&mlow)));
                }
                None
            }
            HirExpr::Cast { expr: inner, .. } => self.eval_null_rhs(inner, st),
            other => self.eval_null(other, st),
        }
    }

    fn eval_alloc_cap(&self, expr: &HirExpr, st: &WpState) -> Option<LinearExpr> {
        match expr {
            HirExpr::List { elements, .. } => Some(LinearExpr::from_const(elements.len() as i128)),
            HirExpr::Ident { name, .. } => st.env_buf_cap.get(name).cloned(),
            HirExpr::Cast { expr: inner, .. } => self.eval_alloc_cap(inner, st),
            HirExpr::Call {
                callee,
                args,
                is_new,
                ..
            } => {
                let (_, m, _) = extract_callee_info(callee);
                let mlow = self.index.resolve_define(&m).to_ascii_lowercase();
                if mlow == "calloc" {
                    return args.first().and_then(|a| self.eval_linear(&a.value, st, 0));
                }
                if matches!(mlow.as_str(), "malloc" | "alloca" | "_alloca") {
                    let a0 = args.first()?;
                    let eb = extract_sizeof_factor(&a0.value, self.lang).unwrap_or(1);
                    let raw = self.eval_linear(&a0.value, st, 0)?;
                    if eb > 1 {
                        return div_linear_by_const(&raw, eb);
                    }
                    return Some(raw);
                }
                if mlow == "realloc" {
                    let a1 = args.get(1)?;
                    let eb = extract_sizeof_factor(&a1.value, self.lang).unwrap_or(1);
                    let raw = self.eval_linear(&a1.value, st, 0)?;
                    if eb > 1 {
                        return div_linear_by_const(&raw, eb);
                    }
                    return Some(raw);
                }
                if *is_new {
                    return args.first().and_then(|a| self.eval_linear(&a.value, st, 0));
                }
                None
            }
            _ => None,
        }
    }

    fn lookup_buf_cap(&self, base: &HirExpr, st: &WpState) -> Option<LinearExpr> {
        match base {
            HirExpr::Ident { name, .. } => st.env_buf_cap.get(name).cloned(),
            _ => None,
        }
    }

    fn var_taint_status(&self, name: &str, st: &WpState) -> TaintStatus {
        let resolved = self.index.resolve_define(name);
        if is_source_ident_or_base(self.lang, resolved) {
            return TaintStatus::Tainted;
        }
        if st.env_tainted.get(resolved) == Some(&true) {
            return TaintStatus::Tainted;
        }
        if st.env_uncertain.contains(resolved) {
            return TaintStatus::Uncertain;
        }
        if matches!(st.env_str.get(resolved), Some(StrSym::Const(_)))
            || st.env_tainted.get(resolved) == Some(&false)
            || self.index.immutable_globals.contains_key(resolved)
        {
            return TaintStatus::ProvablyClean;
        }
        TaintStatus::Uncertain
    }

    fn eval_taint_and_vars(
        &self,
        expr: &HirExpr,
        st: &WpState,
        sink_vars: &mut HashSet<SmtVar>,
        depth: usize,
    ) -> TaintStatus {
        if depth >= MAX_WP_EXPR_DEPTH {
            return TaintStatus::Uncertain;
        }
        match expr {
            HirExpr::Lit { .. } => TaintStatus::ProvablyClean,

            HirExpr::Ident { name, .. } => {
                let resolved = self.index.resolve_define(name);
                if resolved != name && resolved.parse::<i128>().is_ok() {
                    return TaintStatus::ProvablyClean;
                }
                if is_source_ident_or_base(self.lang, resolved) {
                    sink_vars.insert(SmtVar(resolved.to_string()));
                    return TaintStatus::Tainted;
                }
                if st.env_tainted.get(resolved) == Some(&true) {
                    if let Some(StrSym::Sym { var, .. }) = st.env_str.get(resolved) {
                        sink_vars.insert(var.clone());
                    } else if let Some(lin) = st.env_lin.get(resolved) {
                        for v in lin.terms.keys() {
                            if st.source_vars.contains(v) {
                                sink_vars.insert(v.clone());
                            }
                        }
                    } else {
                        sink_vars.insert(SmtVar(resolved.to_string()));
                    }
                    return TaintStatus::Tainted;
                }
                if st.env_uncertain.contains(resolved) {
                    return TaintStatus::Uncertain;
                }
                if matches!(st.env_str.get(resolved), Some(StrSym::Const(_)))
                    || st.env_tainted.get(resolved) == Some(&false)
                    || self.index.immutable_globals.contains_key(resolved)
                {
                    return TaintStatus::ProvablyClean;
                }
                TaintStatus::Uncertain
            }

            HirExpr::Index { base, index, .. } => {
                if let Some(src_key) = self.extract_source_index_key(base, index) {
                    sink_vars.insert(SmtVar(src_key));
                    return TaintStatus::Tainted;
                }
                let bt = self.eval_taint_and_vars(base, st, sink_vars, depth + 1);
                if bt == TaintStatus::Tainted {
                    TaintStatus::Tainted
                } else {
                    TaintStatus::Uncertain
                }
            }

            HirExpr::Field { base, field, .. } => {
                if let HirExpr::Ident { name: bname, .. } = base.as_ref() {
                    if eval_well_known_static_field(bname, field).is_some() {
                        return TaintStatus::ProvablyClean;
                    }
                    let qual = format!("{bname}.{field}");
                    if self.index.immutable_globals.contains_key(&qual) {
                        return TaintStatus::ProvablyClean;
                    }
                    if is_source_ident_or_base(self.lang, &qual) || is_source_field(bname, field) {
                        sink_vars.insert(SmtVar(qual));
                        return TaintStatus::Tainted;
                    }
                }
                let bt = self.eval_taint_and_vars(base, st, sink_vars, depth + 1);
                if bt == TaintStatus::Tainted {
                    if let Some(StrSym::Sym { var, tainted: true }) = self.eval_str(expr, st, 0) {
                        sink_vars.insert(var);
                    }
                    TaintStatus::Tainted
                } else {
                    TaintStatus::Uncertain
                }
            }

            HirExpr::Binary { left, right, .. } => {
                let lt = self.eval_taint_and_vars(left, st, sink_vars, depth + 1);
                let rt = self.eval_taint_and_vars(right, st, sink_vars, depth + 1);
                lt.join(rt)
            }

            HirExpr::Unary { operand, .. } => {
                self.eval_taint_and_vars(operand, st, sink_vars, depth + 1)
            }

            HirExpr::Cast { expr: inner, .. } => {
                let inner_t = self.eval_taint_and_vars(inner, st, sink_vars, depth + 1);
                if inner_t == TaintStatus::ProvablyClean {
                    TaintStatus::ProvablyClean
                } else {
                    TaintStatus::Uncertain
                }
            }

            HirExpr::Template { parts, .. } => {
                let mut acc = TaintStatus::ProvablyClean;
                for p in parts {
                    if let HirTemplatePart::Expr(e) = p {
                        let pt = self.eval_taint_and_vars(e, st, sink_vars, depth + 1);
                        acc = acc.join(pt);
                    }
                }
                acc
            }

            HirExpr::Call { callee, args, .. } => {
                let (raw_full, raw_method, recv_expr) = extract_callee_info(callee);
                let resolved_method = self.index.resolve_define(&raw_method).to_string();
                let resolved_full = if resolved_method != raw_method && !raw_full.contains('.') {
                    resolved_method.clone()
                } else {
                    raw_full
                };
                if is_external_source_call(self.lang, &resolved_full, &resolved_method).is_some() {
                    let key = if let Some(a0) = args.first()
                        && let HirExpr::Lit {
                            value: HirLiteral::Str(k),
                            ..
                        } = &a0.value
                    {
                        format!("{resolved_full}({k})")
                    } else {
                        resolved_full
                    };
                    sink_vars.insert(SmtVar(key));
                    return TaintStatus::Tainted;
                }
                let mlow = resolved_method.to_ascii_lowercase();
                if is_taint_propagating_string_fn(&mlow) {
                    let mut acc = TaintStatus::ProvablyClean;
                    if let Some(r) = recv_expr {
                        acc = acc.join(self.eval_taint_and_vars(r, st, sink_vars, depth + 1));
                    }
                    for a in args {
                        acc =
                            acc.join(self.eval_taint_and_vars(&a.value, st, sink_vars, depth + 1));
                    }
                    return acc;
                }
                TaintStatus::Uncertain
            }

            HirExpr::Raw { text, .. } => {
                let t = text.trim();
                if t.parse::<i128>().is_ok() || t == "true" || t == "false" {
                    TaintStatus::ProvablyClean
                } else {
                    TaintStatus::Uncertain
                }
            }

            _ => TaintStatus::Uncertain,
        }
    }
}

// =============================================================================
// Pure Algebraic & Pre-Scan Helpers
// =============================================================================

#[derive(Copy, Clone)]
enum StrPredKind {
    Prefix,
    Suffix,
    Contains,
}

enum FoldedAtom {
    Tautology,
    Contradiction,
    Atom(SmtAtom),
}

fn lower_str_eq_cmp(l: StrSym, r: StrSym, is_eq: bool) -> Vec<Vec<SmtAtom>> {
    match (l, r) {
        (StrSym::Const(a), StrSym::Const(b)) => {
            if (a == b) == is_eq {
                vec![vec![]]
            } else {
                vec![]
            }
        }
        (StrSym::Sym { var, .. }, StrSym::Const(lit))
        | (StrSym::Const(lit), StrSym::Sym { var, .. }) => {
            let atom = if is_eq {
                SmtAtom::StrEq(var, lit)
            } else {
                SmtAtom::StrNe(var, lit)
            };
            vec![vec![atom]]
        }
        (StrSym::Sym { var: a, .. }, StrSym::Sym { var: b, .. }) => {
            if a == b {
                return if is_eq { vec![vec![]] } else { vec![] };
            }
            let atom = if is_eq {
                SmtAtom::StrVarEq(a, b)
            } else {
                SmtAtom::StrVarNe(a, b)
            };
            vec![vec![atom]]
        }
    }
}

fn str_len_linear(ss: &StrSym) -> LinearExpr {
    match ss {
        StrSym::Const(s) => LinearExpr::from_const(s.len() as i128),
        StrSym::Sym { var, .. } => LinearExpr::from_var(SmtVar(format!("__len__{}", var.0))),
    }
}

fn flip_cmp(op: CmpOp) -> CmpOp {
    match op {
        CmpOp::Eq => CmpOp::Eq,
        CmpOp::Ne => CmpOp::Ne,
        CmpOp::Lt => CmpOp::Gt,
        CmpOp::Le => CmpOp::Ge,
        CmpOp::Gt => CmpOp::Lt,
        CmpOp::Ge => CmpOp::Le,
    }
}

/// Builds a `StrLenCmp` when comparing a single string length variable against an integer
/// constant (so `smt.rs` registers the string variable and links `__len__<var>`), or a
/// canonical `LinearCmp` otherwise.
fn build_linear_or_strlen_cmp(l: &LinearExpr, op: CmpOp, r: &LinearExpr) -> Option<FoldedAtom> {
    let diff = l.sub(r)?;
    if diff.terms.is_empty() {
        return Some(if op.eval(diff.constant, 0) {
            FoldedAtom::Tautology
        } else {
            FoldedAtom::Contradiction
        });
    }
    if diff.terms.len() == 1 {
        let (v, &c) = diff.terms.iter().next()?;
        if let Some(raw_str_var) = v.0.strip_prefix("__len__") {
            if c == 1
                && let Some(rhs) = diff.constant.checked_neg()
            {
                return Some(FoldedAtom::Atom(SmtAtom::StrLenCmp {
                    var: SmtVar(raw_str_var.to_string()),
                    op,
                    rhs,
                }));
            }
            if c == -1 {
                return Some(FoldedAtom::Atom(SmtAtom::StrLenCmp {
                    var: SmtVar(raw_str_var.to_string()),
                    op: flip_cmp(op),
                    rhs: diff.constant,
                }));
            }
        }
    }
    Some(FoldedAtom::Atom(SmtAtom::LinearCmp {
        lhs: diff,
        op,
        rhs: 0,
    }))
}

fn div_linear_by_const(lin: &LinearExpr, divisor: i128) -> Option<LinearExpr> {
    if divisor <= 0 {
        return None;
    }
    if lin.constant % divisor != 0 {
        return None;
    }
    let mut terms = std::collections::BTreeMap::new();
    for (v, &c) in &lin.terms {
        if c % divisor != 0 {
            return None;
        }
        let q = c.checked_div(divisor)?;
        if q != 0 {
            terms.insert(v.clone(), q);
        }
    }
    Some(LinearExpr {
        terms,
        constant: lin.constant.checked_div(divisor)?,
    })
}

fn is_null_literal_expr(expr: &HirExpr) -> bool {
    match expr {
        HirExpr::Lit {
            value: HirLiteral::Null,
            ..
        } => true,
        HirExpr::Ident { name, .. } => {
            matches!(name.as_str(), "NULL" | "nullptr" | "null" | "None" | "nil")
        }
        HirExpr::Cast { expr: inner, .. } => is_null_literal_expr(inner),
        _ => false,
    }
}

fn is_zero_literal_expr(expr: &HirExpr) -> bool {
    matches!(
        expr,
        HirExpr::Lit {
            value: HirLiteral::Int(0),
            ..
        }
    )
}

fn is_terminating_call(expr: &HirExpr) -> bool {
    let HirExpr::Call { callee, .. } = expr else {
        return false;
    };
    let (_, m, _) = extract_callee_info(callee);
    matches!(
        m.to_ascii_lowercase().as_str(),
        "exit" | "_exit" | "die" | "abort" | "panic" | "quick_exit"
    )
}

fn is_builtin_constant(name: &str) -> bool {
    matches!(
        name,
        "INT_MAX"
            | "INT_MIN"
            | "SHRT_MAX"
            | "SHRT_MIN"
            | "CHAR_MAX"
            | "CHAR_MIN"
            | "LLONG_MAX"
            | "LLONG_MIN"
            | "UINT_MAX"
            | "ULONG_MAX"
            | "true"
            | "false"
            | "NULL"
            | "nullptr"
            | "null"
            | "None"
            | "nil"
    )
}

fn is_static_or_self_base(base: &HirExpr) -> bool {
    match base {
        HirExpr::Ident { name, .. } => {
            matches!(
                name.as_str(),
                "this"
                    | "self"
                    | "super"
                    | "Math"
                    | "Integer"
                    | "Long"
                    | "Short"
                    | "Byte"
                    | "Double"
                    | "Float"
                    | "String"
                    | "System"
                    | "IO"
                    | "os"
                    | "sys"
                    | "re"
                    | "std"
                    | "cursor"
                    | "stmt"
                    | "conn"
                    | "db"
                    | "req"
                    | "request"
                    | "res"
                    | "response"
                    | "resp"
            )
        }
        _ => false,
    }
}

fn is_source_index_expr(lang: &str, base: &HirExpr, index: &HirExpr) -> bool {
    if matches!(
        index,
        HirExpr::Lit {
            value: HirLiteral::Str(_),
            ..
        }
    ) {
        return true;
    }
    match base {
        HirExpr::Ident { name, .. } => is_source_ident_or_base(lang, name),
        HirExpr::Field {
            base: b2, field, ..
        } => {
            if let HirExpr::Ident { name: bname, .. } = b2.as_ref() {
                let qual = format!("{bname}.{field}");
                is_source_ident_or_base(lang, &qual) || is_source_field(bname, field)
            } else {
                false
            }
        }
        _ => false,
    }
}

fn is_pure_readonly_method(mlow: &str) -> bool {
    matches!(
        mlow,
        "startswith"
            | "endswith"
            | "contains"
            | "includes"
            | "equals"
            | "equalsignorecase"
            | "length"
            | "len"
            | "size"
            | "count"
            | "charat"
            | "indexof"
            | "lastindexof"
            | "find"
            | "rfind"
            | "substring"
            | "substr"
            | "slice"
            | "trim"
            | "strip"
            | "lstrip"
            | "rstrip"
            | "tolowercase"
            | "touppercase"
            | "lower"
            | "upper"
            | "split"
            | "replace"
            | "replaceall"
            | "get"
            | "isempty"
            | "matches"
            | "ismatch"
            | "tostring"
            | "strlen"
            | "wcslen"
            | "mb_strlen"
            | "strcmp"
    )
}

fn is_taint_propagating_string_fn(mlow: &str) -> bool {
    matches!(
        mlow,
        "sprintf"
            | "format"
            | "concat"
            | "trim"
            | "strip"
            | "lstrip"
            | "rstrip"
            | "lower"
            | "upper"
            | "tolowercase"
            | "touppercase"
            | "substring"
            | "substr"
            | "slice"
            | "replace"
            | "str_replace"
            | "replaceall"
            | "urlencode"
            | "rawurlencode"
            | "urldecode"
            | "rawurldecode"
            | "addslashes"
            | "base64_encode"
            | "base64_decode"
            | "tostring"
            | "str"
    )
}

/// Returns `true` for compile-time constant false loop conditions (`0`, `false`).
fn is_const_false_expr(expr: &HirExpr) -> bool {
    matches!(
        expr,
        HirExpr::Lit {
            value: HirLiteral::Int(0) | HirLiteral::Bool(false),
            ..
        }
    )
}

/// Collects root variable names that may be mutated indirectly inside `stmts` via index writes
/// (`buf[i] = ...`), field writes (`obj.f = ...`), or non-pure call arguments/receivers
/// (`recv(sock, data + len, ...)`, `strcpy(data, ...)`, `sb.append(...)`).
fn collect_deep_mutated_vars(stmts: &[HirStmt], out: &mut HashSet<String>, depth: usize) {
    if depth >= MAX_WP_DEPTH {
        return;
    }
    for stmt in stmts {
        match stmt {
            HirStmt::VarDecl { init, .. } => {
                if let Some(e) = init {
                    collect_deep_mutated_expr(e, out, 0);
                }
            }
            HirStmt::Assign { target, value, .. } => {
                collect_deep_mutated_target(target, out);
                collect_deep_mutated_expr(value, out, 0);
            }
            HirStmt::Expr { expr, .. } => collect_deep_mutated_expr(expr, out, 0),
            HirStmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                collect_deep_mutated_expr(cond, out, 0);
                collect_deep_mutated_vars(then_body, out, depth + 1);
                collect_deep_mutated_vars(else_body, out, depth + 1);
            }
            HirStmt::Switch {
                scrutinee,
                arms,
                default,
                ..
            } => {
                collect_deep_mutated_expr(scrutinee, out, 0);
                for a in arms {
                    collect_deep_mutated_vars(&a.body, out, depth + 1);
                }
                collect_deep_mutated_vars(default, out, depth + 1);
            }
            HirStmt::Loop {
                init,
                cond,
                update,
                body,
                ..
            } => {
                if let Some(i) = init {
                    collect_deep_mutated_vars(std::slice::from_ref(i.as_ref()), out, depth + 1);
                }
                if let Some(c) = cond {
                    collect_deep_mutated_expr(c, out, 0);
                }
                if let Some(u) = update {
                    collect_deep_mutated_vars(std::slice::from_ref(u.as_ref()), out, depth + 1);
                }
                collect_deep_mutated_vars(body, out, depth + 1);
            }
            HirStmt::Try {
                body,
                catches,
                finally,
                ..
            } => {
                collect_deep_mutated_vars(body, out, depth + 1);
                for c in catches {
                    collect_deep_mutated_vars(&c.body, out, depth + 1);
                }
                collect_deep_mutated_vars(finally, out, depth + 1);
            }
            HirStmt::Return { value, .. } | HirStmt::Throw { value, .. } => {
                if let Some(e) = value {
                    collect_deep_mutated_expr(e, out, 0);
                }
            }
            HirStmt::Block { stmts, .. } => collect_deep_mutated_vars(stmts, out, depth + 1),
            HirStmt::Break { .. } | HirStmt::Continue { .. } | HirStmt::LocalFn(_) => {}
        }
    }
}

fn collect_deep_mutated_target(target: &HirTarget, out: &mut HashSet<String>) {
    match target {
        HirTarget::Index { base, .. } | HirTarget::Field { base, .. } => {
            if let Some(r) = extract_ptr_root(base) {
                out.insert(r);
            }
        }
        HirTarget::Destructure(items) => {
            for t in items {
                collect_deep_mutated_target(t, out);
            }
        }
        _ => {}
    }
}

fn collect_deep_mutated_expr(expr: &HirExpr, out: &mut HashSet<String>, depth: usize) {
    if depth >= MAX_WP_EXPR_DEPTH {
        return;
    }
    match expr {
        HirExpr::Call { callee, args, .. } => {
            let (_, m, recv) = extract_callee_info(callee);
            let mlow = m.to_ascii_lowercase();
            if !is_pure_readonly_method(&mlow) {
                if let Some(r) = recv
                    && let Some(root) = extract_ptr_root(r)
                {
                    out.insert(root);
                }
                for a in args {
                    if let Some(root) = extract_ptr_root(&a.value) {
                        out.insert(root);
                    }
                }
            }
            if let Some(r) = recv {
                collect_deep_mutated_expr(r, out, depth + 1);
            }
            for a in args {
                collect_deep_mutated_expr(&a.value, out, depth + 1);
            }
        }
        HirExpr::AssignExpr { target, value, .. } => {
            collect_deep_mutated_target(target, out);
            collect_deep_mutated_expr(value, out, depth + 1);
        }
        HirExpr::Binary { left, right, .. } => {
            collect_deep_mutated_expr(left, out, depth + 1);
            collect_deep_mutated_expr(right, out, depth + 1);
        }
        HirExpr::Unary { operand, .. }
        | HirExpr::Cast { expr: operand, .. }
        | HirExpr::Deref { expr: operand, .. }
        | HirExpr::AddressOf { expr: operand, .. } => {
            collect_deep_mutated_expr(operand, out, depth + 1);
        }
        HirExpr::Ternary {
            cond,
            then_expr,
            else_expr,
            ..
        } => {
            collect_deep_mutated_expr(cond, out, depth + 1);
            collect_deep_mutated_expr(then_expr, out, depth + 1);
            collect_deep_mutated_expr(else_expr, out, depth + 1);
        }
        HirExpr::Index { base, index, .. } => {
            collect_deep_mutated_expr(base, out, depth + 1);
            collect_deep_mutated_expr(index, out, depth + 1);
        }
        HirExpr::Field { base, .. } => collect_deep_mutated_expr(base, out, depth + 1),
        HirExpr::List { elements, .. } => {
            for e in elements {
                collect_deep_mutated_expr(e, out, depth + 1);
            }
        }
        HirExpr::Map { entries, .. } => {
            for (k, v) in entries {
                if let Some(ke) = k {
                    collect_deep_mutated_expr(ke, out, depth + 1);
                }
                collect_deep_mutated_expr(v, out, depth + 1);
            }
        }
        HirExpr::Template { parts, .. } => {
            for p in parts {
                if let HirTemplatePart::Expr(e) = p {
                    collect_deep_mutated_expr(e, out, depth + 1);
                }
            }
        }
        HirExpr::Lit { .. }
        | HirExpr::Ident { .. }
        | HirExpr::Closure { .. }
        | HirExpr::Raw { .. } => {}
    }
}

/// Extracts the root variable name from a pointer/buffer expression (`data`, `&data`,
/// `data + offset`, `&data[i]`, `(char *)data`, `*p`).
fn extract_ptr_root(expr: &HirExpr) -> Option<String> {
    match expr {
        HirExpr::Ident { name, .. } => Some(name.clone()),
        HirExpr::AddressOf { expr, .. }
        | HirExpr::Deref { expr, .. }
        | HirExpr::Cast { expr, .. } => extract_ptr_root(expr),
        HirExpr::Index { base, .. } | HirExpr::Field { base, .. } => extract_ptr_root(base),
        HirExpr::Binary {
            op: BinOp::Add | BinOp::Sub,
            left,
            ..
        } => extract_ptr_root(left),
        _ => None,
    }
}

/// Collects `root` and every variable currently sharing its alias class in `st.env_alias`.
fn collect_alias_group(root: &str, st: &WpState) -> Vec<String> {
    let mut out = vec![root.to_string()];
    if let Some(alias_id) = st.env_alias.get(root) {
        for (k, v) in &st.env_alias {
            if v == alias_id && k != root {
                out.push(k.clone());
            }
        }
    }
    out
}

/// Returns `true` if `expr` contains ANY function/method call that is not a provably pure
/// read-only primitive. In imperative languages, two distinct calls to an unmodeled function
/// (`rand()`, `next()`, `globalReturnsTrueOrFalse()`, etc.) may return different results, so
/// equating them via EUF `BoolPred` would be unsound.
fn contains_impure_call(expr: &HirExpr) -> bool {
    match expr {
        HirExpr::Call { callee, args, .. } => {
            let (_, m, recv) = extract_callee_info(callee);
            let mlow = m.to_ascii_lowercase();
            if !is_pure_readonly_method(&mlow) {
                return true;
            }
            if recv.is_some_and(contains_impure_call) {
                return true;
            }
            args.iter().any(|a| contains_impure_call(&a.value))
        }
        HirExpr::Binary { left, right, .. } => {
            contains_impure_call(left) || contains_impure_call(right)
        }
        HirExpr::Unary { operand, .. }
        | HirExpr::Cast { expr: operand, .. }
        | HirExpr::Deref { expr: operand, .. }
        | HirExpr::AddressOf { expr: operand, .. } => contains_impure_call(operand),
        HirExpr::Field { base, .. } => contains_impure_call(base),
        HirExpr::Index { base, index, .. } => {
            contains_impure_call(base) || contains_impure_call(index)
        }
        HirExpr::Ternary {
            cond,
            then_expr,
            else_expr,
            ..
        } => {
            contains_impure_call(cond)
                || contains_impure_call(then_expr)
                || contains_impure_call(else_expr)
        }
        _ => false,
    }
}

fn build_versioned_key(expr: &HirExpr, st: &WpState, out: &mut String, depth: usize) -> Option<()> {
    if depth >= MAX_WP_EXPR_DEPTH {
        return None;
    }
    match expr {
        HirExpr::Ident { name, .. } => {
            out.push_str(name);
            if let Some(&v) = st.var_versions.get(name)
                && v > 0
            {
                out.push('#');
                out.push_str(&v.to_string());
            }
            Some(())
        }
        HirExpr::Field { base, field, .. } => {
            build_versioned_key(base, st, out, depth + 1)?;
            out.push('.');
            out.push_str(field);
            Some(())
        }
        HirExpr::Lit { value, .. } => {
            match value {
                HirLiteral::Int(n) => out.push_str(&n.to_string()),
                HirLiteral::Bool(b) => out.push_str(&b.to_string()),
                HirLiteral::Str(s) => {
                    out.push('"');
                    out.push_str(s);
                    out.push('"');
                }
                HirLiteral::Null => out.push_str("null"),
                _ => return None,
            }
            Some(())
        }
        HirExpr::Call { callee, args, .. } => {
            build_versioned_key(callee, st, out, depth + 1)?;
            out.push('(');
            for (i, a) in args.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                build_versioned_key(&a.value, st, out, depth + 1)?;
            }
            out.push(')');
            Some(())
        }
        HirExpr::Binary {
            op, left, right, ..
        } => {
            out.push('(');
            build_versioned_key(left, st, out, depth + 1)?;
            out.push_str(&format!("{op:?}"));
            build_versioned_key(right, st, out, depth + 1)?;
            out.push(')');
            Some(())
        }
        HirExpr::Unary { op, operand, .. } => {
            out.push_str(&format!("{op:?}("));
            build_versioned_key(operand, st, out, depth + 1)?;
            out.push(')');
            Some(())
        }
        _ => None,
    }
}

// =============================================================================
// Fast Pre-Scan (Conditional Detection + Pointer Discovery + Static Site Table)
// =============================================================================

fn collect_prescan_ptrs(stmts: &[HirStmt], out: &mut HashSet<String>, depth: usize) {
    if depth >= MAX_WP_DEPTH {
        return;
    }
    for stmt in stmts {
        match stmt {
            HirStmt::VarDecl {
                target: HirTarget::Ident(name),
                ty,
                init,
                ..
            } => {
                let is_ptr_ty = ty.as_deref().is_some_and(|t| t.contains('*'));
                let is_ptr_init = init.as_ref().is_some_and(|e| match e {
                    HirExpr::Lit {
                        value: HirLiteral::Null,
                        ..
                    }
                    | HirExpr::AddressOf { .. } => true,
                    HirExpr::Ident { name: n, .. } => matches!(n.as_str(), "NULL" | "nullptr"),
                    HirExpr::Cast { ty, .. } => ty.contains('*'),
                    HirExpr::Call { callee, .. } => {
                        let (_, m, _) = extract_callee_info(callee);
                        matches!(
                            m.to_ascii_lowercase().as_str(),
                            "malloc" | "calloc" | "realloc" | "alloca" | "_alloca"
                        )
                    }
                    _ => false,
                });
                if is_ptr_ty || is_ptr_init {
                    out.insert(name.clone());
                }
            }
            HirStmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                collect_prescan_ptrs_in_expr(cond, out, 0);
                collect_prescan_ptrs(then_body, out, depth + 1);
                collect_prescan_ptrs(else_body, out, depth + 1);
            }
            HirStmt::Switch {
                scrutinee,
                arms,
                default,
                ..
            } => {
                collect_prescan_ptrs_in_expr(scrutinee, out, 0);
                for a in arms {
                    collect_prescan_ptrs(&a.body, out, depth + 1);
                }
                collect_prescan_ptrs(default, out, depth + 1);
            }
            HirStmt::Loop {
                init, cond, body, ..
            } => {
                if let Some(i) = init {
                    collect_prescan_ptrs(std::slice::from_ref(i.as_ref()), out, depth + 1);
                }
                if let Some(c) = cond {
                    collect_prescan_ptrs_in_expr(c, out, 0);
                }
                collect_prescan_ptrs(body, out, depth + 1);
            }
            HirStmt::Assign { value, .. } | HirStmt::Expr { expr: value, .. } => {
                collect_prescan_ptrs_in_expr(value, out, 0);
            }
            HirStmt::Return { value: Some(v), .. } | HirStmt::Throw { value: Some(v), .. } => {
                collect_prescan_ptrs_in_expr(v, out, 0);
            }
            HirStmt::Try {
                body,
                catches,
                finally,
                ..
            } => {
                collect_prescan_ptrs(body, out, depth + 1);
                for c in catches {
                    collect_prescan_ptrs(&c.body, out, depth + 1);
                }
                collect_prescan_ptrs(finally, out, depth + 1);
            }
            HirStmt::Block { stmts, .. } => collect_prescan_ptrs(stmts, out, depth + 1),
            _ => {}
        }
    }
}

fn collect_prescan_ptrs_in_expr(expr: &HirExpr, out: &mut HashSet<String>, depth: usize) {
    if depth >= MAX_WP_EXPR_DEPTH {
        return;
    }
    match expr {
        HirExpr::Deref { expr: inner, .. } => {
            if let HirExpr::Ident { name, .. } = inner.as_ref() {
                out.insert(name.clone());
            }
            collect_prescan_ptrs_in_expr(inner, out, depth + 1);
        }
        HirExpr::Binary {
            op, left, right, ..
        } => {
            if matches!(op, BinOp::Eq | BinOp::Ne | BinOp::Is | BinOp::IsNot) {
                if is_null_literal_expr(right)
                    && let HirExpr::Ident { name, .. } = left.as_ref()
                {
                    out.insert(name.clone());
                } else if is_null_literal_expr(left)
                    && let HirExpr::Ident { name, .. } = right.as_ref()
                {
                    out.insert(name.clone());
                }
            }
            collect_prescan_ptrs_in_expr(left, out, depth + 1);
            collect_prescan_ptrs_in_expr(right, out, depth + 1);
        }
        HirExpr::Unary { operand, .. } | HirExpr::Cast { expr: operand, .. } => {
            collect_prescan_ptrs_in_expr(operand, out, depth + 1);
        }
        HirExpr::Ternary {
            cond,
            then_expr,
            else_expr,
            ..
        } => {
            collect_prescan_ptrs_in_expr(cond, out, depth + 1);
            collect_prescan_ptrs_in_expr(then_expr, out, depth + 1);
            collect_prescan_ptrs_in_expr(else_expr, out, depth + 1);
        }
        HirExpr::Call { callee, args, .. } => {
            collect_prescan_ptrs_in_expr(callee, out, depth + 1);
            for a in args {
                collect_prescan_ptrs_in_expr(&a.value, out, depth + 1);
            }
        }
        _ => {}
    }
}

fn prescan_stmts(index: &FileIndex<'_>, stmts: &[HirStmt], pre: &mut PrescanInfo, depth: usize) {
    if depth >= MAX_WP_DEPTH {
        return;
    }
    for stmt in stmts {
        match stmt {
            HirStmt::VarDecl {
                target, init, span, ..
            } => {
                prescan_target(index, target, *span, pre, 0);
                if let Some(e) = init {
                    prescan_expr(index, e, pre, 0);
                }
            }
            HirStmt::Assign {
                target,
                op,
                value,
                span,
            } => {
                if *op == AssignOp::Assign
                    && let HirTarget::Ident(name) = target
                    && pre.ptr_vars.contains(name)
                    && matches!(
                        value,
                        HirExpr::Lit {
                            value: HirLiteral::Int(_) | HirLiteral::Float(_) | HirLiteral::Bool(_),
                            ..
                        }
                    )
                {
                    pre.has_fault_or_sink = true;
                    pre.ast_sites.insert((22, (span.start, span.end)));
                }
                prescan_target(index, target, *span, pre, 0);
                prescan_expr(index, value, pre, 0);
            }
            HirStmt::Expr { expr, .. } => prescan_expr(index, expr, pre, 0),
            HirStmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                pre.has_conditional = true;
                prescan_expr(index, cond, pre, 0);
                prescan_stmts(index, then_body, pre, depth + 1);
                prescan_stmts(index, else_body, pre, depth + 1);
            }
            HirStmt::Switch {
                scrutinee,
                arms,
                default,
                ..
            } => {
                pre.has_conditional = true;
                prescan_expr(index, scrutinee, pre, 0);
                for a in arms {
                    for p in &a.patterns {
                        prescan_expr(index, p, pre, 0);
                    }
                    prescan_stmts(index, &a.body, pre, depth + 1);
                }
                prescan_stmts(index, default, pre, depth + 1);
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
                    prescan_stmts(index, std::slice::from_ref(i.as_ref()), pre, depth + 1);
                }
                if let Some(c) = cond {
                    prescan_expr(index, c, pre, 0);
                }
                if let Some(u) = update {
                    prescan_stmts(index, std::slice::from_ref(u.as_ref()), pre, depth + 1);
                }
                if let Some(ie) = iter_expr {
                    prescan_expr(index, ie, pre, 0);
                }
                prescan_stmts(index, body, pre, depth + 1);
            }
            HirStmt::Try {
                body,
                catches,
                finally,
                ..
            } => {
                prescan_stmts(index, body, pre, depth + 1);
                for c in catches {
                    prescan_stmts(index, &c.body, pre, depth + 1);
                }
                prescan_stmts(index, finally, pre, depth + 1);
            }
            HirStmt::Return { value, .. } | HirStmt::Throw { value, .. } => {
                if let Some(e) = value {
                    prescan_expr(index, e, pre, 0);
                }
            }
            HirStmt::Block { stmts, .. } => prescan_stmts(index, stmts, pre, depth + 1),
            HirStmt::Break { .. } | HirStmt::Continue { .. } | HirStmt::LocalFn(_) => {}
        }
    }
}

fn prescan_target(
    index: &FileIndex<'_>,
    target: &HirTarget,
    span: Span,
    pre: &mut PrescanInfo,
    depth: usize,
) {
    if depth >= MAX_WP_EXPR_DEPTH {
        return;
    }
    match target {
        HirTarget::Index { base, index: idx } => {
            prescan_expr(index, base, pre, depth + 1);
            prescan_expr(index, idx, pre, depth + 1);
            if !is_source_index_expr(index.lang, base, idx) {
                pre.has_fault_or_sink = true;
                pre.ast_sites.insert((26, (span.start, span.end)));
                pre.ast_sites.insert((27, (span.start, span.end)));
            }
        }
        HirTarget::Field { base, field } => {
            prescan_expr(index, base, pre, depth + 1);
            if !is_static_or_self_base(base) {
                pre.has_fault_or_sink = true;
                pre.ast_sites.insert((22, (span.start, span.end)));
            }
            if field.eq_ignore_ascii_case("CommandText") {
                pre.has_fault_or_sink = true;
                pre.ast_sites.insert((1, (span.start, span.end)));
            }
        }
        HirTarget::Destructure(items) => {
            for t in items {
                prescan_target(index, t, span, pre, depth + 1);
            }
        }
        HirTarget::Ident(_) | HirTarget::Wildcard => {}
    }
}

fn prescan_expr(index: &FileIndex<'_>, expr: &HirExpr, pre: &mut PrescanInfo, depth: usize) {
    if depth >= MAX_WP_EXPR_DEPTH {
        return;
    }
    match expr {
        HirExpr::Binary {
            op,
            left,
            right,
            span,
        } => {
            if matches!(op, BinOp::Div | BinOp::Mod) {
                pre.has_fault_or_sink = true;
                pre.ast_sites.insert((28, (span.start, span.end)));
            }
            prescan_expr(index, left, pre, depth + 1);
            prescan_expr(index, right, pre, depth + 1);
        }
        HirExpr::Ternary {
            cond,
            then_expr,
            else_expr,
            ..
        } => {
            pre.has_conditional = true;
            prescan_expr(index, cond, pre, depth + 1);
            prescan_expr(index, then_expr, pre, depth + 1);
            prescan_expr(index, else_expr, pre, depth + 1);
        }
        HirExpr::Deref { expr: inner, span } => {
            pre.has_fault_or_sink = true;
            pre.ast_sites.insert((22, (span.start, span.end)));
            prescan_expr(index, inner, pre, depth + 1);
        }
        HirExpr::Field {
            base,
            optional,
            span,
            ..
        } => {
            if !*optional && !is_static_or_self_base(base) {
                pre.has_fault_or_sink = true;
                pre.ast_sites.insert((22, (span.start, span.end)));
            }
            prescan_expr(index, base, pre, depth + 1);
        }
        HirExpr::Index {
            base,
            index: idx,
            optional,
            span,
        } => {
            if !*optional && !is_source_index_expr(index.lang, base, idx) {
                pre.has_fault_or_sink = true;
                pre.ast_sites.insert((26, (span.start, span.end)));
                pre.ast_sites.insert((27, (span.start, span.end)));
            }
            prescan_expr(index, base, pre, depth + 1);
            prescan_expr(index, idx, pre, depth + 1);
        }
        HirExpr::Call {
            callee, args, span, ..
        } => {
            let (raw_full, raw_method, recv_expr) = extract_callee_info(callee);
            let resolved_method = index.resolve_define(&raw_method).to_string();
            let resolved_full = if resolved_method != raw_method && !raw_full.contains('.') {
                resolved_method.clone()
            } else {
                raw_full
            };
            if let Some(spec) =
                lookup_sink_spec(index.lang, &resolved_full, &resolved_method, args.len())
            {
                pre.has_fault_or_sink = true;
                pre.ast_sites
                    .insert((spec.grammar.rule_id(), (span.start, span.end)));
            }
            if matches!(
                resolved_method.to_ascii_lowercase().as_str(),
                "snprintf" | "_snprintf" | "snwprintf" | "_snwprintf"
            ) && args.len() > 2
            {
                pre.has_fault_or_sink = true;
                pre.ast_sites.insert((25, (span.start, span.end)));
            }
            if let Some(r) = recv_expr {
                prescan_expr(index, r, pre, depth + 1);
            }
            for a in args {
                prescan_expr(index, &a.value, pre, depth + 1);
            }
        }
        HirExpr::Unary { operand, .. }
        | HirExpr::Cast { expr: operand, .. }
        | HirExpr::AddressOf { expr: operand, .. } => {
            prescan_expr(index, operand, pre, depth + 1);
        }
        HirExpr::Template { parts, .. } => {
            for p in parts {
                if let HirTemplatePart::Expr(e) = p {
                    prescan_expr(index, e, pre, depth + 1);
                }
            }
        }
        HirExpr::List { elements, .. } => {
            for e in elements {
                prescan_expr(index, e, pre, depth + 1);
            }
        }
        HirExpr::Map { entries, .. } => {
            for (k, v) in entries {
                if let Some(ke) = k {
                    prescan_expr(index, ke, pre, depth + 1);
                }
                prescan_expr(index, v, pre, depth + 1);
            }
        }
        HirExpr::AssignExpr {
            target,
            value,
            span,
            ..
        } => {
            prescan_target(index, target, *span, pre, depth + 1);
            prescan_expr(index, value, pre, depth + 1);
        }
        HirExpr::Lit { .. }
        | HirExpr::Ident { .. }
        | HirExpr::Closure { .. }
        | HirExpr::Raw { .. } => {}
    }
}

#[cfg(test)]
mod tests {
    use ironoak::{Language, Parser};
    use ironoak_hir::lower_to_hir;

    use super::*;

    fn run_wp_all(lang_name: &'static str, src: &str) -> WpOutcome {
        let lang = Language::by_name(lang_name).expect("supported language");
        let mut parser = Parser::new(lang);
        let tree = parser.parse(src).expect("parse ok");
        let hir = lower_to_hir(lang_name, &tree, src);
        let index = FileIndex::build(&hir, src);
        let mut merged = WpOutcome::default();
        if !hir.top_stmts.is_empty() {
            let o = analyze_unit_wp(&index, &RunUnit::TopStmts(&hir.top_stmts));
            merged.replay_plans.extend(o.replay_plans);
            merged.refuted_safe.extend(o.refuted_safe);
        }
        for f in &hir.functions {
            if !f.body.is_empty() {
                let o = analyze_unit_wp(&index, &RunUnit::Func(f));
                merged.replay_plans.extend(o.replay_plans);
                merged.refuted_safe.extend(o.refuted_safe);
            }
        }
        for c in &hir.classes {
            for m in &c.methods {
                if !m.body.is_empty() {
                    let o = analyze_unit_wp(&index, &RunUnit::Func(m));
                    merged.replay_plans.extend(o.replay_plans);
                    merged.refuted_safe.extend(o.refuted_safe);
                }
            }
        }
        merged
    }

    #[test]
    fn test_wp_coupled_lia_must_fault_synthesizes_exact_model() {
        let src = r#"
void f(int a, int b) {
    if (a > 10 && a < 20) {
        if (b == a + 5) {
            if (a + b == 31) {
                int y = 100 / (b - 18);
            }
        }
    }
}
"#;
        let out = run_wp_all("c", src);
        assert!(
            out.replay_plans.iter().any(|p| {
                p.int_name_overrides.get("a") == Some(&13)
                    && p.int_name_overrides.get("b") == Some(&18)
            }),
            "expected WP to synthesize a=13, b=18 witness, got: {:?}",
            out.replay_plans
        );
        assert!(
            !out.refuted_safe.iter().any(|(rid, _)| *rid == 28),
            "must-fault div0 must NOT be refuted safe"
        );
    }

    #[test]
    fn test_wp_unguarded_helper_no_replay_no_refutation() {
        let src = "int helper(int x) { return 100 / x; }";
        let out = run_wp_all("c", src);
        assert!(
            out.replay_plans.is_empty(),
            "unguarded helper param must not synthesize fault replay plan: {:?}",
            out.replay_plans
        );
        assert!(
            !out.refuted_safe.iter().any(|(rid, _)| *rid == 28),
            "unguarded helper div0 must not be falsely refuted"
        );
    }

    #[test]
    fn test_wp_string_length_prefix_guarded_sqli_witness() {
        let src = r#"
@app.route("/search")
def route(role, token, q):
    if role == "admin" and len(token) >= 8 and token.startswith("tok_"):
        cursor.execute("SELECT * FROM u WHERE n='" + q + "'")
"#;
        let out = run_wp_all("python", src);
        assert!(
            out.replay_plans.iter().any(|p| {
                p.str_name_overrides.get("role").map(String::as_str) == Some("admin")
                    && p.str_name_overrides
                        .get("token")
                        .is_some_and(|t| t.len() >= 8 && t.starts_with("tok_"))
                    && !p.str_name_overrides.contains_key("q")
            }),
            "expected WP to pin role='admin' and token='tok_...' while leaving q free, got: {:?}",
            out.replay_plans
        );
        assert!(!out.refuted_safe.iter().any(|(rid, _)| *rid == 1));
    }

    #[test]
    fn test_wp_unsat_refutations_correlated_dead_bounds_null_ternary() {
        // 1. Correlated-branch PHP SQLi safe
        let php_safe = r#"<?php
if ($mode == "A") {
    $val = "safe";
} else {
    $val = $_GET['x'];
}
if ($mode == "A") {
    mysqli_query($c, "SELECT * FROM u WHERE id=" . $val);
}
?>"#;
        let o_php = run_wp_all("php", php_safe);
        assert!(
            o_php.refuted_safe.iter().any(|(rid, _)| *rid == 1),
            "correlated safe PHP SQLi must be UNSAT-refuted, got: {:?}",
            o_php.refuted_safe
        );

        // 2. Java ternary constant-folded safe arm (7*42 - 86 = 208 > 200 -> "safe")
        let java_safe = r#"
class T {
    void f(String param) {
        int num = 86;
        String bar = (7 * 42) - num > 200 ? "safe" : param;
        stmt.execute(bar);
    }
}
"#;
        let o_java_safe = run_wp_all("java", java_safe);
        assert!(
            o_java_safe.refuted_safe.iter().any(|(rid, _)| *rid == 1),
            "Java ternary picking 'safe' must be UNSAT-refuted, got: {:?}",
            o_java_safe.refuted_safe
        );

        // 2b. Java ternary picking `param` arm (7*42 - 106 = 188 <= 200 -> param!) MUST NOT refute!
        let java_unsafe = r#"
class T {
    void f(String param) {
        int num = 106;
        String bar = (7 * 42) - num > 200 ? "safe" : param;
        stmt.execute(bar);
    }
}
"#;
        let o_java_unsafe = run_wp_all("java", java_unsafe);
        assert!(
            !o_java_unsafe.refuted_safe.iter().any(|(rid, _)| *rid == 1),
            "Java ternary picking `param` arm (188 <= 200) must NOT be refuted, got: {:?}",
            o_java_unsafe.refuted_safe
        );

        // 3. Dead branch UNSAT div-by-zero
        let c_dead = r#"
void dead(int x) {
    if (x > 10) {
        if (x < 5) {
            int z = 100 / 0;
        }
    }
}
"#;
        let o_dead = run_wp_all("c", c_dead);
        assert!(
            o_dead.refuted_safe.iter().any(|(rid, _)| *rid == 28),
            "dead branch div0 must be UNSAT-refuted, got: {:?}",
            o_dead.refuted_safe
        );

        // 4. Guarded bounds UNSAT
        let c_bounds = r#"
void guarded_buf(int n) {
    if (n >= 0 && n < 10) {
        int buf[10];
        buf[n] = 1;
    }
}
"#;
        let o_bounds = run_wp_all("c", c_bounds);
        assert!(
            o_bounds.refuted_safe.iter().any(|(rid, _)| *rid == 26)
                && o_bounds.refuted_safe.iter().any(|(rid, _)| *rid == 27),
            "guarded array write must UNSAT-refute rules 26 & 27, got: {:?}",
            o_bounds.refuted_safe
        );

        // 5. Guarded NULL deref UNSAT (`if (p != NULL) { *p = 1; }` and early return)
        let c_null = r#"
void guarded_ptr(int *p) {
    if (p != NULL) {
        *p = 1;
    }
}
void early_ret(int *q) {
    if (q == NULL) return;
    int v = *q;
}
"#;
        let o_null = run_wp_all("c", c_null);
        assert!(
            o_null
                .refuted_safe
                .iter()
                .filter(|(rid, _)| *rid == 22)
                .count()
                >= 2,
            "guarded NULL derefs must be UNSAT-refuted, got: {:?}",
            o_null.refuted_safe
        );

        // 6. Early return div-by-zero guard
        let c_div_guard = r#"
int safe_div(int x) {
    if (x == 0) return 0;
    return 100 / x;
}
"#;
        let o_div = run_wp_all("c", c_div_guard);
        assert!(
            o_div.refuted_safe.iter().any(|(rid, _)| *rid == 28),
            "early-return `if (x == 0) return;` must UNSAT-refute div0, got: {:?}",
            o_div.refuted_safe
        );
    }

    #[test]
    fn test_wp_soundness_negatives_no_false_refutation() {
        // 1. Feasible tainted correlated branch MUST NOT refute
        let php_vuln = r#"<?php
if ($mode == "A") {
    $val = $_GET['x'];
} else {
    $val = "safe";
}
if ($mode == "A") {
    mysqli_query($c, "SELECT * FROM u WHERE id=" . $val);
}
?>"#;
        let o_vuln = run_wp_all("php", php_vuln);
        assert!(
            !o_vuln.refuted_safe.iter().any(|(rid, _)| *rid == 1),
            "feasible tainted correlated branch must NOT be refuted"
        );

        // 2. Loop mutating `$val` MUST NOT falsely refute
        let php_loop = r#"<?php
$val = "safe";
for ($i = 0; $i < 10; $i++) {
    $val = $_GET['x'];
}
mysqli_query($c, "SELECT * FROM u WHERE id=" . $val);
?>"#;
        let o_loop = run_wp_all("php", php_loop);
        assert!(
            !o_loop.refuted_safe.iter().any(|(rid, _)| *rid == 1),
            "loop-mutated variable must NOT be falsely refuted"
        );

        // 3. Unknown call taking `&x` MUST NOT falsely refute div0
        let c_addrof = r#"
void addr_mut() {
    int x = 1;
    external_mutate(&x);
    int y = 100 / x;
}
"#;
        let o_addrof = run_wp_all("c", c_addrof);
        assert!(
            !o_addrof.refuted_safe.iter().any(|(rid, _)| *rid == 28),
            "`&x` passed to unknown call must havoc `x` and NOT falsely refute div0"
        );

        // 4. Non-route function parameter passed directly to sink MUST NOT refute
        let py_param = r#"
def db_exec(q):
    cursor.execute(q)
"#;
        let o_param = run_wp_all("python", py_param);
        assert!(
            !o_param.refuted_safe.iter().any(|(rid, _)| *rid == 1),
            "function parameter passed to sink must NOT be refuted (may be tainted by cross-file caller)"
        );

        // 5. C buffer mutated via pointer arithmetic `fgets(data + dataLen, ...)` & alias `data = dataBuffer`
        //    MUST NOT falsely refute `system(data)`!
        let c_ptr_mut = r#"
void cmd_mut(int cond) {
    char dataBuffer[100] = "";
    char *data = dataBuffer;
    size_t dataLen = strlen(data);
    if (cond) {
        fgets(data + dataLen, 100 - dataLen, stdin);
    }
    system(data);
}
"#;
        let o_ptr = run_wp_all("c", c_ptr_mut);
        assert!(
            !o_ptr.refuted_safe.iter().any(|(rid, _)| *rid == 2),
            "C buffer mutated via `fgets(data + dataLen, ...)` must NOT refute `system(data)`"
        );

        // 6. C buffer mutated via `strcpy(dataBuffer, ...)` through alias `data = dataBuffer` MUST NOT refute!
        let c_alias_mut = r#"
void alias_mut(int cond, const char *src) {
    char dataBuffer[100] = "";
    char *data = dataBuffer;
    if (cond) {
        strcpy(dataBuffer, src);
    }
    system(data);
}
"#;
        let o_alias = run_wp_all("c", c_alias_mut);
        assert!(
            !o_alias.refuted_safe.iter().any(|(rid, _)| *rid == 2),
            "C aliased buffer mutated via `strcpy(dataBuffer, ...)` must NOT refute `system(data)`"
        );

        // 7. Two separate calls to an unmodeled function `flip()` MUST NOT be conflated by EUF!
        let c_impure = r#"
void impure_calls() {
    int x = 1;
    if (flip()) {
        x = 0;
    }
    if (!flip()) {
        int y = 100 / x;
    }
}
"#;
        let o_impure = run_wp_all("c", c_impure);
        assert!(
            !o_impure.refuted_safe.iter().any(|(rid, _)| *rid == 28),
            "two distinct calls to unmodeled `flip()` must NOT be conflated as EUF contradiction"
        );

        // 8. C `do { recv(sock, (char*)(data + dataLen), ...); } while (0); system(data);`
        //    MUST preserve `body_out` taint and MUST NOT refute `system(data)`!
        let c_do_while_zero = r#"
void recv_do_while(int sock) {
    char dataBuffer[100] = "ls ";
    char *data = dataBuffer;
    size_t dataLen = strlen(data);
    do {
        int r = recv(sock, (char *)(data + dataLen), 100 - dataLen - 1, 0);
        if (r <= 0) { break; }
        data[dataLen + r] = '\0';
    } while (0);
    system(data);
}
"#;
        let o_dw = run_wp_all("c", c_do_while_zero);
        assert!(
            !o_dw.refuted_safe.iter().any(|(rid, _)| *rid == 2),
            "C `do {{ recv(sock, data + dataLen, ...); }} while (0)` must NOT refute `system(data)`"
        );

        // 9. C `strlen(buf)` on `char buf[100]` MUST return string length (NOT buffer capacity 100),
        //    so `if (100 - strlen(buf) > 1) { fgets(...); }` is FEASIBLE and NEVER pruned as dead!
        let c_strlen_cap = r#"
void console_fgets() {
    char data_buf[100] = "ls ";
    char *data = data_buf;
    size_t dataLen = strlen(data);
    if (100 - dataLen > 1) {
        if (fgets(data + dataLen, (int)(100 - dataLen), stdin) != NULL) {
            dataLen = strlen(data);
        }
    }
    if (system(data) != 0) {
        exit(1);
    }
}
"#;
        let o_sl = run_wp_all("c", c_strlen_cap);
        assert!(
            !o_sl.refuted_safe.iter().any(|(rid, _)| *rid == 2),
            "`strlen(data)` on `char data_buf[100]` must NOT equal capacity 100 or prune `100 - dataLen > 1`"
        );
    }
}
