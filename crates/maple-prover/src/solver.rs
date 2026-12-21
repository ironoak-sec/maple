//! Zero-Dependency Interval + Affine + Difference-Bound Matrix (DBM) Constraint Solver.
//!
//! Solves bounded conjunctive linear integer constraint systems extracted along
//! CFG paths in [`crate::cfg::ProverCfg`]:
//! 1. **Affine symbolic expressions** (`const + sum(a_i * v_i)`) with bounded
//!    substitution through local linear definitions (`MAX_TERMS = 8`).
//! 2. **Interval propagation** with exact floor/ceil integer division, GCD
//!    parity checks, multi-variable bound tightening, and pairwise 2-variable
//!    linear equality elimination.
//! 3. **Difference-Bound Matrix (DBM)** closure (Floyd-Warshall over up to
//!    `MAX_DBM_VARS = 16` variables) for relational UNSAT detection (negative
//!    cycles) and direct shortest-path model extraction.
//! 4. **General multi-variable affine fallback** (equality pivot solving,
//!    coordinate-wise repair, and bounded boundary search) with strict full-set
//!    verification including `!=` constraints.

use std::collections::{BTreeMap, HashMap};

use ironoak_hir::{BinOp, HirExpr, HirLiteral, UnaryOp};
use maple_core::axioms::{self, LangLitToken};

pub const MAX_TERMS: usize = 8;
pub const MAX_DBM_VARS: usize = 16;
pub const MAX_SOLVED_MODELS: usize = 3;

const MAX_CONSTRAINTS: usize = 64;
const MAX_EXPR_DEPTH: usize = 32;
const MAX_PROP_ROUNDS: usize = 6;
const MAX_REPAIR_STEPS: usize = 6;
const DBM_INF: i128 = i128::MAX / 4;
const DBM_WEIGHT_LIMIT: i128 = i128::MAX / 16;
const I32_MIN_128: i128 = i32::MIN as i128;
const I32_MAX_128: i128 = i32::MAX as i128;

/// Sparse linear integer expression: `const_term + sum(coeff_i * var_i)`.
///
/// `terms` is kept sorted by variable name with strictly non-zero coefficients
/// and bounded to at most [`MAX_TERMS`] entries.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AffineExpr {
    pub const_term: i128,
    pub terms: Vec<(String, i128)>,
}

impl AffineExpr {
    pub fn constant(c: i128) -> Self {
        Self {
            const_term: c,
            terms: Vec::new(),
        }
    }

    pub fn var(name: impl Into<String>) -> Self {
        Self {
            const_term: 0,
            terms: vec![(name.into(), 1)],
        }
    }

    pub fn var_scaled(name: impl Into<String>, coeff: i128) -> Self {
        if coeff == 0 {
            Self::constant(0)
        } else {
            Self {
                const_term: 0,
                terms: vec![(name.into(), coeff)],
            }
        }
    }

    pub fn is_const(&self) -> Option<i128> {
        if self.terms.is_empty() {
            Some(self.const_term)
        } else {
            None
        }
    }

    pub fn add(&self, other: &Self) -> Option<Self> {
        let const_term = self.const_term.checked_add(other.const_term)?;
        let mut merged: BTreeMap<String, i128> = BTreeMap::new();
        for (v, c) in &self.terms {
            merged.insert(v.clone(), *c);
        }
        for (v, c) in &other.terms {
            let entry = merged.entry(v.clone()).or_insert(0);
            *entry = entry.checked_add(*c)?;
        }
        let terms: Vec<(String, i128)> = merged.into_iter().filter(|(_, c)| *c != 0).collect();
        if terms.len() > MAX_TERMS {
            return None;
        }
        Some(Self { const_term, terms })
    }

    pub fn neg(&self) -> Option<Self> {
        let const_term = self.const_term.checked_neg()?;
        let mut terms = Vec::with_capacity(self.terms.len());
        for (v, c) in &self.terms {
            terms.push((v.clone(), c.checked_neg()?));
        }
        Some(Self { const_term, terms })
    }

    pub fn sub(&self, other: &Self) -> Option<Self> {
        let neg = other.neg()?;
        self.add(&neg)
    }

    pub fn scale(&self, factor: i128) -> Option<Self> {
        if factor == 0 {
            return Some(Self::constant(0));
        }
        let const_term = self.const_term.checked_mul(factor)?;
        let mut terms = Vec::with_capacity(self.terms.len());
        for (v, c) in &self.terms {
            terms.push((v.clone(), c.checked_mul(factor)?));
        }
        Some(Self { const_term, terms })
    }

    /// Substitutes every variable present in `env` with its symbolic affine definition.
    pub fn substitute(&self, env: &HashMap<String, AffineExpr>) -> Option<Self> {
        let mut acc = Self::constant(self.const_term);
        for (v, c) in &self.terms {
            let term_expr = match env.get(v) {
                Some(def) => def.scale(*c)?,
                None => Self::var_scaled(v.clone(), *c),
            };
            acc = acc.add(&term_expr)?;
        }
        Some(acc)
    }

    /// Evaluates this affine expression under a concrete variable model.
    pub fn eval(&self, model: &HashMap<String, i128>) -> Option<i128> {
        let mut acc = self.const_term;
        for (v, c) in &self.terms {
            let val = *model.get(v)?;
            let prod = c.checked_mul(val)?;
            acc = acc.checked_add(prod)?;
        }
        Some(acc)
    }

    /// Attempts to lower a pure integer-linear [`HirExpr`] into an [`AffineExpr`].
    pub fn from_hir_expr(expr: &HirExpr) -> Option<Self> {
        Self::from_hir_inner(expr, 0)
    }

    fn from_hir_inner(expr: &HirExpr, depth: usize) -> Option<Self> {
        if depth >= MAX_EXPR_DEPTH {
            return None;
        }
        match expr {
            HirExpr::Lit { value, .. } => match value {
                HirLiteral::Int(k) => Some(Self::constant(i128::from(*k))),
                HirLiteral::Bool(b) => Some(Self::constant(i128::from(*b))),
                _ => None,
            },
            HirExpr::Ident { name, .. } => match axioms::parse_lang_literal_ident(name) {
                Some(LangLitToken::Bool(b)) => Some(Self::constant(i128::from(b))),
                Some(LangLitToken::Null) => None,
                None => Some(Self::var(name.clone())),
            },
            HirExpr::Cast { expr: inner, .. } => Self::from_hir_inner(inner, depth + 1),
            HirExpr::Unary {
                op: UnaryOp::Neg,
                operand,
                ..
            } => Self::from_hir_inner(operand, depth + 1)?.neg(),
            HirExpr::Unary {
                op: UnaryOp::Plus,
                operand,
                ..
            } => Self::from_hir_inner(operand, depth + 1),
            HirExpr::Binary {
                op, left, right, ..
            } => {
                let l = Self::from_hir_inner(left, depth + 1)?;
                let r = Self::from_hir_inner(right, depth + 1)?;
                match op {
                    BinOp::Add => l.add(&r),
                    BinOp::Sub => l.sub(&r),
                    BinOp::Mul => {
                        if let Some(c) = l.is_const() {
                            r.scale(c)
                        } else if let Some(c) = r.is_const() {
                            l.scale(c)
                        } else {
                            None
                        }
                    }
                    BinOp::Shl => {
                        let shift = r.is_const()?;
                        if (0..=30).contains(&shift) {
                            l.scale(1i128 << shift)
                        } else {
                            None
                        }
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    }
}

/// Relational operator for a [`LinearConstraint`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RelOp {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

impl RelOp {
    pub fn from_binop(op: BinOp) -> Option<Self> {
        match op {
            BinOp::Eq => Some(Self::Eq),
            BinOp::Ne => Some(Self::Ne),
            BinOp::Lt => Some(Self::Lt),
            BinOp::Le => Some(Self::Le),
            BinOp::Gt => Some(Self::Gt),
            BinOp::Ge => Some(Self::Ge),
            _ => None,
        }
    }

    pub fn negate(self) -> Self {
        match self {
            Self::Eq => Self::Ne,
            Self::Ne => Self::Eq,
            Self::Lt => Self::Ge,
            Self::Le => Self::Gt,
            Self::Gt => Self::Le,
            Self::Ge => Self::Lt,
        }
    }

    pub fn flip(self) -> Self {
        match self {
            Self::Eq => Self::Eq,
            Self::Ne => Self::Ne,
            Self::Lt => Self::Gt,
            Self::Le => Self::Ge,
            Self::Gt => Self::Lt,
            Self::Ge => Self::Le,
        }
    }
}

/// Linear integer constraint `lhs <op> rhs`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LinearConstraint {
    pub lhs: AffineExpr,
    pub op: RelOp,
    pub rhs: i128,
}

impl LinearConstraint {
    pub fn new(lhs: AffineExpr, op: RelOp, rhs: i128) -> Self {
        Self { lhs, op, rhs }
    }

    /// Builds a normalized constraint from `lhs <op> rhs`.
    pub fn from_exprs(lhs: &AffineExpr, op: RelOp, rhs: &AffineExpr) -> Option<Self> {
        let diff = lhs.sub(rhs)?;
        let raw = Self {
            lhs: diff,
            op,
            rhs: 0,
        };
        raw.normalize()
    }

    /// Normalizes into `sum(a_i * v_i) <op'> c` where `lhs.const_term == 0`,
    /// `op'` is in `{Le, Eq, Ne}`, and coefficients are GCD-reduced.
    pub fn normalize(&self) -> Option<Self> {
        let rhs0 = self.rhs.checked_sub(self.lhs.const_term)?;
        let mut lhs = AffineExpr {
            const_term: 0,
            terms: self.lhs.terms.clone(),
        };
        let (op, mut rhs) = match self.op {
            RelOp::Eq => (RelOp::Eq, rhs0),
            RelOp::Ne => (RelOp::Ne, rhs0),
            RelOp::Le => (RelOp::Le, rhs0),
            RelOp::Lt => (RelOp::Le, rhs0.checked_sub(1)?),
            RelOp::Ge => {
                lhs = lhs.neg()?;
                (RelOp::Le, rhs0.checked_neg()?)
            }
            RelOp::Gt => {
                lhs = lhs.neg()?;
                (RelOp::Le, rhs0.checked_neg()?.checked_sub(1)?)
            }
        };

        // Canonicalize leading sign for Eq/Ne so duplicates deduplicate cleanly.
        if matches!(op, RelOp::Eq | RelOp::Ne)
            && let Some((_, first_c)) = lhs.terms.first()
            && *first_c < 0
        {
            lhs = lhs.neg()?;
            rhs = rhs.checked_neg()?;
        }

        // GCD reduction across coefficients (handles parity UNSAT & scaled DBM constraints).
        if !lhs.terms.is_empty() {
            let mut g = 0u128;
            for (_, c) in &lhs.terms {
                g = gcd_u128(g, c.unsigned_abs());
            }
            if g > 1
                && let Ok(g_i) = i128::try_from(g)
            {
                match op {
                    RelOp::Le => {
                        for (_, c) in &mut lhs.terms {
                            *c /= g_i;
                        }
                        rhs = div_floor_pos(rhs, g_i);
                    }
                    RelOp::Eq => {
                        if rhs % g_i != 0 {
                            // Constant UNSAT: `0 == 1`.
                            return Some(Self {
                                lhs: AffineExpr::constant(0),
                                op: RelOp::Eq,
                                rhs: 1,
                            });
                        }
                        for (_, c) in &mut lhs.terms {
                            *c /= g_i;
                        }
                        rhs /= g_i;
                    }
                    RelOp::Ne => {
                        if rhs % g_i != 0 {
                            // Constant tautology: `0 == 0`.
                            return Some(Self {
                                lhs: AffineExpr::constant(0),
                                op: RelOp::Eq,
                                rhs: 0,
                            });
                        }
                        for (_, c) in &mut lhs.terms {
                            *c /= g_i;
                        }
                        rhs /= g_i;
                    }
                    _ => {}
                }
            }
        }

        Some(Self { lhs, op, rhs })
    }

    pub fn is_satisfied(&self, model: &HashMap<String, i128>) -> bool {
        let Some(v) = self.lhs.eval(model) else {
            return false;
        };
        eval_rel(v, self.op, self.rhs)
    }
}

/// Conjunctive set of normalized linear integer constraints.
#[derive(Clone, Debug, Default)]
pub struct ConstraintSet {
    pub constraints: Vec<LinearConstraint>,
    pub unsat: bool,
}

impl ConstraintSet {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn is_empty(&self) -> bool {
        !self.unsat && self.constraints.is_empty()
    }

    pub fn push(&mut self, c: LinearConstraint) {
        if self.unsat {
            return;
        }
        let Some(norm) = c.normalize() else {
            return;
        };
        if norm.lhs.terms.is_empty() {
            if !eval_rel(norm.lhs.const_term, norm.op, norm.rhs) {
                self.unsat = true;
            }
            return;
        }
        if self.constraints.len() < MAX_CONSTRAINTS && !self.constraints.contains(&norm) {
            self.constraints.push(norm);
        }
    }

    pub fn extend_from(&mut self, other: &Self) {
        if other.unsat {
            self.unsat = true;
            return;
        }
        for c in &other.constraints {
            self.push(c.clone());
        }
    }

    /// Returns a deterministic sorted list of all unique variables in this constraint set.
    pub fn vars(&self) -> Vec<String> {
        let mut names: Vec<String> = Vec::new();
        for c in &self.constraints {
            for (v, _) in &c.lhs.terms {
                if !names.contains(v) {
                    names.push(v.clone());
                }
            }
        }
        names.sort();
        names
    }

    /// Returns `true` iff `self` is not marked UNSAT and every constraint holds under `model`.
    pub fn check_model(&self, model: &HashMap<String, i128>) -> bool {
        !self.unsat && self.constraints.iter().all(|c| c.is_satisfied(model))
    }
}

/// Target hazard goal to conjoin with CFG path constraints.
#[derive(Clone, Debug)]
pub enum SolverGoal {
    /// Array/buffer index out of bounds: `index >= cap` OR `index < 0`.
    IndexOob {
        index: AffineExpr,
        cap: Option<i128>,
    },
    /// Integer division/modulo by zero: `denom == 0`.
    DivZero { denom: AffineExpr },
    /// 32-bit signed integer overflow on `lhs <op> rhs`.
    SignedOverflow {
        op: BinOp,
        lhs: AffineExpr,
        rhs: AffineExpr,
    },
}

/// Outcome of linear integer constraint solving.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SolveResult {
    Sat(Vec<HashMap<String, i128>>),
    Unsat,
    Unknown,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct Interval {
    lo: Option<i128>,
    hi: Option<i128>,
}

impl Interval {
    fn tighten_lo(&mut self, v: i128) -> bool {
        match self.lo {
            Some(prev) if prev >= v => false,
            _ => {
                self.lo = Some(v);
                true
            }
        }
    }

    fn tighten_hi(&mut self, v: i128) -> bool {
        match self.hi {
            Some(prev) if prev <= v => false,
            _ => {
                self.hi = Some(v);
                true
            }
        }
    }

    fn is_empty(self) -> bool {
        matches!((self.lo, self.hi), (Some(l), Some(h)) if l > h)
    }

    fn exact(self) -> Option<i128> {
        match (self.lo, self.hi) {
            (Some(l), Some(h)) if l == h => Some(l),
            _ => None,
        }
    }

    fn contains(self, v: i128) -> bool {
        self.lo.is_none_or(|l| v >= l) && self.hi.is_none_or(|h| v <= h)
    }
}

#[derive(Clone, Copy, Debug)]
enum PickStrategy {
    Min,
    Max,
    NearZero,
}

/// Solves a conjunctive [`ConstraintSet`] using interval propagation, DBM closure,
/// and general multi-variable linear fallback.
pub fn solve(cs: &ConstraintSet) -> SolveResult {
    if cs.unsat {
        return SolveResult::Unsat;
    }
    if cs.constraints.is_empty() {
        return SolveResult::Sat(vec![HashMap::new()]);
    }

    let vars = cs.vars();
    let var_idx: HashMap<&str, usize> = vars
        .iter()
        .enumerate()
        .map(|(i, v)| (v.as_str(), i))
        .collect();
    let mut intervals = vec![Interval::default(); vars.len()];

    // Stage 1: Interval propagation + pairwise 2-var equality elimination.
    if !propagate_intervals(cs, &var_idx, &mut intervals) {
        return SolveResult::Unsat;
    }

    // Stage 2: Difference-Bound Matrix (DBM) closure for <= MAX_DBM_VARS variables.
    let dbm = if vars.len() <= MAX_DBM_VARS {
        let Some(matrix) = build_and_close_dbm(cs, &var_idx, &mut intervals) else {
            return SolveResult::Unsat;
        };
        if !propagate_intervals(cs, &var_idx, &mut intervals) {
            return SolveResult::Unsat;
        }
        Some(matrix)
    } else {
        None
    };

    // Check explicit single-var / DBM-forced `Ne` contradictions.
    if has_forced_ne_contradiction(cs, &var_idx, &intervals, dbm.as_ref()) {
        return SolveResult::Unsat;
    }

    // Stage 3: Model synthesis & full ConstraintSet verification.
    let mut models: Vec<HashMap<String, i128>> = Vec::with_capacity(MAX_SOLVED_MODELS);
    let mut seeds: Vec<HashMap<String, i128>> = Vec::new();

    if let Some(ref matrix) = dbm {
        for strategy in [PickStrategy::Min, PickStrategy::Max, PickStrategy::NearZero] {
            if let Some(model) = extract_dbm_model(matrix, &vars, &var_idx, cs, strategy) {
                if cs.check_model(&model) {
                    push_unique_model(&mut models, model.clone());
                }
                seeds.push(model);
            }
        }
    }

    for strategy in [PickStrategy::Min, PickStrategy::Max, PickStrategy::NearZero] {
        let model = build_interval_model(&vars, &intervals, strategy);
        if cs.check_model(&model) {
            push_unique_model(&mut models, model.clone());
        }
        if !seeds.contains(&model) {
            seeds.push(model);
        }
    }

    if models.len() < MAX_SOLVED_MODELS {
        solve_general_equalities(cs, &vars, &var_idx, &intervals, &seeds, &mut models);
    }

    if models.len() < MAX_SOLVED_MODELS {
        for seed in &seeds {
            if models.len() >= MAX_SOLVED_MODELS {
                break;
            }
            if let Some(repaired) = repair_model(cs, &var_idx, &intervals, seed) {
                push_unique_model(&mut models, repaired);
            }
        }
    }

    if models.is_empty() && vars.len() <= 3 {
        search_small_grid(cs, &vars, &intervals, &mut models);
    }

    if !models.is_empty() {
        SolveResult::Sat(models)
    } else {
        SolveResult::Unknown
    }
}

/// Solves `path_cs` conjoined with an optional target [`SolverGoal`].
///
/// When `clamp_i32` is `true`, prefers solutions whose variables fit within signed
/// 32-bit integer range (`i32::MIN..=i32::MAX`) so C `int` parameters bind cleanly
/// as `SignedI32` in the Proof Kernel.
pub fn solve_with_goal(
    path_cs: &ConstraintSet,
    goal: Option<&SolverGoal>,
    clamp_i32: bool,
) -> SolveResult {
    if path_cs.unsat {
        return SolveResult::Unsat;
    }

    let Some(goal) = goal else {
        if clamp_i32 {
            let bounded = with_i32_bounds(path_cs);
            if let SolveResult::Sat(m) = solve(&bounded) {
                return SolveResult::Sat(m);
            }
        }
        return solve(path_cs);
    };

    let goal_branches = build_goal_branches(goal);
    if goal_branches.is_empty() {
        return solve(path_cs);
    }

    let is_signed_ovf = matches!(goal, SolverGoal::SignedOverflow { .. });
    let mut collected: Vec<HashMap<String, i128>> = Vec::with_capacity(MAX_SOLVED_MODELS);
    let mut all_unsat = true;

    for g_cs in &goal_branches {
        let mut combined = path_cs.clone();
        combined.extend_from(g_cs);

        let res = if is_signed_ovf {
            // Signed 32-bit overflow witnesses must keep input variables inside i32 bounds.
            let bounded = with_i32_bounds(&combined);
            solve(&bounded)
        } else if clamp_i32 {
            let bounded = with_i32_bounds(&combined);
            match solve(&bounded) {
                SolveResult::Sat(m) => SolveResult::Sat(m),
                _ => solve(&combined),
            }
        } else {
            solve(&combined)
        };

        match res {
            SolveResult::Sat(ms) => {
                all_unsat = false;
                for m in ms {
                    push_unique_model(&mut collected, m);
                }
                if collected.len() >= MAX_SOLVED_MODELS {
                    break;
                }
            }
            SolveResult::Unsat => {}
            SolveResult::Unknown => {
                all_unsat = false;
            }
        }
    }

    if !collected.is_empty() {
        SolveResult::Sat(collected)
    } else if all_unsat {
        SolveResult::Unsat
    } else {
        SolveResult::Unknown
    }
}

fn with_i32_bounds(cs: &ConstraintSet) -> ConstraintSet {
    let mut out = cs.clone();
    for v in cs.vars() {
        out.push(LinearConstraint::new(
            AffineExpr::var(v.clone()),
            RelOp::Le,
            I32_MAX_128,
        ));
        out.push(LinearConstraint::new(
            AffineExpr::var(v),
            RelOp::Ge,
            I32_MIN_128,
        ));
    }
    out
}

fn build_goal_branches(goal: &SolverGoal) -> Vec<ConstraintSet> {
    let mut branches = Vec::new();
    match goal {
        SolverGoal::IndexOob { index, cap } => {
            if let Some(c) = *cap {
                let mut hi = ConstraintSet::new();
                hi.push(LinearConstraint::new(index.clone(), RelOp::Ge, c));
                branches.push(hi);
            }
            let mut neg = ConstraintSet::new();
            neg.push(LinearConstraint::new(index.clone(), RelOp::Lt, 0));
            branches.push(neg);
        }
        SolverGoal::DivZero { denom } => {
            let mut zero = ConstraintSet::new();
            zero.push(LinearConstraint::new(denom.clone(), RelOp::Eq, 0));
            branches.push(zero);
        }
        SolverGoal::SignedOverflow { op, lhs, rhs } => match op {
            BinOp::Add => {
                if let Some(sum) = lhs.add(rhs) {
                    let mut hi = ConstraintSet::new();
                    hi.push(LinearConstraint::new(sum.clone(), RelOp::Gt, I32_MAX_128));
                    branches.push(hi);
                    let mut lo = ConstraintSet::new();
                    lo.push(LinearConstraint::new(sum, RelOp::Lt, I32_MIN_128));
                    branches.push(lo);
                }
            }
            BinOp::Sub => {
                if let Some(diff) = lhs.sub(rhs) {
                    let mut hi = ConstraintSet::new();
                    hi.push(LinearConstraint::new(diff.clone(), RelOp::Gt, I32_MAX_128));
                    branches.push(hi);
                    let mut lo = ConstraintSet::new();
                    lo.push(LinearConstraint::new(diff, RelOp::Lt, I32_MIN_128));
                    branches.push(lo);
                }
            }
            BinOp::Mul => {
                let linear_prod = if let Some(c) = lhs.is_const() {
                    rhs.scale(c)
                } else if let Some(c) = rhs.is_const() {
                    lhs.scale(c)
                } else {
                    None
                };
                if let Some(prod) = linear_prod {
                    let mut hi = ConstraintSet::new();
                    hi.push(LinearConstraint::new(prod.clone(), RelOp::Gt, I32_MAX_128));
                    branches.push(hi);
                    let mut lo = ConstraintSet::new();
                    lo.push(LinearConstraint::new(prod, RelOp::Lt, I32_MIN_128));
                    branches.push(lo);
                } else {
                    // Non-linear multiplication `lhs * rhs`: probe linear overflow quadrants.
                    for (l_op, l_k, r_op, r_k) in [
                        (RelOp::Ge, 50_000, RelOp::Ge, 50_000),
                        (RelOp::Ge, 50_000, RelOp::Le, -50_000),
                        (RelOp::Le, -50_000, RelOp::Le, -50_000),
                    ] {
                        let mut quad = ConstraintSet::new();
                        quad.push(LinearConstraint::new(lhs.clone(), l_op, l_k));
                        quad.push(LinearConstraint::new(rhs.clone(), r_op, r_k));
                        branches.push(quad);
                    }
                }
            }
            _ => {}
        },
    }
    branches
}

fn propagate_intervals(
    cs: &ConstraintSet,
    var_idx: &HashMap<&str, usize>,
    intervals: &mut [Interval],
) -> bool {
    for _ in 0..MAX_PROP_ROUNDS {
        let mut changed = false;

        // 1. Single-variable constraints.
        for c in &cs.constraints {
            if c.lhs.terms.len() != 1 {
                continue;
            }
            let (ref name, coeff) = c.lhs.terms[0];
            let idx = var_idx[name.as_str()];
            if !apply_unary_constraint(coeff, c.op, c.rhs, &mut intervals[idx], &mut changed) {
                return false;
            }
        }

        // 2. Multi-variable bound propagation (`sum a_i * x_i <= rhs` / `== rhs`).
        for c in &cs.constraints {
            if c.lhs.terms.len() < 2 || c.op == RelOp::Ne {
                continue;
            }
            if !propagate_le_terms(&c.lhs.terms, c.rhs, var_idx, intervals, &mut changed) {
                return false;
            }
            if c.op == RelOp::Eq
                && let Some(neg_rhs) = c.rhs.checked_neg()
            {
                let mut neg_terms = Vec::with_capacity(c.lhs.terms.len());
                let mut ok = true;
                for (v, a) in &c.lhs.terms {
                    if let Some(na) = a.checked_neg() {
                        neg_terms.push((v.clone(), na));
                    } else {
                        ok = false;
                        break;
                    }
                }
                if ok && !propagate_le_terms(&neg_terms, neg_rhs, var_idx, intervals, &mut changed)
                {
                    return false;
                }
            }
        }

        // 3. Pairwise 2-variable equality elimination (`a1*x + b1*y == c1`, `a2*x + b2*y == c2`).
        if !eliminate_two_var_eq_pairs(cs, var_idx, intervals, &mut changed) {
            return false;
        }

        if !changed {
            break;
        }
    }
    true
}

fn apply_unary_constraint(
    coeff: i128,
    op: RelOp,
    rhs: i128,
    iv: &mut Interval,
    changed: &mut bool,
) -> bool {
    if coeff == 0 {
        return eval_rel(0, op, rhs);
    }
    match op {
        RelOp::Le => {
            if coeff > 0 {
                let bound = div_floor_pos(rhs, coeff);
                *changed |= iv.tighten_hi(bound);
            } else if let (Some(pos_a), Some(neg_rhs)) = (coeff.checked_neg(), rhs.checked_neg()) {
                let bound = div_ceil_pos(neg_rhs, pos_a);
                *changed |= iv.tighten_lo(bound);
            }
        }
        RelOp::Eq => {
            if rhs % coeff != 0 {
                return false;
            }
            let val = rhs / coeff;
            *changed |= iv.tighten_lo(val);
            *changed |= iv.tighten_hi(val);
        }
        RelOp::Ne if rhs % coeff == 0 => {
            let forb = rhs / coeff;
            if iv.lo == Some(forb)
                && let Some(next) = forb.checked_add(1)
            {
                *changed |= iv.tighten_lo(next);
            }
            if iv.hi == Some(forb)
                && let Some(prev) = forb.checked_sub(1)
            {
                *changed |= iv.tighten_hi(prev);
            }
        }
        _ => {}
    }
    !iv.is_empty()
}

fn propagate_le_terms(
    terms: &[(String, i128)],
    rhs: i128,
    var_idx: &HashMap<&str, usize>,
    intervals: &mut [Interval],
    changed: &mut bool,
) -> bool {
    for (target_pos, (target_name, target_coeff)) in terms.iter().enumerate() {
        let mut min_other: i128 = 0;
        let mut finite = true;
        for (i, (v, a)) in terms.iter().enumerate() {
            if i == target_pos {
                continue;
            }
            let iv = intervals[var_idx[v.as_str()]];
            let term_min = if *a > 0 {
                iv.lo.and_then(|l| a.checked_mul(l))
            } else {
                iv.hi.and_then(|h| a.checked_mul(h))
            };
            if let Some(tm) = term_min
                && let Some(sum) = min_other.checked_add(tm)
            {
                min_other = sum;
            } else {
                finite = false;
                break;
            }
        }
        if !finite {
            continue;
        }
        let Some(rem) = rhs.checked_sub(min_other) else {
            continue;
        };
        let idx = var_idx[target_name.as_str()];
        if !apply_unary_constraint(*target_coeff, RelOp::Le, rem, &mut intervals[idx], changed) {
            return false;
        }
    }
    true
}

fn eliminate_two_var_eq_pairs(
    cs: &ConstraintSet,
    var_idx: &HashMap<&str, usize>,
    intervals: &mut [Interval],
    changed: &mut bool,
) -> bool {
    let eq2: Vec<&LinearConstraint> = cs
        .constraints
        .iter()
        .filter(|c| c.op == RelOp::Eq && c.lhs.terms.len() == 2)
        .collect();
    for i in 0..eq2.len() {
        for j in (i + 1)..eq2.len() {
            let c1 = eq2[i];
            let c2 = eq2[j];
            if c1.lhs.terms[0].0 != c2.lhs.terms[0].0 || c1.lhs.terms[1].0 != c2.lhs.terms[1].0 {
                continue;
            }
            let a1 = c1.lhs.terms[0].1;
            let b1 = c1.lhs.terms[1].1;
            let r1 = c1.rhs;
            let a2 = c2.lhs.terms[0].1;
            let b2 = c2.lhs.terms[1].1;
            let r2 = c2.rhs;

            let (Some(p1), Some(p2)) = (a1.checked_mul(b2), a2.checked_mul(b1)) else {
                continue;
            };
            let Some(det) = p1.checked_sub(p2) else {
                continue;
            };
            let (Some(nx1), Some(nx2)) = (r1.checked_mul(b2), r2.checked_mul(b1)) else {
                continue;
            };
            let (Some(ny1), Some(ny2)) = (a1.checked_mul(r2), a2.checked_mul(r1)) else {
                continue;
            };
            let (Some(num_x), Some(num_y)) = (nx1.checked_sub(nx2), ny1.checked_sub(ny2)) else {
                continue;
            };

            if det == 0 {
                if num_x != 0 || num_y != 0 {
                    return false;
                }
                continue;
            }
            if num_x % det != 0 || num_y % det != 0 {
                return false;
            }
            let vx = num_x / det;
            let vy = num_y / det;
            let ix = var_idx[c1.lhs.terms[0].0.as_str()];
            let iy = var_idx[c1.lhs.terms[1].0.as_str()];
            *changed |= intervals[ix].tighten_lo(vx);
            *changed |= intervals[ix].tighten_hi(vx);
            *changed |= intervals[iy].tighten_lo(vy);
            *changed |= intervals[iy].tighten_hi(vy);
            if intervals[ix].is_empty() || intervals[iy].is_empty() {
                return false;
            }
        }
    }
    true
}

/// Difference-Bound Matrix over `0` (zero node) and `1..=n` (variables).
///
/// Entry `dist[u][v] = w` encodes `val[v] - val[u] <= w`.
struct Dbm {
    n: usize,
    dist: Vec<Vec<i128>>,
}

impl Dbm {
    fn new(num_vars: usize) -> Self {
        let size = num_vars + 1;
        let mut dist = vec![vec![DBM_INF; size]; size];
        for (i, row) in dist.iter_mut().enumerate() {
            row[i] = 0;
        }
        Self { n: num_vars, dist }
    }

    /// Adds constraint `val[to] - val[from] <= weight`.
    fn add_edge(&mut self, from: usize, to: usize, weight: i128) {
        if (-DBM_WEIGHT_LIMIT..=DBM_WEIGHT_LIMIT).contains(&weight) && weight < self.dist[from][to]
        {
            self.dist[from][to] = weight;
        }
    }

    /// Computes all-pairs shortest paths via Floyd-Warshall; returns `false` on negative cycle.
    fn close(&mut self) -> bool {
        let size = self.n + 1;
        for m in 0..size {
            for i in 0..size {
                let dim = self.dist[i][m];
                if dim >= DBM_INF {
                    continue;
                }
                for j in 0..size {
                    let dmj = self.dist[m][j];
                    if dmj >= DBM_INF {
                        continue;
                    }
                    if let Some(cand) = dim.checked_add(dmj)
                        && cand < self.dist[i][j]
                    {
                        self.dist[i][j] = cand;
                    }
                }
                if self.dist[i][i] < 0 {
                    return false;
                }
            }
        }
        true
    }
}

fn build_and_close_dbm(
    cs: &ConstraintSet,
    var_idx: &HashMap<&str, usize>,
    intervals: &mut [Interval],
) -> Option<Dbm> {
    let mut dbm = Dbm::new(intervals.len());

    // Unary bounds: `v_i <= hi` => edge(0, i+1, hi), `v_i >= lo` => edge(i+1, 0, -lo).
    for (i, iv) in intervals.iter().enumerate() {
        let node = i + 1;
        if let Some(hi) = iv.hi {
            dbm.add_edge(0, node, hi);
        }
        if let Some(lo) = iv.lo
            && let Some(neg_lo) = lo.checked_neg()
        {
            dbm.add_edge(node, 0, neg_lo);
        }
    }

    // Binary difference constraints: `u - v <= w` or `u - v == w`.
    for c in &cs.constraints {
        if c.lhs.terms.len() != 2 || c.op == RelOp::Ne {
            continue;
        }
        let (ref u_name, a) = c.lhs.terms[0];
        let (ref v_name, b) = c.lhs.terms[1];
        let u = var_idx[u_name.as_str()] + 1;
        let v = var_idx[v_name.as_str()] + 1;

        if a == 1 && b == -1 {
            // `u - v <= rhs` -> edge(v, u, rhs)
            dbm.add_edge(v, u, c.rhs);
            if c.op == RelOp::Eq
                && let Some(neg_rhs) = c.rhs.checked_neg()
            {
                dbm.add_edge(u, v, neg_rhs);
            }
        } else if a == -1 && b == 1 {
            // `v - u <= rhs` -> edge(u, v, rhs)
            dbm.add_edge(u, v, c.rhs);
            if c.op == RelOp::Eq
                && let Some(neg_rhs) = c.rhs.checked_neg()
            {
                dbm.add_edge(v, u, neg_rhs);
            }
        }
    }

    if !dbm.close() {
        return None;
    }

    // Feed tightened unary DBM bounds back into `intervals`.
    for (i, iv) in intervals.iter_mut().enumerate() {
        let node = i + 1;
        let hi_w = dbm.dist[0][node];
        if hi_w <= DBM_WEIGHT_LIMIT {
            iv.tighten_hi(hi_w);
        }
        let lo_w = dbm.dist[node][0];
        if lo_w <= DBM_WEIGHT_LIMIT
            && let Some(lo) = lo_w.checked_neg()
        {
            iv.tighten_lo(lo);
        }
        if iv.is_empty() {
            return None;
        }
    }

    Some(dbm)
}

fn has_forced_ne_contradiction(
    cs: &ConstraintSet,
    var_idx: &HashMap<&str, usize>,
    intervals: &[Interval],
    dbm: Option<&Dbm>,
) -> bool {
    for c in &cs.constraints {
        if c.op != RelOp::Ne {
            continue;
        }
        if c.lhs.terms.len() == 1 {
            let (ref name, a) = c.lhs.terms[0];
            if let Some(exact) = intervals[var_idx[name.as_str()]].exact()
                && a.checked_mul(exact) == Some(c.rhs)
            {
                return true;
            }
        } else if c.lhs.terms.len() == 2
            && let Some(matrix) = dbm
        {
            let (ref u_name, a) = c.lhs.terms[0];
            let (ref v_name, b) = c.lhs.terms[1];
            let u = var_idx[u_name.as_str()] + 1;
            let v = var_idx[v_name.as_str()] + 1;
            if a == 1
                && b == -1
                && matrix.dist[v][u] == c.rhs
                && c.rhs.checked_neg() == Some(matrix.dist[u][v])
            {
                return true;
            }
            if a == -1
                && b == 1
                && matrix.dist[u][v] == c.rhs
                && c.rhs.checked_neg() == Some(matrix.dist[v][u])
            {
                return true;
            }
        }
    }
    false
}

/// Extracts a valid concrete model from a closed, consistent DBM via incremental assignment.
fn extract_dbm_model(
    dbm: &Dbm,
    vars: &[String],
    var_idx: &HashMap<&str, usize>,
    cs: &ConstraintSet,
    strategy: PickStrategy,
) -> Option<HashMap<String, i128>> {
    let mut vals = vec![0i128; vars.len() + 1]; // vals[0] = 0

    for i in 1..=vars.len() {
        let mut lo: Option<i128> = None;
        let mut hi: Option<i128> = None;
        for (j, &vj) in vals.iter().enumerate().take(i) {
            let d_ij = dbm.dist[i][j];
            if d_ij <= DBM_WEIGHT_LIMIT
                && let Some(cand_lo) = vj.checked_sub(d_ij)
            {
                lo = Some(lo.map_or(cand_lo, |prev| prev.max(cand_lo)));
            }
            let d_ji = dbm.dist[j][i];
            if d_ji <= DBM_WEIGHT_LIMIT
                && let Some(cand_hi) = vj.checked_add(d_ji)
            {
                hi = Some(hi.map_or(cand_hi, |prev| prev.min(cand_hi)));
            }
        }
        if let (Some(l), Some(h)) = (lo, hi)
            && l > h
        {
            return None;
        }
        let forbidden = collect_forbidden_for_var(i - 1, &vals, var_idx, cs);
        vals[i] = pick_in_interval(Interval { lo, hi }, strategy, &forbidden);
    }

    let mut model = HashMap::with_capacity(vars.len());
    for (i, name) in vars.iter().enumerate() {
        model.insert(name.clone(), vals[i + 1]);
    }
    Some(model)
}

fn collect_forbidden_for_var(
    target_var: usize,
    assigned: &[i128],
    var_idx: &HashMap<&str, usize>,
    cs: &ConstraintSet,
) -> Vec<i128> {
    let mut forb = Vec::new();
    for c in &cs.constraints {
        if c.op != RelOp::Ne {
            continue;
        }
        let mut target_coeff = None;
        let mut other_sum = 0i128;
        let mut all_others_assigned = true;
        for (v, a) in &c.lhs.terms {
            let idx = var_idx[v.as_str()];
            if idx == target_var {
                target_coeff = Some(*a);
            } else if idx < target_var {
                if let Some(prod) = a.checked_mul(assigned[idx + 1])
                    && let Some(sum) = other_sum.checked_add(prod)
                {
                    other_sum = sum;
                } else {
                    all_others_assigned = false;
                    break;
                }
            } else {
                all_others_assigned = false;
                break;
            }
        }
        if let Some(a) = target_coeff
            && all_others_assigned
            && a != 0
            && let Some(rem) = c.rhs.checked_sub(other_sum)
            && rem % a == 0
        {
            let f = rem / a;
            if !forb.contains(&f) {
                forb.push(f);
            }
        }
    }
    forb
}

fn pick_in_interval(iv: Interval, strategy: PickStrategy, forbidden: &[i128]) -> i128 {
    let base = match strategy {
        PickStrategy::Min => match (iv.lo, iv.hi) {
            (Some(l), _) => l,
            (None, Some(h)) => h.min(0),
            (None, None) => 0,
        },
        PickStrategy::Max => match (iv.lo, iv.hi) {
            (_, Some(h)) => h,
            (Some(l), None) => l.max(0),
            (None, None) => 0,
        },
        PickStrategy::NearZero => match (iv.lo, iv.hi) {
            (Some(l), Some(h)) => {
                if l <= 0 && 0 <= h {
                    0
                } else {
                    l + (h - l) / 2
                }
            }
            (Some(l), None) => l.max(0),
            (None, Some(h)) => h.min(0),
            (None, None) => 0,
        },
    };
    if !forbidden.contains(&base) {
        return base;
    }
    for step in 1i128..=8 {
        if let Some(up) = base.checked_add(step)
            && iv.contains(up)
            && !forbidden.contains(&up)
        {
            return up;
        }
        if let Some(dn) = base.checked_sub(step)
            && iv.contains(dn)
            && !forbidden.contains(&dn)
        {
            return dn;
        }
    }
    base
}

fn build_interval_model(
    vars: &[String],
    intervals: &[Interval],
    strategy: PickStrategy,
) -> HashMap<String, i128> {
    let mut m = HashMap::with_capacity(vars.len());
    for (v, &iv) in vars.iter().zip(intervals.iter()) {
        m.insert(v.clone(), pick_in_interval(iv, strategy, &[]));
    }
    m
}

/// Solves general multi-variable linear equalities (`a_1*x_1 + ... + a_m*x_m == c`)
/// by picking a minimal-coefficient pivot variable and solving directly from seed models.
fn solve_general_equalities(
    cs: &ConstraintSet,
    vars: &[String],
    var_idx: &HashMap<&str, usize>,
    intervals: &[Interval],
    seeds: &[HashMap<String, i128>],
    models: &mut Vec<HashMap<String, i128>>,
) {
    let multi_eqs: Vec<&LinearConstraint> = cs
        .constraints
        .iter()
        .filter(|c| c.op == RelOp::Eq && c.lhs.terms.len() >= 2)
        .collect();
    if multi_eqs.is_empty() {
        return;
    }

    for eq in &multi_eqs {
        if models.len() >= MAX_SOLVED_MODELS {
            break;
        }
        // Choose pivot with smallest |coeff| (prefer |coeff| == 1 for guaranteed integrality).
        let Some((pivot_name, pivot_coeff)) = eq
            .lhs
            .terms
            .iter()
            .min_by_key(|(_, a)| a.unsigned_abs())
            .map(|(n, a)| (n.as_str(), *a))
        else {
            continue;
        };
        if pivot_coeff == 0 {
            continue;
        }
        let pivot_iv = intervals[var_idx[pivot_name]];

        for seed in seeds {
            if models.len() >= MAX_SOLVED_MODELS {
                break;
            }
            try_pivot_solve(cs, eq, pivot_name, pivot_coeff, pivot_iv, seed, models);

            // Also perturb one non-pivot variable slightly within its interval to handle
            // parity (`2*x + 3*y == 17`) or `!=` constraints.
            for (free_name, _) in &eq.lhs.terms {
                if models.len() >= MAX_SOLVED_MODELS {
                    break;
                }
                if free_name == pivot_name {
                    continue;
                }
                let free_iv = intervals[var_idx[free_name.as_str()]];
                let cur_val = seed.get(free_name).copied().unwrap_or(0);
                for delta in [-2i128, -1, 1, 2, 3] {
                    if models.len() >= MAX_SOLVED_MODELS {
                        break;
                    }
                    if let Some(nv) = cur_val.checked_add(delta)
                        && free_iv.contains(nv)
                    {
                        let mut cand = seed.clone();
                        cand.insert(free_name.clone(), nv);
                        try_pivot_solve(cs, eq, pivot_name, pivot_coeff, pivot_iv, &cand, models);
                    }
                }
            }
        }
    }

    // If still empty and there are 2 variables with an equality, sample interval candidates.
    if models.is_empty()
        && vars.len() == 2
        && let Some(eq) = multi_eqs.first()
        && let Some((pivot_name, pivot_coeff)) = eq
            .lhs
            .terms
            .iter()
            .min_by_key(|(_, a)| a.unsigned_abs())
            .map(|(n, a)| (n.as_str(), *a))
    {
        let pivot_iv = intervals[var_idx[pivot_name]];
        let other_idx = usize::from(vars[0] == pivot_name);
        let other_name = &vars[other_idx];
        let other_iv = intervals[other_idx];
        for v in sample_values(other_iv) {
            if models.len() >= MAX_SOLVED_MODELS {
                break;
            }
            let mut cand = HashMap::with_capacity(2);
            cand.insert(other_name.clone(), v);
            cand.insert(pivot_name.to_string(), 0);
            try_pivot_solve(cs, eq, pivot_name, pivot_coeff, pivot_iv, &cand, models);
        }
    }
}

fn try_pivot_solve(
    cs: &ConstraintSet,
    eq: &LinearConstraint,
    pivot_name: &str,
    pivot_coeff: i128,
    pivot_iv: Interval,
    base: &HashMap<String, i128>,
    models: &mut Vec<HashMap<String, i128>>,
) {
    let mut other_sum = 0i128;
    for (v, a) in &eq.lhs.terms {
        if v == pivot_name {
            continue;
        }
        let val = base.get(v).copied().unwrap_or(0);
        let Some(prod) = a.checked_mul(val) else {
            return;
        };
        let Some(next) = other_sum.checked_add(prod) else {
            return;
        };
        other_sum = next;
    }
    let Some(rem) = eq.rhs.checked_sub(other_sum) else {
        return;
    };
    if rem % pivot_coeff != 0 {
        return;
    }
    let pv = rem / pivot_coeff;
    if !pivot_iv.contains(pv) {
        return;
    }
    let mut cand = base.clone();
    cand.insert(pivot_name.to_string(), pv);
    if cs.check_model(&cand) {
        push_unique_model(models, cand);
    }
}

/// Coordinate-wise greedy repair for multi-variable linear constraints.
fn repair_model(
    cs: &ConstraintSet,
    var_idx: &HashMap<&str, usize>,
    intervals: &[Interval],
    seed: &HashMap<String, i128>,
) -> Option<HashMap<String, i128>> {
    let mut cur = seed.clone();
    for _ in 0..MAX_REPAIR_STEPS {
        if cs.check_model(&cur) {
            return Some(cur);
        }
        let violated = cs.constraints.iter().find(|c| !c.is_satisfied(&cur))?;
        let mut fixed_one = false;
        for (v, a) in &violated.lhs.terms {
            if *a == 0 {
                continue;
            }
            let iv = intervals[var_idx[v.as_str()]];
            let mut other_sum = 0i128;
            let mut ok = true;
            for (ov, oa) in &violated.lhs.terms {
                if ov == v {
                    continue;
                }
                let val = cur.get(ov).copied().unwrap_or(0);
                if let Some(p) = oa.checked_mul(val)
                    && let Some(s) = other_sum.checked_add(p)
                {
                    other_sum = s;
                } else {
                    ok = false;
                    break;
                }
            }
            if !ok {
                continue;
            }
            let Some(rem) = violated.rhs.checked_sub(other_sum) else {
                continue;
            };
            let new_val = match violated.op {
                RelOp::Eq => {
                    if rem % *a == 0 {
                        Some(rem / *a)
                    } else {
                        None
                    }
                }
                RelOp::Le => {
                    if *a > 0 {
                        Some(div_floor_pos(rem, *a))
                    } else if let (Some(pa), Some(nr)) = (a.checked_neg(), rem.checked_neg()) {
                        Some(div_ceil_pos(nr, pa))
                    } else {
                        None
                    }
                }
                RelOp::Ne => {
                    let old = cur.get(v).copied().unwrap_or(0);
                    [1i128, -1, 2, -2]
                        .into_iter()
                        .filter_map(|d| old.checked_add(d))
                        .find(|&cand| iv.contains(cand))
                }
                _ => None,
            };
            if let Some(nv) = new_val
                && iv.contains(nv)
                && cur.get(v).copied() != Some(nv)
            {
                cur.insert(v.clone(), nv);
                fixed_one = true;
                break;
            }
        }
        if !fixed_one {
            break;
        }
    }
    if cs.check_model(&cur) {
        Some(cur)
    } else {
        None
    }
}

fn search_small_grid(
    cs: &ConstraintSet,
    vars: &[String],
    intervals: &[Interval],
    models: &mut Vec<HashMap<String, i128>>,
) {
    let samples: Vec<Vec<i128>> = intervals.iter().map(|&iv| sample_values(iv)).collect();
    let mut cur = HashMap::with_capacity(vars.len());
    grid_dfs(cs, vars, &samples, 0, &mut cur, models);
}

fn grid_dfs(
    cs: &ConstraintSet,
    vars: &[String],
    samples: &[Vec<i128>],
    pos: usize,
    cur: &mut HashMap<String, i128>,
    models: &mut Vec<HashMap<String, i128>>,
) {
    if models.len() >= MAX_SOLVED_MODELS {
        return;
    }
    if pos == vars.len() {
        if cs.check_model(cur) {
            push_unique_model(models, cur.clone());
        }
        return;
    }
    for &v in &samples[pos] {
        cur.insert(vars[pos].clone(), v);
        grid_dfs(cs, vars, samples, pos + 1, cur, models);
        if models.len() >= MAX_SOLVED_MODELS {
            return;
        }
    }
}

fn sample_values(iv: Interval) -> Vec<i128> {
    let mut out = Vec::with_capacity(4);
    let mut push = |v: i128| {
        if out.len() < 4 && iv.contains(v) && !out.contains(&v) {
            out.push(v);
        }
    };
    if let Some(l) = iv.lo {
        push(l);
        if let Some(l1) = l.checked_add(1) {
            push(l1);
        }
    }
    if let Some(h) = iv.hi {
        push(h);
        if let Some(h1) = h.checked_sub(1) {
            push(h1);
        }
    }
    push(0);
    push(1);
    push(-1);
    out
}

fn push_unique_model(out: &mut Vec<HashMap<String, i128>>, model: HashMap<String, i128>) {
    if out.len() < MAX_SOLVED_MODELS && !out.contains(&model) {
        out.push(model);
    }
}

fn eval_rel(lhs: i128, op: RelOp, rhs: i128) -> bool {
    match op {
        RelOp::Eq => lhs == rhs,
        RelOp::Ne => lhs != rhs,
        RelOp::Lt => lhs < rhs,
        RelOp::Le => lhs <= rhs,
        RelOp::Gt => lhs > rhs,
        RelOp::Ge => lhs >= rhs,
    }
}

fn div_floor_pos(a: i128, b: i128) -> i128 {
    debug_assert!(b > 0);
    let q = a / b;
    let r = a % b;
    if r < 0 { q - 1 } else { q }
}

fn div_ceil_pos(a: i128, b: i128) -> i128 {
    debug_assert!(b > 0);
    let q = a / b;
    let r = a % b;
    if r > 0 { q + 1 } else { q }
}

fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn interval_intersection_and_affine_eq() {
        let mut cs = ConstraintSet::new();
        cs.push(LinearConstraint::new(AffineExpr::var("x"), RelOp::Gt, 7));
        cs.push(LinearConstraint::new(AffineExpr::var("x"), RelOp::Lt, 10));
        let SolveResult::Sat(models) = solve(&cs) else {
            panic!("expected SAT");
        };
        assert!(models.iter().any(|m| m.get("x") == Some(&8)));

        let mut eq = ConstraintSet::new();
        let two_x_plus_1 = AffineExpr::var_scaled("x", 2)
            .add(&AffineExpr::constant(1))
            .unwrap();
        eq.push(LinearConstraint::new(two_x_plus_1, RelOp::Eq, 11));
        let SolveResult::Sat(m2) = solve(&eq) else {
            panic!("expected SAT for 2*x + 1 == 11");
        };
        assert_eq!(m2[0].get("x"), Some(&5));
    }

    #[test]
    fn dbm_relational_sat_and_unsat() {
        let mut sat = ConstraintSet::new();
        let x_minus_y = AffineExpr::var("x").sub(&AffineExpr::var("y")).unwrap();
        sat.push(LinearConstraint::new(x_minus_y, RelOp::Gt, 0));
        sat.push(LinearConstraint::new(AffineExpr::var("y"), RelOp::Gt, 6));
        sat.push(LinearConstraint::new(AffineExpr::var("x"), RelOp::Lt, 10));
        let SolveResult::Sat(models) = solve(&sat) else {
            panic!("expected SAT for x > y && y > 6 && x < 10");
        };
        assert!(models.iter().all(|m| sat.check_model(m)));

        let mut unsat = ConstraintSet::new();
        let xy = AffineExpr::var("x").sub(&AffineExpr::var("y")).unwrap();
        let yz = AffineExpr::var("y").sub(&AffineExpr::var("z")).unwrap();
        let zx = AffineExpr::var("z").sub(&AffineExpr::var("x")).unwrap();
        unsat.push(LinearConstraint::new(xy, RelOp::Gt, 0));
        unsat.push(LinearConstraint::new(yz, RelOp::Gt, 0));
        unsat.push(LinearConstraint::new(zx, RelOp::Gt, 0));
        assert_eq!(solve(&unsat), SolveResult::Unsat);
    }

    #[test]
    fn two_var_affine_sum_and_parity_unsat() {
        let mut cs = ConstraintSet::new();
        let x_plus_y = AffineExpr::var("x").add(&AffineExpr::var("y")).unwrap();
        cs.push(LinearConstraint::new(x_plus_y, RelOp::Eq, 10));
        cs.push(LinearConstraint::new(AffineExpr::var("x"), RelOp::Gt, 3));
        let SolveResult::Sat(models) = solve(&cs) else {
            panic!("expected SAT for x + y == 10 && x > 3");
        };
        assert!(cs.check_model(&models[0]));

        let mut parity = ConstraintSet::new();
        let two_x_plus_2y = AffineExpr::var_scaled("x", 2)
            .add(&AffineExpr::var_scaled("y", 2))
            .unwrap();
        parity.push(LinearConstraint::new(two_x_plus_2y, RelOp::Eq, 5));
        assert_eq!(solve(&parity), SolveResult::Unsat);
    }
}
