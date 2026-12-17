//! Exact Linear Integer Arithmetic (LIA) engine over checked `i128` arithmetic:
//! GCD parity detection, bounded Gaussian elimination with Euclidean row reduction,
//! interval propagation, disequality boundary tightening, and exact integer helpers.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use super::types::{CmpOp, LinearExpr, SmtVar};

/// Maximum variable eliminations during Gaussian elimination.
const MAX_SUBSTITUTIONS: usize = 32;
/// Maximum Euclidean row-reduction steps for non-unit linear equalities.
const MAX_ROW_REDUCTIONS: usize = 32;
/// Maximum number of terms permitted in a derived linear constraint.
const MAX_CONSTRAINT_TERMS: usize = 32;
/// Maximum interval + DBM propagation rounds.
const MAX_PROP_ROUNDS: usize = 32;

#[derive(Clone, Debug)]
pub(super) struct LinConstraint {
    pub(super) terms: BTreeMap<SmtVar, i128>,
    pub(super) rhs: i128,
}

#[derive(Copy, Clone, Debug, Default)]
pub(super) struct VarBound {
    pub(super) lo: Option<i128>,
    pub(super) hi: Option<i128>,
}

impl VarBound {
    pub(super) fn tighten_lo(&mut self, new_lo: i128) -> Result<bool, ()> {
        let changed = match self.lo {
            Some(prev) if new_lo <= prev => false,
            _ => {
                self.lo = Some(new_lo);
                true
            }
        };
        if let (Some(l), Some(h)) = (self.lo, self.hi)
            && l > h
        {
            return Err(());
        }
        Ok(changed)
    }

    pub(super) fn tighten_hi(&mut self, new_hi: i128) -> Result<bool, ()> {
        let changed = match self.hi {
            Some(prev) if new_hi >= prev => false,
            _ => {
                self.hi = Some(new_hi);
                true
            }
        };
        if let (Some(l), Some(h)) = (self.lo, self.hi)
            && l > h
        {
            return Err(());
        }
        Ok(changed)
    }

    #[inline]
    pub(super) fn fixed(self) -> Option<i128> {
        match (self.lo, self.hi) {
            (Some(l), Some(h)) if l == h => Some(l),
            _ => None,
        }
    }
}

#[derive(Default)]
pub(super) struct LiaSystem {
    pub(super) vars: BTreeSet<SmtVar>,
    pub(super) length_vars: HashSet<SmtVar>,
    equalities: Vec<LinConstraint>,
    pub(super) le_ineqs: Vec<LinConstraint>,
    pub(super) disequalities: Vec<LinConstraint>,
    pub(super) substitutions: Vec<(SmtVar, LinearExpr)>,
    pub(super) bounds: BTreeMap<SmtVar, VarBound>,
}

impl LiaSystem {
    pub(super) fn register_var(&mut self, v: &SmtVar) {
        self.vars.insert(v.clone());
        self.bounds.entry(v.clone()).or_default();
    }

    pub(super) fn register_length_var(&mut self, v: &SmtVar) {
        self.register_var(v);
        if self.length_vars.insert(v.clone()) {
            // Implicit non-negativity: -v <= 0 (i.e. v >= 0), kept in le_ineqs so
            // Gaussian elimination preserves it if `v` is substituted.
            let mut terms = BTreeMap::new();
            terms.insert(v.clone(), -1);
            self.le_ineqs.push(LinConstraint { terms, rhs: 0 });
            let _ = self.bounds.entry(v.clone()).or_default().tighten_lo(0);
        }
    }

    pub(super) fn add_eq_raw(&mut self, mut terms: BTreeMap<SmtVar, i128>, rhs: i128) {
        terms.retain(|_, c| *c != 0);
        for v in terms.keys() {
            self.register_var(v);
        }
        self.equalities.push(LinConstraint { terms, rhs });
    }

    pub(super) fn add_le_raw(&mut self, mut terms: BTreeMap<SmtVar, i128>, rhs: i128) {
        terms.retain(|_, c| *c != 0);
        for v in terms.keys() {
            self.register_var(v);
        }
        self.le_ineqs.push(LinConstraint { terms, rhs });
    }

    /// Normalizes `lhs <op> rhs` into exact integer constraints.
    ///
    /// On `i128` overflow, skips adding the overflowing constraint (sound weakening
    /// for UNSAT; mandatory final verification prevents any false SAT).
    pub(super) fn add_linear_cmp(
        &mut self,
        lhs: &LinearExpr,
        op: CmpOp,
        rhs: i128,
    ) -> Result<(), String> {
        let mut terms: BTreeMap<SmtVar, i128> = BTreeMap::new();
        for (v, &c) in &lhs.terms {
            if c != 0 {
                self.register_var(v);
                terms.insert(v.clone(), c);
            }
        }

        // Constant-only comparison: evaluate directly without subtraction overflow.
        if terms.is_empty() {
            if !op.eval(lhs.constant, rhs) {
                return Err(format!(
                    "constant linear contradiction: {} {:?} {}",
                    lhs.constant, op, rhs
                ));
            }
            return Ok(());
        }

        let Some(k) = rhs.checked_sub(lhs.constant) else {
            return Ok(());
        };

        match op {
            CmpOp::Eq => {
                self.equalities.push(LinConstraint { terms, rhs: k });
            }
            CmpOp::Ne => {
                self.disequalities.push(LinConstraint { terms, rhs: k });
            }
            CmpOp::Le => {
                self.le_ineqs.push(LinConstraint { terms, rhs: k });
            }
            CmpOp::Lt => {
                if let Some(k_minus_1) = k.checked_sub(1) {
                    self.le_ineqs.push(LinConstraint {
                        terms,
                        rhs: k_minus_1,
                    });
                }
            }
            CmpOp::Ge => {
                if let (Some(neg_terms), Some(neg_k)) = (negate_terms(&terms), k.checked_neg()) {
                    self.le_ineqs.push(LinConstraint {
                        terms: neg_terms,
                        rhs: neg_k,
                    });
                } else if terms.len() == 1
                    && let Some((v, &c)) = terms.iter().next()
                    && c == 1
                {
                    // `x >= i128::MIN` is a tautology over i128; record `lo` safely.
                    let _ = self.bounds.entry(v.clone()).or_default().tighten_lo(k);
                }
            }
            CmpOp::Gt => {
                if let Some(k_plus_1) = k.checked_add(1)
                    && let (Some(neg_terms), Some(neg_rhs)) =
                        (negate_terms(&terms), k_plus_1.checked_neg())
                {
                    self.le_ineqs.push(LinConstraint {
                        terms: neg_terms,
                        rhs: neg_rhs,
                    });
                }
            }
        }
        Ok(())
    }

    /// Exact Gaussian elimination with GCD parity detection, Euclidean row reduction,
    /// and bounded unit-coefficient substitution.
    pub(super) fn eliminate_equalities(&mut self) -> Result<(), String> {
        let mut subs_done = 0usize;
        let mut row_reds_done = 0usize;

        loop {
            // 1. Simplify all equalities with GCD parity check.
            let mut i = 0;
            while i < self.equalities.len() {
                self.equalities[i].terms.retain(|_, c| *c != 0);
                if self.equalities[i].terms.is_empty() {
                    if self.equalities[i].rhs != 0 {
                        return Err(format!(
                            "linear equality contradiction: 0 == {}",
                            self.equalities[i].rhs
                        ));
                    }
                    self.equalities.swap_remove(i);
                    continue;
                }

                // Special exact check for single-variable equality `c * x == rhs`.
                if self.equalities[i].terms.len() == 1 {
                    let (v, c) = self.equalities[i]
                        .terms
                        .iter()
                        .next()
                        .map(|(v, &c)| (v.clone(), c))
                        .expect("len == 1");
                    let rhs = self.equalities[i].rhs;
                    if c == i128::MIN {
                        if rhs == 0 {
                            self.equalities[i].terms.insert(v, 1);
                            self.equalities[i].rhs = 0;
                        } else if rhs == i128::MIN {
                            self.equalities[i].terms.insert(v, 1);
                            self.equalities[i].rhs = 1;
                        } else {
                            return Err(format!(
                                "integer divisibility contradiction: {} * {} == {}",
                                c, v.0, rhs
                            ));
                        }
                        i += 1;
                        continue;
                    }
                }

                let g = gcd_of_terms(&self.equalities[i].terms);
                if g > 1 {
                    let rhs_abs = self.equalities[i].rhs.unsigned_abs();
                    if !rhs_abs.is_multiple_of(g) {
                        return Err(format!(
                            "integer parity/divisibility contradiction: gcd={g} does not divide {}",
                            self.equalities[i].rhs
                        ));
                    }
                    if let Ok(g_i128) = i128::try_from(g) {
                        let mut ok = true;
                        let mut divided = BTreeMap::new();
                        for (v, &c) in &self.equalities[i].terms {
                            if let Some(q) = c.checked_div(g_i128) {
                                divided.insert(v.clone(), q);
                            } else {
                                ok = false;
                                break;
                            }
                        }
                        if ok && let Some(new_rhs) = self.equalities[i].rhs.checked_div(g_i128) {
                            self.equalities[i].terms = divided;
                            self.equalities[i].rhs = new_rhs;
                        }
                    }
                }
                i += 1;
            }

            if subs_done >= MAX_SUBSTITUTIONS {
                break;
            }

            // 2. Find best pivot equality with a ±1 coefficient (preferring 1-var, then shortest).
            let mut best_pivot: Option<(usize, SmtVar, i128, usize)> = None;
            for (idx, eq) in self.equalities.iter().enumerate() {
                let len = eq.terms.len();
                for (v, &c) in &eq.terms {
                    if c == 1 || c == -1 {
                        let better = match &best_pivot {
                            None => true,
                            Some((_, _, _, best_len)) => len < *best_len,
                        };
                        if better {
                            best_pivot = Some((idx, v.clone(), c, len));
                            break;
                        }
                    }
                }
                if matches!(best_pivot, Some((_, _, _, 1))) {
                    break;
                }
            }

            if let Some((pivot_idx, pivot_var, pivot_coeff, _)) = best_pivot {
                let eq = &self.equalities[pivot_idx];
                if let Some(replacement) = solve_unit_var(eq, &pivot_var, pivot_coeff)
                    && self.try_commit_substitution(pivot_idx, pivot_var, replacement)
                {
                    subs_done += 1;
                    continue;
                }
                // Substitution overflowed or grew too large; stop trying this pivot path.
                break;
            }

            // 3. No unit-coefficient equality found: try one unimodular Euclidean row reduction.
            if row_reds_done < MAX_ROW_REDUCTIONS && self.try_euclidean_row_reduction() {
                row_reds_done += 1;
                continue;
            }

            break;
        }

        // Convert any remaining uneliminated equalities into both `<=` and `>=` inequalities
        // so interval propagation and Bellman-Ford can still extract bounds and contradictions.
        for eq in &self.equalities {
            self.le_ineqs.push(eq.clone());
            if let (Some(neg_terms), Some(neg_rhs)) =
                (negate_terms(&eq.terms), eq.rhs.checked_neg())
            {
                self.le_ineqs.push(LinConstraint {
                    terms: neg_terms,
                    rhs: neg_rhs,
                });
            }
        }

        Ok(())
    }

    /// Checks whether substituting `pivot_var -> replacement` succeeds without overflow or blowup
    /// across all constraints, and if so commits it atomically.
    fn try_commit_substitution(
        &mut self,
        pivot_idx: usize,
        pivot_var: SmtVar,
        replacement: LinearExpr,
    ) -> bool {
        let mut next_eqs = Vec::with_capacity(self.equalities.len().saturating_sub(1));
        for (idx, eq) in self.equalities.iter().enumerate() {
            if idx == pivot_idx {
                continue;
            }
            let Some(subbed) = substitute_constraint(eq, &pivot_var, &replacement) else {
                return false;
            };
            next_eqs.push(subbed);
        }

        let mut next_les = Vec::with_capacity(self.le_ineqs.len());
        for le in &self.le_ineqs {
            let Some(subbed) = substitute_constraint(le, &pivot_var, &replacement) else {
                return false;
            };
            next_les.push(subbed);
        }

        let mut next_nes = Vec::with_capacity(self.disequalities.len());
        for ne in &self.disequalities {
            let Some(subbed) = substitute_constraint(ne, &pivot_var, &replacement) else {
                return false;
            };
            next_nes.push(subbed);
        }

        self.equalities = next_eqs;
        self.le_ineqs = next_les;
        self.disequalities = next_nes;
        self.substitutions.push((pivot_var, replacement));
        true
    }

    /// Performs one unimodular integer row reduction `eq_j <- eq_j - q * eq_i` where `|c_i| <= |c_j|`.
    fn try_euclidean_row_reduction(&mut self) -> bool {
        let n = self.equalities.len().min(16);
        for i in 0..n {
            for j in (i + 1)..n {
                for (v, &ci) in &self.equalities[i].terms {
                    let Some(&cj) = self.equalities[j].terms.get(v) else {
                        continue;
                    };
                    if ci == 0 || cj == 0 {
                        continue;
                    }
                    let (src, dst, c_small, c_big) = if ci.unsigned_abs() <= cj.unsigned_abs() {
                        (i, j, ci, cj)
                    } else {
                        (j, i, cj, ci)
                    };
                    let Some(q) = c_big.checked_div(c_small) else {
                        continue;
                    };
                    if q == 0 {
                        continue;
                    }
                    if let Some(reduced) =
                        combine_constraints(&self.equalities[dst], &self.equalities[src], q)
                        && reduced.terms.len() <= MAX_CONSTRAINT_TERMS
                    {
                        self.equalities[dst] = reduced;
                        return true;
                    }
                }
            }
        }
        false
    }

    /// Fixed-point Interval Propagation + Disequality Boundary Tightening + DBM Bellman-Ford.
    pub(super) fn propagate_bounds_and_dbm(&mut self) -> Result<(), String> {
        // Pre-clean and GCD-tighten all inequalities.
        let mut idx = 0;
        while idx < self.le_ineqs.len() {
            self.le_ineqs[idx].terms.retain(|_, c| *c != 0);
            if self.le_ineqs[idx].terms.is_empty() {
                if self.le_ineqs[idx].rhs < 0 {
                    return Err(format!(
                        "linear inequality contradiction: 0 <= {}",
                        self.le_ineqs[idx].rhs
                    ));
                }
                self.le_ineqs.swap_remove(idx);
                continue;
            }
            let g = gcd_of_terms(&self.le_ineqs[idx].terms);
            if g > 1
                && let Ok(g_i128) = i128::try_from(g)
            {
                let mut ok = true;
                let mut divided = BTreeMap::new();
                for (v, &c) in &self.le_ineqs[idx].terms {
                    if let Some(q) = c.checked_div(g_i128) {
                        divided.insert(v.clone(), q);
                    } else {
                        ok = false;
                        break;
                    }
                }
                if ok && let Some(new_rhs) = floor_div(self.le_ineqs[idx].rhs, g_i128) {
                    self.le_ineqs[idx].terms = divided;
                    self.le_ineqs[idx].rhs = new_rhs;
                }
            }
            idx += 1;
        }

        // Remove zero entries from disequalities and catch `0 != 0`.
        let mut d_idx = 0;
        while d_idx < self.disequalities.len() {
            self.disequalities[d_idx].terms.retain(|_, c| *c != 0);
            if self.disequalities[d_idx].terms.is_empty() {
                if self.disequalities[d_idx].rhs == 0 {
                    return Err("constant disequality contradiction: 0 != 0".to_string());
                }
                self.disequalities.swap_remove(d_idx);
                continue;
            }
            d_idx += 1;
        }

        for _round in 0..MAX_PROP_ROUNDS {
            let mut changed = false;

            // Pass A: 1-var and multi-var interval propagation.
            for le in &self.le_ineqs {
                if le.terms.len() == 1 {
                    let (v, &c) = le.terms.iter().next().expect("len == 1");
                    if tighten_single_var_bound(&mut self.bounds, v, c, le.rhs)? {
                        changed = true;
                    }
                    continue;
                }

                // Multi-variable bound propagation (`sum c_i * x_i <= rhs`).
                let mut term_mins: Vec<(&SmtVar, i128, Option<i128>)> =
                    Vec::with_capacity(le.terms.len());
                let mut missing_count = 0usize;
                let mut sum_known: i128 = 0;
                let mut overflowed = false;

                for (v, &c) in &le.terms {
                    let b = self.bounds.get(v).copied().unwrap_or_default();
                    let min_contrib = if c > 0 {
                        b.lo.and_then(|l| c.checked_mul(l))
                    } else {
                        b.hi.and_then(|h| c.checked_mul(h))
                    };
                    match min_contrib {
                        Some(m) => match sum_known.checked_add(m) {
                            Some(s) => sum_known = s,
                            None => {
                                overflowed = true;
                                break;
                            }
                        },
                        None => missing_count += 1,
                    }
                    term_mins.push((v, c, min_contrib));
                }

                if overflowed || missing_count > 1 {
                    continue;
                }

                if missing_count == 0 {
                    if sum_known > le.rhs {
                        return Err(format!(
                            "interval bound contradiction: min_sum {sum_known} > rhs {}",
                            le.rhs
                        ));
                    }
                    for (v, c, min_c) in term_mins {
                        let Some(m) = min_c else { continue };
                        let Some(rest_min) = sum_known.checked_sub(m) else {
                            continue;
                        };
                        let Some(rem) = le.rhs.checked_sub(rest_min) else {
                            continue;
                        };
                        if tighten_single_var_bound(&mut self.bounds, v, c, rem)? {
                            changed = true;
                        }
                    }
                } else {
                    // Exactly one term is missing its bounding endpoint: tighten that unique var.
                    for (v, c, min_c) in term_mins {
                        if min_c.is_none()
                            && let Some(rem) = le.rhs.checked_sub(sum_known)
                            && tighten_single_var_bound(&mut self.bounds, v, c, rem)?
                        {
                            changed = true;
                        }
                    }
                }
            }

            // Pass B: Disequality checking and boundary tightening.
            for ne in &self.disequalities {
                // Evaluate if all variables in `ne` are fixed (`lo == hi`).
                let mut all_fixed = true;
                let mut sum: i128 = 0;
                for (v, &c) in &ne.terms {
                    let Some(val) = self.bounds.get(v).and_then(|b| b.fixed()) else {
                        all_fixed = false;
                        break;
                    };
                    let Some(prod) = c.checked_mul(val) else {
                        all_fixed = false;
                        break;
                    };
                    let Some(next) = sum.checked_add(prod) else {
                        all_fixed = false;
                        break;
                    };
                    sum = next;
                }
                if all_fixed && sum == ne.rhs {
                    return Err(format!(
                        "disequality contradiction: expression fixed to {} != {}",
                        sum, ne.rhs
                    ));
                }

                // Single-variable disequality `c * x != rhs` can tighten endpoint `lo` or `hi`.
                if ne.terms.len() == 1 {
                    let (v, &c) = ne.terms.iter().next().expect("len == 1");
                    if c != 0
                        && ne.rhs.checked_rem(c) == Some(0)
                        && let Some(forbid) = ne.rhs.checked_div(c)
                    {
                        let entry = self.bounds.entry(v.clone()).or_default();
                        if entry.lo == Some(forbid)
                            && let Some(next_lo) = forbid.checked_add(1)
                        {
                            if entry.tighten_lo(next_lo).is_err() {
                                return Err(format!(
                                    "disequality emptied domain of `{}` at {forbid}",
                                    v.0
                                ));
                            }
                            changed = true;
                        }
                        if entry.hi == Some(forbid)
                            && let Some(next_hi) = forbid.checked_sub(1)
                        {
                            if entry.tighten_hi(next_hi).is_err() {
                                return Err(format!(
                                    "disequality emptied domain of `{}` at {forbid}",
                                    v.0
                                ));
                            }
                            changed = true;
                        }
                    }
                }
            }

            // Pass C: Difference-Bound Matrix / Bellman-Ford negative-cycle & bound tightening.
            if self.run_dbm_bellman_ford()? {
                changed = true;
            }

            if !changed {
                break;
            }
        }

        Ok(())
    }

    /// Returns the exact fixed value of `v` if `v` is uniquely determined after elimination & tightening.
    pub(super) fn fixed_value(&self, v: &SmtVar) -> Option<i128> {
        let mut fixed_map: HashMap<SmtVar, i128> = HashMap::new();
        for (var, b) in &self.bounds {
            if let Some(val) = b.fixed() {
                fixed_map.insert(var.clone(), val);
            }
        }
        for (sub_var, expr) in self.substitutions.iter().rev() {
            if let Some(val) = expr.eval(&fixed_map) {
                fixed_map.insert(sub_var.clone(), val);
            }
        }
        fixed_map.get(v).copied()
    }
}

// =============================================================================
// Checked Exact Integer Math Helpers
// =============================================================================

#[inline]
fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

fn gcd_of_terms(terms: &BTreeMap<SmtVar, i128>) -> u128 {
    let mut g = 0u128;
    for &c in terms.values() {
        g = gcd_u128(g, c.unsigned_abs());
        if g == 1 {
            return 1;
        }
    }
    g
}

/// Exact mathematical `floor(n / d)` for `d > 0`.
#[inline]
pub(super) fn floor_div(n: i128, d: i128) -> Option<i128> {
    if d <= 0 {
        return None;
    }
    n.checked_div_euclid(d)
}

/// Exact mathematical `ceil(n / d)` for `d > 0`.
#[inline]
pub(super) fn ceil_div(n: i128, d: i128) -> Option<i128> {
    if d <= 0 {
        return None;
    }
    let q = n.checked_div_euclid(d)?;
    let r = n.checked_rem_euclid(d)?;
    if r == 0 { Some(q) } else { q.checked_add(1) }
}

/// Overflow-free midpoint `floor((a + b) / 2)` for `a <= b`.
#[inline]
pub(super) fn checked_midpoint(a: i128, b: i128) -> i128 {
    if a >= b {
        return a;
    }
    // `a + (b - a) / 2` computed via `u128` difference so it never overflows `i128`.
    let half_diff = b.abs_diff(a) / 2;
    let delta = i128::try_from(half_diff).unwrap_or(0);
    a.saturating_add(delta)
}

fn negate_terms(terms: &BTreeMap<SmtVar, i128>) -> Option<BTreeMap<SmtVar, i128>> {
    let mut out = BTreeMap::new();
    for (v, &c) in terms {
        out.insert(v.clone(), c.checked_neg()?);
    }
    Some(out)
}

/// Given `pivot_coeff * pivot_var + rest == eq.rhs` with `pivot_coeff in {1, -1}`,
/// solves for `pivot_var = expr`.
fn solve_unit_var(eq: &LinConstraint, pivot_var: &SmtVar, pivot_coeff: i128) -> Option<LinearExpr> {
    let mut terms = BTreeMap::new();
    let constant = if pivot_coeff == 1 {
        for (v, &c) in &eq.terms {
            if v != pivot_var && c != 0 {
                terms.insert(v.clone(), c.checked_neg()?);
            }
        }
        eq.rhs
    } else if pivot_coeff == -1 {
        for (v, &c) in &eq.terms {
            if v != pivot_var && c != 0 {
                terms.insert(v.clone(), c);
            }
        }
        eq.rhs.checked_neg()?
    } else {
        return None;
    };
    Some(LinearExpr { terms, constant })
}

/// Substitutes `var -> expr` into `c` (`sum(c_i * x_i) <op> c.rhs`).
fn substitute_constraint(
    c: &LinConstraint,
    var: &SmtVar,
    expr: &LinearExpr,
) -> Option<LinConstraint> {
    let Some(&coeff) = c.terms.get(var) else {
        return Some(c.clone());
    };
    let mut terms = c.terms.clone();
    terms.remove(var);

    let const_shift = coeff.checked_mul(expr.constant)?;
    let rhs = c.rhs.checked_sub(const_shift)?;

    for (v, &ec) in &expr.terms {
        let delta = coeff.checked_mul(ec)?;
        let next = match terms.get(v) {
            Some(&prev) => prev.checked_add(delta)?,
            None => delta,
        };
        if next == 0 {
            terms.remove(v);
        } else {
            terms.insert(v.clone(), next);
        }
    }

    if terms.len() > MAX_CONSTRAINT_TERMS {
        return None;
    }
    Some(LinConstraint { terms, rhs })
}

/// Computes `dst - q * src` with checked arithmetic.
fn combine_constraints(dst: &LinConstraint, src: &LinConstraint, q: i128) -> Option<LinConstraint> {
    let rhs_sub = q.checked_mul(src.rhs)?;
    let rhs = dst.rhs.checked_sub(rhs_sub)?;
    let mut terms = dst.terms.clone();
    for (v, &sc) in &src.terms {
        let delta = q.checked_mul(sc)?;
        let next = match terms.get(v) {
            Some(&prev) => prev.checked_sub(delta)?,
            None => 0_i128.checked_sub(delta)?,
        };
        if next == 0 {
            terms.remove(v);
        } else {
            terms.insert(v.clone(), next);
        }
    }
    Some(LinConstraint { terms, rhs })
}

/// Tightens `v` in `bounds` from exact integer inequality `c * v <= rhs` (`c != 0`).
fn tighten_single_var_bound(
    bounds: &mut BTreeMap<SmtVar, VarBound>,
    v: &SmtVar,
    c: i128,
    rhs: i128,
) -> Result<bool, String> {
    let entry = bounds.entry(v.clone()).or_default();
    if c > 0 {
        if let Some(hi) = floor_div(rhs, c) {
            return entry.tighten_hi(hi).map_err(|()| {
                format!("empty interval for `{}`: lo={:?} > hi={hi}", v.0, entry.lo)
            });
        }
    } else if c < 0
        && let (Some(d), Some(neg_rhs)) = (c.checked_neg(), rhs.checked_neg())
        && let Some(lo) = ceil_div(neg_rhs, d)
    {
        return entry
            .tighten_lo(lo)
            .map_err(|()| format!("empty interval for `{}`: lo={lo} > hi={:?}", v.0, entry.hi));
    }
    Ok(false)
}

/// Evaluates `sum(c_i * x_i)` if every variable in `terms` is present in `assign`.
pub(super) fn eval_terms(
    terms: &BTreeMap<SmtVar, i128>,
    assign: &HashMap<SmtVar, i128>,
) -> Option<i128> {
    let mut acc: i128 = 0;
    for (v, &c) in terms {
        let &x = assign.get(v)?;
        let prod = c.checked_mul(x)?;
        acc = acc.checked_add(prod)?;
    }
    Some(acc)
}
