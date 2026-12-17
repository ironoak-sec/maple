//! Coupled LIA + String model search, witness completion, and independent mandatory
//! model verification against every input [`SmtAtom`].

use std::collections::{BTreeMap, HashMap, HashSet};

use super::linear::{LiaSystem, VarBound, ceil_div, checked_midpoint, eval_terms, floor_div};
use super::string::{MAX_SYNTH_STR_LEN, StrClassInfo};
use super::types::{SmtAtom, SmtModel, SmtVar};

/// Maximum backtracking steps during LIA + String model search.
const MAX_SEARCH_STEPS: usize = 512;
/// Maximum backtracking branches explored during LIA + String model search.
const MAX_SEARCH_BACKTRACKS: usize = 64;
/// Maximum free variables explored with recursive backtracking (larger systems use greedy synthesis).
const MAX_RECURSIVE_VARS: usize = 64;

pub(super) struct SynthesisCtx<'a> {
    pub(super) atoms: &'a [SmtAtom],
    pub(super) bools: &'a HashMap<String, bool>,
    pub(super) ptr_ids: &'a HashMap<SmtVar, usize>,
    pub(super) null_model: &'a HashMap<SmtVar, bool>,
    pub(super) str_classes: &'a BTreeMap<usize, StrClassInfo>,
    pub(super) class_ne_pairs: &'a [(usize, usize)],
    pub(super) len_var_to_class: &'a HashMap<SmtVar, usize>,
}

impl LiaSystem {
    /// Synthesizes a concrete model and verifies it against all original atoms.
    pub(super) fn synthesize_verified_model(&self, ctx: &SynthesisCtx<'_>) -> Option<SmtModel> {
        let eliminated: HashSet<&SmtVar> = self.substitutions.iter().map(|(v, _)| v).collect();
        let mut free_vars: Vec<SmtVar> = self
            .vars
            .iter()
            .filter(|v| !eliminated.contains(*v))
            .cloned()
            .collect();

        // Order free variables: fixed first, then tightest interval width, then non-length/length.
        free_vars.sort_by(|a, b| {
            let ba = self.bounds.get(a).copied().unwrap_or_default();
            let bb = self.bounds.get(b).copied().unwrap_or_default();
            let rank = |bd: VarBound| -> (u8, u128) {
                match (bd.lo, bd.hi) {
                    (Some(l), Some(h)) if l == h => (0, 0),
                    (Some(l), Some(h)) => (1, h.abs_diff(l)),
                    (Some(_), None) | (None, Some(_)) => (2, u128::MAX),
                    (None, None) => (3, u128::MAX),
                }
            };
            rank(ba).cmp(&rank(bb)).then_with(|| a.cmp(b))
        });

        let mut assign: HashMap<SmtVar, i128> = HashMap::with_capacity(self.vars.len());

        // Large free-variable sets use iterative greedy synthesis (zero stack risk).
        if free_vars.len() > MAX_RECURSIVE_VARS {
            for v in &free_vars {
                let (lo, hi) = self.dynamic_bounds(v, &assign)?;
                let cands = self.candidates_for_var(v, lo, hi, ctx);
                let chosen = cands.into_iter().next()?;
                assign.insert(v.clone(), chosen);
            }
            return self.complete_and_verify(&assign, ctx);
        }

        let mut steps_left = MAX_SEARCH_STEPS;
        let mut backtracks_left = MAX_SEARCH_BACKTRACKS;
        self.search_recursive(
            &free_vars,
            0,
            &mut assign,
            ctx,
            &mut steps_left,
            &mut backtracks_left,
        )
    }

    fn search_recursive(
        &self,
        free_vars: &[SmtVar],
        depth: usize,
        assign: &mut HashMap<SmtVar, i128>,
        ctx: &SynthesisCtx<'_>,
        steps_left: &mut usize,
        backtracks_left: &mut usize,
    ) -> Option<SmtModel> {
        if *steps_left == 0 {
            return None;
        }
        *steps_left -= 1;

        if depth == free_vars.len() {
            return self.complete_and_verify(assign, ctx);
        }

        let var = &free_vars[depth];
        let (lo, hi) = self.dynamic_bounds(var, assign)?;
        let cands = self.candidates_for_var(var, lo, hi, ctx);

        for (ci, val) in cands.into_iter().enumerate() {
            if ci > 0 {
                if *backtracks_left == 0 {
                    break;
                }
                *backtracks_left -= 1;
            }
            assign.insert(var.clone(), val);
            if self.partial_consistent(assign)
                && let Some(model) = self.search_recursive(
                    free_vars,
                    depth + 1,
                    assign,
                    ctx,
                    steps_left,
                    backtracks_left,
                )
            {
                return Some(model);
            }
            assign.remove(var);
        }
        None
    }

    /// Dynamically tightens `[lo, hi]` for `var` using all inequalities where `var` is the
    /// sole remaining unassigned variable.
    fn dynamic_bounds(
        &self,
        var: &SmtVar,
        assign: &HashMap<SmtVar, i128>,
    ) -> Option<(Option<i128>, Option<i128>)> {
        let mut b = self.bounds.get(var).copied().unwrap_or_default();

        for le in &self.le_ineqs {
            let Some(&c_var) = le.terms.get(var) else {
                continue;
            };
            let mut rest_sum: i128 = 0;
            let mut all_others_assigned = true;
            for (other, &c_other) in &le.terms {
                if other == var {
                    continue;
                }
                let Some(&val) = assign.get(other) else {
                    all_others_assigned = false;
                    break;
                };
                let Some(prod) = c_other.checked_mul(val) else {
                    all_others_assigned = false;
                    break;
                };
                let Some(next) = rest_sum.checked_add(prod) else {
                    all_others_assigned = false;
                    break;
                };
                rest_sum = next;
            }
            if !all_others_assigned {
                continue;
            }
            let Some(rem) = le.rhs.checked_sub(rest_sum) else {
                continue;
            };
            if c_var > 0 {
                if let Some(hi) = floor_div(rem, c_var) {
                    b.tighten_hi(hi).ok()?;
                }
            } else if c_var < 0
                && let (Some(d), Some(neg_rem)) = (c_var.checked_neg(), rem.checked_neg())
                && let Some(lo) = ceil_div(neg_rem, d)
            {
                b.tighten_lo(lo).ok()?;
            }
        }

        Some((b.lo, b.hi))
    }

    /// Checks whether all fully-assigned inequalities and disequalities hold under `assign`.
    fn partial_consistent(&self, assign: &HashMap<SmtVar, i128>) -> bool {
        for le in &self.le_ineqs {
            if let Some(sum) = eval_terms(&le.terms, assign)
                && sum > le.rhs
            {
                return false;
            }
        }
        for ne in &self.disequalities {
            if let Some(sum) = eval_terms(&ne.terms, assign)
                && sum == ne.rhs
            {
                return false;
            }
        }
        true
    }

    /// Generates a bounded, deduplicated list of candidate `i128` values inside `[lo, hi]`.
    fn candidates_for_var(
        &self,
        var: &SmtVar,
        lo: Option<i128>,
        hi: Option<i128>,
        ctx: &SynthesisCtx<'_>,
    ) -> Vec<i128> {
        let mut out: Vec<i128> = Vec::with_capacity(12);
        let in_range = |v: i128| -> bool { lo.is_none_or(|l| v >= l) && hi.is_none_or(|h| v <= h) };
        let mut push = |v: i128| {
            if in_range(v) && !out.contains(&v) {
                out.push(v);
            }
        };

        if let (Some(l), Some(h)) = (lo, hi)
            && l == h
        {
            push(l);
            return out;
        }

        // For string length variables, prefer `preferred_len` and small valid non-negative lengths.
        if self.length_vars.contains(var) {
            if let Some(&rep) = ctx.len_var_to_class.get(var)
                && let Some(info) = ctx.str_classes.get(&rep)
            {
                push(info.preferred_len as i128);
                if let Some(p1) = (info.preferred_len as i128).checked_add(1) {
                    push(p1);
                }
            }
            if let Some(l) = lo {
                push(l);
                for delta in 1..=5 {
                    if let Some(v) = l.checked_add(delta) {
                        push(v);
                    }
                }
            } else {
                for v in 0..=5 {
                    push(v);
                }
            }
            if let Some(h) = hi {
                if h <= MAX_SYNTH_STR_LEN as i128 {
                    push(h);
                }
                if let Some(l) = lo {
                    push(checked_midpoint(l, h.min(MAX_SYNTH_STR_LEN as i128)));
                }
            }
            return out;
        }

        // General integer variables: boundaries, small integers, midpoint, and small offsets.
        if let Some(l) = lo {
            push(l);
        }
        if let Some(h) = hi {
            push(h);
        }
        push(0);
        push(1);
        push(-1);
        if let (Some(l), Some(h)) = (lo, hi) {
            push(checked_midpoint(l, h));
        }
        if let Some(l) = lo {
            for delta in 1..=4 {
                if let Some(v) = l.checked_add(delta) {
                    push(v);
                }
            }
        }
        if let Some(h) = hi {
            for delta in 1..=4 {
                if let Some(v) = h.checked_sub(delta) {
                    push(v);
                }
            }
        }
        if lo.is_none() && hi.is_none() {
            push(2);
            push(-2);
            push(3);
        }
        out
    }

    /// Back-substitutes eliminated variables, synthesizes concrete strings, and runs
    /// mandatory verification against all original atoms.
    fn complete_and_verify(
        &self,
        free_assign: &HashMap<SmtVar, i128>,
        ctx: &SynthesisCtx<'_>,
    ) -> Option<SmtModel> {
        let mut ints = free_assign.clone();
        for (sub_var, expr) in self.substitutions.iter().rev() {
            let val = expr.eval(&ints)?;
            ints.insert(sub_var.clone(), val);
        }

        // Synthesize concrete strings for each equivalence class at its solved length.
        let mut class_strings: HashMap<usize, String> =
            HashMap::with_capacity(ctx.str_classes.len());
        // Synthesize constrained classes (`eq_val` or smaller lengths) first.
        let mut order: Vec<usize> = ctx.str_classes.keys().copied().collect();
        order.sort_by_key(|rep| {
            let info = &ctx.str_classes[rep];
            (if info.eq_val.is_some() { 0u8 } else { 1u8 }, *rep)
        });

        for rep in order {
            let info = &ctx.str_classes[&rep];
            let len_i128 = ints.get(&info.rep_var.len_var()).copied()?;
            let target_len = usize::try_from(len_i128).ok()?;

            // Collect strings already chosen for classes that must be unequal to `rep`.
            let mut forbidden: HashSet<&str> = HashSet::new();
            for &(ra, rb) in ctx.class_ne_pairs {
                if ra == rep
                    && let Some(s) = class_strings.get(&rb)
                {
                    forbidden.insert(s.as_str());
                } else if rb == rep
                    && let Some(s) = class_strings.get(&ra)
                {
                    forbidden.insert(s.as_str());
                }
            }

            let synthesized = info.synthesize(target_len, &forbidden)?;
            class_strings.insert(rep, synthesized);
        }

        let mut strs: HashMap<SmtVar, String> = HashMap::new();
        for (&rep, info) in ctx.str_classes {
            let s = class_strings.get(&rep)?;
            for member in &info.members {
                strs.insert(member.clone(), s.clone());
                ints.insert(member.len_var(), s.len() as i128);
            }
        }

        let model = SmtModel {
            ints,
            strs,
            bools: ctx.bools.clone(),
        };

        if verify_model(ctx.atoms, &model, ctx.ptr_ids, ctx.null_model) {
            Some(model)
        } else {
            None
        }
    }
}

// =============================================================================
// Independent Mandatory Model Verifier
// =============================================================================

/// Independently verifies that `model` (plus internal pointer/null witness) satisfies
/// EVERY single input [`SmtAtom`].
fn verify_model(
    atoms: &[SmtAtom],
    model: &SmtModel,
    ptr_ids: &HashMap<SmtVar, usize>,
    null_model: &HashMap<SmtVar, bool>,
) -> bool {
    for atom in atoms {
        match atom {
            SmtAtom::LinearCmp { lhs, op, rhs } => {
                let Some(val) = lhs.eval(&model.ints) else {
                    return false;
                };
                if !op.eval(val, *rhs) {
                    return false;
                }
            }
            SmtAtom::StrEq(v, expected) => {
                if model.strs.get(v).map(String::as_str) != Some(expected.as_str()) {
                    return false;
                }
            }
            SmtAtom::StrNe(v, forbidden) => {
                let Some(actual) = model.strs.get(v) else {
                    return false;
                };
                if actual == forbidden {
                    return false;
                }
            }
            SmtAtom::StrVarEq(a, b) => {
                let (Some(sa), Some(sb)) = (model.strs.get(a), model.strs.get(b)) else {
                    return false;
                };
                if sa != sb {
                    return false;
                }
            }
            SmtAtom::StrVarNe(a, b) => {
                let (Some(sa), Some(sb)) = (model.strs.get(a), model.strs.get(b)) else {
                    return false;
                };
                if sa == sb {
                    return false;
                }
            }
            SmtAtom::StrPrefix(v, prefix) => {
                let Some(actual) = model.strs.get(v) else {
                    return false;
                };
                if !actual.starts_with(prefix.as_str()) {
                    return false;
                }
            }
            SmtAtom::StrSuffix(v, suffix) => {
                let Some(actual) = model.strs.get(v) else {
                    return false;
                };
                if !actual.ends_with(suffix.as_str()) {
                    return false;
                }
            }
            SmtAtom::StrContains(v, sub) => {
                let Some(actual) = model.strs.get(v) else {
                    return false;
                };
                if !actual.contains(sub.as_str()) {
                    return false;
                }
            }
            SmtAtom::StrLenCmp { var, op, rhs } => {
                let Some(actual) = model.strs.get(var) else {
                    return false;
                };
                if !op.eval(actual.len() as i128, *rhs) {
                    return false;
                }
            }
            SmtAtom::StrCharset { var, allowed } => {
                let Some(actual) = model.strs.get(var) else {
                    return false;
                };
                if !actual
                    .bytes()
                    .all(|b| (b as usize) < 128 && allowed[b as usize])
                {
                    return false;
                }
            }
            SmtAtom::BoolPred { key, val } => {
                if model.bools.get(key) != Some(val) {
                    return false;
                }
            }
            SmtAtom::IsNull { var, is_null } => {
                if null_model.get(var) != Some(is_null) {
                    return false;
                }
            }
            SmtAtom::VarAlias { a, b } => {
                let (Some(pa), Some(pb)) = (ptr_ids.get(a), ptr_ids.get(b)) else {
                    return false;
                };
                if pa != pb {
                    return false;
                }
                if (model.strs.contains_key(a) || model.strs.contains_key(b))
                    && model.strs.get(a) != model.strs.get(b)
                {
                    return false;
                }
                if null_model.get(a) != null_model.get(b) {
                    return false;
                }
            }
            SmtAtom::VarNotAlias { a, b } => {
                let (Some(pa), Some(pb)) = (ptr_ids.get(a), ptr_ids.get(b)) else {
                    return false;
                };
                if pa == pb {
                    return false;
                }
            }
        }
    }
    true
}
