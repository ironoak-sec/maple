//! Path-sensitive execution state (`ExecState`), join/widening, constraint purging,
//! and cross-file provenance records for the Maple MIR verifier.

use std::collections::{HashMap, HashSet};

use maple_value::smt::{LinearExpr, SmtAtom, SmtVar};

use crate::ir::{BlockId, Callee, LocalId, MirFn, MirModule, Operand, Place};
use crate::state::{MirState, MirVal, RegionId};

/// Cross-file deallocation provenance recording both the callee `free` location and the caller callsite.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub(super) struct FreeOrigin {
    pub(super) file_id: u32,
    pub(super) callee_span: (u32, u32),
    pub(super) call_span: (u32, u32),
}

pub(super) struct CallInst<'a> {
    pub(super) dest: Option<LocalId>,
    pub(super) callee: &'a Callee,
    pub(super) args: &'a [Operand],
    pub(super) arg_names: &'a [Option<String>],
    pub(super) is_new: bool,
    pub(super) span: (u32, u32),
}

/// Complete path-sensitive execution state combining [`MirState`] with exact
/// address-of aliasing, copy-alias refinement links, relational linear expressions,
/// negation links, cross-file provenance metadata, and return-sentinel obligations.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct ExecState {
    pub(crate) mir: MirState,
    /// Maps pointer-cell `RegionId` created by `AddrOf(place)` to the exact target `Place`.
    pub(super) addr_aliases: HashMap<RegionId, Place>,
    /// Tracks value-copy links `Local(dst) == src_place` for propagating branch refinements.
    pub(super) copy_aliases: HashMap<LocalId, Place>,
    /// Exact affine linear expressions `sum(c_i * x_i) + k` for locals (used by SMT bounds checks).
    pub(super) linear_exprs: HashMap<LocalId, LinearExpr>,
    /// Tracks `dest = !inner` so branch refinement inverts bare boolean/untyped guards cleanly.
    pub(super) negated_operands: HashMap<LocalId, Operand>,
    /// Tracks `dest = abs(place)` (unwrapping casts/copies) for `PredOrigin::AbsCmp` refinement.
    pub(super) abs_of: HashMap<LocalId, Place>,
    /// Tracks `dest = (T)place` so `abs((long)data)` unwraps back to `Place::Local(data)`.
    pub(super) cast_sources: HashMap<LocalId, Place>,
    /// Qualified class names recorded at `Rvalue::Alloc` (e.g. `"java.util.Random"`).
    pub(super) region_raw_class: HashMap<RegionId, String>,
    /// Cross-file deallocation provenance for freed heap regions.
    pub(super) region_free_origin: HashMap<RegionId, FreeOrigin>,
    /// Cross-file allocation provenance `(callee_file_id, callee_alloc_span)`.
    pub(super) region_alloc_origin: HashMap<RegionId, (u32, (u32, u32))>,
    /// Tracks regions created inside the current function that have escaped via return/global/field/out-param.
    pub(super) escaped_regions: HashSet<RegionId>,
    /// Tracks exact per-loop-header back-edge unroll counts before Cousot-Cousot widening kicks in.
    pub(super) loop_iters: HashMap<BlockId, u8>,
    /// Active ISO C / POSIX fallible return-sentinel obligations (CWE-252/253/690).
    pub(super) obligations: super::obligations::ObligationState,
    /// Lexical capture environments snapshotted at `Rvalue::Closure` creation sites.
    pub(super) closure_envs: HashMap<String, Vec<(String, MirVal)>>,
}

impl ExecState {
    pub(super) fn from_mir(mir: MirState) -> Self {
        Self {
            mir,
            addr_aliases: HashMap::new(),
            copy_aliases: HashMap::new(),
            linear_exprs: HashMap::new(),
            negated_operands: HashMap::new(),
            abs_of: HashMap::new(),
            cast_sources: HashMap::new(),
            region_raw_class: HashMap::new(),
            region_free_origin: HashMap::new(),
            region_alloc_origin: HashMap::new(),
            escaped_regions: HashSet::new(),
            loop_iters: HashMap::new(),
            obligations: super::obligations::ObligationState::default(),
            closure_envs: HashMap::new(),
        }
    }

    /// Snapshots lexical captures for a newly constructed `Rvalue::Closure`.
    pub(super) fn record_closure_env(&mut self, fn_name: &str, captures: &[LocalId], func: &MirFn) {
        if captures.is_empty() {
            return;
        }
        let mut env = Vec::with_capacity(captures.len());
        for &cid in captures {
            if let (Some(loc), Some(val)) = (
                func.locals.get(cid.index()),
                self.mir.locals.get(cid.index()),
            ) {
                let mut v = val.clone();
                if v.str_dom.source_bits == 0 {
                    v.str_dom = self.mir.resolve_str_domain(val);
                }
                env.push((loc.name.clone(), v));
            }
        }
        if !env.is_empty() {
            self.closure_envs.insert(fn_name.to_string(), env);
        }
    }

    /// Sound lattice join of two execution states at a CFG merge point.
    pub(super) fn join(&self, other: &Self) -> Self {
        let (mir, other_map) = self.mir.join_with_remap(&other.mir);
        let map_r = |rid: RegionId| other_map.get(rid.index()).copied().unwrap_or(rid);

        let mut addr_aliases = self.addr_aliases.clone();
        for (&rid, place) in &other.addr_aliases {
            addr_aliases
                .entry(map_r(rid))
                .or_insert_with(|| place.clone());
        }

        // Only copy aliases valid on BOTH incoming paths survive a merge.
        let copy_aliases = self
            .copy_aliases
            .iter()
            .filter(|(k, v)| other.copy_aliases.get(*k) == Some(*v))
            .map(|(&k, v)| (k, v.clone()))
            .collect();

        // Only identical linear expressions survive a merge.
        let linear_exprs = self
            .linear_exprs
            .iter()
            .filter(|(k, v)| other.linear_exprs.get(*k) == Some(*v))
            .map(|(&k, v)| (k, v.clone()))
            .collect();

        let negated_operands = self
            .negated_operands
            .iter()
            .filter(|(k, v)| other.negated_operands.get(*k) == Some(*v))
            .map(|(&k, v)| (k, v.clone()))
            .collect();

        let abs_of = self
            .abs_of
            .iter()
            .filter(|(k, v)| other.abs_of.get(*k) == Some(*v))
            .map(|(&k, v)| (k, v.clone()))
            .collect();

        let cast_sources = self
            .cast_sources
            .iter()
            .filter(|(k, v)| other.cast_sources.get(*k) == Some(*v))
            .map(|(&k, v)| (k, v.clone()))
            .collect();

        let mut region_raw_class = self.region_raw_class.clone();
        for (&rid, cls) in &other.region_raw_class {
            region_raw_class
                .entry(map_r(rid))
                .or_insert_with(|| cls.clone());
        }

        let mut region_free_origin = self.region_free_origin.clone();
        for (&rid, &orig) in &other.region_free_origin {
            region_free_origin.entry(map_r(rid)).or_insert(orig);
        }

        let mut region_alloc_origin = self.region_alloc_origin.clone();
        for (&rid, &orig) in &other.region_alloc_origin {
            region_alloc_origin.entry(map_r(rid)).or_insert(orig);
        }

        let mut escaped_regions = self.escaped_regions.clone();
        escaped_regions.extend(other.escaped_regions.iter().map(|&r| map_r(r)));

        let mut loop_iters = self.loop_iters.clone();
        for (&bb, &cnt) in &other.loop_iters {
            loop_iters
                .entry(bb)
                .and_modify(|e| *e = (*e).max(cnt))
                .or_insert(cnt);
        }

        let obligations = self.obligations.join(&other.obligations);
        let mut closure_envs = self.closure_envs.clone();
        for (k, v) in &other.closure_envs {
            closure_envs.entry(k.clone()).or_insert_with(|| v.clone());
        }

        Self {
            mir,
            addr_aliases,
            copy_aliases,
            linear_exprs,
            negated_operands,
            abs_of,
            cast_sources,
            region_raw_class,
            region_free_origin,
            region_alloc_origin,
            escaped_regions,
            loop_iters,
            obligations,
            closure_envs,
        }
    }

    /// Cousot-Cousot widening applied on loop back-edges so induction variables converge
    /// in 2 iterations and are immediately tightened by the loop header condition.
    pub(super) fn widen_with(&self, incoming: &Self) -> Self {
        let mut joined = self.join(incoming);
        for (i, val) in joined.mir.locals.iter_mut().enumerate() {
            let (Some(old), Some(new_v)) = (self.mir.locals.get(i), incoming.mir.locals.get(i))
            else {
                continue;
            };
            if old.num.is_known && new_v.num.is_known {
                let (ty_min, ty_max) = val
                    .ty
                    .int_bounds()
                    .unwrap_or((i64::MIN as i128, i64::MAX as i128));
                if new_v.num.hi > old.num.hi {
                    val.num.hi = ty_max;
                }
                if new_v.num.lo < old.num.lo {
                    val.num.lo = ty_min;
                }
            }
        }
        joined
    }

    /// Clears stale copy-alias, linear-expr, abs, cast-source, obligation, and indirect
    /// `addr_aliases` entries whenever `target` is overwritten.
    pub(super) fn invalidate_on_write(&mut self, target: &Place) {
        if let Place::Local(id) = target {
            self.copy_aliases.remove(id);
            self.linear_exprs.remove(id);
            self.negated_operands.remove(id);
            self.abs_of.remove(id);
            self.cast_sources.remove(id);
            self.obligations.clear_local(*id);
            self.copy_aliases
                .retain(|_, src| src.root_local() != Some(*id));
            self.abs_of.retain(|_, src| src.root_local() != Some(*id));
            self.cast_sources
                .retain(|_, src| src.root_local() != Some(*id));
            self.addr_aliases
                .retain(|_, aliased| !aliased.addr_depends_on_local(*id));
        } else if let Place::Global(gid) = target {
            self.copy_aliases
                .retain(|_, src| src.root_global() != Some(*gid));
            self.abs_of.retain(|_, src| src.root_global() != Some(*gid));
            self.cast_sources
                .retain(|_, src| src.root_global() != Some(*gid));
            self.addr_aliases
                .retain(|_, aliased| !aliased.addr_depends_on_global(*gid));
        }
    }

    /// Purges stale SMT `path_atoms` and `active_guards` referencing `id` once `id` is
    /// overwritten (required for soundness in non-SSA loops with exact unrolling).
    pub(super) fn purge_local_constraints(&mut self, id: LocalId) {
        let var_name = format!("local_{}", id.0);
        let len_var = format!("__len__local_{}", id.0);
        self.mir
            .path_atoms
            .retain(|a| !atom_mentions_var(a, &var_name, &len_var));
        self.mir
            .active_guards
            .retain(|g| !pred_mentions_local(g, id));
    }

    /// Marks any region referenced by `val` as escaped from the current function.
    pub(super) fn mark_escaped(&mut self, val: &MirVal) {
        if let Some(ptr) = &val.ptr {
            self.escaped_regions.insert(ptr.region);
        }
    }

    /// Computes a linear expression for `op` if available.
    pub(super) fn operand_linear_expr(
        &self,
        op: &Operand,
        module: &MirModule,
    ) -> Option<LinearExpr> {
        match op {
            Operand::ConstInt(v, _) => Some(LinearExpr::from_const(*v)),
            Operand::ConstBool(b) => Some(LinearExpr::from_const(i128::from(*b))),
            Operand::Copy(Place::Local(id)) => {
                if let Some(expr) = self.linear_exprs.get(id) {
                    return Some(expr.clone());
                }
                let val = self.mir.locals.get(id.index())?;
                if let Some(c) = val.num.exact_val() {
                    return Some(LinearExpr::from_const(c));
                }
                let sym = val
                    .num
                    .sym
                    .clone()
                    .unwrap_or_else(|| format!("local_{}", id.0));
                Some(LinearExpr::from_var(SmtVar(sym)))
            }
            Operand::Copy(Place::Global(gid)) => {
                let gname = module
                    .globals
                    .get(gid.index())
                    .map(|g| g.name.as_str())
                    .unwrap_or("global");
                if let Some(val) = self.mir.globals.get(gname)
                    && let Some(c) = val.num.exact_val()
                {
                    return Some(LinearExpr::from_const(c));
                }
                Some(LinearExpr::from_var(SmtVar(format!("global_{gname}"))))
            }
            _ => None,
        }
    }
}

fn atom_mentions_var(atom: &SmtAtom, var_name: &str, len_var: &str) -> bool {
    let matches_v = |v: &SmtVar| v.0 == var_name || v.0 == len_var;
    match atom {
        SmtAtom::LinearCmp { lhs, .. } => lhs.terms.keys().any(matches_v),
        SmtAtom::StrEq(v, _)
        | SmtAtom::StrNe(v, _)
        | SmtAtom::StrPrefix(v, _)
        | SmtAtom::StrSuffix(v, _)
        | SmtAtom::StrContains(v, _)
        | SmtAtom::StrLenCmp { var: v, .. }
        | SmtAtom::StrCharset { var: v, .. }
        | SmtAtom::IsNull { var: v, .. } => matches_v(v),
        SmtAtom::StrVarEq(a, b)
        | SmtAtom::StrVarNe(a, b)
        | SmtAtom::VarAlias { a, b }
        | SmtAtom::VarNotAlias { a, b } => matches_v(a) || matches_v(b),
        SmtAtom::BoolPred { key, .. } => key == var_name || key == len_var,
    }
}

fn pred_mentions_local(pred: &crate::state::PredOrigin, id: LocalId) -> bool {
    use crate::state::PredOrigin;
    match pred {
        PredOrigin::Cmp { lhs, rhs_place, .. } => {
            lhs.as_ref().is_some_and(|p| p.root_local() == Some(id))
                || rhs_place
                    .as_ref()
                    .is_some_and(|p| p.root_local() == Some(id))
        }
        PredOrigin::StrStartsWith {
            place,
            prefix_place,
            ..
        } => {
            place.root_local() == Some(id)
                || prefix_place
                    .as_ref()
                    .is_some_and(|p| p.root_local() == Some(id))
        }
        PredOrigin::NullCheck { place, .. }
        | PredOrigin::StrEq { place, .. }
        | PredOrigin::StrInAllowlist { place, .. }
        | PredOrigin::StrContains { place, .. }
        | PredOrigin::RegexMatch { place, .. }
        | PredOrigin::AbsCmp { place, .. } => place.root_local() == Some(id),
        PredOrigin::And(a, b) | PredOrigin::Or(a, b) => {
            pred_mentions_local(a, id) || pred_mentions_local(b, id)
        }
        PredOrigin::Not(inner) => pred_mentions_local(inner, id),
    }
}
