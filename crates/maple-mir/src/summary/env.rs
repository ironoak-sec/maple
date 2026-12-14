//! Abstract environment ([`AbsEnv`]) propagated across CFG basic blocks during
//! per-function MIR summary extraction.

use std::collections::{HashMap, HashSet};

use crate::ir::{AllocKind, LocalId, MirFn, MirModule, Place};

use super::compose::StringTransform;
use super::helpers::{const_operand_to_effect, const_operand_to_num_range};
use super::{NumRangeEffect, ValueEffect, WorkspaceSummaries, fn_explicit_params, fn_this_local};

/// Abstract environment propagated across basic blocks during summary extraction.
#[derive(Clone, Debug, Default)]
pub(super) struct AbsEnv {
    pub(super) locals: Vec<ValueEffect>,
    /// Tracks dereferenced value of pointer/ref parameters (`Deref(Local(param))`).
    pub(super) param_deref: HashMap<usize, ValueEffect>,
    /// Linear scaling factor `(param_idx, scale)` for allocation sizes (`n * sizeof(T)`).
    pub(super) param_scales: HashMap<LocalId, (usize, u32)>,
    /// Tracks `AddrOf(place)` bindings (`int *p = &x`).
    pub(super) addr_of: HashMap<LocalId, Place>,
    /// Tracks underlying buffer/pointer base for pointer arithmetic (`p + off`), casts, and aliases.
    pub(super) ptr_base: HashMap<LocalId, Place>,
    /// Tracks known function-pointer / closure targets (`void (*fp)(...) = badSink`).
    pub(super) fn_refs: HashMap<LocalId, String>,
    /// Tracks known global function-pointer targets (`static fp_t g_fp = badSink`).
    pub(super) global_fn_refs: HashMap<String, String>,
    /// Tracks global variable effects written earlier inside this function.
    pub(super) local_globals: HashMap<String, ValueEffect>,
    /// Object heap identity assigned to locals (including `this` at ObjId 0).
    pub(super) local_objs: HashMap<LocalId, u32>,
    /// Object heap identity assigned to globals (e.g. `$temp = new Input()` in `<module>`).
    pub(super) global_objs: HashMap<String, u32>,
    /// Known class name per object ID.
    pub(super) obj_class: HashMap<u32, String>,
    /// Field values per `(obj_id, field, index)`.
    pub(super) obj_fields: HashMap<(u32, String, Option<i64>), ValueEffect>,
    /// Concrete string transforms applied to a local derived from a parameter.
    pub(super) local_transforms: HashMap<LocalId, Vec<StringTransform>>,
    /// Parameters known to have been written via `Deref(Local(param))` before a read.
    pub(super) written_deref_params: HashSet<usize>,
    /// Parameters guarded by a null/zero check in a dominating block.
    pub(super) null_checked_params: HashSet<usize>,
    /// Bounded numeric/float ranges tracked on locals.
    pub(super) local_num_ranges: HashMap<LocalId, NumRangeEffect>,
    /// Bounded numeric/float ranges written to globals inside this function.
    pub(super) local_global_num_ranges: HashMap<String, NumRangeEffect>,
    /// Bounded numeric/float ranges written to `(obj_id, field, index)`.
    pub(super) obj_field_num_ranges: HashMap<(u32, String, Option<i64>), NumRangeEffect>,
    /// Bounded numeric/float ranges written through pointer/ref parameters.
    pub(super) param_deref_num_ranges: HashMap<usize, NumRangeEffect>,
    /// Boolean conditions derived from non-const globals or class fields (`local -> (flag_name, polarity)`).
    pub(super) cond_flags: HashMap<LocalId, (String, bool)>,
    /// Active dominating non-const global/field control-flag guard on the current block.
    pub(super) active_global_guard: Option<(String, bool)>,
    /// Globals/fields checked against zero in a dominating branch.
    pub(super) zero_checked_globals: HashSet<String>,
    pub(super) zero_checked_fields: HashSet<String>,
    /// Upper/lower numeric range guards per param, global, and field.
    pub(super) upper_guarded_params: HashSet<usize>,
    pub(super) lower_guarded_params: HashSet<usize>,
    pub(super) upper_guarded_globals: HashSet<String>,
    pub(super) lower_guarded_globals: HashSet<String>,
    pub(super) upper_guarded_fields: HashSet<String>,
    pub(super) lower_guarded_fields: HashSet<String>,
}

impl AbsEnv {
    pub(super) fn new(func: &MirFn, module: &MirModule, ws: Option<&WorkspaceSummaries>) -> Self {
        let mut env = Self {
            locals: vec![ValueEffect::Unknown; func.locals.len()],
            ..Self::default()
        };

        // Reserve ObjId 0 for `this` when inside a method or constructor.
        if let Some(this_id) = fn_this_local(func) {
            env.local_objs.insert(this_id, 0);
            if let Some(ref cls) = func.class_name {
                env.obj_class.insert(0, cls.clone());
                // Seed constant class field initializers on `this` only inside constructors.
                if func.is_constructor
                    && let Some(c) = module.classes.iter().find(|c| &c.name == cls)
                {
                    for (fname, _, init_op) in &c.fields {
                        if let Some(op) = init_op {
                            if let Some(eff) = const_operand_to_effect(op) {
                                env.obj_fields.insert((0, fname.clone(), None), eff);
                            }
                            if let Some(nr) = const_operand_to_num_range(op) {
                                env.obj_field_num_ranges
                                    .insert((0, fname.clone(), None), nr);
                            }
                        }
                    }
                }
            }
        }

        // Bind explicit parameters to `ValueEffect::Param(idx)`.
        for (p_idx, &loc_id) in fn_explicit_params(func).iter().enumerate() {
            if loc_id.index() < env.locals.len() {
                env.locals[loc_id.index()] = ValueEffect::Param(p_idx);
            }
        }

        // Pre-seed stack array allocations from local metadata.
        for loc in &func.locals {
            if let Some(len) = loc.stack_array_len {
                let elem_bytes = loc.ty.pointee_type().byte_width().unwrap_or(1).max(1);
                env.locals[loc.id.index()] = ValueEffect::Alloc {
                    kind: AllocKind::Stack,
                    elem_bytes,
                    cap_elems: Some(i128::from(len)),
                    cap_param: None,
                    class_name: None,
                };
            }
        }

        let _ = ws;
        env
    }

    pub(super) fn join_from(&mut self, other: &Self) {
        let len = self.locals.len().min(other.locals.len());
        for i in 0..len {
            self.locals[i] = self.locals[i].join(&other.locals[i]);
        }
        for (&p, eff) in &other.param_deref {
            self.param_deref
                .entry(p)
                .and_modify(|cur| *cur = cur.join(eff))
                .or_insert_with(|| eff.clone());
        }
        for (g, eff) in &other.local_globals {
            self.local_globals
                .entry(g.clone())
                .and_modify(|cur| *cur = cur.join(eff))
                .or_insert_with(|| eff.clone());
        }
        for (&loc, &oid) in &other.local_objs {
            self.local_objs.entry(loc).or_insert(oid);
        }
        for (g, &oid) in &other.global_objs {
            self.global_objs.entry(g.clone()).or_insert(oid);
        }
        for (&oid, cls) in &other.obj_class {
            self.obj_class.entry(oid).or_insert_with(|| cls.clone());
        }
        for (k, eff) in &other.obj_fields {
            self.obj_fields
                .entry(k.clone())
                .and_modify(|cur| *cur = cur.join(eff))
                .or_insert_with(|| eff.clone());
        }
        for (&loc, target) in &other.fn_refs {
            self.fn_refs.entry(loc).or_insert_with(|| target.clone());
        }
        for (g, target) in &other.global_fn_refs {
            self.global_fn_refs
                .entry(g.clone())
                .or_insert_with(|| target.clone());
        }
        for (&loc, place) in &other.addr_of {
            self.addr_of.entry(loc).or_insert_with(|| place.clone());
        }
        for (&loc, base) in &other.ptr_base {
            self.ptr_base.entry(loc).or_insert_with(|| base.clone());
        }
        for (&loc, &scale) in &other.param_scales {
            self.param_scales.entry(loc).or_insert(scale);
        }
        for (&loc, xforms) in &other.local_transforms {
            self.local_transforms
                .entry(loc)
                .or_insert_with(|| xforms.clone());
        }
        for (&loc, nr) in &other.local_num_ranges {
            self.local_num_ranges
                .entry(loc)
                .and_modify(|cur| *cur = cur.join(nr))
                .or_insert_with(|| nr.clone());
        }
        for (g, nr) in &other.local_global_num_ranges {
            self.local_global_num_ranges
                .entry(g.clone())
                .and_modify(|cur| *cur = cur.join(nr))
                .or_insert_with(|| nr.clone());
        }
        for (k, nr) in &other.obj_field_num_ranges {
            self.obj_field_num_ranges
                .entry(k.clone())
                .and_modify(|cur| *cur = cur.join(nr))
                .or_insert_with(|| nr.clone());
        }
        for (&p, nr) in &other.param_deref_num_ranges {
            self.param_deref_num_ranges
                .entry(p)
                .and_modify(|cur| *cur = cur.join(nr))
                .or_insert_with(|| nr.clone());
        }
        for (&loc, fl) in &other.cond_flags {
            self.cond_flags.entry(loc).or_insert_with(|| fl.clone());
        }

        // Dominating global guard persists ONLY when all incoming predecessors agree.
        if self.active_global_guard != other.active_global_guard {
            self.active_global_guard = None;
        }

        // Must-sets intersect across predecessors.
        self.written_deref_params
            .retain(|p| other.written_deref_params.contains(p));
        self.null_checked_params
            .retain(|p| other.null_checked_params.contains(p));
        self.zero_checked_globals
            .retain(|g| other.zero_checked_globals.contains(g));
        self.zero_checked_fields
            .retain(|f| other.zero_checked_fields.contains(f));
        self.upper_guarded_params
            .retain(|p| other.upper_guarded_params.contains(p));
        self.lower_guarded_params
            .retain(|p| other.lower_guarded_params.contains(p));
        self.upper_guarded_globals
            .retain(|g| other.upper_guarded_globals.contains(g));
        self.lower_guarded_globals
            .retain(|g| other.lower_guarded_globals.contains(g));
        self.upper_guarded_fields
            .retain(|f| other.upper_guarded_fields.contains(f));
        self.lower_guarded_fields
            .retain(|f| other.lower_guarded_fields.contains(f));
    }
}
