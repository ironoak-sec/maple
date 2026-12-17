//! Structured branch predicates (`PredOrigin`), De Morgan negation, edge/predicate refinement
//! (`MirState::refine_edge`), path-condition tracking, and SMT feasibility / bounds checks.

use ironoak_hir::BinOp;
use maple_abi::{HAZ_PATH, MapleCharSet128, TS_MAYBE_NULL};
use maple_dataflow::charset::{
    charset_for_literal_allowlist, compile_anchored_regex_charset_for_lang,
};
use maple_value::smt::{CmpOp, LinearExpr, SmtAtom, SmtVar, is_unsat};

use crate::ir::{MirModule, MirType, Operand, Place};

use super::memory::RegionLife;
use super::numeric::{FloatState, float_to_i128_sat};
use super::string::{
    MAX_ALLOWLIST_ENTRIES, StrDomain, StrPiece, has_disabling_regex_flags, strip_regex_delimiters,
};
use super::{MemFault, MirState, global_name};

/// Maximum SMT path-condition atoms retained per [`MirState`].
pub const MAX_PATH_ATOMS: usize = 64;
/// Maximum structured active branch guards retained per [`MirState`].
pub const MAX_ACTIVE_GUARDS: usize = 64;
/// Maximum recursion depth while refining compound boolean [`PredOrigin`] trees.
const MAX_PRED_DEPTH: usize = 16;

/// Semantic predicate tracked on boolean MIR temporaries for exact branch refinement.
#[derive(Clone, Debug, PartialEq)]
pub enum PredOrigin {
    Cmp {
        op: BinOp,
        lhs: Option<Place>,
        rhs_const: Option<i128>,
        rhs_place: Option<Place>,
        rhs_str: Option<String>,
    },
    AbsCmp {
        place: Place,
        op: BinOp,
        rhs: f64,
    },
    NullCheck {
        place: Place,
        is_not_null: bool,
    },
    StrEq {
        place: Place,
        literal: String,
        negated: bool,
    },
    StrInAllowlist {
        place: Place,
        literals: Vec<String>,
        negated: bool,
    },
    StrContains {
        place: Place,
        needle: String,
        negated: bool,
    },
    StrStartsWith {
        place: Place,
        prefix_lit: Option<String>,
        prefix_place: Option<Place>,
        component_wise: bool,
        negated: bool,
    },
    RegexMatch {
        place: Place,
        pattern: String,
        negated: bool,
    },
    And(Box<PredOrigin>, Box<PredOrigin>),
    Or(Box<PredOrigin>, Box<PredOrigin>),
    Not(Box<PredOrigin>),
}

impl PredOrigin {
    /// Returns the exact logical negation of this predicate, applying De Morgan's laws to
    /// `And`/`Or` and inverting atomic comparisons and string/regex/null predicates.
    pub fn negate(&self) -> Self {
        match self {
            Self::Cmp {
                op,
                lhs,
                rhs_const,
                rhs_place,
                rhs_str,
            } => {
                if let Some(inv) = negate_cmp_binop(*op) {
                    Self::Cmp {
                        op: inv,
                        lhs: lhs.clone(),
                        rhs_const: *rhs_const,
                        rhs_place: rhs_place.clone(),
                        rhs_str: rhs_str.clone(),
                    }
                } else {
                    Self::Not(Box::new(self.clone()))
                }
            }
            Self::AbsCmp { place, op, rhs } => {
                if let Some(inv) = negate_cmp_binop(*op) {
                    Self::AbsCmp {
                        place: place.clone(),
                        op: inv,
                        rhs: *rhs,
                    }
                } else {
                    Self::Not(Box::new(self.clone()))
                }
            }
            Self::NullCheck { place, is_not_null } => Self::NullCheck {
                place: place.clone(),
                is_not_null: !*is_not_null,
            },
            Self::StrEq {
                place,
                literal,
                negated,
            } => Self::StrEq {
                place: place.clone(),
                literal: literal.clone(),
                negated: !*negated,
            },
            Self::StrInAllowlist {
                place,
                literals,
                negated,
            } => Self::StrInAllowlist {
                place: place.clone(),
                literals: literals.clone(),
                negated: !*negated,
            },
            Self::StrContains {
                place,
                needle,
                negated,
            } => Self::StrContains {
                place: place.clone(),
                needle: needle.clone(),
                negated: !*negated,
            },
            Self::StrStartsWith {
                place,
                prefix_lit,
                prefix_place,
                component_wise,
                negated,
            } => Self::StrStartsWith {
                place: place.clone(),
                prefix_lit: prefix_lit.clone(),
                prefix_place: prefix_place.clone(),
                component_wise: *component_wise,
                negated: !*negated,
            },
            Self::RegexMatch {
                place,
                pattern,
                negated,
            } => Self::RegexMatch {
                place: place.clone(),
                pattern: pattern.clone(),
                negated: !*negated,
            },
            Self::And(a, b) => Self::Or(Box::new(a.negate()), Box::new(b.negate())),
            Self::Or(a, b) => Self::And(Box::new(a.negate()), Box::new(b.negate())),
            Self::Not(inner) => (**inner).clone(),
        }
    }

    /// Unwraps a comparison between a predicate-producing return value and a constant integer or
    /// boolean literal (e.g. `preg_match(...) == 1`, `regexec(...) == 0`, `strcmp(...) != 0`).
    pub fn unwrap_cmp_with_const(
        &self,
        op: BinOp,
        rhs_const: Option<i128>,
        rhs_bool: Option<bool>,
        zero_means_true: bool,
    ) -> Option<Self> {
        unwrap_pred_cmp(self, op, rhs_const, rhs_bool, zero_means_true)
    }
}

/// Unwraps a comparison between a predicate-producing call result and a constant integer or
/// boolean literal into the effective [`PredOrigin`].
///
/// - When `zero_means_true` is `false` (e.g. `preg_match`, `re.match`, boolean helpers):
///   `== 1`, `!= 0`, `> 0`, `>= 1`, `== true`, `!= false` preserve `pred`;
///   `== 0`, `!= 1`, `<= 0`, `< 1`, `== false`, `!= true` negate `pred`.
///   For [`PredOrigin::StrContains`] (`indexOf`/`strpos`), `!= -1` and `>= 0` preserve `pred`,
///   while `== -1` and `< 0` negate `pred`.
/// - When `zero_means_true` is `true` (e.g. `strcmp`, `strncmp`, `regexec`):
///   `== 0` preserves `pred`, while `!= 0`, `> 0`, and `< 0` negate `pred`.
pub fn unwrap_pred_cmp(
    pred: &PredOrigin,
    op: BinOp,
    rhs_const: Option<i128>,
    rhs_bool: Option<bool>,
    zero_means_true: bool,
) -> Option<PredOrigin> {
    if let Some(b) = rhs_bool {
        return match (op, b) {
            (BinOp::Eq, true) | (BinOp::Ne, false) => Some(pred.clone()),
            (BinOp::Eq, false) | (BinOp::Ne, true) => Some(pred.negate()),
            _ => None,
        };
    }

    let c = rhs_const?;
    if zero_means_true {
        return match (op, c) {
            (BinOp::Eq, 0) => Some(pred.clone()),
            (BinOp::Ne | BinOp::Gt | BinOp::Lt, 0) => Some(pred.negate()),
            _ => None,
        };
    }

    if matches!(pred, PredOrigin::StrContains { .. }) {
        match (op, c) {
            (BinOp::Eq, -1) | (BinOp::Lt, 0) => return Some(pred.negate()),
            (BinOp::Ne, -1) | (BinOp::Ge, 0) => return Some(pred.clone()),
            _ => {}
        }
    }

    match (op, c) {
        (BinOp::Eq, k) if k > 0 => Some(pred.clone()),
        (BinOp::Ne, 1) => Some(pred.negate()),
        (BinOp::Eq, 0) | (BinOp::Le, 0) | (BinOp::Lt, 1) => Some(pred.negate()),
        (BinOp::Ne, 0) | (BinOp::Gt, 0) | (BinOp::Ge, 1) => Some(pred.clone()),
        _ => None,
    }
}

/// Applies exact linear scaling (`* k`) or unit division (`/ 1`, `/ -1`) to a [`LinearExpr`].
///
/// Preserves exact linear expressions for identity divisions such as `recvResult / sizeof(char)`
/// (`sizeof(char) == 1`) so downstream SMT bounds proofs remain exact.
pub fn scale_or_div_linear(expr: &LinearExpr, op: BinOp, rhs: i128) -> Option<LinearExpr> {
    match op {
        BinOp::Mul => expr.scale(rhs),
        BinOp::Div if rhs == 1 => Some(expr.clone()),
        BinOp::Div if rhs == -1 => expr.scale(-1),
        _ => None,
    }
}

impl MirState {
    /// Appends an [`SmtAtom`] to `path_atoms` if within [`MAX_PATH_ATOMS`] and not duplicate.
    pub fn push_path_atom(&mut self, atom: SmtAtom) {
        if self.path_atoms.len() < MAX_PATH_ATOMS && !self.path_atoms.contains(&atom) {
            self.path_atoms.push(atom);
        }
    }

    /// Appends a structured branch guard to `active_guards` if within [`MAX_ACTIVE_GUARDS`].
    pub fn push_active_guard(&mut self, guard: PredOrigin) {
        if self.active_guards.len() < MAX_ACTIVE_GUARDS && !self.active_guards.contains(&guard) {
            self.active_guards.push(guard);
        }
    }

    /// Returns `true` iff `self.path_atoms ∧ extra_atoms` is NOT proven unsatisfiable by the SMT
    /// micro-solver.
    pub fn is_fault_feasible(&self, extra_atoms: &[SmtAtom]) -> bool {
        if self.path_atoms.is_empty() && extra_atoms.is_empty() {
            return true;
        }
        let mut combined = Vec::with_capacity(self.path_atoms.len() + extra_atoms.len() + 4);
        combined.extend(self.path_atoms.iter().cloned());
        combined.extend(extra_atoms.iter().cloned());
        let derived = derive_equality_consequences(&combined);
        combined.extend(derived);
        if has_opposing_linear_contradiction(&combined) {
            return false;
        }
        !is_unsat(&combined)
    }

    /// Checks whether indexing a buffer of capacity `cap` with linear expression `idx_expr` can
    /// violate `0 <= idx_expr < cap` under `self.path_atoms`.
    ///
    /// Returns `None` if BOTH `idx_expr < 0` AND `idx_expr >= cap` are proven UNSAT by SMT.
    pub fn check_index_bounds_smt(
        &self,
        idx_expr: &LinearExpr,
        cap: i128,
        is_write: bool,
        span: (u32, u32),
    ) -> Option<MemFault> {
        let underflow_atom = SmtAtom::LinearCmp {
            lhs: idx_expr.clone(),
            op: CmpOp::Lt,
            rhs: 0,
        };
        let overflow_atom = SmtAtom::LinearCmp {
            lhs: idx_expr.clone(),
            op: CmpOp::Ge,
            rhs: cap,
        };
        let underflow_feasible = self.is_fault_feasible(&[underflow_atom]);
        let overflow_feasible = self.is_fault_feasible(&[overflow_atom]);
        if !underflow_feasible && !overflow_feasible {
            return None;
        }
        let desc = if overflow_feasible {
            format!("index may exceed buffer capacity {cap}")
        } else {
            "negative buffer index".to_string()
        };
        if is_write {
            Some(MemFault::BufferOverflow { span, desc })
        } else {
            Some(MemFault::OobRead { span, desc })
        }
    }

    /// Refines `self` along the outgoing `take_true` branch edge of `cond`.
    ///
    /// Returns `None` if the branch edge is provably infeasible (constant mismatch, empty numeric
    /// interval, contradictory active guard, or SMT `Unsat`).
    pub fn refine_edge(&self, cond: &Operand, take_true: bool, module: &MirModule) -> Option<Self> {
        match cond {
            Operand::ConstBool(b) => (*b == take_true).then(|| self.clone()),
            Operand::ConstInt(v, _) => ((*v != 0) == take_true).then(|| self.clone()),
            Operand::ConstFloat(v, _) => {
                ((*v != 0.0 && !v.is_nan()) == take_true).then(|| self.clone())
            }
            Operand::ConstStr(s) => ((!s.is_empty()) == take_true).then(|| self.clone()),
            Operand::ConstNull => (!take_true).then(|| self.clone()),
            Operand::ConstRegex { .. } | Operand::FnRef(_) => take_true.then(|| self.clone()),
            Operand::Copy(place) => {
                let (val, _) = self.read_place_raw(place, module);
                if val.definitely_null {
                    return (!take_true).then(|| self.clone());
                }
                if matches!(val.ty, MirType::Bool | MirType::Int { .. })
                    && let Some(c) = val.num.exact_val()
                    && (c != 0) != take_true
                {
                    return None;
                }

                if let Some(pred) = &val.pred_origin {
                    let pred_holds = if val.zero_means_true {
                        !take_true
                    } else {
                        take_true
                    };
                    let effective = if pred_holds {
                        pred.clone()
                    } else {
                        pred.negate()
                    };
                    return self.refine_pred(&effective, module, 0);
                }

                // Bare variable guard (`if (flag)` / `if (!flag)` / `if (ptr)`).
                let mut next = self.clone();
                let key = place_smt_key(place, module);
                next.push_path_atom(SmtAtom::BoolPred {
                    key: key.clone(),
                    val: take_true,
                });

                if matches!(val.ty, MirType::Ptr { .. }) || val.may_be_null || val.ptr.is_some() {
                    let null_pred = PredOrigin::NullCheck {
                        place: place.clone(),
                        is_not_null: take_true,
                    };
                    next = next.refine_pred(&null_pred, module, 0)?;
                } else if matches!(val.ty, MirType::Bool | MirType::Int { .. })
                    || val.ty.is_float()
                    || val.flt.is_some()
                {
                    let op = if take_true { BinOp::Ne } else { BinOp::Eq };
                    let cmp_pred = PredOrigin::Cmp {
                        op,
                        lhs: Some(place.clone()),
                        rhs_const: Some(0),
                        rhs_place: None,
                        rhs_str: None,
                    };
                    next = next.refine_pred(&cmp_pred, module, 0)?;
                }

                if is_unsat(&next.path_atoms) {
                    return None;
                }
                Some(next)
            }
        }
    }

    /// Recursively applies a structured [`PredOrigin`] to refine intervals, nullability, string
    /// allowlists, charsets, excluded substrings, and SMT path conditions.
    fn refine_pred(&self, pred: &PredOrigin, module: &MirModule, depth: usize) -> Option<Self> {
        if depth >= MAX_PRED_DEPTH {
            return Some(self.clone());
        }
        if self.active_guards.contains(&pred.negate()) {
            return None;
        }

        match pred {
            PredOrigin::Not(inner) => self.refine_pred(&inner.negate(), module, depth + 1),
            PredOrigin::And(a, b) => {
                let s1 = self.refine_pred(a, module, depth + 1)?;
                s1.refine_pred(b, module, depth + 1)
            }
            PredOrigin::Or(a, b) => {
                let sa = self.refine_pred(a, module, depth + 1);
                let sb = self.refine_pred(b, module, depth + 1);
                match (sa, sb) {
                    (None, None) => None,
                    (Some(s), None) | (None, Some(s)) => Some(s),
                    (Some(s1), Some(s2)) => Some(s1.join(&s2)),
                }
            }
            PredOrigin::Cmp {
                op,
                lhs,
                rhs_const,
                rhs_place,
                rhs_str,
            } => {
                if let (Some(lhs_place), Some(lit)) = (lhs, rhs_str)
                    && matches!(op, BinOp::Eq | BinOp::Ne)
                {
                    let str_pred = PredOrigin::StrEq {
                        place: lhs_place.clone(),
                        literal: lit.clone(),
                        negated: *op == BinOp::Ne,
                    };
                    return self.refine_pred(&str_pred, module, depth + 1);
                }

                let mut next = self.clone();
                next.push_active_guard(pred.clone());

                if let Some(lhs_place) = lhs {
                    let (mut lhs_val, _) = next.read_place_raw(lhs_place, module);
                    let lhs_sym = lhs_val
                        .num
                        .sym
                        .clone()
                        .unwrap_or_else(|| place_smt_key(lhs_place, module));

                    if let Some(c) = *rhs_const {
                        if lhs_val.ty.is_float() || lhs_val.flt.is_some() {
                            let flt = lhs_val
                                .flt
                                .get_or_insert_with(|| FloatState::top(lhs_val.num.external));
                            if !refine_float_cmp(flt, *op, c as f64) {
                                return None;
                            }
                            let _ = next.write_place(lhs_place, lhs_val, (0, 0), module);
                        } else {
                            lhs_val.num = lhs_val.num.refine_cmp(*op, c)?;
                            lhs_val.num.sym = Some(lhs_sym.clone());
                            let _ = next.write_place(lhs_place, lhs_val, (0, 0), module);
                            if let Some(cmp_op) = binop_to_cmpop(*op) {
                                next.push_path_atom(SmtAtom::LinearCmp {
                                    lhs: LinearExpr::from_var(SmtVar(lhs_sym)),
                                    op: cmp_op,
                                    rhs: c,
                                });
                            }
                        }
                    } else if let Some(rhs_p) = rhs_place {
                        let (mut rhs_val, _) = next.read_place_raw(rhs_p, module);
                        let rhs_sym = rhs_val
                            .num
                            .sym
                            .clone()
                            .unwrap_or_else(|| place_smt_key(rhs_p, module));

                        let lhs_is_float = lhs_val.ty.is_float() || lhs_val.flt.is_some();
                        let rhs_is_float = rhs_val.ty.is_float() || rhs_val.flt.is_some();

                        if lhs_is_float {
                            if let Some(rf) = rhs_val
                                .flt
                                .as_ref()
                                .and_then(|f| f.val)
                                .or_else(|| rhs_val.num.exact_val().map(|c| c as f64))
                            {
                                let flt = lhs_val
                                    .flt
                                    .get_or_insert_with(|| FloatState::top(lhs_val.num.external));
                                if !refine_float_cmp(flt, *op, rf) {
                                    return None;
                                }
                                let _ =
                                    next.write_place(lhs_place, lhs_val.clone(), (0, 0), module);
                            }
                        } else if let Some(rc) = rhs_val.num.exact_val() {
                            lhs_val.num = lhs_val.num.refine_cmp(*op, rc)?;
                            lhs_val.num.sym = Some(lhs_sym.clone());
                            let _ = next.write_place(lhs_place, lhs_val.clone(), (0, 0), module);
                            if let Some(cmp_op) = binop_to_cmpop(*op) {
                                next.push_path_atom(SmtAtom::LinearCmp {
                                    lhs: LinearExpr::from_var(SmtVar(lhs_sym.clone())),
                                    op: cmp_op,
                                    rhs: rc,
                                });
                            }
                        } else if rhs_val.num.is_known {
                            let refined = match *op {
                                BinOp::Lt => lhs_val.num.refine_cmp(BinOp::Lt, rhs_val.num.hi),
                                BinOp::Le => lhs_val.num.refine_cmp(BinOp::Le, rhs_val.num.hi),
                                BinOp::Gt => lhs_val.num.refine_cmp(BinOp::Gt, rhs_val.num.lo),
                                BinOp::Ge => lhs_val.num.refine_cmp(BinOp::Ge, rhs_val.num.lo),
                                BinOp::Eq => lhs_val
                                    .num
                                    .refine_cmp(BinOp::Ge, rhs_val.num.lo)
                                    .and_then(|iv| iv.refine_cmp(BinOp::Le, rhs_val.num.hi)),
                                _ => Some(lhs_val.num.clone()),
                            }?;
                            lhs_val.num = refined;
                            lhs_val.num.sym = Some(lhs_sym.clone());
                            let _ = next.write_place(lhs_place, lhs_val.clone(), (0, 0), module);
                        }

                        if let Some(flipped) = flip_cmp_binop(*op) {
                            if rhs_is_float {
                                if let Some(lf) = lhs_val
                                    .flt
                                    .as_ref()
                                    .and_then(|f| f.val)
                                    .or_else(|| lhs_val.num.exact_val().map(|c| c as f64))
                                {
                                    let flt = rhs_val.flt.get_or_insert_with(|| {
                                        FloatState::top(rhs_val.num.external)
                                    });
                                    if !refine_float_cmp(flt, flipped, lf) {
                                        return None;
                                    }
                                    let _ = next.write_place(rhs_p, rhs_val, (0, 0), module);
                                }
                            } else if let Some(lc) = lhs_val.num.exact_val() {
                                rhs_val.num = rhs_val.num.refine_cmp(flipped, lc)?;
                                rhs_val.num.sym = Some(rhs_sym.clone());
                                let _ = next.write_place(rhs_p, rhs_val, (0, 0), module);
                                if let Some(cmp_op) = binop_to_cmpop(flipped) {
                                    next.push_path_atom(SmtAtom::LinearCmp {
                                        lhs: LinearExpr::from_var(SmtVar(rhs_sym.clone())),
                                        op: cmp_op,
                                        rhs: lc,
                                    });
                                }
                            } else if lhs_val.num.is_known {
                                let refined = match flipped {
                                    BinOp::Lt => rhs_val.num.refine_cmp(BinOp::Lt, lhs_val.num.hi),
                                    BinOp::Le => rhs_val.num.refine_cmp(BinOp::Le, lhs_val.num.hi),
                                    BinOp::Gt => rhs_val.num.refine_cmp(BinOp::Gt, lhs_val.num.lo),
                                    BinOp::Ge => rhs_val.num.refine_cmp(BinOp::Ge, lhs_val.num.lo),
                                    BinOp::Eq => rhs_val
                                        .num
                                        .refine_cmp(BinOp::Ge, lhs_val.num.lo)
                                        .and_then(|iv| iv.refine_cmp(BinOp::Le, lhs_val.num.hi)),
                                    _ => Some(rhs_val.num.clone()),
                                }?;
                                rhs_val.num = refined;
                                rhs_val.num.sym = Some(rhs_sym.clone());
                                let _ = next.write_place(rhs_p, rhs_val, (0, 0), module);
                            }
                        }

                        if !lhs_is_float
                            && !rhs_is_float
                            && let Some(cmp_op) = binop_to_cmpop(*op)
                            && let Some(diff) = LinearExpr::from_var(SmtVar(lhs_sym))
                                .sub(&LinearExpr::from_var(SmtVar(rhs_sym)))
                        {
                            next.push_path_atom(SmtAtom::LinearCmp {
                                lhs: diff,
                                op: cmp_op,
                                rhs: 0,
                            });
                        }
                    }
                }

                if is_unsat(&next.path_atoms) {
                    return None;
                }
                Some(next)
            }
            PredOrigin::AbsCmp { place, op, rhs } => {
                let mut next = self.clone();
                next.push_active_guard(pred.clone());

                if !rhs.is_finite() {
                    return Some(next);
                }
                if (*op == BinOp::Lt && *rhs <= 0.0)
                    || (matches!(*op, BinOp::Le | BinOp::Eq) && *rhs < 0.0)
                {
                    return None;
                }

                let (mut val, _) = next.read_place_raw(place, module);
                let sym = val
                    .num
                    .sym
                    .clone()
                    .unwrap_or_else(|| place_smt_key(place, module));
                let is_float = val.ty.is_float() || val.flt.is_some();

                let excludes_zero = (*op == BinOp::Gt && *rhs >= 0.0)
                    || (*op == BinOp::Ge && *rhs > 0.0)
                    || (*op == BinOp::Ne && *rhs == 0.0)
                    || (*op == BinOp::Eq && *rhs > 0.0);

                if excludes_zero {
                    if is_float {
                        let flt = val
                            .flt
                            .get_or_insert_with(|| FloatState::top(val.num.external));
                        if flt.val == Some(0.0) {
                            return None;
                        }
                        flt.may_be_zero = false;
                        val.num.non_zero = true;
                    } else {
                        if val.num.is_definitely_zero() {
                            return None;
                        }
                        val.num = val.num.refine_cmp(BinOp::Ne, 0)?;
                        val.num.sym = Some(sym.clone());
                        next.push_path_atom(SmtAtom::LinearCmp {
                            lhs: LinearExpr::from_var(SmtVar(sym.clone())),
                            op: CmpOp::Ne,
                            rhs: 0,
                        });
                    }
                }

                if matches!(*op, BinOp::Lt | BinOp::Le | BinOp::Eq) && *rhs >= 0.0 {
                    if is_float {
                        let flt = val
                            .flt
                            .get_or_insert_with(|| FloatState::top(val.num.external));
                        if *op == BinOp::Eq && *rhs == 0.0 {
                            if !flt.may_be_zero || flt.lo > 0.0 || flt.hi < 0.0 {
                                return None;
                            }
                            let ext = flt.external;
                            *flt = FloatState::exact(0.0);
                            flt.external = ext;
                        } else {
                            flt.lo = flt.lo.max(-*rhs);
                            flt.hi = flt.hi.min(*rhs);
                            if flt.lo > flt.hi {
                                return None;
                            }
                            if flt.lo == flt.hi {
                                flt.val = Some(flt.lo);
                            }
                            flt.may_be_zero = flt.may_be_zero && (flt.lo <= 0.0 && flt.hi >= 0.0);
                        }
                    } else {
                        let bound_opt: Option<i128> = match *op {
                            BinOp::Le => Some(float_to_i128_sat(rhs.floor())),
                            BinOp::Lt if *rhs > 0.0 => {
                                let fl = rhs.floor();
                                let b = if *rhs == fl {
                                    float_to_i128_sat(fl).saturating_sub(1)
                                } else {
                                    float_to_i128_sat(fl)
                                };
                                Some(b)
                            }
                            BinOp::Eq => Some(float_to_i128_sat(rhs.floor())),
                            _ => None,
                        };
                        if let Some(bound) = bound_opt
                            && bound >= 0
                        {
                            let neg_bound = bound.saturating_neg();
                            val.num = val.num.refine_cmp(BinOp::Ge, neg_bound)?;
                            val.num = val.num.refine_cmp(BinOp::Le, bound)?;
                            val.num.sym = Some(sym.clone());
                            next.push_path_atom(SmtAtom::LinearCmp {
                                lhs: LinearExpr::from_var(SmtVar(sym.clone())),
                                op: CmpOp::Ge,
                                rhs: neg_bound,
                            });
                            next.push_path_atom(SmtAtom::LinearCmp {
                                lhs: LinearExpr::from_var(SmtVar(sym)),
                                op: CmpOp::Le,
                                rhs: bound,
                            });
                        }
                    }
                }

                let _ = next.write_place(place, val, (0, 0), module);
                if is_unsat(&next.path_atoms) {
                    return None;
                }
                Some(next)
            }
            PredOrigin::NullCheck { place, is_not_null } => {
                let mut next = self.clone();
                next.push_active_guard(pred.clone());
                let (mut v, _) = next.read_place_raw(place, module);

                if *is_not_null {
                    if v.definitely_null {
                        return None;
                    }
                    v.may_be_null = false;
                    v.definitely_null = false;
                    v.typestate &= !TS_MAYBE_NULL;
                    if let Some(ptr) = &v.ptr
                        && let Some(reg) = next.regions.get_mut(ptr.region.index())
                        && reg.life == RegionLife::MaybeNull
                    {
                        reg.life = RegionLife::Alive;
                    }
                } else {
                    if !v.may_be_null && v.ptr.is_some() {
                        return None;
                    }
                    v.may_be_null = true;
                    v.definitely_null = true;
                    v.typestate |= TS_MAYBE_NULL;
                }

                let _ = next.write_place(place, v, (0, 0), module);
                next.push_path_atom(SmtAtom::IsNull {
                    var: SmtVar(place_smt_key(place, module)),
                    is_null: !*is_not_null,
                });
                if is_unsat(&next.path_atoms) {
                    return None;
                }
                Some(next)
            }
            PredOrigin::StrEq {
                place,
                literal,
                negated,
            } => {
                let mut next = self.clone();
                next.push_active_guard(pred.clone());
                let (mut v, _) = next.read_place_raw(place, module);
                let var = SmtVar(place_smt_key(place, module));

                if !*negated {
                    if let Some(ex) = &v.str_dom.exact_lit
                        && ex != literal
                    {
                        return None;
                    }
                    if let Some(lits) = &v.str_dom.allowlist
                        && !lits.contains(literal)
                    {
                        return None;
                    }
                    v.str_dom = StrDomain::constant(literal.clone());
                    next.push_path_atom(SmtAtom::StrEq(var, literal.clone()));
                } else {
                    if let Some(ex) = &v.str_dom.exact_lit
                        && ex == literal
                    {
                        return None;
                    }
                    if let Some(lits) = &mut v.str_dom.allowlist {
                        lits.retain(|s| s != literal);
                        if lits.is_empty() {
                            return None;
                        }
                        if lits.len() == 1 {
                            v.str_dom = StrDomain::constant(lits[0].clone());
                        }
                    }
                    next.push_path_atom(SmtAtom::StrNe(var, literal.clone()));
                }

                let _ = next.write_place(place, v, (0, 0), module);
                if is_unsat(&next.path_atoms) {
                    return None;
                }
                Some(next)
            }
            PredOrigin::StrInAllowlist {
                place,
                literals,
                negated,
            } => {
                let mut next = self.clone();
                next.push_active_guard(pred.clone());
                let (mut v, _) = next.read_place_raw(place, module);
                let var = SmtVar(place_smt_key(place, module));

                if !*negated {
                    if literals.is_empty() {
                        return None;
                    }
                    if let Some(ex) = &v.str_dom.exact_lit {
                        if !literals.contains(ex) {
                            return None;
                        }
                        v.str_dom.source_bits = 0;
                        v.str_dom.hazards = 0;
                    } else {
                        let mut filtered = literals.clone();
                        if let Some(existing) = &v.str_dom.allowlist {
                            filtered.retain(|s| existing.contains(s));
                            if filtered.is_empty() {
                                return None;
                            }
                        }
                        let cs = charset_for_literal_allowlist(&filtered)
                            .unwrap_or(MapleCharSet128::EMPTY);
                        v.str_dom.allowlist = Some(
                            filtered
                                .iter()
                                .take(MAX_ALLOWLIST_ENTRIES)
                                .cloned()
                                .collect(),
                        );
                        if filtered.len() == 1 {
                            v.str_dom = StrDomain::constant(filtered[0].clone());
                        } else {
                            v.str_dom.intersect_charset(cs);
                            // Finite-set domain theorem: membership in a finite set of compile-time
                            // constant literals proves the value carries zero attacker-controlled bytes.
                            v.str_dom.source_bits = 0;
                            v.str_dom.hazards = 0;
                            for piece in &mut v.str_dom.pieces {
                                if let StrPiece::Hole {
                                    source_bits,
                                    hazards,
                                    ..
                                } = piece
                                {
                                    *source_bits = 0;
                                    *hazards = 0;
                                }
                            }
                        }
                    }
                } else {
                    if let Some(ex) = &v.str_dom.exact_lit
                        && literals.contains(ex)
                    {
                        return None;
                    }
                    if let Some(existing) = &mut v.str_dom.allowlist {
                        existing.retain(|s| !literals.contains(s));
                        if existing.is_empty() {
                            return None;
                        }
                    }
                    for lit in literals.iter().take(8) {
                        next.push_path_atom(SmtAtom::StrNe(var.clone(), lit.clone()));
                    }
                }

                let _ = next.write_place(place, v, (0, 0), module);
                if is_unsat(&next.path_atoms) {
                    return None;
                }
                Some(next)
            }
            PredOrigin::StrContains {
                place,
                needle,
                negated,
            } => {
                let mut next = self.clone();
                next.push_active_guard(pred.clone());
                let (mut v, _) = next.read_place_raw(place, module);
                let var = SmtVar(place_smt_key(place, module));

                if !*negated {
                    if let Some(ex) = &v.str_dom.exact_lit
                        && !ex.contains(needle.as_str())
                    {
                        return None;
                    }
                    if v.str_dom.excluded_substrings.contains(needle) {
                        return None;
                    }
                    next.push_path_atom(SmtAtom::StrContains(var, needle.clone()));
                } else {
                    if let Some(ex) = &v.str_dom.exact_lit
                        && ex.contains(needle.as_str())
                    {
                        return None;
                    }
                    v.str_dom.exclude_substring(needle.clone());
                    if let Some(lits) = &mut v.str_dom.allowlist {
                        lits.retain(|s| !s.contains(needle.as_str()));
                        if lits.is_empty() {
                            return None;
                        }
                    }
                }

                let _ = next.write_place(place, v, (0, 0), module);
                if is_unsat(&next.path_atoms) {
                    return None;
                }
                Some(next)
            }
            PredOrigin::RegexMatch {
                place,
                pattern,
                negated,
            } => {
                let mut next = self.clone();
                next.push_active_guard(pred.clone());
                let (mut v, _) = next.read_place_raw(place, module);

                if !*negated {
                    let compiled = compile_anchored_regex_charset_for_lang(
                        pattern,
                        module.language,
                        true,
                        true,
                    )
                    .or_else(|| {
                        let stripped = strip_regex_delimiters(pattern, module.language);
                        if stripped != pattern && !has_disabling_regex_flags(pattern) {
                            compile_anchored_regex_charset_for_lang(
                                stripped,
                                module.language,
                                true,
                                true,
                            )
                        } else {
                            None
                        }
                    });
                    if let Some(cs) = compiled {
                        v.str_dom.intersect_charset(cs);
                        if let Some(ex) = &v.str_dom.exact_lit
                            && ex
                                .bytes()
                                .any(|b| b < 128 && !v.str_dom.charset.contains_byte(b))
                        {
                            return None;
                        }
                        let mut allowed = [false; 128];
                        for (b, slot) in allowed.iter_mut().enumerate() {
                            *slot = v.str_dom.charset.contains_byte(b as u8);
                        }
                        next.push_path_atom(SmtAtom::StrCharset {
                            var: SmtVar(place_smt_key(place, module)),
                            allowed,
                        });
                    }
                }

                let _ = next.write_place(place, v, (0, 0), module);
                if is_unsat(&next.path_atoms) {
                    return None;
                }
                Some(next)
            }
            PredOrigin::StrStartsWith {
                place,
                prefix_lit,
                prefix_place,
                component_wise,
                negated,
            } => {
                let mut next = self.clone();
                next.push_active_guard(pred.clone());
                let (mut v, _) = next.read_place_raw(place, module);
                let var = SmtVar(place_smt_key(place, module));

                let eff_prefix = prefix_lit.clone().or_else(|| {
                    prefix_place
                        .as_ref()
                        .and_then(|pp| next.read_place_raw(pp, module).0.str_dom.exact_lit)
                });
                let prefix_is_clean = if prefix_lit.is_some() {
                    true
                } else if let Some(pp) = prefix_place {
                    next.read_place_raw(pp, module).0.str_dom.source_bits == 0
                } else {
                    false
                };

                if !*negated {
                    if let Some(ref pfx) = eff_prefix {
                        if let Some(ex) = &v.str_dom.exact_lit
                            && !ex.starts_with(pfx.as_str())
                        {
                            return None;
                        }
                        next.push_path_atom(SmtAtom::StrPrefix(var, pfx.clone()));
                    }
                    // Path containment theorem:
                    // A canonicalized path is provably confined iff:
                    // - For component-wise `Path::starts_with(root)` (Rust): `root` is clean/untainted.
                    // - For string-level `startswith(prefix)`: `prefix` is non-root and ends with `/` or `\`.
                    if v.str_dom.canonicalized {
                        let confines = if *component_wise {
                            prefix_is_clean
                        } else {
                            eff_prefix.as_deref().is_some_and(is_strict_dir_prefix)
                        };
                        if confines {
                            v.str_dom.hazards &= !HAZ_PATH;
                            for piece in &mut v.str_dom.pieces {
                                if let StrPiece::Hole { hazards, .. } = piece {
                                    *hazards &= !HAZ_PATH;
                                }
                            }
                        }
                    }
                } else if let Some(ref pfx) = eff_prefix
                    && let Some(ex) = &v.str_dom.exact_lit
                    && ex.starts_with(pfx.as_str())
                {
                    return None;
                }

                let _ = next.write_place(place, v, (0, 0), module);
                if is_unsat(&next.path_atoms) {
                    return None;
                }
                Some(next)
            }
        }
    }
}

fn derive_equality_consequences(atoms: &[SmtAtom]) -> Vec<SmtAtom> {
    let mut derived = Vec::new();
    for eq in atoms {
        let SmtAtom::LinearCmp {
            lhs: eq_lhs,
            op: CmpOp::Eq,
            rhs: eq_rhs,
        } = eq
        else {
            continue;
        };
        if eq_lhs.terms.len() < 3 {
            continue;
        }
        let Some(eq_k) = eq_rhs.checked_sub(eq_lhs.constant) else {
            continue;
        };
        for (v, &c) in &eq_lhs.terms {
            if c != 1 && c != -1 {
                continue;
            }
            // From `c*v + rest == eq_k`, we have:
            //   `rest == eq_k - c*v`   and   `-rest == c*v - eq_k`.
            let mut rest_terms = eq_lhs.terms.clone();
            rest_terms.remove(v);
            let mut neg_rest_terms = rest_terms.clone();
            let mut neg_ok = true;
            for val in neg_rest_terms.values_mut() {
                if let Some(nv) = val.checked_neg() {
                    *val = nv;
                } else {
                    neg_ok = false;
                    break;
                }
            }

            for ineq in atoms {
                let SmtAtom::LinearCmp {
                    lhs: ineq_lhs,
                    op: ineq_op,
                    rhs: ineq_rhs,
                } = ineq
                else {
                    continue;
                };
                if ineq_lhs.terms == rest_terms {
                    // Replace `rest` with `eq_k - c*v` -> `(-c)*v + (eq_k + ineq_lhs.constant) <op> ineq_rhs`.
                    if let (Some(neg_c), Some(new_const)) =
                        (c.checked_neg(), eq_k.checked_add(ineq_lhs.constant))
                    {
                        let mut terms = std::collections::BTreeMap::new();
                        terms.insert(v.clone(), neg_c);
                        derived.push(SmtAtom::LinearCmp {
                            lhs: LinearExpr {
                                terms,
                                constant: new_const,
                            },
                            op: *ineq_op,
                            rhs: *ineq_rhs,
                        });
                    }
                } else if neg_ok && ineq_lhs.terms == neg_rest_terms {
                    // Replace `-rest` with `c*v - eq_k` -> `c*v + (ineq_lhs.constant - eq_k) <op> ineq_rhs`.
                    if let Some(new_const) = ineq_lhs.constant.checked_sub(eq_k) {
                        let mut terms = std::collections::BTreeMap::new();
                        terms.insert(v.clone(), c);
                        derived.push(SmtAtom::LinearCmp {
                            lhs: LinearExpr {
                                terms,
                                constant: new_const,
                            },
                            op: *ineq_op,
                            rhs: *ineq_rhs,
                        });
                    }
                }
            }
        }
    }
    derived
}

/// Sound 1-step Farkas / Fourier-Motzkin check: detects opposing-sign linear inequalities
/// `E <= b1` and `-E <= b2` whose sum yields `0 <= b1 + b2 < 0` using checked `i128` arithmetic.
fn has_opposing_linear_contradiction(atoms: &[SmtAtom]) -> bool {
    let mut le_list: Vec<(std::collections::BTreeMap<SmtVar, i128>, i128)> = Vec::new();
    for atom in atoms {
        let SmtAtom::LinearCmp { lhs, op, rhs } = atom else {
            continue;
        };
        let terms: std::collections::BTreeMap<SmtVar, i128> = lhs
            .terms
            .iter()
            .filter(|&(_, &c)| c != 0)
            .map(|(v, &c)| (v.clone(), c))
            .collect();
        if terms.is_empty() {
            if !op.eval(lhs.constant, *rhs) {
                return true;
            }
            continue;
        }
        let Some(k) = rhs.checked_sub(lhs.constant) else {
            continue;
        };
        let neg_terms = || -> Option<std::collections::BTreeMap<SmtVar, i128>> {
            let mut out = std::collections::BTreeMap::new();
            for (v, &c) in &terms {
                out.insert(v.clone(), c.checked_neg()?);
            }
            Some(out)
        };
        match op {
            CmpOp::Le => le_list.push((terms, k)),
            CmpOp::Lt => {
                if let Some(km1) = k.checked_sub(1) {
                    le_list.push((terms, km1));
                }
            }
            CmpOp::Ge => {
                if let (Some(nt), Some(nk)) = (neg_terms(), k.checked_neg()) {
                    le_list.push((nt, nk));
                }
            }
            CmpOp::Gt => {
                if let Some(kp1) = k.checked_add(1)
                    && let (Some(nt), Some(nk)) = (neg_terms(), kp1.checked_neg())
                {
                    le_list.push((nt, nk));
                }
            }
            CmpOp::Eq => {
                if let (Some(nt), Some(nk)) = (neg_terms(), k.checked_neg()) {
                    le_list.push((nt, nk));
                }
                le_list.push((terms, k));
            }
            CmpOp::Ne => {}
        }
    }

    for i in 0..le_list.len() {
        let (t1, b1) = &le_list[i];
        for (t2, b2) in &le_list[i + 1..] {
            if t1.len() != t2.len() {
                continue;
            }
            let opposite = t1
                .iter()
                .all(|(v, &c1)| t2.get(v).is_some_and(|&c2| c1.checked_add(c2) == Some(0)));
            if opposite && b1.checked_add(*b2).is_some_and(|sum| sum < 0) {
                return true;
            }
        }
    }
    false
}

/// Returns `true` iff `pfx` is a non-root directory prefix ending with a path separator
/// (`/` or `\`), preventing both root-bypass (`"/"`) and sibling-directory prefix bypasses
/// (`"/var/uploads"` matching `"/var/uploads_secret"`).
fn is_strict_dir_prefix(pfx: &str) -> bool {
    let bytes = pfx.as_bytes();
    if bytes.len() <= 1 {
        return false;
    }
    let last = *bytes.last().unwrap_or(&0);
    if last != b'/' && last != b'\\' {
        return false;
    }
    // Reject pure separator prefixes (`"//"`, `"\\"`) and bare drive roots (`"C:\\"`).
    let trimmed = pfx.trim_end_matches(['/', '\\']);
    if trimmed.is_empty() {
        return false;
    }
    if trimmed.len() == 2 && trimmed.as_bytes()[1] == b':' {
        return false;
    }
    true
}

fn place_smt_key(place: &Place, module: &MirModule) -> String {
    match place {
        Place::Local(id) => format!("local_{}", id.0),
        Place::Global(id) => format!("global_{}", global_name(*id, module)),
        Place::Field { base, field } => format!("{}.{field}", place_smt_key(base, module)),
        Place::UnionAlias(base) => format!("{}.@union", place_smt_key(base, module)),
        Place::Index { base, .. } => format!("{}[]", place_smt_key(base, module)),
        Place::Deref(base) => format!("*{}", place_smt_key(base, module)),
    }
}

const fn negate_cmp_binop(op: BinOp) -> Option<BinOp> {
    match op {
        BinOp::Eq => Some(BinOp::Ne),
        BinOp::Ne => Some(BinOp::Eq),
        BinOp::Lt => Some(BinOp::Ge),
        BinOp::Le => Some(BinOp::Gt),
        BinOp::Gt => Some(BinOp::Le),
        BinOp::Ge => Some(BinOp::Lt),
        _ => None,
    }
}

const fn flip_cmp_binop(op: BinOp) -> Option<BinOp> {
    match op {
        BinOp::Eq => Some(BinOp::Eq),
        BinOp::Ne => Some(BinOp::Ne),
        BinOp::Lt => Some(BinOp::Gt),
        BinOp::Le => Some(BinOp::Ge),
        BinOp::Gt => Some(BinOp::Lt),
        BinOp::Ge => Some(BinOp::Le),
        _ => None,
    }
}

const fn binop_to_cmpop(op: BinOp) -> Option<CmpOp> {
    match op {
        BinOp::Eq => Some(CmpOp::Eq),
        BinOp::Ne => Some(CmpOp::Ne),
        BinOp::Lt => Some(CmpOp::Lt),
        BinOp::Le => Some(CmpOp::Le),
        BinOp::Gt => Some(CmpOp::Gt),
        BinOp::Ge => Some(CmpOp::Ge),
        _ => None,
    }
}

/// Refines a [`FloatState`] under `self <op> c`. Returns `false` iff the resulting domain is
/// provably empty (UNSAT).
fn refine_float_cmp(flt: &mut FloatState, op: BinOp, c: f64) -> bool {
    if c.is_nan() {
        return true;
    }
    match op {
        BinOp::Eq => {
            if c < flt.lo || c > flt.hi || (c == 0.0 && !flt.may_be_zero) {
                return false;
            }
            let ext = flt.external;
            *flt = FloatState::exact(c);
            flt.external = ext;
        }
        BinOp::Ne => {
            if flt.val == Some(c) {
                return false;
            }
            if c == 0.0 {
                flt.may_be_zero = false;
            }
        }
        BinOp::Gt => {
            if flt.hi <= c {
                return false;
            }
            flt.lo = flt.lo.max(c);
            if c >= 0.0 {
                flt.may_be_zero = false;
            }
        }
        BinOp::Ge => {
            if flt.hi < c {
                return false;
            }
            flt.lo = flt.lo.max(c);
            if c > 0.0 {
                flt.may_be_zero = false;
            }
        }
        BinOp::Lt => {
            if flt.lo >= c {
                return false;
            }
            flt.hi = flt.hi.min(c);
            if c <= 0.0 {
                flt.may_be_zero = false;
            }
        }
        BinOp::Le => {
            if flt.lo > c {
                return false;
            }
            flt.hi = flt.hi.min(c);
            if c < 0.0 {
                flt.may_be_zero = false;
            }
        }
        _ => {}
    }
    if flt.lo > flt.hi {
        return false;
    }
    if flt.lo == flt.hi && flt.lo.is_finite() {
        flt.val = Some(flt.lo);
    }
    flt.may_be_zero = flt.may_be_zero && (flt.lo <= 0.0 && flt.hi >= 0.0);
    true
}
