//! Pure ISO C / POSIX Return-Sentinel Obligation Automaton (CWE-252 / CWE-253 / CWE-690).

use std::collections::HashMap;

use ironoak_hir::BinOp;
use maple_vm::smt::{CmpOp, SmtAtom};

use crate::ir::{Callee, LocalId, MirFn, MirInstKind, MirModule, MirTerm, Operand, Place, Rvalue};
use crate::state::{MirVal, PredOrigin, RegionId};

use super::exec::ExecState;
use super::helpers::flip_cmp;
use super::{CallCtx, FnAnalyzer, MirTraceStep, RULE_NULL_DEREF};

pub(super) const RULE_WRONG_RETURN_CHECK: u32 = 34;

/// Verified finding `(rule_id, fault_span, origin_span, msg, witness)` & active obligation `(callee, sentinel, call_span)`.
pub(super) type ObFinding = (u32, (u32, u32), (u32, u32), String, String);
pub(super) type ReturnObligation = (String, SentinelKind, (u32, u32));

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub(super) enum SentinelKind {
    NullPtr,
    NegInt(bool),
    ZeroOkNonZeroErr(bool),
    UnsignedCount(Option<i128>),
}

/// Per-path lattice of active fallible-return obligations (stored on `ExecState`).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(super) struct ObligationState {
    pub(super) locals: HashMap<LocalId, ReturnObligation>,
    pub(super) regions: HashMap<RegionId, ReturnObligation>,
}

impl ObligationState {
    pub(super) fn record(&mut self, d: LocalId, reg: Option<RegionId>, ob: ReturnObligation) {
        if let Some(r) = reg.filter(|_| ob.1 == SentinelKind::NullPtr) {
            self.regions.insert(r, ob.clone());
        }
        self.locals.insert(d, ob);
    }

    pub(super) fn propagate_copy(&mut self, dst: LocalId, src: LocalId) {
        if let Some(ob) = self.locals.get(&src).cloned() {
            self.locals.insert(dst, ob);
        }
    }

    pub(super) fn clear_local(&mut self, id: LocalId) {
        self.locals.remove(&id);
    }

    pub(super) fn join(&self, other: &Self) -> Self {
        let mut out = self.clone();
        for (&k, v) in &other.locals {
            out.locals.entry(k).or_insert_with(|| v.clone());
        }
        for (&k, v) in &other.regions {
            out.regions.entry(k).or_insert_with(|| v.clone());
        }
        out
    }

    /// Checks CWE-690 deref/index/field/non-null-arg of an unchecked `NullPtr` return.
    pub(super) fn check_deref(
        &self,
        p: Option<&Place>,
        v: &MirVal,
        st: &ExecState,
        sp: (u32, u32),
        ctx: &str,
    ) -> Option<ObFinding> {
        if let Some(ptr) = &v.ptr
            && st
                .mir
                .regions
                .get(ptr.region.index())
                .is_some_and(|r| r.life == crate::state::RegionLife::Freed)
        {
            return None;
        }
        let o = match p {
            Some(Place::Local(id)) => self.locals.get(id).filter(|o| o.1 == SentinelKind::NullPtr),
            _ => None,
        }
        .or_else(|| v.ptr.as_ref().and_then(|ptr| self.regions.get(&ptr.region)))?;
        (!is_null_checked(st, p, v)).then(|| {
            let msg = format!("Unchecked nullable return from `{}` {ctx}.", o.0);
            (RULE_NULL_DEREF, sp, o.2, msg, ctx.into())
        })
    }

    /// Checks CWE-690 non-null args before a C/C++ stdlib call.
    pub(super) fn check_null_args(
        &self,
        lang: &str,
        leaf: &str,
        c: &CallCtx<'_>,
        st: &ExecState,
    ) -> Vec<ObFinding> {
        if !matches!(lang, "c" | "cpp") {
            return Vec::new();
        }
        let ctx = format!("passed to `{leaf}` without `!= NULL` check");
        non_null_c_arg_indices(leaf)
            .iter()
            .filter_map(|&i| {
                let p = match c.args.get(i) {
                    Some(Operand::Copy(p)) => Some(p),
                    _ => None,
                };
                self.check_deref(p, c.arg_vals.get(i)?, st, c.span, &ctx)
            })
            .collect()
    }

    /// Records a fallible return obligation or reports a discarded fallible return (CWE-252).
    pub(super) fn observe_call(
        &mut self,
        leaf: &str,
        c: &CallCtx<'_>,
        fm: (&MirFn, &MirModule),
        mir: &crate::state::MirState,
    ) -> Option<ObFinding> {
        let (mut s, disc, sidx) = classify_fallible_c_call(fm.1.language, leaf)?;
        if matches!(s, SentinelKind::UnsignedCount(_)) {
            s = SentinelKind::UnsignedCount(c.arg_vals.get(2).and_then(|v| v.num.exact_val()));
        }
        if let Some(d) = c.dest
            && !is_discarded_temp(fm.0, Some(d))
        {
            let reg = mir
                .locals
                .get(d.index())
                .and_then(|v| v.ptr.as_ref())
                .map(|p| p.region);
            self.record(d, reg, (leaf.into(), s, c.span));
            return None;
        }
        let sname = match sidx.and_then(|i| c.args.get(i)) {
            Some(Operand::Copy(Place::Global(g))) => {
                fm.1.globals.get(g.index()).map(|x| x.name.as_str())
            }
            Some(Operand::Copy(Place::Local(l))) => {
                fm.0.locals.get(l.index()).map(|x| x.name.as_str())
            }
            _ => None,
        };
        if !disc
            || matches!(sname, Some("stdout" | "stderr"))
            || snprintf_fits(leaf, c.arg_vals, mir)
        {
            return None;
        }
        let (m, w) = (
            format!("Unchecked fallible return from `{leaf}`."),
            format!("`{leaf}` return discarded"),
        );
        Some((RULE_WRONG_RETURN_CHECK, c.span, c.span, m, w))
    }

    /// Checks a binary comparison against active return-sentinel obligations (CWE-253).
    pub(super) fn check_cmp(
        &self,
        op: BinOp,
        l: (&Operand, &MirVal),
        r: (&Operand, &MirVal),
        sp: (u32, u32),
    ) -> Option<ObFinding> {
        let chk = |lop: &Operand, cop: BinOp, rop: &Operand, rv: &MirVal| {
            let Operand::Copy(Place::Local(lid)) = lop else {
                return None;
            };
            let o = self.locals.get(lid)?;
            let rn = matches!(rop, Operand::ConstNull) || rv.definitely_null;
            let why =
                wrong_sentinel_reason(o.1, cop, rn, (!rn).then(|| rv.num.exact_val()).flatten())?;
            Some((
                RULE_WRONG_RETURN_CHECK,
                sp,
                o.2,
                format!("Incorrect return check for `{}`: {why}.", o.0),
                why.into(),
            ))
        };
        chk(l.0, op, r.0, r.1).or_else(|| flip_cmp(op).and_then(|fl| chk(r.0, fl, l.0, l.1)))
    }
}

pub(super) fn classify_fallible_c_call(
    lang: &str,
    leaf: &str,
) -> Option<(SentinelKind, bool, Option<usize>)> {
    use SentinelKind::{NegInt, NullPtr, UnsignedCount, ZeroOkNonZeroErr};
    if !matches!(lang, "c" | "cpp") {
        return None;
    }
    match leaf {
        "malloc" | "calloc" | "realloc" | "strdup" | "strndup" | "wcsdup" | "getenv"
        | "wgetenv" | "_wgetenv" | "strchr" | "strrchr" | "strstr" | "memchr" | "wcschr"
        | "wcsrchr" | "wcsstr" => Some((NullPtr, false, None)),
        "fopen" | "_wfopen" | "fdopen" | "freopen" | "tmpfile" | "fgets" | "fgetws" => {
            Some((NullPtr, true, None))
        }
        "fputs" | "fputws" | "puts" | "putchar" | "putc" | "fputc" | "scanf" | "fscanf"
        | "sscanf" | "wscanf" | "fwscanf" | "swscanf" => Some((NegInt(true), true, None)),
        "fprintf" | "fwprintf" => Some((NegInt(true), true, Some(0))),
        "snprintf" | "_snprintf" | "vsnprintf" | "swprintf" | "snwprintf" | "_snwprintf"
        | "recv" | "recvfrom" | "send" | "sendto" | "read" | "write" | "ftell" => {
            Some((NegInt(false), true, None))
        }
        "remove" | "_wremove" | "rename" | "_wrename" => Some((ZeroOkNonZeroErr(true), true, None)),
        "fseek" | "fgetpos" | "fsetpos" => Some((ZeroOkNonZeroErr(false), true, None)),
        "fclose" | "fflush" | "unlink" | "rmdir" | "chmod" | "chown" | "mkdir" | "chdir"
        | "setuid" | "setgid" | "seteuid" | "setegid" => {
            Some((ZeroOkNonZeroErr(false), false, None))
        }
        "fread" | "fwrite" => Some((UnsignedCount(None), true, None)),
        _ => None,
    }
}

pub(super) fn wrong_sentinel_reason(
    s: SentinelKind,
    op: BinOp,
    rn: bool,
    rc: Option<i128>,
) -> Option<&'static str> {
    use BinOp::{Eq, Ge, Gt, Le, Lt, Ne};
    use SentinelKind::{NegInt, NullPtr, UnsignedCount, ZeroOkNonZeroErr};
    match (s, op, rn, rc) {
        (NullPtr, Lt | Le | Gt | Ge, _, Some(0 | -1)) => Some("pointer checked with ordering op"),
        (NullPtr, Eq | Ne, _, Some(-1)) => Some("pointer compared to -1/EOF"),
        (NegInt(_), _, true, _) => Some("integer return compared to NULL"),
        (NegInt(true), Eq, _, Some(0)) => Some("EOF-returning call checked against == 0"),
        (ZeroOkNonZeroErr(_), _, true, _) => Some("0-on-success call compared to NULL"),
        (ZeroOkNonZeroErr(_), Gt | Le, _, Some(0)) => Some("0-on-success checked with > 0 or <= 0"),
        (ZeroOkNonZeroErr(true), Eq, _, Some(0)) => Some("0-on-success call checked against == 0"),
        (UnsignedCount(_), _, true, _) => Some("unsigned count compared to NULL"),
        (UnsignedCount(_), Lt | Ge, _, Some(0)) | (UnsignedCount(_), Eq | Ne | Le, _, Some(-1)) => {
            Some("unsigned size_t cannot be < 0 or EOF")
        }
        (UnsignedCount(Some(n)), Eq, _, Some(0)) if n > 1 => {
            Some("multi-item fread/fwrite checked only against == 0")
        }
        _ => None,
    }
}

pub(super) fn non_null_c_arg_indices(leaf: &str) -> &'static [usize] {
    match leaf {
        "strcpy" | "strncpy" | "strcat" | "strncat" | "wcscpy" | "wcsncpy" | "wcscat"
        | "wcsncat" | "memcpy" | "memmove" | "wmemcpy" | "wmemmove" | "strcmp" | "strncmp"
        | "wcscmp" | "wcsncmp" | "memcmp" | "fputs" | "fputws" | "fprintf" | "fwprintf"
        | "rename" | "_wrename" => &[0, 1],
        "strlen" | "wcslen" | "strnlen" | "memset" | "wmemset" | "sprintf" | "snprintf"
        | "_snprintf" | "swprintf" | "snwprintf" | "fclose" | "fflush" | "fseek" | "ftell"
        | "fgetpos" | "fsetpos" | "fscanf" | "fwscanf" | "sscanf" | "swscanf" | "atoi" | "atol"
        | "atoll" | "atof" | "strtol" | "strtoul" | "strtod" | "remove" | "_wremove" => &[0],
        "fgets" | "fgetws" => &[0, 2],
        "fread" | "fwrite" => &[0, 3],
        _ => &[],
    }
}

pub(super) fn is_null_checked(st: &ExecState, place: Option<&Place>, val: &MirVal) -> bool {
    let mut ids = Vec::new();
    if let Some(Place::Local(start_id)) = place {
        let mut id = *start_id;
        ids.push(id);
        while ids.len() < 8
            && let Some(Place::Local(s)) = st
                .cast_sources
                .get(&id)
                .or_else(|| st.copy_aliases.get(&id))
        {
            ids.push(*s);
            id = *s;
        }
    }
    if let Some(ptr) = &val.ptr {
        for (i, lv) in st.mir.locals.iter().enumerate() {
            if lv.ptr.as_ref().is_some_and(|p| p.region == ptr.region) {
                ids.push(LocalId(i as u32));
            }
        }
    }
    let matches_place =
        |gp: &Place| place == Some(gp) || matches!(gp, Place::Local(x) if ids.contains(x));
    let matches_var = |name: &str| {
        name.strip_prefix("local_")
            .and_then(|s| s.parse::<u32>().ok())
            .is_some_and(|n| ids.contains(&LocalId(n)))
    };
    if val
        .pred_origin
        .as_ref()
        .into_iter()
        .chain(
            ids.iter()
                .filter_map(|id| st.mir.locals.get(id.index())?.pred_origin.as_ref()),
        )
        .any(|p| {
            matches!(p, PredOrigin::StrContains { negated: false, .. })
                && st.mir.active_guards.contains(p)
        })
    {
        return true;
    }
    st.mir.active_guards.iter().any(|g| match g {
        PredOrigin::NullCheck {
            place: gp,
            is_not_null: true,
        } => matches_place(gp),
        PredOrigin::Cmp {
            op: BinOp::Ne | BinOp::Gt,
            lhs: Some(gp),
            rhs_const: Some(0),
            ..
        } => matches_place(gp),
        PredOrigin::Cmp {
            op: BinOp::Ne | BinOp::Lt,
            lhs: None,
            rhs_const: Some(0),
            rhs_place: Some(gp),
            ..
        } => matches_place(gp),
        _ => false,
    }) || st.mir.path_atoms.iter().any(|a| match a {
        SmtAtom::IsNull {
            var,
            is_null: false,
        } => matches_var(&var.0),
        SmtAtom::BoolPred { key, val: true } => matches_var(key),
        SmtAtom::LinearCmp { lhs, op, rhs: 0 } if lhs.constant == 0 && lhs.terms.len() == 1 => {
            lhs.terms.iter().next().is_some_and(|(var, &coeff)| {
                matches_var(&var.0)
                    && ((coeff == 1 && matches!(op, CmpOp::Ne | CmpOp::Gt))
                        || (coeff == -1 && matches!(op, CmpOp::Ne | CmpOp::Lt)))
            })
        }
        _ => false,
    })
}

fn snprintf_fits(leaf: &str, vals: &[MirVal], mir: &crate::state::MirState) -> bool {
    let cap = matches!(
        leaf,
        "snprintf" | "_snprintf" | "swprintf" | "snwprintf" | "_snwprintf"
    )
    .then(|| vals.get(1)?.num.exact_val())
    .flatten();
    let fmt = vals
        .get(2)
        .and_then(|v| mir.resolve_str_domain(v).exact_lit);
    let (Some(cap), Some(fmt)) = (cap.filter(|&n| n > 0), fmt) else {
        return false;
    };
    let clean = fmt.replace("%%", "");
    let specs: Vec<&str> = clean.split('%').skip(1).collect();
    let num_only = specs.iter().all(|p| {
        p.bytes()
            .find(|b| !b"-+ #0123456789.hlz".contains(b))
            .is_some_and(|c| b"diuoxXfegc".contains(&c))
    });
    num_only && ((fmt.len() + specs.len() * 24) as i128) < cap
}

/// Returns `true` iff `dest` is `None`, or a compiler temporary (`_t*`) never read in `func`.
pub(super) fn is_discarded_temp(func: &MirFn, dest: Option<LocalId>) -> bool {
    let Some(d) = dest else {
        return true;
    };
    if !func
        .locals
        .get(d.index())
        .is_some_and(|l| l.name.starts_with("_t"))
    {
        return false;
    }
    !local_is_read_in_fn(func, d)
}

fn local_is_read_in_fn(func: &MirFn, id: LocalId) -> bool {
    func.blocks.iter().any(|bb| {
        let in_insts = bb.insts.iter().any(|inst| match &inst.kind {
            MirInstKind::Assign { rvalue, .. } => rvalue_uses_local(rvalue, id),
            MirInstKind::Store { place, value } => {
                value.uses_local(id)
                    || (!matches!(place, Place::Local(p) if *p == id) && place.uses_local(id))
            }
            MirInstKind::Call { callee, args, .. } => {
                let in_callee = match callee {
                    Callee::Method { receiver, .. } | Callee::Indirect(receiver) => {
                        receiver.uses_local(id)
                    }
                    Callee::Direct(_) => false,
                };
                in_callee || args.iter().any(|a| a.uses_local(id))
            }
            MirInstKind::Nop => false,
        });
        let in_term = match &bb.term {
            MirTerm::Branch { cond, .. } => cond.uses_local(id),
            MirTerm::Return(Some(op), _) => op.uses_local(id),
            MirTerm::Goto(_) | MirTerm::Return(None, _) | MirTerm::Unreachable => false,
        };
        in_insts || in_term
    })
}

fn rvalue_uses_local(rv: &Rvalue, id: LocalId) -> bool {
    match rv {
        Rvalue::Use(op)
        | Rvalue::UnaryOp { operand: op, .. }
        | Rvalue::Cast { operand: op, .. }
        | Rvalue::Alloc { count: op, .. } => op.uses_local(id),
        Rvalue::BinaryOp { left, right, .. } => left.uses_local(id) || right.uses_local(id),
        Rvalue::AddrOf(p) => p.uses_local(id),
        Rvalue::StringConcat(ops) | Rvalue::ArrayLit(ops) => ops.iter().any(|o| o.uses_local(id)),
        Rvalue::Format { fmt, args } => fmt.uses_local(id) || args.iter().any(|o| o.uses_local(id)),
        Rvalue::MapLit(entries) => entries
            .iter()
            .any(|(k, v)| k.as_ref().is_some_and(|ko| ko.uses_local(id)) || v.uses_local(id)),
        Rvalue::Closure { captures, .. } => captures.contains(&id),
        Rvalue::SizeOf(_) | Rvalue::RawExpr(_) => false,
    }
}

impl<'a> FnAnalyzer<'a> {
    pub(super) fn emit_obligation_finding(
        &mut self,
        (rid, sp, csp, msg, wit): ObFinding,
        st: &ExecState,
    ) {
        if !st.mir.is_fault_feasible(&[]) || self.is_infeasible_by_cross_module_const(st) {
            self.refuted_count += 1;
            return;
        }
        let s = |span, label| MirTraceStep {
            file_id: self.module.file_id,
            span,
            label,
        };
        let tr = if csp != sp {
            vec![s(csp, "fallible call".into()), s(sp, wit.clone())]
        } else {
            vec![s(sp, wit.clone())]
        };
        self.verified_count += 1;
        self.emit_finding(rid, sp, msg, wit, true, tr);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sentinel_algebra_and_lattice() {
        let ok = |c, op, rn, rc| {
            wrong_sentinel_reason(classify_fallible_c_call("c", c).unwrap().0, op, rn, rc).is_some()
        };
        assert!(ok("fgets", BinOp::Lt, false, Some(0)) && !ok("fgets", BinOp::Eq, true, None));
        assert!(ok("fputs", BinOp::Eq, true, None) && ok("fputs", BinOp::Eq, false, Some(0)));
        assert!(
            ok("fscanf", BinOp::Eq, false, Some(0)) && !ok("fscanf", BinOp::Eq, false, Some(-1))
        );
        assert!(
            !ok("fscanf", BinOp::Lt, false, Some(0)) && !ok("fscanf", BinOp::Ne, false, Some(1))
        );
        assert!(!ok("fputs", BinOp::Lt, false, Some(0)) && ok("rename", BinOp::Gt, false, Some(0)));
        assert!(!ok("rename", BinOp::Ne, false, Some(0)) && ok("fread", BinOp::Lt, false, Some(0)));
        for c in ["remove", "_wremove", "rename", "_wrename"] {
            assert!(ok(c, BinOp::Eq, false, Some(0)));
            assert!(ok(c, BinOp::Gt, false, Some(0)));
            assert!(ok(c, BinOp::Le, false, Some(0)));
            assert!(!ok(c, BinOp::Ne, false, Some(0)));
            assert!(!ok(c, BinOp::Lt, false, Some(0)));
        }
        assert!(!ok("fseek", BinOp::Eq, false, Some(0)));
        assert!(
            !ok("fread", BinOp::Eq, false, Some(0)) && non_null_c_arg_indices("free").is_empty()
        );
        let ucnt = |n, op| {
            wrong_sentinel_reason(SentinelKind::UnsignedCount(Some(n)), op, false, Some(0))
                .is_some()
        };
        assert!(ucnt(99, BinOp::Eq) && !ucnt(1, BinOp::Eq));
        assert!(!ucnt(99, BinOp::Gt) && !ucnt(99, BinOp::Ne));
        let mut a = ObligationState::default();
        a.record(
            LocalId(1),
            Some(RegionId(0)),
            ("malloc".into(), SentinelKind::NullPtr, (1, 5)),
        );
        a.propagate_copy(LocalId(2), LocalId(1));
        assert!(
            a.join(&ObligationState::default())
                .regions
                .contains_key(&RegionId(0))
        );
        assert_eq!(non_null_c_arg_indices("strcpy"), &[0usize, 1][..]);
    }
}
