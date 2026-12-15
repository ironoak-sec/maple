//! Linear OS Resource-Family Typestate Automaton (`CWE-404` / `CWE-775`).
//!
//! Tracks paired acquire/release provenance across ISO C / POSIX / Win32 handle families
//! (`StdioFile`, `PipeFile`, `PosixFd`, `WinHandle`), catching cross-family release mismatches
//! and unescaped leaks on function exit with zero FPs on `stdin`/`stdout`/`stderr`, failed
//! acquisitions (`NULL`/`-1`/`INVALID_HANDLE_VALUE`), and escaped/returned handles.

use ironoak_hir::BinOp;
use maple_abi::{ALL_INJECTION_HAZ, BIT_FILE_INPUT, BIT_IPC_NET, HAZ_PATH};
use maple_lower::catalog;
use maple_vm::oracle::SinkGrammar;

use crate::ir::{AllocKind, LocalId, MirFn, MirModule, MirType, Operand, Place};
use crate::state::memory::{RES_NONE, RES_PIPE_FILE, RES_POSIX_FD, RES_STDIO_FILE, RES_WIN_HANDLE};
use crate::state::{
    InitState, MirVal, NumInterval, PredOrigin, PtrVal, RegionId, RegionLife, StrDomain,
};

use super::exec::ExecState;
use super::{CallCtx, FnAnalyzer, MirTraceStep, ResolvedCalleeInfo, SinkCheckSpec};

/// Authoritative rule ID for OS resource leaks and cross-family release mismatches (`CWE-775`).
pub(super) const RULE_RESOURCE_LEAK: u32 = 41;

/// Distinct OS resource-handle families requiring exact paired release primitives.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub(super) enum ResourceFamily {
    StdioFile,
    PipeFile,
    PosixFd,
    WinHandle,
}

impl ResourceFamily {
    #[inline]
    pub(super) const fn to_tag(self) -> u8 {
        match self {
            Self::StdioFile => RES_STDIO_FILE,
            Self::PipeFile => RES_PIPE_FILE,
            Self::PosixFd => RES_POSIX_FD,
            Self::WinHandle => RES_WIN_HANDLE,
        }
    }

    #[inline]
    pub(super) const fn from_tag(tag: u8) -> Option<Self> {
        match tag {
            RES_STDIO_FILE => Some(Self::StdioFile),
            RES_PIPE_FILE => Some(Self::PipeFile),
            RES_POSIX_FD => Some(Self::PosixFd),
            RES_WIN_HANDLE => Some(Self::WinHandle),
            _ => None,
        }
    }

    #[inline]
    pub(super) const fn labels(self) -> (&'static str, &'static str) {
        match self {
            Self::StdioFile => ("stdio FILE*", "fclose"),
            Self::PipeFile => ("pipe FILE*", "pclose"),
            Self::PosixFd => ("POSIX file descriptor", "close"),
            Self::WinHandle => ("Win32 HANDLE", "CloseHandle"),
        }
    }
}

pub(super) fn classify_acquirer(leaf: &str) -> Option<ResourceFamily> {
    match leaf {
        "fopen" | "_wfopen" | "fdopen" | "freopen" | "tmpfile" => Some(ResourceFamily::StdioFile),
        "popen" | "_popen" | "wpopen" | "_wpopen" => Some(ResourceFamily::PipeFile),
        "open" | "_open" | "_wopen" | "creat" => Some(ResourceFamily::PosixFd),
        "createfile" | "createfilea" | "createfilew" => Some(ResourceFamily::WinHandle),
        _ => None,
    }
}

pub(super) fn classify_releaser(leaf: &str) -> Option<ResourceFamily> {
    match leaf {
        "fclose" => Some(ResourceFamily::StdioFile),
        "pclose" | "_pclose" => Some(ResourceFamily::PipeFile),
        "close" | "_close" => Some(ResourceFamily::PosixFd),
        "closehandle" => Some(ResourceFamily::WinHandle),
        _ => None,
    }
}

impl<'a> FnAnalyzer<'a> {
    /// Handles C/C++ OS resource acquire/release calls while preserving OS exec/path sink checks.
    pub(super) fn try_handle_os_resource_call(
        &mut self,
        info: &ResolvedCalleeInfo,
        call: &CallCtx<'_>,
        state: &mut ExecState,
    ) -> bool {
        if !matches!(self.module.language, "c" | "cpp") {
            return false;
        }
        let leaf = info.method_leaf.to_ascii_lowercase();
        if let Some(family) = classify_acquirer(&leaf) {
            self.exec_os_resource_acquire(&leaf, family, info, call, state);
            return true;
        }
        if let Some(expected) = classify_releaser(&leaf) {
            self.exec_os_resource_release(&leaf, expected, call, state);
            return true;
        }
        false
    }

    fn exec_os_resource_acquire(
        &mut self,
        leaf: &str,
        family: ResourceFamily,
        info: &ResolvedCalleeInfo,
        call: &CallCtx<'_>,
        state: &mut ExecState,
    ) {
        let span = call.span;
        // 1. Preserve OS exec (`popen`) and path (`fopen`/`open`/`CreateFile`) sink checks.
        if let Some(sink) = catalog::lookup_os_exec_sink(
            self.module.language,
            &info.full_callee,
            &info.method_leaf,
            false,
        ) {
            self.check_os_exec_sink(sink, info, call, state);
        } else if matches!(
            leaf,
            "_open" | "_wopen" | "creat" | "createfile" | "createfilea" | "createfilew"
        ) && let Some(path_v) = call.arg_vals.first()
            && state.mir.resolve_str_domain(path_v).source_bits != 0
        {
            self.verify_and_emit_injection_sink(
                path_v,
                SinkCheckSpec {
                    rule_id: 4,
                    hazard_mask: HAZ_PATH,
                    grammar: Some(SinkGrammar::FilePath),
                    recv_expr_lower: info.recv_expr_lower.as_deref(),
                    span,
                    custom_trace: None,
                },
                state,
            );
        }

        // 2. Ownership transfers (`fdopen` consumes `fd`; `freopen` reuses stream).
        let redirects_std = leaf == "freopen"
            && call
                .args
                .get(2)
                .is_some_and(|op| is_std_stream_operand(op, self.func, self.module));
        let consumed = match leaf {
            "fdopen" => call.arg_vals.first().map(|v| (v, RES_POSIX_FD)),
            "freopen" => call.arg_vals.get(2).map(|v| (v, RES_STDIO_FILE)),
            _ => None,
        };
        if let Some((v, tag)) = consumed
            && let Some(ptr) = &v.ptr
            && let Some(reg) = state.mir.regions.get_mut(ptr.region.index())
            && reg.resource_family == tag
        {
            reg.life = RegionLife::Freed;
            reg.free_span = Some(span);
        }

        // 3. Allocate tracked resource region (skipping `stdin`/`stdout`/`stderr` redirects).
        let rid_opt = if redirects_std {
            None
        } else {
            let cls = Some(family.labels().0.to_string());
            state
                .mir
                .alloc_region(AllocKind::Object, 1, None, None, cls, span)
        };
        if let Some(rid) = rid_opt {
            let reg = &mut state.mir.regions[rid.index()];
            reg.init = InitState::Init;
            reg.resource_family = family.to_tag();
        }

        // 4. Write typed handle (with process-stdout taint for `popen`) to `dest`.
        let Some(d) = call.dest else { return };
        let mut ret = match family {
            ResourceFamily::PipeFile => {
                let mut v = MirVal::tainted_str(
                    BIT_FILE_INPUT | BIT_IPC_NET,
                    ALL_INJECTION_HAZ,
                    Some(info.full_callee.clone()),
                    Some(span),
                );
                v.ty = MirType::Ptr { elem_bits: None };
                v.num.external = true;
                v.ptr = rid_opt.map(PtrVal::new);
                v
            }
            ResourceFamily::PosixFd => {
                let ty = MirType::Int {
                    bits: 32,
                    signed: true,
                };
                let mut v = MirVal::unknown(ty.clone());
                v.num = NumInterval::range(-1, i32::MAX as i128, ty, false);
                v.str_dom = StrDomain::numeric_clean();
                v.ptr = rid_opt.map(PtrVal::new);
                v
            }
            ResourceFamily::StdioFile | ResourceFamily::WinHandle => match rid_opt {
                Some(rid) => MirVal::from_ptr(PtrVal::new(rid), MirType::Ptr { elem_bits: None }),
                None => MirVal::unknown(MirType::Ptr { elem_bits: None }),
            },
        };
        ret.num.sym = Some(format!("local_{}", d.0));
        let _ = state
            .mir
            .write_place(&Place::Local(d), ret, span, self.module);
    }

    fn exec_os_resource_release(
        &mut self,
        leaf: &str,
        expected: ResourceFamily,
        call: &CallCtx<'_>,
        state: &mut ExecState,
    ) {
        let span = call.span;
        let target = call
            .arg_vals
            .first()
            .filter(|v| !v.definitely_null)
            .and_then(|v| v.ptr.as_ref())
            .and_then(|ptr| {
                let r = state.mir.regions.get(ptr.region.index())?;
                Some((
                    ptr.region,
                    ResourceFamily::from_tag(r.resource_family)?,
                    r.alloc_span,
                ))
            });
        if let Some((rid, actual, alloc_span)) = target {
            if actual != expected {
                self.faulted_regions.insert(rid);
                if state.mir.is_fault_feasible(&[])
                    && !self.is_infeasible_by_cross_module_const(state)
                {
                    let (kind_str, closer) = actual.labels();
                    self.verified_count += 1;
                    let mut trace = Vec::new();
                    if alloc_span != (0, 0) {
                        trace.push(MirTraceStep {
                            file_id: self.module.file_id,
                            span: alloc_span,
                            label: format!("acquired {kind_str} handle"),
                        });
                    }
                    trace.push(MirTraceStep {
                        file_id: self.module.file_id,
                        span,
                        label: format!("released via `{leaf}` (expected `{closer}`)"),
                    });
                    self.emit_finding(
                        RULE_RESOURCE_LEAK,
                        span,
                        format!(
                            "Mismatched OS resource release: {kind_str} passed to `{leaf}` instead of `{closer}`."
                        ),
                        format!("{kind_str} handle closed with incompatible `{leaf}`"),
                        true,
                        trace,
                    );
                } else {
                    self.refuted_count += 1;
                }
            } else if let Some(reg) = state.mir.regions.get_mut(rid.index()) {
                reg.life = RegionLife::Freed;
                reg.free_span = Some(span);
            }
        }
        if let Some(d) = call.dest {
            let mut ret = MirVal::unknown(MirType::Int {
                bits: 32,
                signed: true,
            });
            ret.str_dom = StrDomain::numeric_clean();
            let _ = state
                .mir
                .write_place(&Place::Local(d), ret, span, self.module);
        }
    }

    /// Checks on function exit that every unescaped live OS resource handle was released (`CWE-775`).
    pub(super) fn check_resource_leaks(&mut self, state: &ExecState, return_span: (u32, u32)) {
        if !matches!(self.module.language, "c" | "cpp")
            || !state
                .mir
                .regions
                .iter()
                .any(|r| r.resource_family != RES_NONE)
            || !state.mir.is_fault_feasible(&[])
            || self.is_infeasible_by_cross_module_const(state)
        {
            return;
        }
        for reg in &state.mir.regions {
            let Some(fam) = ResourceFamily::from_tag(reg.resource_family) else {
                continue;
            };
            if reg.life != RegionLife::Alive
                || state.escaped_regions.contains(&reg.id)
                || self.faulted_regions.contains(&reg.id)
                || reg.alloc_span == (0, 0)
                || is_failed_acquisition_on_path(reg.id, fam, state, self.module)
            {
                continue;
            }
            let (kind_str, closer) = fam.labels();
            let fid = self.module.file_id;
            self.emit_finding(
                RULE_RESOURCE_LEAK,
                return_span,
                format!("OS resource leak: {kind_str} is not released via `{closer}` before function exit."),
                format!("{kind_str} handle #{} acquired at {:?} leaks on return", reg.id.0, reg.alloc_span),
                true,
                vec![
                    MirTraceStep { file_id: fid, span: reg.alloc_span, label: format!("acquired {kind_str} handle") },
                    MirTraceStep { file_id: fid, span: return_span, label: format!("exits without calling `{closer}`") },
                ],
            );
            break;
        }
    }
}

fn is_std_stream_operand(op: &Operand, func: &MirFn, module: &MirModule) -> bool {
    let name = match op {
        Operand::Copy(Place::Global(g)) => module.globals.get(g.index()).map(|x| x.name.as_str()),
        Operand::Copy(Place::Local(l)) => func.locals.get(l.index()).map(|x| x.name.as_str()),
        _ => None,
    };
    matches!(name, Some("stdin" | "stdout" | "stderr"))
}

fn is_failed_acquisition_on_path(
    reg_id: RegionId,
    fam: ResourceFamily,
    state: &ExecState,
    module: &MirModule,
) -> bool {
    let ids: Vec<LocalId> = state
        .mir
        .locals
        .iter()
        .enumerate()
        .filter_map(|(i, lv)| {
            lv.ptr
                .as_ref()
                .is_some_and(|p| p.region == reg_id)
                .then_some(LocalId(i as u32))
        })
        .collect();
    if ids.is_empty() {
        return false;
    }
    let neg_fails = matches!(fam, ResourceFamily::PosixFd | ResourceFamily::WinHandle);
    let local_failed =
        ids.iter().any(|id| {
            state.mir.locals.get(id.index()).is_some_and(|lv| {
                lv.definitely_null || (neg_fails && lv.num.is_known && lv.num.hi < 0)
            })
        });
    if local_failed {
        return true;
    }
    state.mir.active_guards.iter().any(|g| match g {
        PredOrigin::NullCheck {
            place: Place::Local(id),
            is_not_null: false,
        } => ids.contains(id),
        PredOrigin::Cmp {
            op,
            lhs: Some(Place::Local(id)),
            rhs_const: Some(c),
            ..
        } if ids.contains(id) && neg_fails => {
            (*op == BinOp::Eq && *c < 0)
                || (*op == BinOp::Lt && *c <= 0)
                || (*op == BinOp::Le && *c < 0)
        }
        PredOrigin::Cmp {
            op: BinOp::Eq,
            lhs: Some(Place::Local(id)),
            rhs_place: Some(Place::Global(gid)),
            ..
        }
        | PredOrigin::Cmp {
            op: BinOp::Eq,
            lhs: Some(Place::Global(gid)),
            rhs_place: Some(Place::Local(id)),
            ..
        } if ids.contains(id) && fam == ResourceFamily::WinHandle => module
            .globals
            .get(gid.index())
            .is_some_and(|g| g.name == "INVALID_HANDLE_VALUE"),
        _ => false,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn resource_family_classification_and_tag_bijection() {
        for fam in [
            ResourceFamily::StdioFile,
            ResourceFamily::PipeFile,
            ResourceFamily::PosixFd,
            ResourceFamily::WinHandle,
        ] {
            assert_eq!(ResourceFamily::from_tag(fam.to_tag()), Some(fam));
        }
        assert_eq!(ResourceFamily::from_tag(RES_NONE), None);
        assert_eq!(classify_acquirer("fopen"), Some(ResourceFamily::StdioFile));
        assert_eq!(
            classify_acquirer("_wfopen"),
            Some(ResourceFamily::StdioFile)
        );
        assert_eq!(classify_acquirer("popen"), Some(ResourceFamily::PipeFile));
        assert_eq!(classify_acquirer("open"), Some(ResourceFamily::PosixFd));
        assert_eq!(
            classify_acquirer("createfilew"),
            Some(ResourceFamily::WinHandle)
        );
        assert_eq!(classify_releaser("fclose"), Some(ResourceFamily::StdioFile));
        assert_eq!(classify_releaser("_pclose"), Some(ResourceFamily::PipeFile));
        assert_eq!(classify_releaser("_close"), Some(ResourceFamily::PosixFd));
        assert_eq!(
            classify_releaser("closehandle"),
            Some(ResourceFamily::WinHandle)
        );
    }
}
