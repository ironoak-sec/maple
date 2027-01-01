//! Layer A + Layer B + Layer C Dual-Approximation Epistemic WPDS Engine (Zero Execution!).
//!
//! - Dual-Approximation intervals `(I_under, I_over)` + $O(1)$ ascending/descending Hoare loops
//! - Correlated Guard Disjuncts (`S_guard`, `K <= 4`) preserving sequential correlated branches
//! - Mutual-exclusivity C `#ifdef/#else` arm branching
//! - Strict Closed-Function C `uninit_read` Gate
//! - Round 7 Host Language Type Contracts: Go `(T, error)` channel & Explicit Typed Nullables
//! - Layer B Epistemic Belief Ghost Lattice (`Ax1a`–`Ax6b`)
//! - Layer C 32-bit Dual-Alphabet CSMI (`M1`/`M2a`/`M2b`/`M3`/`M4+`) & Tier-1 Wire Oracles

mod call;
mod cond;
mod cpp_decl;
mod driver;
mod expr;
mod memory;
mod stmt;
mod types;

use std::collections::{BTreeMap, BTreeSet};

use ironoak_hir::HirFn;
use maple_core::{ContractArchive, GraphFile, HeaderTable};

use crate::contracts::FileImportMap;
use crate::domain::AbstractVal;
use crate::epistemic::RawFinding;
use crate::preproc::MacroTable;
use crate::summary::SummaryTable;

pub use driver::analyze_graph_file;
pub(crate) use driver::collect_written_and_addr_vars;
pub use expr::eval_expr;
pub(crate) use expr::eval_literal;
pub use stmt::exec_stmts;

pub(super) const MAX_EXPR_DEPTH: usize = 128;

thread_local! {
    pub(super) static WS_RET_DOMAINS: std::cell::RefCell<Option<(BTreeSet<String>, BTreeSet<String>)>> =
        const { std::cell::RefCell::new(None) };
}

pub(super) struct WsRetDomainsGuard;

impl Drop for WsRetDomainsGuard {
    fn drop(&mut self) {
        WS_RET_DOMAINS.with(|cell| {
            *cell.borrow_mut() = None;
        });
    }
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub(super) enum FreeKind {
    CFree,
    CppDeleteScalar,
    CppDeleteArray,
    SummaryFree,
}

pub struct AnalyzeContext<'a> {
    pub language: &'static str,
    pub graph_file: &'a GraphFile,
    pub macros: &'a MacroTable,
    pub headers: &'a HeaderTable,
    pub summaries: &'a SummaryTable,
    pub findings: &'a mut Vec<RawFinding>,
    pub return_vals: Option<&'a mut Vec<AbstractVal>>,
    pub emit_findings: bool,
    pub strict_oom: bool,
    pub in_top_level: bool,
    pub in_repr_or_str: bool,
    pub fn_name: &'a str,
    pub fmt_witnesses: &'a BTreeMap<String, usize>,
    pub file_fns: &'a BTreeMap<String, &'a HirFn>,
    pub external_imports: &'a BTreeSet<String>,
    pub import_map: Option<&'a FileImportMap>,
    pub contracts: Option<&'a ContractArchive>,
    pub expr_depth: usize,
}
