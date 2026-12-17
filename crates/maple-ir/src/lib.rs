//! Unified polyglot CFG/SSA/Memory Intermediate Representation (`ir`) and
//! Ironoak HIR-to-MIR lowering (`lower`).

#![forbid(unsafe_code)]

pub mod ir;
pub mod lower;

pub use ir::{
    AllocKind, BasicBlock, BlockId, Callee, FnId, GlobalId, LocalId, MirFn, MirGlobal, MirInst,
    MirInstKind, MirLocal, MirModule, MirTerm, MirType, Operand, Place, Rvalue,
};
pub use lower::lower_hir_to_mir;
