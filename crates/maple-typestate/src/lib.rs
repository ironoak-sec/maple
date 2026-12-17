//! **Primitive 2 (Typestate)** — Memory/resource lifecycle, return-value obligations,
//! and protocol state machines:
//! - Heap/stack/object region lifecycle, allocator/deallocator matching, and memory faults (`lifecycle`)
//! - ISO C / POSIX / Win32 return-value sentinel & non-null argument obligation lattice (`obligations`)
//! - Security protocol typestate automata (XML/XXE, CSRF, Cookie, TLS, Auth, OS resource families) (`protocols`)

#![forbid(unsafe_code)]

pub mod lifecycle;
pub mod obligations;
pub mod protocols;

pub use lifecycle::{
    DeallocKind, InitState, MAX_ALT_REGIONS, MAX_CONCRETE_ELEMS, MAX_REGIONS, MemFault, PtrVal,
    RES_NONE, RES_PIPE_FILE, RES_POSIX_FD, RES_STDIO_FILE, RES_WIN_HANDLE, RegionId, RegionLife,
};
pub use obligations::{
    RULE_WRONG_RETURN_CHECK, SentinelKind, classify_fallible_c_call, flip_cmp,
    non_null_c_arg_indices, wrong_sentinel_reason,
};
