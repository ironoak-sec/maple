# AGENTS.md — Maple v3 Engineering Specification

This document is the authoritative specification for AI coding agents and contributors working on **Maple v3**.

## 1. Two Non-Negotiable Mechanical Hard Gates

1. **Hard Gate 1 — Lean-Style Concrete HIR Proof Kernel (`crates/maple-oracle`):**
   - `maple_core::Finding` requires a `VerifiedWitness`, minted **exclusively** by `maple_oracle::verify_proof(graph, &proof)`.
   - `maple-prover` may ONLY propose a concrete [`ProofObject`] `(entry, concrete_inputs, target_line, violation)`. It may NEVER pass pre-digested traces, templates, or arithmetic claims.
   - `maple-oracle` independently replays the **real program HIR** on concrete inputs using ONLY ISO/POSIX/W3C/SQL/Bash/HTML/RFC axioms, stepping into repo-defined helpers directly and halting immediately on unknown external branches/calls.
2. **Hard Gate 2 — Alpha-Equivalence & Zero-Framework-Name CI Lock (`crates/maple/tests/alpha_equivalence_test.rs`):**
   - **Zero third-party framework identifiers** (`django`, `flask`, `gin`, `axum`, `express`, `ZEND_ASSERT`, `HttpResponse`, `url_has_allowed_host_and_scheme`, `BaseCommand`, `CursorWrapper`, `responseText`, etc.) are permitted anywhere in `crates/maple-{core,graph,oracle,prover}/src/`.
   - **Alpha-Equivalence:** Every test case must produce identical findings when all non-stdlib identifiers are scrambled to `sym_0, sym_1, ...`.

## 2. Workspace Invariants

- **Zero third-party Cargo dependencies:** Depend only on Rust `std` and pinned `ironoak` / `ironoak-hir` / `ironoak-ir`.
- **`#![forbid(unsafe_code)]`** in `maple-core`, `maple-graph`, `maple-oracle`, `maple-prover`, and `maple` (only `crates/maple-nn` assembly FFI uses `unsafe`).
- **Zero `#[allow(...)]`** suppressions anywhere in `crates/`.
- **Zero hardcoded `/Users/` paths** anywhere in the repository.

## 3. Verification Commands

```sh
cargo fmt --all --check
cargo clippy --workspace --all-targets -- -D warnings
cargo test --workspace --profile ci
PYTHONPATH=tools/wsp python3 -m unittest discover -s tools/wsp -p 'test_*.py' -v
cargo build --release -p maple --bin maple
```
