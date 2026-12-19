# AGENTS.md — Maple v3 Engineering Specification

This document is the authoritative specification for AI coding agents and contributors working on **Maple v3**.

## 1. Core Law: Constructive Witness `(E, pi, x)`

Maple v3 enforces one non-negotiable invariant across **Primitives 1, 2, and 3**:

> **Never report a finding unless a machine-checkable constructive witness `(E, pi, x)` — a real external entry point `E`, a feasible path `pi`, and a concrete input `x` — triggers a verified violation in `maple-oracle` (`O_lang`).**

### Hard Architectural Rules
1. **Unrepresentable Unverified Findings:** `maple_core::Finding` requires a `VerifiedWitness`, which can ONLY be minted via `OracleMint` inside `crates/maple-oracle`. Never bypass `maple-oracle` or add heuristic "unverified finding" constructors.
2. **Zero Whack-a-Mole Rules:** Never patch a false positive or benchmark case by hardcoding repository names, benchmark identifiers, or ad-hoc suppression lists. Fix root semantic causes in:
   - `maple-graph` (entry-point trust boundaries `E`)
   - `maple-prover` (path sensitivity, guard/join logic, interprocedural slicing, constraint synthesis)
   - `maple-oracle` (formal language-spec oracles `O_lang` and `LangSpec`)
3. **Zero Third-Party Dependencies:** The entire workspace depends only on Rust `std` and `ironoak` / `ironoak-hir` (pinned by exact git commit).
4. **Memory Safety & Hygiene:**
   - `#![forbid(unsafe_code)]` in `maple-core`, `maple-graph`, `maple-oracle`, `maple-prover`, and `maple` (only `crates/maple-nn` assembly FFI uses `unsafe`).
   - **Zero `#[allow(...)]`** suppressions anywhere in `crates/`.
   - **Zero hardcoded `/Users/` paths** anywhere in the repository.
5. **Primitive 4 Decoupling:** Keep static posture / configuration-absence rules out of the constructive witness prover; Primitive 4 is a separate policy-check problem, not an existential witness problem.

## 2. Workspace Crates

- `crates/maple-core` — Domain types (`Primitive`, `LangSpec`, `EntryPoint`, `PathStep`, `WitnessInput`, `OracleProof`, sealed `OracleMint` → `VerifiedWitness`, `Finding`, `ScanReport`, `format_text`, `format_json`).
- `crates/maple-graph` — Parallel Ironoak CST parsing → `ironoak-hir` lowering and strict entry-point discovery `E`.
- `crates/maple-oracle` — Formal verifiers `O_lang` (P1 Ironoak Differential AST / Algebraic Path / RFC 3986 Origin, P2 `LangSpec` Typestate State Machine, P3 `LangSpec` Arithmetic & Bounds Evaluator).
- `crates/maple-prover` — Constructive P1/P2/P3 candidate witness synthesizers with path-sensitive guard & post-if join semantics.
- `crates/maple-nn` — Pure-assembly CPU transformer inference engine (`ARMv9 SME2 FMOPA` / `NEON SMMLA` / `x86_64 AVX2+FMA`), reserved strictly for search-policy guidance (never direct alert emission).
- `crates/maple` — Public library facade, `maple` CLI, and end-to-end Django + C witness test suite.
- `tools/wsp` — Zero-gradient Weight-Space Programming (WSP) utilities for `maple-nn`.

## 3. Verification Commands

```sh
cargo fmt --all --check
cargo clippy --workspace --all-targets -- -D warnings
cargo test --workspace --profile ci
PYTHONPATH=tools/wsp python3 -m unittest discover -s tools/wsp -p 'test_*.py' -v
cargo build --release -p maple --bin maple
```

All commands must pass with zero warnings before committing.
