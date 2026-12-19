# Maple v3 — Constructive Witness `(E, pi, x)` SAST Engine

> **Never report a bug unless you construct a machine-checkable witness `(E, pi, x)` — a real external entry point `E`, a feasible execution path `pi`, and a concrete input `x` that triggers an explicit violation in the target language's formal oracle `O_lang`.**

Maple v3 is a zero-dependency, Rust + pure-assembly SAST engine built on [Ironoak](https://github.com/ironoak-sec/ironoak). It abandons traditional over-approximating static rule lists (archived in branch [`archive/v2-overapprox`](https://github.com/ironoak-sec/maple/tree/archive/v2-overapprox)) in favor of **constructive proof verification** across the three semantic security primitives:

- **Primitive 1 — Dataflow + Grammar (`P1`)**: Untrusted input mutates a sink's formal grammar AST (verified by Ironoak's real assembly parsers for SQL, Bash, HTML, Python, JS), escapes algebraic path confinement, or mutates an RFC 3986 redirect origin.
- **Primitive 2 — Typestate / Temporal (`P2`)**: Concrete lifecycle trace violates a language's real memory/resource state machine (`UseAfterFree`, `DoubleFree`, `NullDeref`, `UninitRead`), gated strictly by `LangSpec`.
- **Primitive 3 — Value / Interval (`P3`)**: Concrete arithmetic or bounds operation triggers a violation in the target language's real numeric/indexing specification (`BufferOverflow`, `OutOfBoundsRead`, `SignedIntOverflow`, `DivisionByZero`), gated strictly by `LangSpec`.

*(Primitive 4 — static configuration posture / missing-header checks — is intentionally decoupled because posture absence is a policy check rather than an existential execution witness.)*

---

## Why Traditional SAST Regresses to Whack-a-Mole (and How Maple v3 Breaks Out)

```mermaid
flowchart LR
    subgraph V2["Traditional Over-Approximating SAST (Maple v2 / Classic Engines)"]
        direction TB
        S1["Source Code"] --> R1["Heuristic Rules + Coarse Taint"]
        R1 --> F1["Alert: 'May Be Vulnerable'"]
        F1 -->|"Real Repo FP Storm"| W1["Add Exception / Suppression Rule"]
        W1 -->|"Breaks Next Repo"| R1
    end

    subgraph V3["Maple v3: Constructive Witness (AlphaProof Principle)"]
        direction TB
        S2["Source Code"] --> G2["maple-graph (Ironoak CST -> HIR + Strict Entry E)"]
        G2 --> P2["maple-prover (Synthesize Candidate E, pi, x)"]
        P2 --> O2{"maple-oracle: O_lang(E, pi, x)"}
        O2 -->|"Refuted"| D2["Drop Silently (0 FPs)"]
        O2 -->|"Proven"| M2["Mint VerifiedWitness -> Finding"]
    end
```

In Maple v3, **unverified findings are unrepresentable at compile time**: `maple_core::Finding` requires a `VerifiedWitness`, whose sole minter (`OracleMint`) is owned exclusively by `maple-oracle`. Every future improvement to path search, interprocedural slicing, SMT solving, or pure-assembly neural policy guidance (`maple-nn`) can **only increase recall** — the formal oracle `O_lang` acts as a mathematical firewall against false positives.

---

## Live Verification Results (Django Production + Witness Suite)

Scanned directly against upstream `django/django/` (`930` production files, commit `75c3564`) alongside Maple v3's end-to-end Django + C constructive witness test suite:

| Engine / Architecture | Live `django/django/` (`930` files) | Django + C Witness Suite (`P1 + P2 + P3`) | Wall-Clock Time |
| :--- | :---: | :---: | :---: |
| Maple v2 (`e455994`, 18-crate over-approx) | `413` alerts (FP storm) | — | — |
| Maple v2 (`991b623`, 13-crate over-approx) | `181` alerts (FP storm) | — | — |
| **Maple v3 (Constructive Witness `(E, pi, x)`)** | **`0` findings** (`89` verified HTTP entries, `0` FPs) | **`12/12` TPs proven (`100%`), `0` FPs on all safe idioms** | **`2.20 s`** (`0 ms` proving) |

---

## Unified P1 / P2 / P3 Oracle Architecture

```mermaid
flowchart TD
    Code["Repository Source Files"] --> Ironoak["Ironoak Pure-Assembly CST Parsers (Parallel)"]
    Ironoak --> HIR["ironoak-hir (Universal Pure-Syntax HIR)"]
    HIR --> Entries["maple-graph: Strict Entry Discovery E"]
    Entries -->|"HTTP Routes / Views / C Boundaries"| Prover["maple-prover: Path & Input Synthesis"]

    Prover -->|"P1 Candidate: (E, pi, Template)"| O1["maple-oracle::p1\nIronoak SQL/Bash/HTML/Eval AST\nAlgebraic Path + RFC 3986 Origin"]
    Prover -->|"P2 Candidate: (E, pi, Trace)"| O2["maple-oracle::p2\nLangSpec Temporal State Machine\n(UAF / DoubleFree / NullDeref / Uninit)"]
    Prover -->|"P3 Candidate: (E, pi, Concrete Value)"| O3["maple-oracle::p3\nLangSpec Arith & Bounds Evaluator\n(BOF / OOB / IntOverflow / DivByZero)"]

    O1 -->|"OracleMint"| VW["VerifiedWitness (E, pi, x, Proof)"]
    O2 -->|"OracleMint"| VW
    O3 -->|"OracleMint"| VW
    VW --> Report["Finding / ScanReport (text | json)"]
```

---

## Workspace Layout (6 Clean Crates, Zero Third-Party Dependencies)

| Crate | Purpose | Safety |
| :--- | :--- | :--- |
| `crates/maple-core` | Domain types (`Primitive`, `LangSpec`, `EntryPoint`, `PathStep`, `WitnessInput`, `OracleProof`, sealed `OracleMint` → `VerifiedWitness`, `Finding`, `ScanReport`) | `#![forbid(unsafe_code)]` |
| `crates/maple-graph` | Parallel Ironoak CST → `ironoak-hir` lowering and strict external entry-point discovery `E` (HTTP routes/views vs. C boundaries; excludes CLI commands & internal drivers by default) | `#![forbid(unsafe_code)]` |
| `crates/maple-oracle` | Sole minter of `VerifiedWitness`: P1 Ironoak Differential AST / Algebraic Path / RFC 3986 Oracles, P2 `LangSpec` Typestate Machine, P3 `LangSpec` Arithmetic & Bounds Evaluator | `#![forbid(unsafe_code)]` |
| `crates/maple-prover` | Path-sensitive P1/P2/P3 candidate witness synthesizers with guard & post-if join reasoning and 1-hop helper inlining | `#![forbid(unsafe_code)]` |
| `crates/maple-nn` | Pure-assembly CPU transformer engine (`ARMv9 SME2 FMOPA` / `NEON SMMLA` / `x86_64 AVX2+FMA`) for future neural search-policy guidance (zero external deps) | Assembly FFI only |
| `crates/maple` | Public library facade, `maple` CLI binary, and end-to-end Django + C witness test suite | `#![forbid(unsafe_code)]` |

Supporting research tooling in `tools/wsp/` provides zero-gradient Weight-Space Programming (WSP) utilities for `maple-nn` (`.maplenn` Q4/Q8 serialization, SLERP/TIES/SVD fusion, nullspace orthogonalization).

---

## Quick Start

```sh
# Format, lint, and run all Rust + assembly + Django/C witness tests
cargo fmt --all --check
cargo clippy --workspace --all-targets -- -D warnings
cargo test --workspace --profile ci

# Run WSP unit tests
PYTHONPATH=tools/wsp python3 -m unittest discover -s tools/wsp -p 'test_*.py' -v

# Build release CLI and scan a repository
cargo build --release -p maple --bin maple
./target/release/maple scan /path/to/repo
./target/release/maple scan /path/to/repo --format json
```

See [docs/architecture.md](docs/architecture.md) for deep technical diagrams covering the constructive proof contract, `LangSpec` semantic gating, path-sensitive post-if join semantics, and how `maple-nn` will guide proof search without compromising soundness.
