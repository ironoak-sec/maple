# Maple v3 — Lean-Style Constructive Witness `(E, pi, x)` SAST Engine

> **Never report a bug unless an untrusted prover proposes a concrete `ProofObject = (entry, concrete_inputs, target_line, violation)` and an immutable Concrete HIR Proof Kernel independently replays the real program HIR from scratch and observes the violation.**

Maple v3 is a zero-dependency Rust + pure-assembly SAST engine built on [Ironoak](https://github.com/ironoak-sec/ironoak) (`ironoak`, `ironoak-hir`, `ironoak-ir`). It replaces over-approximating static rule lists (archived in [`archive/v2-overapprox`](https://github.com/ironoak-sec/maple/tree/archive/v2-overapprox)) with **two mechanical hard gates** inspired by Lean/AlphaProof:

1. **Hard Gate 1 — Concrete HIR Proof Kernel (`crates/maple-oracle`):**
   - Never trusts the prover's reasoning or pre-digested summaries.
   - Independently replays the **real program HIR** on concrete inputs (`x_benign` vs `x_attack` for P1; concrete inputs / `alloc#k -> NULL` for P2/P3) using only ISO/POSIX/W3C/SQL/Bash/HTML/RFC axioms.
   - Steps directly into repo-defined helpers and validators (e.g., URL guards, query builders).
   - Unknown external calls or unmodeled branch conditions immediately **HALT and reject the proof** (zero guessing).
2. **Hard Gate 2 — Alpha-Equivalence & Zero-Framework-Name Audit (`crates/maple/tests/alpha_equivalence_test.rs`):**
   - Mechanically forbids third-party framework identifiers (`django`, `flask`, `gin`, `axum`, `express`, `ZEND_ASSERT`, `HttpResponse`, `url_has_allowed_host_and_scheme`, etc.) across all analyzer source files.
   - Scrambles every non-stdlib identifier in test programs to `sym_0, sym_1, ...` and asserts **identical verdicts** — making framework whack-a-mole impossible to merge.

---

## Architecture (Hard Gate 1 + Hard Gate 2)

```mermaid
flowchart TB
    Code["Repository Source\n(Ironoak CST -> ironoak-hir + ironoak-ir::WorkspaceIr)"]

    subgraph Untrusted["Untrusted Search Layer (Zero Framework Names)"]
        Graph["maple-graph\nStructural Entry Discovery via WorkspaceIr\n(External callbacks, exports, uncalled roots, W3C DOM)"]
        Prover["maple-prover\nProposes ONLY concrete ProofObjects:\n(entry, inputs, attack_inputs, fail_alloc, target_line)"]
        Graph --> Prover
    end

    subgraph Gate1["HARD GATE 1: Lean-Style Proof Kernel (maple-oracle)"]
        Kernel["Concrete HIR Interpreter\nReplays REAL HIR from scratch on concrete x\n• Evaluates real if / loop / switch / try / casts / #ifdef\n• Executes repo-defined helpers & validators directly\n• Unknown branch/call -> HALT (Proof Rejected)"]
        SubOracle["Formal Axioms:\nP1: Ironoak SQL/Bash/HTML/Eval AST + Path + RFC 3986\nP2: Concrete Heap/Null/UAF/DoubleFree under LangSpec\nP3: Concrete Bounds/i32 Overflow/Div0 under LangSpec"]
        Kernel --> SubOracle
        SubOracle -->|"Pass"| Mint["OracleMint -> VerifiedWitness -> Finding"]
        SubOracle -->|"Fail / Halted"| Drop["Refuted (0 FPs)"]
    end

    subgraph Gate2["HARD GATE 2: Anti-Cheating CI Lock"]
        Alpha["Alpha-Equivalence Test (sym_0..sym_N)\n+ Zero-Framework-Name Source Audit"]
    end

    Code --> Graph
    Code --> Kernel
    Prover -->|"ProofObject"| Kernel
    Gate2 -.->|"Enforces 0 whack-a-mole"| Untrusted
    Gate2 -.->|"Enforces 0 whack-a-mole"| Gate1
```

---

## Live 5-Repo Production Stress Test (3,822 Files, 4 Languages, 0 Framework Names)

Every scan below ran with **zero framework names** in the analyzer, replaying **`121,094` concrete `ProofObject`s** through Hard Gate 1 in **`250 ms`** total proving time (`99.980%` refuted):

| Production Repo | Language | Files | Candidates Replayed | Refuted by Kernel | Findings | Wall-Clock (Proving) |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: |
| **`django/django/`** | Python | `931` | `45,135` | `45,132` (`99.993%`) | **`3`** *(down from `413` in v2!)* | `2.07 s` (`62 ms`) |
| **`gin-gonic/gin`** | Go | `99` | `2,698` | `2,698` (`100%`) | **`0`** | `0.34 s` (`2 ms`) |
| **`tokio-rs/axum`** | Rust | `316` | `6,896` | `6,896` (`100%`) | **`0`** | `0.35 s` (`12 ms`) |
| **`ironoak` (`/crates`)** | Rust | `92` | `28,385` | `28,384` (`99.996%`) | **`1`** (`extension.rs` `sys::open`) | `0.61 s` (`34 ms`) |
| **`php/php-src` (`8.5.12`)** | C + HTML/JS | `2,384` | `37,980` | `37,960` (`99.947%`) | **`20`** *(down **240×** from `4,801`; `0` uninit FPs!)* | `14.51 s` (`140 ms`) |

---

## Workspace Layout (6 Crates, Zero Third-Party Dependencies)

| Crate | Purpose | Safety |
| :--- | :--- | :--- |
| `crates/maple-core` | `Primitive`, `LangSpec`, `ConcreteVal`, `ProofObject`, sealed `OracleMint` → `VerifiedWitness`, `Finding`, `ScanReport` | `#![forbid(unsafe_code)]` |
| `crates/maple-graph` | Parallel Ironoak CST → `ironoak-hir` + `ironoak-ir::WorkspaceIr` structural entry discovery (zero framework names) + C `#ifdef` branch partitioning + HTML `<script>` extraction | `#![forbid(unsafe_code)]` |
| `crates/maple-oracle` | **Hard Gate 1:** Lean-style Concrete HIR Proof Kernel (`verify_proof`) + Ironoak Differential AST / Path / RFC 3986 oracles | `#![forbid(unsafe_code)]` |
| `crates/maple-prover` | Untrusted `ProofObject` candidate generator (cannot mint findings) | `#![forbid(unsafe_code)]` |
| `crates/maple-nn` | Pure-assembly CPU transformer engine (`ARMv9 SME2 FMOPA` / `NEON SMMLA` / `x86_64 AVX2+FMA`) for future search-policy guidance | Assembly FFI only |
| `crates/maple` | Public facade, `maple` CLI, Django/C witness tests, and **Hard Gate 2** (`alpha_equivalence_test.rs`) | `#![forbid(unsafe_code)]` |

---

## Quick Start

```sh
cargo fmt --all --check
cargo clippy --workspace --all-targets -- -D warnings
cargo test --workspace --profile ci
PYTHONPATH=tools/wsp python3 -m unittest discover -s tools/wsp -p 'test_*.py' -v
cargo build --release -p maple --bin maple
./target/release/maple scan /path/to/repo
```
