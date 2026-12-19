# Maple — Constructive Witness `(E, π, x)` SAST Engine

> **Unified Constructive Witness Law:** Never report a vulnerability across Primitives 1–3 unless there exists a machine-checkable witness $(E, \pi, x)$ — a structural external entry point $E$, a feasible execution path $\pi$, and a concrete input $x$ — such that executing the program's transition semantics $\llbracket P \rrbracket(E, \pi, x)$ reaches a state $\sigma$ that violates a formal safety invariant $\Phi(\sigma)$.

Maple is a zero-dependency Rust + pure-assembly security analysis engine built on [Ironoak](https://github.com/ironoak-sec/ironoak) (`ironoak`, `ironoak-hir`, `ironoak-ir`). Rather than maintaining endless framework or standard-library rule dictionaries (archived in [`archive/v2-overapprox`](https://github.com/ironoak-sec/maple/tree/archive/v2-overapprox)), Maple grounds detection in **program structure, host-language operational semantics, and formal oracles**, locked down by **two mechanical hard gates**.

See [AGENTS.md](AGENTS.md), [docs/experiment_log.md](docs/experiment_log.md), and [.agents/rules/](.agents/rules/) for the full engineering specification, anti-whack-a-mole rules, and experiment history.

![Maple Constructive Witness Law and Primitives 1-4](docs/constructive_witness_infographic.svg)

---

## Unified Theory: Primitives 1–3 (and Primitive 4)

All three execution primitives are instances of **one single theorem** ($\llbracket P \rrbracket(E, \pi, x) \models \neg \Phi$), differing only in which projection of machine state $\sigma$ the safety invariant $\Phi$ checks — and whether $\Phi$ is **host-language intrinsic** or crosses an **external call boundary**:

| Primitive | State Projection in $\sigma$ | Formal Safety Invariant $\Phi(\sigma)$ | Failure Condition ($\neg \Phi$) | Theory Status Today |
| :--- | :--- | :--- | :--- | :--- |
| **P3 — Value / Domain / Bounds** | Numeric values, buffer extents, pointer nullability (`HirType` + `LanguageSemantics`) | Every operator stays inside its host-language domain | $i \notin [0, N)$ (OOB), $y = 0$ (div/mod 0), `*null`, fixed-width overflow / truncation | **100% Host-Language Intrinsic** — closed inside repo semantics; zero API dictionaries needed. |
| **P2 — Typestate / Lifecycle** | Per-resource automaton $(r \mapsto q)$ across paths and scope exits | Every op is a legal transition $\delta(q, \text{op}) \neq \bot$; every exit ends in an accepting state | UAF (`Free → Use`), double-free / double-delete, uninit read, stack-pointer escape, asymmetric missing cleanup on an exit path | **Intrinsic Half Closed** via HIR `Goto`/`Label`/`Defer`/`ScopedResource`/`Delete` + asymmetric path invariants; extrinsic protocol pairs depend on external contracts. |
| **P1 — Dataflow + Grammar Breakout** | Concrete string/byte buffer $S$ reaching a guest grammar evaluator $G$ | Attacker input $x$ preserves the guest grammar's AST shape | $\text{Shape}(G(S(x_{\text{attack}}))) \neq \text{Shape}(G(S(\text{"benign"})))$ (SQL, HTML, Bash, Path, URI, HTTP header) | **Grammar Oracle Closed** (via Ironoak SQL/HTML/Bash parsers); **External Call Boundary Open** (`CallTarget::External` sanitizer vs. sink semantics hit the alpha-equivalence wall on isolated files). |
| **P4 — Static Config Posture** | Declarative config / IaC / absence properties | Structural posture invariants | Missing TLS/auth/CSP flags, insecure defaults | **Intentionally Decoupled** from $(E, \pi, x)$ — absence properties are not existential execution witnesses. |

### The Repository Boundary Split (`Internal` vs. `External`)
- **Inside the repository (`CallTarget::Internal` + host language):** The unified $(E, \pi, x)$ theory is complete and actionable today for **P3** and **Intrinsic P2** on top of Ironoak's hardened compiler-frontend contract (`ironoak-hir` + `ironoak-ir::WorkspaceIr`).
- **Across the external boundary (`CallTarget::External`):** In an isolated source file, alpha-renaming `htmlspecialchars → f` and `trim → f` yields identical ASTs/HIRs. Maple refuses to fake P1 recall with framework or stdlib shims; instead, the post-HIR pipeline preserves a clean `CallTarget::External` seam while external-boundary semantics are designed from first principles.

---

## Two Non-Negotiable Mechanical Hard Gates

1. **Hard Gate 1 — Lean-Style Concrete HIR Proof Kernel (`crates/maple-oracle`):**
   - `Finding` requires a `VerifiedWitness`, which can only be minted by the sealed `OracleMint` inside `maple_oracle::verify_proof`.
   - `maple-prover` is untrusted: it proposes only concrete `ProofObject`s `(entry, concrete_inputs, target_line, violation)`.
   - `maple-oracle` independently replays the **real program HIR** on concrete inputs, stepping directly into repo-defined helpers and OOP methods, and **immediately halts & rejects on any `Unknown` branch or opaque external call**.
2. **Hard Gate 2 — Zero-Loophole Ironoak AST Self-Audit & Alpha-Equivalence (`crates/maple/tests/alpha_equivalence_test.rs`):**
   - **Zero exempted files:** Ironoak's own Rust parser audits all four analyzer crates (`maple-core`, `maple-graph`, `maple-oracle`, `maple-prover`), enforcing **0** ad-hoc identifier string matches outside `axioms.rs` and **`MAX_AXIOM_LITERALS <= 20`** inside `axioms.rs` — blocking both **Level 1 (framework/rule)** and **Level 2 (stdlib-shim)** whack-a-mole.
   - **Ironoak CST Auto-Alpha-Equivalence:** Scrambles non-core identifiers in multi-file tests to `sym_0, sym_1, ...` and asserts **100% identical verdicts**.

---

## Architecture (Post-HIR Pipeline + Hard Gates)

```mermaid
flowchart TB
    Code["Repository Source\n(Ironoak CST -> ironoak-hir + ironoak-ir::WorkspaceIr)"]

    subgraph Frontend["Compiler-Frontend Substrate (Ironoak)"]
        HIR["ironoak-hir (15 procedural modes)\nHirType + LanguageSemantics + HirVisibility\nGoto/Label, Defer, ScopedResource, Delete, SizeOf, Slice, Range, HirParamMode"]
        WS["ironoak-ir::WorkspaceIr\nImportTarget::Internal / External\nCallTarget::Internal / Ambiguous / External + resolved_callers_by_sym"]
    end

    subgraph PostHIR["Post-HIR Analysis & Untrusted Search Layer (Zero Whack-a-Mole)"]
        CFG["Normalized Post-HIR CFG (Next Step)\n• Explicit Basic Blocks, Goto/Label, LIFO Defer & ScopedResource exit edges\n• Structural Entry Discovery E (public/exported/extern, 0 internal callers)\n• Explicit Internal vs. External Call Seam (P1 external boundary parked cleanly)"]
        Prover["maple-prover\nBackward Fault-Driven Witness Search (P3 + Intrinsic P2)\nProposes ONLY concrete ProofObjects: (entry, inputs, target_line, violation)"]
        CFG --> Prover
    end

    subgraph Gate1["HARD GATE 1: Lean-Style Proof Kernel (maple-oracle)"]
        Kernel["Concrete HIR Interpreter\nReplays REAL HIR from scratch on concrete x\n• Cell-store memory (&var / *p), real control flow & repo calls\n• Unknown branch or CallTarget::External -> HALT (Rejected)"]
        SubOracle["Formal Oracles Φ:\nP3: Domain / Bounds / Overflow / Null / Div0 (HirType + LanguageSemantics)\nP2: UAF / DoubleFree / DoubleDelete / Uninit / Asymmetric Cleanup\nP1: Ironoak SQL/Bash/HTML Differential AST + Path + RFC 3986"]
        Kernel --> SubOracle
        SubOracle -->|"Verified"| Mint["OracleMint -> VerifiedWitness -> Finding"]
        SubOracle -->|"Refuted / Halted"| Drop["Refuted (0 FPs)"]
    end

    subgraph Gate2["HARD GATE 2: Zero-Loophole CI Lock"]
        Alpha["Ironoak AST Self-Audit (0 exempted files, MAX_AXIOM_LITERALS <= 20)\n+ CST Auto-Alpha-Equivalence (sym_0..sym_N)"]
    end

    Code --> HIR
    Code --> WS
    HIR --> CFG
    WS --> CFG
    HIR --> Kernel
    Prover -->|"ProofObject"| Kernel
    Gate2 -.->|"Blocks L1 & L2 whack-a-mole"| PostHIR
    Gate2 -.->|"Blocks L1 & L2 whack-a-mole"| Gate1
```

---

## Workspace Layout (5 Crates, Zero Third-Party Dependencies, 100% Safe Rust)

| Crate | Purpose | Safety |
| :--- | :--- | :--- |
| `crates/maple-core` | `Primitive`, `ConcreteVal`, `ProofObject`, sealed `OracleMint` → `VerifiedWitness`, `Finding`, `ScanReport`, and minimal `axioms.rs` (`<= 20` literals) | `#![forbid(unsafe_code)]` |
| `crates/maple-graph` | Thin Ironoak loader (`ironoak-hir` + `ironoak-ir::WorkspaceIr` adapter), structural entry discovery, C `#ifdef` partitioning *(being consolidated onto Ironoak's native `WorkspaceIr` + Normalized Post-HIR CFG)* | `#![forbid(unsafe_code)]` |
| `crates/maple-oracle` | **Hard Gate 1:** Lean-style Concrete cell-store HIR Proof Kernel (`verify_proof`) + Ironoak Differential AST / Path / RFC 3986 oracles | `#![forbid(unsafe_code)]` |
| `crates/maple-prover` | Untrusted `ProofObject` candidate generator (cannot mint findings) | `#![forbid(unsafe_code)]` |
| `crates/maple` | Public facade, `maple` CLI, Django/C witness tests, and **Hard Gate 2** (`alpha_equivalence_test.rs`) | `#![forbid(unsafe_code)]` |

---

## Quick Start

```sh
cargo fmt --all --check
cargo clippy --workspace --all-targets -- -D warnings
cargo test --workspace --profile ci
cargo build --release -p maple --bin maple
./target/release/maple scan /path/to/repo
```
