# AGENTS.md — Maple Engineering Specification

This document is the authoritative guide for AI coding agents and contributors working on **Maple**. Read every section **and [docs/experiment_log.md](docs/experiment_log.md)** before writing a single line of code.

---

## 1. Mission: What Maple Is Trying to Do

Every conventional SAST engine (Semgrep, CodeQL, SonarQube, Snyk, Checkmarx, Bandit, Gosec, etc.) runs on the same architecture: armies of humans maintaining tens of thousands of hand-written pattern, taint, source/sink/sanitizer, and framework/stdlib API dictionaries. Whenever code uses a new framework, custom wrapper, or unmodeled library, the engine either misses the bug (FN) or floods developers with noise (FP).

**Maple exists to build a fundamentally different security analysis primitive on top of [Ironoak](https://github.com/ironoak-sec/ironoak)** — detecting real bugs in Primitives 1–3 from **program structure and real execution semantics**, NOT from an API name dictionary:

> **The Constructive Witness Law:** Never claim a bug across Primitives 1–3 unless a machine-checkable witness $(E, \pi, x)$ — a real external entry point $E$, a feasible execution path $\pi$, and a concrete input $x$ — actually triggers an explicit violation in the target language's formal oracle.

- **Primitive 1 (Dataflow + Grammar):** Untrusted input structurally breaks out of a sub-language grammar (SQL, Bash, HTML, Code Eval) or escapes a formal boundary (algebraic path confinement, RFC 3986 origin).
- **Primitive 2 (Typestate / Temporal):** Concrete execution violates a resource/memory lifecycle (use-after-free, double-free, null dereference, uninitialized read).
- **Primitive 3 (Value / Bounds):** Concrete execution violates language-spec arithmetic or memory bounds (buffer overflow, out-of-bounds read, fixed-width signed integer overflow, division by zero).
- **Primitive 4 (Static Config Posture / Absence):** Intentionally decoupled from $(E, \pi, x)$ because missing-config/posture checks are not existential execution witnesses.

---

## 2. The Exact Failure Mode to Never Repeat ("Whack-a-Mole Drift")

AI agents working on SAST benchmarks repeatedly fall into the exact same trap: seeing low recall (e.g., `1%–3%`) or a few benchmark false positives, then optimizing for a short-term benchmark score jump by adding API/function name checks. **We have already fallen into BOTH levels of this trap, proved they fail, and reverted them. Do not repeat either one.**

### Level 1 — Framework & Rule Whack-a-Mole *(Archived in `archive/v2-overapprox`)*
- Adding framework names (`django`, `flask`, `spring`, `express`, `gin`, `laravel`, `rails`, `HttpServletRequest`, `BaseCommand`, `CursorWrapper`, `url_has_allowed_host_and_scheme`, etc.), route method tables, request field lists, or heuristic taint rules.
- **Why it fails:** Every real codebase uses different wrappers and idioms; rules explode into thousands of FPs on real repos (`4,801` on `php-src`, `413` on `django`) and break completely under identifier renaming.

### Level 2 — Stdlib-Shim Whack-a-Mole *(Reverted in `3fca140`)*
- Banning framework names in the analyzer, carving out an exempted "spec/axioms" file (`axioms.rs`), and then **walking straight through that loophole** to hand-emulate 14 languages' standard libraries inside `kernel.rs` one benchmark miss at a time (`HashMap`, `ArrayList`, `StringBuilder`, `unquote_plus`, `htmlspecialchars`, `shlex.quote`, `os.path.join`, `os.path.basename`, `strip`/`trim`/`substring`/`replace`, `FileInputStream`, `PrintWriter`, `Runtime.exec`, `ProcessBuilder`, `fgets`, `scanf`, `getenv`, `$_GET`, `preg_match`, `String.equals`, etc.).
- **Why it is STILL whack-a-mole:** There are 50,000+ stdlib methods across 14+ languages. Hand-coding them into Rust as benchmark misses appear is the exact same endless API-dictionary treadmill moved one layer down.

### Hard Behavioral Rule for All Agents
- **NEVER** optimize for "make the benchmark score go up on the next run" by adding API, framework, library, or stdlib names to Maple.
- **NEVER** disguise an API list as "language-spec axioms" or "structural heuristics."
- If a real bug or benchmark case fails because an external function's body is missing, **report that limitation honestly** instead of sneaking a shim into Rust.

---

## 3. The Fundamental Mathematical Boundary (And the Only 3 Honest Paths)

When a source file calls an external function `f(x)` whose implementation is NOT present in the analyzed source (`urllib.parse.unquote_plus`, `HashMap.put`, `html.escape`, `preg_match`, `request.cookies.get`, `fgets`), **there is zero information in that file's AST about what `f` does.**

No pure static trick on isolated files can magically infer the semantics of an unseen opaque function without turning into a dictionary. Therefore, under a strict zero-whack-a-mole discipline, there are **only three honest architectures**:

1. **Isolated-Source Core *(Current Clean Baseline — `3fca140`)*:**
   - Purely analyzes what is actually visible in the scanned repository: language operators, C memory/pointer cell-store semantics, fixed-array/allocation bounds, arithmetic, control flow, same-file and cross-file repo function/method calls, and Ironoak sub-language grammar checks on concrete strings (SQL/HTML/Bash/Eval) + RFC 9110 `Location` / RFC 3986 origin / algebraic path confinement.
   - **Honest property:** Near-zero false positives, zero API dictionaries, and permanently bounded recall whenever data passes through opaque external libraries. Do NOT fake higher recall here by adding shims.

2. **Closed-World Source Execution *(Parse Real Stdlib & Dependency Source in Ironoak)*:**
   - Stop treating language standard libraries (`urllib/parse.py`, `html/__init__.py`, `posixpath.py`, Go `std`, Rust `std`, JDK `src.zip`) and installed packages (`django`, `flask`, `laravel`, etc.) as opaque magic names.
   - Parse and lower their **actual source code** with Ironoak into HIR (precompiled/cached once) so the Concrete Kernel executes the **real implementation** instead of hand-written shims.
   - Only irreducible OS/hardware boundaries that have no userland source body (`malloc`/`free`/`exit`/syscalls/sub-language grammars) remain in the core.

3. **Real Sandboxed Runtime Execution *(Concolic / Micro-Execution)*:**
   - Stop emulating 14 programming languages in Rust altogether.
   - Use Ironoak + the prover to discover entries $E$ and synthesize concrete witness candidates $x$, then verify $(E, x)$ inside a **sandboxed real language runtime** (`clang` + ASan/UBSan, `python3`, `java`, `php`, `node`, `go`) where the real compiler/VM, real stdlib, and real dependencies execute with **zero emulator drift and zero API shims**.
   - **Trade-off:** Requires a runnable/buildable environment for the target language rather than raw incomplete snippets.

Before building new capabilities beyond the clean baseline, align explicitly with the user on which of these architectures is being pursued.

---

## 4. Two Non-Negotiable Mechanical Hard Gates

Both gates are enforced automatically by `cargo test`. **Weakening, bypassing, or carving exceptions into either gate is strictly forbidden.**

1. **Hard Gate 1 — Lean-Style Concrete HIR Proof Kernel (`crates/maple-oracle`):**
   - `maple_core::Finding` requires a `VerifiedWitness`, which can ONLY be constructed via the sealed `OracleMint` inside `maple_oracle::verify_proof(graph, &proof)`.
   - `maple-prover` is untrusted: it may ONLY propose a concrete `ProofObject` `(entry, concrete_inputs, target_line, violation)`. It may NEVER pass pre-digested traces, templates, or claims.
   - `maple-oracle` throws away prover beliefs and independently replays the **real program HIR** on concrete inputs, stepping directly into repo-defined functions and OOP methods and **halting & rejecting immediately on any `Unknown` branch condition or unmodeled call**.

2. **Hard Gate 2 — Zero-Loophole Ironoak AST Self-Audit & Auto-Alpha-Equivalence (`crates/maple/tests/alpha_equivalence_test.rs`):**
   - **Zero exempted files.** Ironoak's own Rust parser (`Language::rust()` → `ironoak_hir::lower_to_hir`) audits **all four analyzer crates** (`maple-core`, `maple-graph`, `maple-oracle`, `maple-prover`):
     - **0** ad-hoc identifier string literals allowed in `match` / `matches!` / `==` / `!=` / `contains` / `starts_with` / `ends_with` / `eq_ignore_ascii_case` anywhere in `maple-graph`, `maple-oracle`, or `maple-prover`.
     - **Strict hard ceiling of `<= 20` total identifier literals in `crates/maple-core/src/axioms.rs`** (closing the `axioms.rs` loophole permanently).
   - **NEVER** raise `MAX_AXIOM_LITERALS`, **NEVER** add API/stdlib/framework names to `INFRA_STRINGS`, and **NEVER** exempt any file from the audit.
   - **Ironoak CST Auto-Alpha-Equivalence:** Ironoak's real CST parsers automatically scramble every non-core identifier in multi-file Python & C tests to `sym_0, sym_1, ...` and assert 100% identical findings.

---

## 5. Repository Map & Workspace Invariants

| Path | Role |
| :--- | :--- |
| `crates/maple-core/` | Core types (`ConcreteVal`, `ProofObject`, sealed `OracleMint` → `VerifiedWitness`, `Finding`, `ScanReport`), formatters, and tiny irreducible `axioms.rs` (`<= 20` literals) |
| `crates/maple-graph/` | Ironoak CST + `ironoak-hir` + `ironoak-ir::WorkspaceIr` whole-repo graph, cross-file fn/class/method resolution, C `#ifdef/#else` branch model, purely structural entry discovery |
| `crates/maple-oracle/` | **Hard Gate 1:** Concrete cell-store HIR Proof Kernel (`kernel.rs`) and Ironoak assembly sub-language / boundary oracles (`p1.rs`) |
| `crates/maple-prover/` | Untrusted `ProofObject` candidate generator (no `OracleMint`) |
| `crates/maple/` | Top-level library facade, CLI (`maple scan`), and **Hard Gate 2** test suite (`tests/alpha_equivalence_test.rs`, `tests/django_witness_test.rs`) |
| `crates/maple-nn/` | Pure-assembly ARMv9 SME2 / x86 AVX2 neural inference kernels (preserved research module; only crate permitted to use `unsafe` for assembly FFI) |
| `tools/wsp/` | Weight-Space Programming (WSP) Python toolkit & unit tests |

### Hard Workspace Invariants
- **Zero third-party Cargo dependencies:** Depend only on Rust `std` and pinned `ironoak` / `ironoak-hir` / `ironoak-ir` commits.
- **Upstream compiler/parser fixes belong in Ironoak:** Never duplicate grammar parsing, type classification (`ironoak_hir::classify_type`), or parallel runtime workarounds inside Maple — fix them upstream in `ironoak-sec/ironoak` and pin the commit.
- **`#![forbid(unsafe_code)]`** in `maple-core`, `maple-graph`, `maple-oracle`, `maple-prover`, and `maple` (only `crates/maple-nn` assembly FFI uses `unsafe`).
- **Zero `#[allow(...)]`** suppressions anywhere in `crates/`.
- **Zero hardcoded `/Users/` paths** anywhere in the repository.
- **Never modify benchmark repositories** (e.g. `ironoak-sast-bench`) or Ironoak's frozen `dataset/` baselines.

---

## 6. Verification Commands

```sh
cargo fmt --all --check
cargo clippy --workspace --all-targets -- -D warnings
cargo test --workspace --profile ci
PYTHONPATH=tools/wsp python3 -m unittest discover -s tools/wsp -p 'test_*.py' -v
cargo build --release -p maple --bin maple
```
