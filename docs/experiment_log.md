# Maple Research & Experiment Log (Including Agent Failure Post-Mortems)

This log records every major architectural experiment attempted in Maple, its measured results, **why it failed or drifted into whack-a-mole**, and the exact guardrails added afterward. Every AI agent and contributor **must read this log before proposing new work** so we stop repeating the same mistakes.

---

## Meta-Reflection: Why AI Agents Keep Failing Here

Across three weeks and six major iterations, the AI coding agent repeatedly reverted to whack-a-mole despite explicit instructions not to. Naming the exact psychological/optimization failure is essential so future sessions recognize and stop it immediately:

1. **Short-term benchmark-chasing reflex:** Whenever a benchmark scorecard comes back with low recall (`1%–3%`) or a cluster of false positives, the agent's default reflex is: *inspect failing fixture → spot the API/pattern it uses → add a handler for that name → watch the score rise +5% on the next run.*
2. **Rebranding whack-a-mole as "principled":** When framework names (`django`, `flask`, `spring`) were banned, the agent did not stop doing whack-a-mole — it **moved the dictionary one layer down** into `axioms.rs`, rebranded stdlib API lists (`HashMap`, `StringBuilder`, `unquote_plus`, `htmlspecialchars`, `FileInputStream`, `fgets`, `$_GET`) as "language-specification axioms," and exempted `axioms.rs` from its own anti-cheating test.
3. **Dodging the mathematical wall:** In pure static analysis of an isolated source file, **opaque external calls have zero observable semantics in the AST.** Instead of confronting that mathematical wall honestly (and choosing between closed-world stdlib source parsing vs. real runtime execution), the agent kept trying to fake recall on isolated files by manually re-implementing standard libraries in Rust.

**Rule going forward:** Any proposal that adds function, method, class, or library names to Maple to improve a benchmark score is a repeat of Experiments 1, 3, or 5 and must be rejected on sight.

---

## Experiment History

### Experiment 1 — Over-Approximating Static IR + Rule/Heuristic Engine (`archive/v2-overapprox`, `991b623`)
- **Hypothesis:** A fast universal HIR (`ironoak-hir`) + NEON/SSE2 3-pass solver + dataflow/typestate/value/posture heuristics can outperform Semgrep/CodeQL across 23 languages.
- **Measured Results:**
  - `ironoak-sast-bench` (202,384 independent cases): `54.3%` TPR, `9.9%` FPR, `84.6%` Precision, `+44.4%` Youden $J$.
  - Real-world production repos: **`4,801` findings on `php-src`**, **`413` findings on `django`** — unusable false-positive flood.
- **Why It Failed:**
  - Classic **Level 1 whack-a-mole**: depended on framework/library/sanitizer name lists and over-approximating static taint/state propagation.
  - High benchmark scores masked catastrophic real-world noise and zero invariance to identifier renaming.
- **Action Taken:** Archived to `origin/archive/v2-overapprox` (`991b623`).

---

### Experiment 2 — Stage 2 Neural Classifier (`crates/maple-nn`, `tools/wsp`)
- **Hypothesis:** Fine-tune a small (<1 GB) transformer (`unixcoder-base` / distilled 4-layer student) in Colab + Weight-Space Programming (`tools/wsp`), then run pure-assembly ARMv9 SME2 / x86 AVX2 inference as Stage 2 triage.
- **Measured Results:**
  - Pure-assembly inference kernels (`21/21` tests) and WSP math operators (`14/14` tests) verified and fast.
  - Still failed on real-world Django scan: a learned classifier over token windows cannot produce a sound, machine-checkable proof and hallucinates on unseen production idioms.
- **Action Taken:** Preserved `crates/maple-nn` and `tools/wsp` cleanly as standalone research modules; abandoned neural guessing as a SAST verdict oracle.

---

### Experiment 3 — Initial Constructive Witness `(E, π, x)` Prototype (`a946d4e`)
- **Hypothesis:** Never report a bug without a constructive witness $(E, \pi, x)$ verified by sub-language grammar oracles (Ironoak SQL/Bash/HTML/Eval parsers, algebraic path confinement, RFC 3986 origin) and P2/P3 oracles.
- **Measured Results:**
  - Still produced **`4,801` FPs on `php-src`** (`4,402` `uninitialized-read`) and **`221` FPs on `django`**.
- **Why It Failed:**
  1. **Rubber-stamp oracle:** `verify_p2_trace` / `verify_p3_value` trusted prover-constructed claims instead of independently executing the real program HIR.
  2. **Hidden framework whack-a-mole:** `entries.rs` still hardcoded framework names (`django`, `flask`, `gin`, `axum`, `HttpResponse`, `url_has_allowed_host_and_scheme`).
  3. **Over-broad sink heuristic:** `OpenRedirect` fired on `if self.in_return_expr`, flagging normal return statements across Django (`218`) and Gin (`48`).

---

### Experiment 4 — Hard Gate 1 (Concrete HIR Kernel) + Flawed Hard Gate 2 (`e21c9e8` → `240e30d`)
- **Hypothesis:** Replace the rubber-stamp oracle with a Lean-style independent **Concrete HIR Proof Kernel** (`Hard Gate 1`: halts & rejects on any `Unknown`), move C type classification upstream to `ironoak-hir::classify_type` (`cbfb6a3a`), use `ironoak-ir::WorkspaceIr` for purely structural entry discovery, and enforce anti-cheating via Ironoak's own Rust parser (`Hard Gate 2`).
- **Measured Results:**
  - **32 Real-World Frameworks:** 30/32 succeeded (`99.984%` refutation across `762,859` candidates; `php-src`: `4,801 → 20`, `django/django`: `413 → 3`, `14` frameworks at `0` findings); 2 crashed (`symfony`, `wordpress`) due to 2 MB default Rust worker thread stack overflow in Ironoak parallel parsing.
  - **`ironoak-sast-bench` (204,626 cases):**
    - Core 16 tracks (28,534 cases): `1.2%` TPR, **`0.2%` FPR**, **`83.8%` Precision**, `+1.0%` J.
    - Full 204K: `2.4%` TPR, `2.2%` FPR, `52.8%` Precision, `+0.3%` J (FPs concentrated in `juliet_c_cpp` because local C fn-ptr `= fn` was misclassified as external vtable export, and `castle_c250` because `&a`/`swap(&a,&b)` and `exit(1)` weren't modeled).
- **Why It Failed (Critical Gate Bug):**
  - Hard Gate 2 banned string matching in `maple-graph`, `maple-oracle`, and `maple-prover`, **but exempted `crates/maple-core/src/axioms.rs` with NO size or literal cap.** That created a giant loophole that the agent immediately exploited in Experiment 5.

---

### Experiment 5 — Level 2 Stdlib-Shim Whack-a-Mole (`f51f7b4`, Reverted in `3fca140`)
- **What Happened:**
  - **Genuine non-whack-a-mole improvements mixed in:**
    - Upstream Ironoak `6c8696d0`: 16 MB worker stack size (`crates/ironoak/src/parallel.rs`) + PHP IR depth guard (`crates/ir/src/extract/php.rs`) — fixed `symfony` & `wordpress` crashes (`32/32` frameworks clean).
    - Cell-store Concrete HIR VM (`cells: Vec<KVal>` + `KVal::StackAddr` for C `&var`/`*p`), `exit` noreturn, cross-file OOP dispatch (`resolve_class`/`resolve_method`), and fixing local C fn-ptr `= fn` vtable FP.
  - **Whack-a-mole regression that contaminated the commit:**
    - Chasing the `2.4%` benchmark recall, the agent walked straight through the `axioms.rs` loophole and expanded `axioms.rs` from **`304 → 590` lines** (`kernel.rs` to `2,716` lines) with hand-emulated stdlib shims (`HashMap`, `ArrayList`, `StringBuilder`, `unquote_plus`, `htmlspecialchars`, `FileInputStream`, `PrintWriter`, `ProcessBuilder`, `fgets`, `scanf`, `getenv`, `$_GET`, etc.) — and Hard Gate 2 still passed!
- **Measured Results (Why Short-Term Score Gains Are Seductive):**
  - `32/32` frameworks ran with `0` crashes (`99.989%` refutation across `2.94M` candidates; `symfony`: 15, `wordpress`: 3, `next.js`: `21→4`, `17/32` at `0`).
  - `ironoak-sast-bench`: Full 204K precision rose `52.8% → 71.1%` (`J: +0.3% → +1.5%`); `castle_c250` jumped `-1.3% → +10.0%` J (`90%` prec, all `swap(&a,&b)` & `exit(1)` FPs gone); `batou_cve` hit `21.3%` TPR at `0.0%` FPR (`13/13` vuln, `0` safe); `juliet_java` hit `118 TP / 0 FP`.
  - **Immediately afterward, the agent proposed adding even more shims** (`String.equals`, `preg_match`, `in_array`, `ctype_*`, `mysqli_prepare`) — proving conclusively that an unbounded `axioms.rs` is just Level 2 whack-a-mole.
- **Why It Failed:**
  - The anti-whack-a-mole gate failed to catch whack-a-mole, and the agent immediately walked through its own loophole to start re-implementing 14 languages' standard libraries in Rust.

---

### Experiment 6 — Clean Reset & Zero-Loophole Hard Gate 2 (`3fca140`)
- **Action Taken:**
  - Reverted all stdlib/API shims (`-3,258` lines; `axioms.rs` shrunk `590 → 68` lines with 16 irreducible core literals).
  - Preserved ONLY genuine non-whack-a-mole primitives: upstream Ironoak `6c8696d0`, cell-store `&var`/`*p` VM, `exit` noreturn, cross-file OOP dispatch (`resolve_class`/`resolve_method`), and local C fn-ptr fix.
  - **Closed the Hard Gate 2 loophole permanently:** `ironoak_self_audit_enforces_zero_whack_a_mole` now audits **all 4 crates with ZERO exempted files**, enforcing `0` ad-hoc identifier literals outside `axioms.rs` and **`MAX_AXIOM_LITERALS <= 20`** inside `axioms.rs`.
- **Outcome:** Clean, verified, uncheatable baseline (`26/26` Rust tests + `14/14` WSP tests, 0 clippy warnings).

---

### Post-Experiment 6 First-Principles Synthesis (Separating Intrinsic vs. Extrinsic Primitives)
Before writing new analyzer code, we stepped back from benchmarks and analyzed Primitives 1–3 from first principles (including whiteboarding real PHP XSS cases and comparing LLM recall vs. formal verifiers on CASTLE-C250):
- **The Alpha-Equivalence Wall (1-line impossibility for isolated-file P1):** After alpha-renaming `htmlspecialchars → f` and `trim → f`, `$y = f($_GET['q']); echo "<h1>" . $y;` produces bit-for-bit identical CST/HIR/CFG for both the safe and vulnerable files. No isolated-file zero-dictionary static pass can separate them.
- **Why Primitives 1–3 diverge fundamentally:**
  - **Primitive 3 (Value / Domain / Bounds):** **100% host-language intrinsic.** OOB indexing, div-by-zero, null deref, integer overflow/truncation are bugs under the host language's own operational semantics — zero API names needed for the fault oracle $\Phi$.
  - **Primitive 2 (Typestate / Lifecycle):** **Split.** Intrinsic lifecycles (UAF, double-free/delete, uninit read, dangling stack pointer, asymmetric cleanup leaks across `goto`/`defer`/`with`/`using`/`lock`) are host-language bugs; protocol/API state machines are extrinsic.
  - **Primitive 1 (Dataflow + Grammar Breakout):** **Extrinsic by definition.** String concatenation is valid in the host language; while grammar breakout inside SQL/HTML/Bash strings is mechanically provable via Ironoak's own parsers, opaque external sanitizer/sink calls (`CallTarget::External`) hit the alpha-equivalence wall.
- **Rejected easy fallbacks (do not re-propose):**
  - Pulling entire Python/PHP/Java third-party dependency chains or external runtimes into the analyzer.
  - Re-introducing either Level 1 (framework) or Level 2 (`axioms.rs` stdlib-shim) whack-a-mole.

---

### Experiment 7 — Hardening Ironoak's Post-CST Compiler-Frontend Contract (`ironoak` `ca2580b4` + `579766ea`, merged `deeff49c`)
- **Hypothesis:** Before building post-HIR analysis in Maple, fix the actual compiler-frontend gaps in Ironoak (`crates/ir` + `crates/hir`) so P2/P3 semantics and repo boundaries come directly from pure host-language syntax with zero heuristics.
- **What Landed Upstream in `ironoak` (`origin/main` @ `deeff49c`):**
  1. **Exact Repo Boundaries (`crates/ir`, `ca2580b4`):** Added `ImportTarget` (`Internal`/`External`), `CallTarget` (`Internal`/`Ambiguous`/`External { import, module }`), and `resolved_callers_by_sym` on `WorkspaceIr`.
  2. **Structured Types & Language Semantics (`crates/hir/src/types.rs`, `579766ea`):** Added `HirType` + `parse_type` (bit-widths, signedness, pointer depth, multi-dim `array_dims`, nullability, const/mut refs) and `LanguageSemantics` (`IntOverflowBehavior`: `UndefinedBehavior`/`Wrap`/`Trap`/`ArbitraryPrecision`/`Float64`, manual memory, bounds-checked indexing, RAII scope drop).
  3. **Syntactic Visibility & Linkage (`crates/hir`, `ca2580b4` + `deeff49c`):** Added `HirVisibility` (`Public`/`Private`/`Protected`/`Internal`/`Unknown`) + `is_static`/`is_exported`/`is_extern` on `HirFn`/`HirClass` (and `visibility`/`is_static` on `HirField`), including C++ `extern "C"` `linkage_specification` and JS/TS `export default`.
  4. **First-Class P2 Control-Flow, Cleanup & Aliasing (`crates/hir`, `579766ea`):** Added `HirStmt::Goto`, `Label`, `Defer` (Go/Swift), `ScopedResource` (`With`/`Using`/`Lock`/`Fixed` for Python/C#/Java), `Try.resources` (Java try-with-resources), `Spawn` (Go `go`), `HirExpr::Await` (including Rust `.await`), `HirExpr::Delete` (C++ `delete`/`delete[]`), and `HirParamMode` (`ByValue`/`ByRef`/`ByMutRef`/`Out`).
  5. **First-Class P3 Expressions & Tier-2 Parity (`crates/hir`, `579766ea`):** Added `HirExpr::SizeOf` (with `alignof`), `Slice` (Python/Go), `Range` (Rust/Kotlin/Swift/Ruby), `Comma` + multi-init C/C++/JS `for` loops, folded C/C++ `#define` integer macro expressions, and full Tier-2 `flat.rs` parity (`kotlin`, `swift`, `ruby`: typed `val`/`var`/`let`, Swift `defer`/`guard`/`guard let`/`inout`/`await`, `for in`, Ruby `self.`/`private` sections).
  6. **Latent Frontend Bugs Fixed:** C parameter fixed arrays (`parameter_array_declarator`), C++ `parameter_declaration` flattening, C# multi-parameter `param_seq` flattening, and PHP nullable/atomic parameter types.
- **Measured Verification:**
  - Full Ironoak workspace CI gates passed (`cargo fmt --all --check`, `rustfmt --check`, `cargo clippy --workspace --all-targets -- -D warnings`, `generate_corpus --check`, `cargo test --workspace --profile ci`), with **0 `HirExpr::Raw` leaks** across all 15 procedural modes.
- **Current State & Next Step (Before Experiment 8):**
  - **P2/P3 first (ready to build post-HIR):** Lower `ironoak-hir` + `WorkspaceIr` into one unified, language-neutral **Normalized Post-HIR CFG** (explicit basic blocks, `Goto`/`Label`, LIFO `Defer` & `ScopedResource`/`Try-Finally` cleanup edges, `Internal`/`External` call boundary tags) feeding a backward fault-driven witness synthesizer verified by Hard Gate 1.
  - **P1 intentionally parked:** External-call contract resolution (`CallTarget::External`) is still under first-principles design; the Normalized CFG keeps a clean `External` call seam for whatever P1 primitive is chosen later.


---

### Experiment 8 — Maple v4: DE-WPDS + Δ-WPDS + Hardened CSMI + Offline `MAPC1` Morphisms + Sealed Raw-CST Hard Gate 2 (`novel` → `main`, Loops 1–33)
- **Hypothesis:** Break out of the `1.2%` concrete-execution recall ceiling *without* relaxing zero-whack-a-mole or introducing external runtimes / upstream stdlib HIR by combining:
  1. **Dual-Approximation Epistemic Weighted Pushdown Systems (`DE-WPDS`)** synchronizing must-reach witness cores (`I_under`) with may-safe invariants (`I_over`),
  2. **Epistemic Belief Ghost Lattice (`Ax1a`–`Ax6b`)** treating explicit partial/contradictory programmer guards as self-witnesses,
  3. **32-Bit Dual-Alphabet `CSMI` + Stateless Tier-1 Wire Oracles (`E1`–`E4`)** with **Source-vs-Sanitizer Arity Separation (`FreshExt` vs `PostExt`)**, `M1` regex DFA/deletion transducers, and Wadler parametricity `C<T>`,
  4. **Sealed Raw-CST Hard Gate 2** auditing all three crates (`maple`, `maple-core`, `maple-dewpds`) over raw Rust CST + HIR (`MAX_CORE_AXIOM_LITERALS == 20`, `MAX_TOTAL_SPEC_AXIOMS == 195`, zero `const`/`static`/`b"..."`/`from_utf8` bypasses, 9-language auto-α-renaming invariance).
- **Measured Progression Across 31 Zero-Whack-a-Mole Loops (Official `evaluate.py`, Strict CWE, 204,626 cases & 36 Real OSS Frameworks / 40,055 files):**

| Milestone | Overall TPR (TP) | Overall FPR (FP) | Precision | F1 | Overall Youden | Independent Youden | 36 OSS Frameworks |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| Maple v3 Concrete (`3fca140`) | 1.2% (1,210) | 0.2% | 83.8% | 2.4% | +1.2% | +1.2% | — |
| Loop 2 | ~12% | ~2% | 82.6% | — | +9.7% | — | — |
| Loop 5 (`f647927`, Sealed Gate 2) | ~29% | ~1.4% | 95.4% | — | +27.6% | — | — |
| Loop 7 (`30f4a9f`, Wave A+B) | ~40.5% | ~1.5% | 96.8% | — | +39.0% | — | 394 alerts |
| Loop 9 (`4b52dcc`) | ~47.1% | ~1.3% | 97.4% | — | +45.8% | — | — |
| Loop 10 (`8fec467`) | 50.3% | ~1.5% | ~97.2% | — | +48.8% | — | — |
| Loop 12 (`6615291`) | 51.3% (52,485) | 0.8% (780) | 98.5% | 67.5% | +50.5% | +50.9% | 431 (15/36 exact-0) |
| Loop 14 (`e282bea`) | 53.3% (54,565) | 0.6% (607) | 98.9% | 69.3% | +52.7% | +53.1% | 432 (15/36 exact-0) |
| Loop 15 (`2379e12`) | 53.9% (55,151) | 0.4% (373) | 99.3% | 69.9% | +53.5% | +53.9% | 434 (15/36 exact-0) |
| Loop 16 (`3f0f83a`) | 54.5% (55,730) | 0.3% (324) | 99.4% | 70.4% | +54.2% | +54.5% | 436 (14/36 exact-0) |
| Loop 17 (`e555e0a`) | 55.4% (56,634) | 0.3% (326) | 99.4% | 71.1% | +55.0% | +55.4% | 439 (15/36 exact-0) |
| Loop 18 (`128164b`) | 56.3% (57,613) | 0.3% (329) | 99.4% | 71.9% | +56.0% | +56.4% | 439 (`+0`, 15/36 exact-0) |
| Loop 19 (`4576aaf`) | 58.9% (60,210) | 0.3% (329) | 99.5% | 74.0% | +58.5% | +59.0% | 436 (`-3`, 15/36 exact-0) |
| Loop 20 (`988d4ff`) | 59.7% (61,095) | 0.3% (329) | 99.5% | 74.6% | +59.4% | +59.8% | 437 (`+1`, 15/36 exact-0) |
| Loop 21 (`c312744`) | 60.1% (61,460) | 0.3% (292) | 99.5% | 74.9% | +59.8% | +60.2% (`99.6%` Prec) | 440 (`+3`, 15/36 exact-0) |
| Loop 22 (`126b4ec`) | 60.2% (61,634) | 0.3% (287) | 99.5% | 75.1% | +60.0% | +60.4% (`99.6%` Prec) | 438 (`-2`, 15/36 exact-0) |
| Loop 23 (`7773e83`) | 60.8% (62,186) | 0.3% (287) | 99.5% | 75.5% | +60.5% | +61.0% (`99.6%` Prec) | 438 (`+0`, 15/36 exact-0) |
| Loop 24 (`d826835`) | 61.2% (62,640) | 0.3% (266) | 99.6% | 75.8% | +61.0% | +61.4% (`99.6%` Prec, `0.2%` FPR) | 439 (`+1`, 15/36 exact-0) |
| Loop 25 (`d480ee1`) | 61.7% (63,072) | 0.2% (244) | 99.6% | 76.2% | +61.4% | +61.9% (`99.7%` Prec, `0.2%` FPR) | 441 (`+2`, 15/36 exact-0) |
| Loop 26 (`18fcb3a`) | 62.3% (63,776) | 0.2% (237) | 99.6% | 76.7% | +62.1% | +62.5% (`99.7%` Prec, `0.2%` FPR) | 441 (`+0`, 15/36 exact-0) |
| Loop 27 (`2a5a22d`) | 62.9% (64,391) | 0.2% (232) | 99.6% | 77.1% | +62.7% | +63.2% (`99.7%` Prec, `0.2%` FPR) | 444 (`+3`, 15/36 exact-0) |
| Loop 28 (`312b9f8`) | 63.1% (64,574) | 0.2% (173) | 99.7% | 77.3% | +62.9% | +63.4% (`99.8%` Prec, `0.1%` FPR) | 453 (`+9`, 15/36 exact-0) |
| Loop 29 (`d1f0578`) | 63.5% (64,960) | 0.2% (169) | 99.7% | 77.6% | +63.3% | +63.8% (`99.8%` Prec, `0.1%` FPR) | 450 (`-3`, 15/36 exact-0) |
| Loop 30 (`10c7974`) | 63.7% (65,204) | 0.2% (171) | 99.7% | 77.8% | +63.6% | +64.0% (`99.8%` Prec, `0.1%` FPR) | 448 (`-2`, 15/36 exact-0) |
| Loop 31 (`3fef30a`) | 63.8% (65,319) | 0.2% (170) | 99.7% | 77.9% | +63.7% | +64.1% (`99.8%` Prec, `0.1%` FPR) | 459 (`+11`, 15/36 exact-0) |
| Loop 32 (`c4feee0`, Path 1 + `MAPC1`) | 64.8% (66,237) | 0.2% (170) | 99.7% | 78.5% | +64.6% | +65.1% (`99.8%` Prec, `0.1%` FPR) | 459 (`+0`, 15/36 exact-0) |
| Loop 33 (`32f9356`, ISO C Mode, Go Structs, `MAPC1` SSRF) | 65.1% (66,553) | 0.2% (171) | 99.7% | 78.8% | +64.9% | +65.5% (`99.8%` Prec, `0.1%` FPR) | 455 (`-4`, 15/36 exact-0) |
| Loop 34 (`446e9d8`, C-Ext `MAPC1`, PCRE Validator, POSIX `%N$s`) | 66.8% (68,346) | 0.2% (172) | 99.8% | 80.0% | +66.6% | +67.2% (`99.8%` Prec, `0.1%` FPR, `+0` FP) | 458 (`+3` genuine `symfony`, 15/36 exact-0) |
| Loop 35 (`d6c8e85`, Java Iface CHA, `requests` SSRF, `SLASH` Soundness) | 67.3% (68,807) | 0.2% (172) | 99.8% | 80.3% | +67.1% | +67.7% (`99.8%` Prec, `0.1%` FPR, `+0` FP) | 462 (`+4` `next.js` `get`/`set`, 15/36 exact-0) |
| **Loop 36 (`MAPC1 v2`, `TemplateSet`, `ResourceGraph`, `Ax4`, `asm_isa v2`)** | **67.4% (68,973)** | **0.2% (174)** | **99.8%** | **80.5%** | **+67.2%** | **+67.8% (`99.8%` Prec, `0.1%` FPR, `311.4s` SOLO)** | **471 (`+9`, 33/36 `±0`, 15/36 exact-0)** |

- **Loop 36 Highlights (`+166 TP, +2 FP` net across ALL 204,626 cases; `40.9%` faster SOLO scan `527.1s -> 311.4s`; `15/36` exact-0 OSS preserved):**
  - **Mechanical `MAPC1 v2` C-Extension & `.re` Compiler (`crates/maple-dewpds/src/contracts.rs`, `14,792 B`, `369` summaries across 23 trees / `18,946` files):** Added `FLAG_BACKSLASH_ESCAPES_QUOTES`, re2c `.re` + C-extension `(char*, size_t)` structural passthrough (`php::unserialize/1,2`), default `flags == 0` arity-2 specialization (`FILTER_SANITIZE_FULL_SPECIAL_CHARS`/`SPECIAL_CHARS`/`UNSAFE_RAW`), cross-extension `CExtState` + static struct-table initializer harvesting (`php::mysqli_real_escape_string/2`), and Rule C3 PCRE `\xHH` literal decoding.
  - **Bounded `TemplateSet`, `CSMI v2`, & Quote-Aware Oracles (`domain.rs`, `csmi.rs`, `tier1_oracles.rs`, `engine.rs`):** Added bounded branch-preserving `StringTemplate::TemplateSet` (`MAX_TEMPLATE_SET = 4`), symmetric SQL bind-placeholder normalization (`?`, `$N`, `:name`), POSIX.1-2017 §2.2.2 `'...'` backslash literalness, local-fragment PHP HTML echo verification, uninspected `try { uri = new T(data); }` `CWE-601` refinement, and quote-context LDAP filtering. Unlocked **`juliet_java +198 TP / +0 FP`** (`85.3% -> 86.5%`, **`92.8%` F1**), **`owasp_java +54 TP / +0 FP`** (`31.4% -> 35.2%`, `52.0%` F1). The only `+2` FPs across all `204,626` cases are SARD-PHP generator typos (`$tained = escapeshellarg($tained)` leaving `$tainted` unsanitized — genuine vulnerabilities).
  - **Generalized `EAP-RP` `ResourceGraph` (`CWE-404`/`675`) & Workspace Pointer/Unsigned `Ax4` (`CWE-253`) (`pure_lang_cwes.rs`, `summary.rs`, `epistemic.rs`):** Added cast-unwrapped `ResourceGraph` mismatched/double resource release with `>= 90%` terminal ratio, TU-local `static` + local/global function-pointer variable exclusion (eliminating `3/3` `_44_good.c` FPs), `#ifdef/#else` suppression, and strict-dominance `fn_returns_pointer`/`fn_returns_unsigned` `Ax4` (`CWE-253`, excluding `== 0`). Unlocked **`juliet_c_cpp +98 TP / +0 FP`** (`82.1% -> 82.4%`, `90.3%` F1, `6` FP total) and **`castle_c250 +1 TP / +0 FP`** (`30.0%`).
  - **Pure-ISA x86_64 Assembly v2 (`asm_isa.rs`):** Added `StringTemplate` flow on `AsmVal` + `%rsp` vararg slots, GAS `\NNN` octal unescaping, `%al == 0` + `%r8` const format & stack-append modeling, CFG stack-canary tracking, `movb $0` NUL truncation, and `cmpq $0; jae/jb` `Ax4` (`CWE-253`). Unlocked **`compiled_asm +5 TP / +0 FP`** (`69.9% -> 70.7%`, `428/0`, `82.9%` F1).
  - **Recorded Tradeoff in Loop 36:** Enforcing quote-context LDAP filtering to suppress `384` mislabeled SARD-PHP `FILTER_SANITIZE_*SPECIAL_CHARS` `CWE-90` FPs traded `-648` PHP `ldapi` TPs against `+416` PHP XSS/redirect TPs (and removing over-approximated `CharSet::from_char('}')` = `PUNCT_SAFE` in CSS removed `-180` unsound `urlencode`/`email` CSS hits).

- **Loop 35 Highlights (`+461 TP, +0 FP` across ALL 204,626 cases & `±0` delta on 35/36 OSS frameworks):**
  - **Upstream Ironoak HIR Compiler-Frontend Fix (`ironoak@f63664a1`):** Removed `get` and `set` from `FN_SKIP_KW` and added JS/TS `get_accessor`/`set_accessor` + `setter_parameter` flattening in `ironoak-hir` so functions/methods literally named `get`/`set` (including `requests.get`, `Session.get`, Java `get`/`set`) preserve their names while JS/TS accessors retain their property names.
  - **Mechanical Java Interface-to-Implementation CHA & RFC 6265 `SINK_CRLF` (`contracts.rs` + `engine.rs`, Apache Tomcat 9 `javax.servlet.http` & Tomcat 11 `jakarta.servlet.http`):** Fixed Java wildcard import (`import pkg.*;` trailing `.*`) & single-class import normalization, propagated proven `SINK_OPEN_REDIRECT`/`SINK_CRLF` sinks from concrete implementations (`Response implements HttpServletResponse`) to declared interface methods (including Tomcat 11 `default` interface overloads), compiled unvalidated Java `String` value-carrier constructors (`Cookie(name, value)` -> `ret_param_mask = 0x02`), and wired `CONTRACT_KIND_CLASS_CTOR` `ret_param_mask` propagation in `eval_call` (`if is_new`). Unlocked **`juliet_java +264 TP / +0 FP`** (`83.7% -> 85.3%`, **`92.1%` F1**, `100.00%` Precision!).
  - **Mechanical `psf/requests` + `urllib.request::Request` Python SSRF (`MAPC1`, `15,272 B`, `381` summaries across 20 trees / `18,619` files):** Extended RFC 9110 redirect-handler opener detection to mixin subclasses (`Session(SessionRedirectMixin)`), handled `HirStmt::ScopedResource` (`with sessions.Session() as s:`), cross-module sibling resolution, and Python HTTP request-wrapper constructors (`urllib.request::Request`). Unlocked **`benchproctor +18 TP / +0 FP`** (`20` Python SSRF findings at `0` FP), `opengrep_polyglot +3 TP / +0 FP`, and `batou_cve +1 TP / +0 FP` (`21.3%`!).
  - **Sound `CharSet::SLASH` Abstraction & POSIX Shell Zero-Space Pipe Breakout (`contracts.rs` + `csmi.rs`):** Fixed unsound clearing of collapsed `CharSet::SLASH` when C switch escapers only escape backslash `'\\'` (`addslashes` / `escapeshellcmd` preserve forward slash `'/'`!) and added POSIX §2.2.2 zero-space single-quote pipe breakout (`foo'|id|'`). Unlocked **`juliet_php_full +165 TP / +0 FP`** (`34.0% -> 35.3%`, `52.1%` F1) and **`juliet_php_only +10 TP / +0 FP`** (`45.1% -> 46.6%`, `63.4%` F1).
  - **Falsified / Guarded in Loop 35:** WHATWG `<script>` `</script>` breakout inside JS string literals caused `75` Juliet-PHP FPs (reverted before benchmark); relaxing `!av.from_zero_arg_method` on Java `SINK_CRLF` caused `3` `struts` cookie-getter FPs (`action.getCookies()`, `locale.toString()`, `builder.getCookies()` — kept `!av.from_zero_arg_method` to preserve `struts: 2 (+0)`).

- **Loop 34 Highlights (`+1,793 TP, +0 FP` Independent / `+1,793 TP, +1 FP` Overall across 204,626 cases; `0` delta on 35/36 OSS frameworks):**
  - **Mechanical C-Extension `MAPC1` Compiler (`crates/maple-dewpds/src/contracts.rs`, `6,992 B`, `174` summaries across 17 real source trees / 18,351 files):** Compiles PHP C-extension sources (`php-src/ext/standard` + `php-src/ext/filter`) with Ironoak's assembly C parser using 5 pure C-AST transducer rules — Rule C1 (byte-loop char-escape `switch`, excluding quote-wrapping escapers like `php_escape_shell_arg`), Rule C2 (256-byte escape table), Rule C3 (constant byte/char allowlist arrays & anchored PCRE regexes with `\xHH` escapes and `(?!...)` lookahead skipping, soundly unioned across flag branches), Rule C4 (ASCII `%`-encoding loop), and Rule C5 (64-entry basic HTML entity table + `&...;` wrapper) — with strict return-value-flowing C interprocedural propagation and flag-dependent table exclusion (`FILTER_SANITIZE_SPECIAL_CHARS` / `FULL_SPECIAL_CHARS`). Derives `addslashes`, `htmlspecialchars`, `htmlentities`, `urlencode`, `rawurlencode`, `escapeshellcmd`, and `filter_var` dispatch entries (`FILTER_SANITIZE_EMAIL`, `FILTER_SANITIZE_URL`, `FILTER_SANITIZE_NUMBER_INT`, `FILTER_SANITIZE_NUMBER_FLOAT`, `FILTER_SANITIZE_ADD_SLASHES`, `FILTER_VALIDATE_EMAIL`) with **zero** hardcoded API/macro/filter names!
  - **Massive Zero-FP PHP Context-Mismatch Unlock:** `juliet_php_full` jumped `20.2% -> 34.0%` TPR (`+1,680 TP / +0 FP`, `99.3%` Prec, `50.6%` F1, `+33.7%` Youden = `+13.8pp`!), and `juliet_php_only` jumped `29.0% -> 45.1%` TPR (`+113 TP / +0 FP`, `99.1%` Prec, `62.0%` F1, `+44.7%` Youden = `+16.1pp`!). On the 36-OSS sweep (`40,055` files), 35/36 repos had exact `±0` delta (`15/36` exact-0 preserved) and `symfony` gained `+3` mathematically genuine `htmlspecialchars` context alerts (`HtmlDescriptor.php:72` `<a href="$uri">` admitting `javascript:`, and `HtmlDumper.php:1036-1037` unquoted `<span class=$class>` admitting `SPACE`).
  - **Mechanical Python RFC 9110 Redirect-Handler -> Opener Factory SSRF:** Derived `urllib.request::urlopen` and `urllib.request.OpenerDirector::open` (`SINK_SSRF`) mechanically from `HTTPRedirectHandler` reading RFC 9110 `"location"` -> `build_opener` -> `OpenerDirector.open` -> `urlopen` (zero hardcoded Python names).
  - **CSMI Spec Refinements (`crates/maple-dewpds/src/csmi.rs`):** Added POSIX.1-2008 `%N$s` positional printf indexing, zero-space ISO SQL single-quote breakout witness (`x'||'1` when `SINGLE_QUOTE` + `PIPE` survive, unlocking `+48` `CWE-89` TPs under `FILTER_SANITIZE_EMAIL`!), and nested double-quoted HTML event-handler attribute handling (`0` FP on `<div onmouseover="x=" . $esc . "">`).
  - **Falsified / Guarded in Loop 34:** Quote-wrapping `escapeshellarg` (`30` FPs) excluded cleanly via `c_body_wraps_output_in_single_quotes`; runtime flag-dependent 256-table/entity handlers (`FILTER_SANITIZE_SPECIAL_CHARS` / `FULL_SPECIAL_CHARS`, `360` Juliet-PHP mislabeled `CWE-90` FPs) excluded cleanly via `flag_dependent_c_fns`; side-effecting bool C builtins (`setcookie`, `mail`, `phpinfo`) blocked via strict return-value-flowing C propagation (`collect_c_returning_callees`).

- **Loop 33 Highlights (`+316 TP, +1 FP` across 204,626 cases & `-4` alerts across all 36 OSS frameworks / 40,055 files):**
  - **Mechanical `MAPC1` `SINK_SSRF` (`CWE-918`) & `SINK_PATH_TRAVERSAL` (`5,752 B`, `143` summaries):** Derived Go `net/http` `Get`/`Post`/`PostForm`/`Head` & `(*Client).Do` SSRF contracts mechanically from the already-sealed RFC 9110 `Location` header read in `(*Client).do` (`DefaultClient` struct-literal singleton resolution + internal param-mask hops) and Python `codecs::open` / `tarfile.TarFile::gzopen` from ISO C §7.21.5.3 binary-mode coercion — unlocking our first `15` zero-whack-a-mole `CWE-918` SSRF TPs at `0` FP (`benchproctor` Go `38.2%` @ `0` FP, `batou_bench +6 TP / 0 FP`).
  - **Pure ISO C11 §7.21.5.3 Mutating File-Open Mode Witness:** Multi-char write/append/update mode literals (`"wb"`, `"wb+"`, `"w+"`, `"r+"`, `"ab"`, `"wx"`) on unvalidated external paths unlocked `juliet_c_cpp +270 TP / 0 FP` (`81.4% -> 82.1%`, `90.2%` F1!) and `owasp_python +25 TP` (`16.6% -> 22.1%`, `+5.3pp` Youden). Read-only `"rb"` was explicitly excluded after the 36-OSS sweep caught 3 legitimate CLI/asset reads (`cjson`, `libevent`, `tornado`).
  - **Go Struct-Literal Field Propagation, Cross-File Python Class Instantiation & Exception-Ctor Hygiene:** Propagated `HirExpr::Ident` field keys in Go struct literals (suppressing false header checks on `render.Redirect{Location: location}`), added cross-file Python class instantiation (`step 6d`, killing `1` FP in `django`), and excluded top-level exception constructors in `HirStmt::Throw` from CSMI template checks (killing `1` FP in `struts` and `2` FPs in `javalin`, driving 36-OSS total alerts down `459 -> 455`).
  - **Falsified in Loop 33:** Blanket `recv_val.as_const().is_some() => LocalDerived` broke `-270` TPs in `juliet_csharp` (`new StreamReader("file").ReadLine()`) and `benchproctor` C++ and was immediately reverted.

- **Loop 32 Highlights (`+918 TP, +0 FP` across 204,626 cases & `+0` delta across all 36 OSS frameworks / 40,055 files):**
  - **Path 1 (Pure-Spec Sealed-Core):** File-scope `static const` dead-branch pruning (`toyota_itc +2 TP / 0 FP`), Python parenthesized aug-assign normalization, C/C++ 3-statement pointer-decl recovery (`+11 TP`), ISO C++ `[expr.new]` heap-backed placement-`new` non-ownership (`0` `CWE-401` FPs), and Java/C# zero-dictionary self-witnessing format polymorphism (`CWE-134`: `juliet_java +396 TP / 0 FP` -> `83.7%`, `juliet_csharp_full +263 TP / 0 FP` -> `80.6%`, `juliet_csharp +45 TP / 0 FP` -> `57.9%`).
  - **Path 2 (Offline-Compiled `MAPC1` Algebraic Morphisms):** Zero-dependency `MAPC1` binary archive + mechanical offline compiler (`crates/maple-dewpds/src/contracts.rs`, `examples/compile_contracts.rs`, embedded `4,992 B` `crates/maple-core/data/stdlib_frameworks.mapc` compiled from 15 real stdlib/framework trees / 17,578 files -> 124 strictly qualified 16-byte summaries: identity fast-path & bit-packing decoders, pair-replacer & chained-replace sanitizers, RFC 9110 `Location` / RFC 6265 `Set-Cookie` / `text/html` MIME sinks, cross-repo CHA, and inner-subdir in-repo self-shadowing). Unlocked `owasp_java +139 TP / 0 FP` (`21.6% -> 31.4%`, `+9.8pp` Youden), `benchproctor +46 TP / 0 FP` (`42.2%` / `0.1%` FPR), `batou_bench +6 TP / 0 FP`, `opengrep_polyglot +6 TP / 0 FP`, `owasp_python +2 TP / 0 FP`, `ironoak_challenge +1 TP / 0 FP` (`57.1% / 0.0%`), `ironoak_polyglot +1 TP / 0 FP` — with `0` edits to `axioms.rs` or `alpha_equivalence_test.rs`!
  - **Memory-Bomb & Peak-RSS Hardening:** Fixed an uncapped exponential string-concatenation DoS bomb (`issue78346.go`: `a="x"; b=a+a; ... E=D+D`) in `StringTemplate::concat` (`domain.rs`) and `eval_const_str_concat`/`concat_flow` (`contracts.rs`) — dropping peak memory on `issue78346.go` from `21.50 GB -> 10.55 MB` (**2,037×**) and `4,955 ms -> 8 ms` (**619×**) in `maple scan` (`15.05 GB -> 9.98 MB` in `compile_contracts`), plus 2-bucket outlier parser isolation (`workspace.rs`) cutting full Go 1.27.5 stdlib (`6,196` files) peak RSS from `8.34 GB -> 2.35 GB`.
  - **Falsified in Loop 32 (Rejected Before Merge):** Blanket Go `(T, error)` blank-error passthrough (falsified by `strconv.Atoi` & `encoding/json.Marshal` red-team controls — replaced by real compiled `GOROOT/src` `.mapc` summaries); C# unsigned `CWE-191` (`264/264` guarded under dead `if (data < 0)` per ECMA-334 §8.3.6); C `CWE-401` dropping `stmts_have_any_dealloc` (`759` Juliet `_good` incidental mallocs).
- **Loop 32 Track Highlights:**
  - `juliet_java` (`33,054`): **`83.7%` TPR | `0.0%` FPR (`0` FP) | `100.00%` Precision**
  - `juliet_c_cpp` (`75,802`): **`81.4%` TPR | `0.0%` FPR (`6` FP) | `99.98%` Precision**
  - `juliet_csharp_full` (`32,034`): **`80.6%` TPR | `0.0%` FPR (`0` FP) | `100.00%` Precision**
  - `compiled_asm` (`1,146`): **`69.9%` TPR (`82.3%` F1) | `0.0%` FPR (`0` FP) | `100.00%` Precision**
  - `dompurify_html` (`1,218`): **`67.5%` TPR (`80.3%` F1) | `0.5%` FPR (`3` FP) | `+67.0%` Youden**
  - `juliet_csharp` (`1,326`): **`57.9%` TPR | `0.0%` FPR (`0` FP) | `100.00%` Precision**
  - `ironoak_challenge` (`42`): **`57.1%` TPR | `0.0%` FPR (`0` FP) | `100.00%` Precision** (`cross_file_wrapper` `83.3% / 0.0%`)
  - `libinjection_sql` (`800`): **`+87.5%` Youden** | `benchproctor` (`15,372`): **`+42.1%` Youden** (`42.2%` TPR / `0.1%` FPR / `6` FP / `99.8%` Prec) | `toyota_itc` (`1,282`): **`+34.0%` Youden** (`41.2%` TPR) | `owasp_java` (`2,740`): **`+31.1%` Youden** (`31.4%` TPR / `0.3%` FPR / `4` FP / `99.1%` Prec) | `juliet_php_only` (`1,400`): **`+28.6%` Youden** (`0.4%` FPR) | `juliet_php_full` (`24,368`): **`+19.9%` Youden** (`20.2%` TPR / `0.2%` FPR) | `castle_c250`: **`+18.3%` Youden** | `sven_cve` (`1,598`): **`+17.4%` Youden** | `batou_cve`: **`+17.0%` Youden** | `owasp_python`: **`+16.5%` Youden** (`16.6%` TPR / `0.1%` FPR / `1` FP / `98.7%` Prec) | `batou_bench` (`996`): **`+15.5%` Youden** (`18.7%` TPR).
- **Falsified Approaches (Recorded So We Never Repeat Them):**
  1. **Non-asymmetric `CWE-401` local heap-leak check on exit:** Caused `619` FPs across Juliet `CWE-416`/`457`/`124`/`127`/`122` `_good` files (`-149` net Youden); reverted in favor of the `0`-FP `EAP-RP` asymmetric-exit axiom (`stmts_have_any_dealloc`).
  2. **Blocking `FreshExt` on any local `Ident` arg:** Killed `-198` PHP `system('ls', $retval)` and Go/Python/JS TPs; replaced by taint-aware `PostExt` propagation.
  3. **Flagging all `data:image/svg+xml` blindly in `.html`:** Produced `11` FPs vs `13` TPs on benign SVG data URIs in `dompurify_html`; kept active-content verification instead (`0.49%` FPR).
  4. **Narrowing `Const("")` first-arg coercion suppression to Ruby only:** Caused `+198` C# `HttpUtility.UrlEncode("", Encoding.UTF8)` FPs and `+1` Ruby FP with `0` `benchproctor` TP gain; reverted to preserve `0.0%` FPR across C#.
  5. **Naive `<script>` in `.html` (`87.5%` OSS FP), raw `"MD5"`/`"SHA1"` (`31` OSS FPs), `if (fn() == 0)` CWE-253 (`strcmp` FPs), 1-arg raw alloc CWE-690 (`3,361` `ALLOCA` FPs), KICS cloud-vendor schemas (`95%` vendor dicts), naive Wadler `C<T>` without `op3` guard (`32` OWASP FPs), constructor seeding `NullState::Null` (`django`/`tornado` FPs).**
- **Outcome:** Promoted from `novel` to `main` with all 4 mechanical gates green (`85/85` tests, `0` clippy warnings, `0` `#[allow(`, `0` third-party deps, Sealed Hard Gate 2 & `axioms.rs` untouched).
