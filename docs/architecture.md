# Maple v4 Architecture — DE-WPDS + Δ-WPDS Static Analysis Engine

This document describes the mathematical model, crate boundaries, formal wire-format oracles, and mechanical zero-whack-a-mole gate of **Maple v4**.

---

## 1. Core Design: Dual-Approximation Epistemic Witnessing

Traditional SAST engines either over-approximate every unknown call (flooding real repositories with false positives and trapping teams in framework-rule whack-a-mole) or execute concrete paths only (collapsing to `~1%` recall when opaque external APIs appear).

**Maple v4** solves this inside a **single, zero-dependency static binary** built on Ironoak's hand-written AArch64/x86_64 assembly parsers and universal HIR, without executing target code or embedding framework/stdlib/CLI dictionaries:

```mermaid
flowchart TB
    Source["Target Repository\n(23 Ironoak Languages)"] --> Ironoak["Ironoak Assembly CST + HIR + WorkspaceIr\n(Zero-Alloc Arenas, Internal/External Call Graph)"]
    Ironoak --> Core["maple-core\n(#![forbid(unsafe_code)])\nCore Types & Sealed International Standards (<=20 Core Literals)"]
    Core --> Engine["maple-dewpds\n(#![forbid(unsafe_code)])\nLayer A + Layer B + Layer C + Delta-WPDS"]

    subgraph EngineLayers["DE-WPDS Verification Stack"]
        direction TB
        LA["Layer A: Dual-Approximation (I_under, I_over)\nHoare Loops, C/C++ Header Gamma_H, EAP-RP, Pure-ISA x86_64"]
        LB["Layer B: Epistemic Belief Ghost Lattice (Ax1a-Ax6b)\nPartial & Contradictory Programmer Guards as Self-Witnesses"]
        LC["Layer C: 32-Bit Dual-Alphabet CSMI + Tier-1 Oracles (E1-E4)\nFreshExt vs PostExt, M1 Regex DFA, Wadler C<T>, SQL/HTML/Bash/LDAP/XPath/HTTP"]
        LD["PR-Mode Delta-WPDS (maple diff)\nDifferential Epistemic Witnessing over git diff base...head"]
    end

    Engine --> EngineLayers
    EngineLayers --> CLI["maple CLI\nText / JSON / GitHub Code Scanning SARIF 2.1.0"]
    CLI -.->|"Audited on every cargo test"| Gate2["Sealed Hard Gate 2\nRaw Rust CST + HIR Self-Audit\n9-Language Auto-Alpha-Equivalence"]
```

### Hard Invariants
1. **Single Static Binary, Zero Third-Party Dependencies:** Drops straight into CI/GitHub Actions with zero target-language runtime installation.
2. **Zero Whack-a-Mole (Mechanically Sealed):** `crates/maple/tests/alpha_equivalence_test.rs` parses **all three crates** (`maple`, `maple-core`, `maple-dewpds`) with Ironoak's own Rust parser across both raw CST (`const`, `static`, `macro_rules!`, `b"..."`, `br"..."`, banning `from_utf8`) and lowered HIR, enforcing `MAX_CORE_AXIOM_LITERALS == 20`, `MAX_TOTAL_SPEC_AXIOMS == 195`, zero framework/stdlib/CLI dictionaries, and 9-language auto-α-renaming invariance.
3. **Memory-Safe Engine:** `#![forbid(unsafe_code)]`, zero `#[allow(...)]` attributes, zero clippy warnings.

---

## 2. Crate Layout

| Crate | Purpose |
| :--- | :--- |
| `crates/maple-core` | Core findings/SARIF/severity types, sealed international standards (`axioms.rs`), `MAPC1` binary contract archive (`contracts.rs`, embedded `data/stdlib_frameworks.mapc`), and Ironoak workspace loader (with 2-bucket outlier parser isolation) |
| `crates/maple-dewpds` | Unified DE-WPDS engine (`domain.rs` with bounded string-concat widening, `engine.rs`, `epistemic.rs`, `csmi.rs`, `tier1_oracles.rs`, `summary.rs`, `contracts.rs` mechanical offline compiler, `pure_lang_cwes.rs`, `diff.rs`, `asm_isa.rs`) |
| `crates/maple` | Safe facade, `maple scan` & `maple diff` CLI, offline `compile_contracts` example, SARIF 2.1.0 serializer, Sealed Hard Gate 2 (`alpha_equivalence_test.rs`), `contracts_test.rs` (11 suites), and `dewpds_integration_test.rs` (61 suites) |

---

## 3. The Four Analysis Layers

### Layer A — Dual-Approximation Core `(I_under, I_over)` & `EAP-RP`
Maintains synchronized must-reach witness cores (`I_under`) and may-safe invariants (`I_over`) across intra- and inter-procedural HIR CFG paths:
- **Memory & Buffer Safety (ISO C/C++):**
  - Algebraic `(N * sizeof(T)) / sizeof(T) == N` element-count cancellation for opaque `struct`/`class` buffers (`malloc`, `calloc`, `ALLOCA`, `new T[N]`).
  - Feasible cross-branch bounds (`min_cap_elems_feasible`, `max_str_len_feasible`, `has_neg_ptr_offset`) for `_12` mixed allocations, `snprintf`/`memcpy`/`memmove`/`strncpy`/`strcpy`, and pointer underwrite/underread (`CWE-121`/`122`/`124`/`126`/`127`).
  - Struct-field type overrun (`memcpy(s.field, src, sizeof(s))`), `malloc(sizeof(ptr))` (`CWE-467`), in-repo `.h` header table (`Gamma_H` with flexible array member exemption).
  - ISO C++ semantics: true lvalue reference aliasing (`T &ref = x`), pass-by-reference writeback & uninit tracking, placement-`new` (`new(buf) T`) → `delete` (`CWE-590`), `new T[N]` uninitialized heap arrays & POD struct `init_prefix_len` (`CWE-457`), mismatched `malloc`/`new`/`new[]` deallocation (`CWE-762`), `UAF`/`double-free` (`CWE-415`/`416`), and same-file function-pointer dispatch.
- **Numeric, Bit-Shift & Control-Flow Safety (Polyglot):**
  - Signed/unsigned integer overflow & underflow (`CWE-190`/`191`), concrete unsigned `0u - k`, feasible `T::MAX`/`T::MIN` branch witnesses, IEEE-754 `float`/`double` → int and `double` → `float` truncation (`CWE-197`), ISO C99 §6.5.7 out-of-range bit-shifts, division/modulo by zero (`CWE-369`), concrete negative & finite-may array indexing (`CWE-129`), unchecked `malloc`/`realloc` deref (`CWE-690`), reachable `assert` on unguarded external witnesses (`CWE-617`), and Go `(T, error)` / explicit nullable type contracts.
  - Pure-syntax ephemeral 0-arg numeric generators (`(new T()).m()` in Java/C#, 0-arg ALL-CAPS macro `F()` in C/C++) treated as unbounded numeric witnesses without naming any class, method, or macro.
- **Resource & Assembly Analysis:**
  - 4-axiom Dyck-1 `EAP-RP` lock/resource pairing (`CWE-667`, asymmetric-exit `CWE-401`), bounded 2-hop C/C++ variadic (`va_list`) `CWE-134` format-string wrappers, and pure-ISA x86_64 GAS assembly analysis (`asm_x86.rs`).

### Layer B — Epistemic Belief Ghost Lattice (`Ax1a`–`Ax6b`)
Treats explicit programmer-authored partial or contradictory guards as self-witnesses of developer belief about an untrusted value's domain:
- `Ax1a`: lower-only index guard (`if (i >= 0) A[i]`) without upper bound.
- `Ax1b`: upper-only signed index guard (`if (i < N) A[i]`) with negative witness and no `i >= 0`.
- `Ax2`–`Ax6b`: deref-before-null check, sibling branch asymmetry, cast-aware zero-entropy checks, multiplicative overflow/underflow half-guards (`if (x > 0) x * 2` / `if (x < 0) x * 2`), and div-zero half-guards.

### Layer C — 32-Bit Dual-Alphabet `CSMI` + Stateless Tier-1 Wire Oracles (`E1`–`E4`)
Models string-producing and string-sanitizing morphisms purely from structural call shapes and formal international wire grammars:
- **Source-vs-Sanitizer Arity Separation (`FreshExt` vs `PostExt`):** External inputs enter as `FreshExt`; passing tainted data through an opaque 1-arg call yields `PostExt` (fail-closed against false positives on unknown sanitizers like `htmlspecialchars`, `bleach.clean`, `basename`, `ammonia::clean(&s)` without naming any of them).
- **`M1` Regex DFA & Deletion Transducer:** Evaluates PCRE/ECMA regex guards (`preg_match`, `re.match`) and 3-arg regex-deletion transducers `(regex_const, repl_const, x)` (including `\W` and quote-stripping) directly onto the 32-bit `CSMI` metacharacter alphabet.
- **`M2a`/`M2b` Formatters & `M4+` Containers:** Tracks `%` format templates, structural brace templates, Wadler parametricity `C<T>`, branch-joined `List` elements (`["sh", "-c", cmd]`), and PHP numeric/associative map entries.
- **Tier-1 Formal Wire Oracles (`E1`–`E4`):**
  - `E1`: Ironoak's assembly parsers for **SQL** (DML-only), **HTML5** (text, script/style, quoted & unquoted attributes, PHP template-mode context, WHATWG whitespace-stripped active URI schemes), and gated **POSIX Bash**.
  - `E2`: **RFC 4515** LDAP filters (calls and property assignments), **W3C XPath 1.0**, and **RFC 9110** HTTP CRLF / `Location:` headers.
  - `E3`–`E4`: **RFC 7468** PEM + ASN.1 `0x30` DER private keys, **NIST** 3-tuple `*/ECB/*` & `{DES,RC2,RC4}/*/*` cipher transforms, and **POSIX Dockerfile** `RUN` / `USER root`.

### PR-Mode `Δ-WPDS` (`maple diff`)
Runs differential epistemic witnessing over `git diff base...head` (`Δ-Axioms 1–3`), suppressing findings when whole-repo semantic contract preservation (`P_req(head) <= P_req(base)`) holds.

---

## 4. Empirical Verification Summary (Loop 36)

- **Full 204,626-Case `ironoak-sast-bench` (Strict CWE, Official `evaluate.py`):**
  - **Overall:** **`67.4%` TPR (`68,973` TP) | `0.2%` FPR (`174` FP) | `99.8%` Precision | `80.5%` F1 | `+67.2%` Youden** (`+166` TP vs Loop 35, `311.4s` SOLO wall-clock / `40.9%` faster)
  - **Independent Only (`202,384` cases):** **`68.0%` TPR (`68,793` TP) | `0.1%` FPR (`149` FP) | `99.8%` Precision | `80.9%` F1 | `+67.8%` Youden (`+0.16pp`)**
  - **All 4 NIST Juliet Suites (`142,216` cases):** `58,800` TP / `6` FP (`99.990%` Precision, `0.0%` FPR across `juliet_java` `+86.5%` at `0` FP / `92.8%` F1, `juliet_c_cpp` `+82.3%` at `6` FP / `+0` FP delta, `juliet_csharp_full` `+80.6%` at `0` FP, `juliet_csharp` `+57.9%` at `0` FP).
  - **NIST SARD Juliet-PHP (`juliet_php_full`, `24,368` cases & `juliet_php_only`, `1,400` cases):** **`34.3%` TPR (`4,176` TP, `99.2%` Precision, `50.9%` F1, `+34.0%` Youden)** and **`37.9%` TPR (`265` TP, `98.9%` Precision, `54.8%` F1, `+37.4%` Youden)**.
  - **Pure-ISA x86_64 Assembly (`compiled_asm`, `1,146` cases):** **`70.7%` TPR (`428` TP, `82.9%` F1) | `0.0%` FPR (`0` FP) | `100.0%` Precision | `+70.7%` Youden**.
  - **DOMPurify HTML5 (`1,218` cases):** **`67.5%` TPR (`80.3%` F1) | `0.5%` FPR (`3` FP) | `+67.0%` Youden** | **`ironoak_challenge` (`42` cases):** **`57.1%` TPR | `0.0%` FPR (`0` FP) | `+57.1%` Youden** | **BenchProctor (`15,372` cases):** **`42.6%` TPR | `0.1%` FPR (`6` FP) | `99.8%` Precision | `+42.5%` Youden** | **Toyota ITC (`1,282` cases):** **`41.2%` TPR | `+34.0%` Youden** | **OWASP Java (`2,740` cases):** **`35.2%` TPR | `0.3%` FPR (`4` FP) | `99.2%` Precision | `52.0%` F1 | `+34.9%` Youden** | **OWASP Python (`1,230` cases):** **`22.1%` TPR | `0.3%` FPR (`2` FP) | `98.0%` Precision | `+21.9%` Youden**.
- **36 Production Open-Source Frameworks (`40,055` files across 12 languages):**
  - **`471` total alerts (`0.0118` alerts/file; `0` delta across 33/36 repos; `wordpress +7`, `symfony +1`, `cakephp +1`), `0` crashes, `0` timeouts, `15/36` frameworks at exact `0` alerts.**

See [experiment_log.md](experiment_log.md) for the complete experiment history, loop-by-loop scorecard, and falsified hypotheses.
