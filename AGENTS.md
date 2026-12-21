# AGENTS.md — Maple v4 (`DE-WPDS + Δ-WPDS`) Engineering Specification

This document is the authoritative guide for AI coding agents and contributors working on **Maple v4**.

---

## 1. Mission & Architecture: DE-WPDS + Δ-WPDS + Hardened CSMI

Every conventional SAST engine relies on hand-curated framework, library, and stdlib source/sink/sanitizer dictionaries — an endless whack-a-mole treadmill that breaks under custom wrappers and floods real codebases with false positives.

**Maple v4** is a **single fast static binary** built directly on [Ironoak](https://github.com/ironoak-sec/ironoak) (zero third-party dependencies, zero external language runtimes, zero in-repo concrete HIR execution, zero upstream stdlib HIR). It replaces both hand-written rule dictionaries and concrete execution with a **Dual-Approximation Epistemic Weighted Pushdown System (`DE-WPDS`)**:

- **Layer A — Dual-Approximation Core (`(I_under, I_over)`) + Whole-Workspace Bi-Abduction & `EAP-RP`:**
  - Tracks synchronized under-approximate must-reach cores (`I_under`, for ~0%-FPR bug proofs) and over-approximate may-safe invariants (`I_over`, for loop/branch/caller refutation) with $O(1)$ ascending/descending Hoare loop summaries, `S_guard` correlated guard disjuncts (`K <= 4`), in-repo C/C++ `.h` header table (`Gamma_H` with pre-C99 FAM exemption), polyglot `CWE-476`/`129`/`190`/`191`/`369`, C/C++ `CWE-590`/`762`/`761`/`401`/`843a`/`674`/`835`/`617`/`253`, self-witnessed variadic formatters (`CWE-134`), 4-axiom `EAP-RP` Dyck-1 lock/resource pairing (`CWE-667`/`401`), host language type contracts (Go `(T, error)` & explicit `T | null` / `T?` / `Optional[T]`), and pure-ISA x86_64 GAS assembly analysis (`asm_isa.rs`).
- **Layer B — Epistemic Belief Ghost Lattice (`Ax1a`–`Ax6b`):**
  - Treats programmer-authored partial/contradictory guards (`if (i >= 0) A[i]`, upper-only signed guard with negative witness, deref-before-null, same-guard sibling asymmetry, zero-entropy/post-overflow checks, `if (v > 0) v * k` & `if (v < 0) v * k` multiplicative half-guards, div-zero half-guards) as epistemic self-witnesses — cracking opaque-IO bugs without stdlib dictionaries.
- **Layer C — 32-Bit Dual-Alphabet `CSMI` + Stateless Tier-1 Wire Oracles:**
  - Unifies `M1` (regex DFAs), `M2a` (`%` format literals), `M2b` (structural brace templates `const_str.m(args)` — zero `"format"` name), `M4+` (built-in containers/slices + CHA/RTA), and formal international wire-format oracles: Ironoak assembly `sql` (DML-only `!has_error`), `html` (real closing tag/attr), gated `bash`, RFC 4515 LDAP compound filters, W3C XPath 1.0 predicates, Framed RFC 9110 HTTP CRLF & `Location`, RFC 7468 PEM + ASN.1 `0x30` DER private keys, NIST 3-tuple `*/ECB/*` & `{DES,RC2,RC4}/*/*` cipher literals, and POSIX Dockerfile `RUN` + final `USER root/0`.
- **PR-Mode `Δ-WPDS` (`maple diff <path> --base <ref>`):**
  - Differential epistemic witnessing over `git diff base...head` (`Δ-Axioms 1–3`), strictly filtered by whole-repo semantic contract preservation (`P_req(head) <= P_req(base)`) + opaque-predicate introduction gating.

---

## 2. The Spec-Eligibility Axiom (`E1–E4`) — Permanent Anti-Whack-a-Mole Law

Every analyzer component in Maple MUST pass these falsifiable tests:
1. **`E1` (Bijective Host-Identifier $\alpha$-Invariance):** Renaming all non-keyword host identifiers leaves verdicts identical.
2. **`E2` (Language- & Vendor-Independent International Standard):** Any Tier-1 recognizer must implement a finite formal grammar/encoding from ISO, IETF RFC, W3C, IEEE/POSIX, or NIST.
3. **`E3` (Self-Delimiting Syntactic Specificity):** Multi-token grammar trees only — never bare 3-char tokens (`"MD5"`), raw CIDRs (`0.0.0.0/0`), or prose.
4. **`E4` (Machine-Checkable Structural Violation):** Tier-0 host-semantic contradiction or Tier-1 CST topology mutation / unconditional wire secret.

### Hard Prohibitions
- **NEVER** add framework names (`django`, `flask`, `spring`, `express`, `gin`, `laravel`, `rails`, etc.), stdlib API dictionaries (`unquote_plus`, `htmlspecialchars`, `strcpy`, `fopen`, `printf`, `format`, `HashMap`, etc.), cloud vendor schemas (`aws_*`, K8s), or identifier-name heuristics (`password`, `secret`).
- **NEVER** weaken Hard Gate 2 (`crates/maple/tests/alpha_equivalence_test.rs`), raise `MAX_AXIOM_LITERALS` above `20`, or smuggle API names into `INFRA_STRINGS`.

---

## 3. Repository Map & Hard Workspace Invariants

| Path | Role |
| :--- | :--- |
| `crates/maple-core/` | Core types, sealed `CertificationMint` -> `Finding`, `axioms.rs` (`<= 20` literals), C/C++ preprocessor & `.h` `HeaderTable` (`Gamma_H`), parallel Ironoak workspace loader + chunked streaming, and Text/JSON/SARIF 2.1.0 formatters |
| `crates/maple-dewpds/` | Complete `DE-WPDS` (`domain`, `summary`, `engine`, `epistemic`, `pure_lang_cwes`, `csmi`, `tier1_oracles`, `asm_isa`) and `Δ-WPDS` (`diff`) engine |
| `crates/maple/` | Public facade, `maple scan` / `maple diff` CLI, Hard Gate 2 (`tests/alpha_equivalence_test.rs`), and integration test suite (`tests/dewpds_integration_test.rs`) |

*(Previous iterations are preserved on archive branches: `archive/v3-concrete-oracle`, `archive/v2-overapprox`, `archive/nn-and-wsp`.)*

### Workspace Invariants
- **Zero third-party Cargo dependencies** (Rust `std` + pinned `ironoak` / `ironoak-hir` / `ironoak-ir` only).
- **`#![forbid(unsafe_code)]`** across every crate.
- **Zero `#[allow(...)]`** suppressions anywhere in `crates/`.
- **Zero hardcoded local filesystem paths** anywhere in the repository.

---

## 4. Verification Commands

```sh
cargo fmt --all --check
cargo clippy --workspace --all-targets -- -D warnings
cargo test --workspace --profile ci
cargo build --release -p maple --bin maple
```
