# Maple v4 — DE-WPDS + Δ-WPDS Static Analysis Engine

**Maple** is a **single-binary, zero-dependency, zero-whack-a-mole static security analyzer** built on [Ironoak](https://github.com/ironoak-sec/ironoak)'s hand-written AArch64/x86_64 assembly parsers, universal HIR, and whole-workspace `WorkspaceIr`.

Instead of maintaining tens of thousands of framework, library, and stdlib taint rules (or executing target code via external language runtimes), Maple certifies bugs using **Dual-Approximation Epistemic Weighted Pushdown Systems (`DE-WPDS`)**, **Epistemic Structural Parsing Witnesses (`W1`/`W2a`/`W2b`)**, **Hardened Call-Site Structural Morphisms (`CSMI`) with Source-vs-Sanitizer Arity Separation (`FreshExt` vs `PostExt`)**, **Wadler Parametricity (`C<T>`)**, and **Differential PR-Mode Witnessing (`Δ-WPDS`)** — all governed by a **Sealed Raw-CST Hard Gate 2** auditing all three crates (`maple`, `maple-core`, `maple-dewpds`) over raw Rust CST + HIR (`MAX_CORE_AXIOM_LITERALS == 20`, zero `const`/`static`/`b"..."`/`from_utf8` bypasses, 100% polyglot $\alpha$-renaming invariant).

---

## Architecture

- **Layer A — Dual-Approximation Core `(I_under, I_over)` + Whole-Workspace Bi-Abduction & `EAP-RP`:**
  - Synchronized must-reach witness cores (`I_under`) and may-safe invariants (`I_over`), $O(1)$ ascending/descending Hoare loop summaries, `S_guard` correlated guard disjuncts, in-repo C/C++ `.h` header table (`Gamma_H` with flexible array member exemption), polyglot `CWE-476`/`129`/`190`/`191`/`369`, C/C++ `CWE-590`/`762`/`761`/`401`/`843a`/`674`/`835`/`617`/`253`, self-witnessed variadic formatters (`CWE-134`), 4-axiom Dyck-1 `EAP-RP` lock/resource pairing (`CWE-667`), Go `(T, error)` & explicit nullable type contracts, and pure-ISA x86_64 GAS assembly analysis.
- **Layer B — Epistemic Belief Ghost Lattice (`Ax1a`–`Ax6b`):**
  - Treats explicit programmer-authored partial/contradictory guards as epistemic self-witnesses (`if (i >= 0) A[i]`, upper-only signed guards with negative witnesses, deref-before-null, sibling asymmetry, cast-aware zero-entropy checks, multiplicative overflow/underflow half-guards, div-zero half-guards).
- **Layer C — 32-Bit Dual-Alphabet `CSMI` + Stateless Tier-1 Wire Oracles (`E1–E4`) + Offline-Compiled `MAPC1` Morphism Archive:**
  - `M1` regex DFAs, `M2a` `%` formatters, `M2b` structural brace templates (`const_str.m(args)`), `M4+` built-in containers + CHA/RTA, and formal international wire-format oracles: Ironoak assembly `sql` (DML-only), `html`, gated `bash`, RFC 4515 LDAP, W3C XPath 1.0, Framed RFC 9110 HTTP CRLF & `Location`, RFC 6265 `Set-Cookie`, RFC 7468 PEM + ASN.1 `0x30` DER keys, NIST 3-tuple `*/ECB/*` & `{DES,RC2,RC4}/*/*` cipher transforms, and POSIX Dockerfile `RUN` / `USER root`.
  - **Offline-Compiled Algebraic Morphism Archive (`MAPC1 v2`):** `crates/maple-core/data/stdlib_frameworks.mapc` (`14.4 KB`, `369` mechanically compiled 16-byte morphism summaries derived by running Maple's own DE-WPDS & C-extension/re2c compiler over 23 real open-source stdlib and framework trees — including Go/Java/Python/Ruby stdlibs, `php-src`, `psf/requests`, and Apache Tomcat 9/11 Servlet implementations — zero hand-curated symbol lists, zero target-language runtimes, strictly qualified import/dispatch-aware matching with in-repo self-shadowing).
- **PR-Mode `Δ-WPDS` (`maple diff`):**
  - Differential epistemic witnessing across `git diff base...head` (`Δ-Axioms 1–3`) filtered by whole-repo semantic contract preservation (`P_req(head) <= P_req(base)`).

---

## Quick Start

```sh
# Build single static release binary (zero third-party dependencies)
cargo build --release -p maple --bin maple

# Scan a repository (auto-excludes test files/dirs; optional --exclude-dir / --exclude)
./target/release/maple scan /path/to/repo -f sarif -o maple.sarif

# Exclude extra directories or wildcard patterns
./target/release/maple scan /path/to/repo --exclude-dir fixtures,scripts --exclude '*.generated.cs'

# Differential PR-mode scan against a base git ref (Delta-WPDS)
./target/release/maple diff /path/to/repo --base origin/main -f sarif -o diff.sarif
```

---

## Empirical Verification (`ironoak-sast-bench` + 36 Real Frameworks)

### Full 204,626-Case `ironoak-sast-bench` (Strict CWE, Official `evaluate.py` SARIF)
- **Overall (204,626 cases):** **`67.4%` TPR (`68,973` TP) | `0.2%` FPR (`174` FP) | `99.8%` Precision | `80.5%` F1 | `+67.2%` Youden** (`+67.8%` Independent Only, `68.0%` TPR, `0.1%` FPR, `99.8%` Precision, `80.9%` F1; `311.4s` SOLO wall-clock / `657.2 files/s` — with **zero** hand-curated framework, stdlib, or CLI binary dictionaries).
- **Track Highlights:**
  - `libinjection_sql` (`800` cases): **`89.0%` TPR | `1.5%` FPR | `98.3%` Precision | `+87.5%` Youden**
  - `juliet_java` (`33,054` cases): **`86.5%` TPR | `0.0%` FPR (`0` FP) | `100.0%` Precision | `92.8%` F1 | `+86.5%` Youden**
  - `juliet_c_cpp` (`75,802` cases): **`82.4%` TPR | `0.0%` FPR (`6` FP) | `99.98%` Precision | `90.3%` F1 | `+82.3%` Youden**
  - `juliet_csharp_full` (`32,034` cases): **`80.6%` TPR | `0.0%` FPR (`0` FP) | `100.0%` Precision | `89.2%` F1 | `+80.6%` Youden**
  - `compiled_asm` (`1,146` cases): **`70.7%` TPR | `0.0%` FPR (`0` FP) | `100.0%` Precision | `82.9%` F1 | `+70.7%` Youden**
  - `dompurify_html` (`1,218` cases): **`67.5%` TPR | `0.5%` FPR (`3` FP) | `99.3%` Precision | `80.3%` F1 | `+67.0%` Youden**
  - `juliet_csharp` (`1,326` cases): **`57.9%` TPR | `0.0%` FPR (`0` FP) | `100.0%` Precision | `73.4%` F1 | `+57.9%` Youden**
  - `ironoak_challenge` (`42` cases): **`57.1%` TPR | `0.0%` FPR (`0` FP) | `100.0%` Precision | `+57.1%` Youden** (`cross_file_wrapper` `83.3% / 0.0%`, `polyglot_infra_cli` `66.7% / 0.0%`, `secondary_parse_sink` `60.0% / 0.0%`)
  - `benchproctor` (`15,372` cases): **`42.6%` TPR | `0.1%` FPR (`6` FP) | `99.8%` Precision | `+42.5%` Youden**
  - `toyota_itc` (`1,282` cases): **`41.2%` TPR | `7.2%` FPR | `+34.0%` Youden** | `owasp_java` (`2,740` cases): **`35.2%` TPR | `0.3%` FPR (`4` FP) | `99.2%` Precision | `52.0%` F1 | `+34.9%` Youden**
  - `juliet_php_only` (`1,400` cases): **`37.9%` TPR | `0.4%` FPR (`3` FP) | `98.9%` Precision | `54.8%` F1 | `+37.4%` Youden** (`juliet_php_full`, `24,368` cases: **`34.3%` TPR | `0.3%` FPR (`32` FP) | `99.2%` Precision | `50.9%` F1 | `+34.0%` Youden**)
  - `owasp_python` (`1,230` cases): **`22.1%` TPR | `0.3%` FPR (`2` FP) | `98.0%` Precision | `+21.9%` Youden** | `batou_cve`: **`21.3%` TPR | `+19.1%` Youden** | `castle_c250`: **`30.0%` TPR | `+19.0%` Youden** | `ironoak_kotlin` (`140` cases): **`18.6%` TPR | `0.0%` FPR | `+18.6%` Youden** | `sven_cve` (`1,598` real CVEs): **`21.1%` TPR | `+17.4%` Youden** | `batou_bench` (`996` cases): **`19.9%` TPR | `+16.5%` Youden**

### 36 Production Open-Source Frameworks Across All 12 Languages
- **39,557 non-test files / 115,000+ functions scanned (`0` crashes, `0` timeouts): `461` total alerts (`0.0117` alerts/file; `-10` vs Loop 36).**
- **Exact `0` alerts** on **16** major frameworks: `cjson` (C), `fmt` (C++), `axum` & `ironoak` (Rust), `gin`, `gorm` & `echo` (Go), `fastapi` & `starlette` (Python), `express`, `fastify` & `koa` (JS/TS), `slim` (PHP), `spring-petclinic` (Java), `carter` (C#), `sinatra` (Ruby).
- **1–11 alerts** across thousands of files on `fiber` (`1`), `nancy` (`1`), `struts` (`2` / 851 files), `tornado` (`3`), `laravel` (`4` / 1,839 files), `javalin` (`5`), `rails` (`5` / 1,669 files), `vapor` (`5`), `codeigniter4` (`7`), `dapper` (`9`), `libevent` (`11`).

---

## Hard Mechanical Gates

```sh
cargo fmt --all --check
cargo clippy --workspace --all-targets -- -D warnings
cargo test --workspace --profile ci
```

`crates/maple/tests/alpha_equivalence_test.rs` uses Ironoak's own Rust parser to audit **all three crates** (`maple`, `maple-core`, `maple-dewpds`) across both raw CST (`const`, `static`, `macro_rules!`, `b"..."`, `br"..."`, banning `from_utf8(b"...")`) and lowered HIR on every `cargo test` run, enforcing `MAX_CORE_AXIOM_LITERALS == 20`, zero ad-hoc identifier matching outside `axioms.rs`, and 9-language polyglot auto-$\alpha$-renaming invariance.

---

## Documentation

- [Architecture & Formal Oracles](docs/architecture.md)
- [Research & Experiment Log (Experiments 1–8, Loops 1–36)](docs/experiment_log.md)
