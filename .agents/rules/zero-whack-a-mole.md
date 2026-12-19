---
trigger: always_on
description: Strict definition of whack-a-mole and non-negotiable anti-cheating gates for Maple
---

# Zero Whack-a-Mole Rule (Maple)

Read [docs/experiment_log.md](../../docs/experiment_log.md) and [AGENTS.md](../../AGENTS.md) before proposing or writing code.

## What "Whack-a-Mole" Means

Whack-a-mole is **optimizing for benchmark recall or fixing a failing test by adding API, framework, library, or stdlib identifier names to Maple** instead of reasoning from program structure and host-language semantics. We already tried and reverted **both** levels:

1. **Level 1 — Framework & Rule Whack-a-Mole *(Archived in `archive/v2-overapprox`)*:**
   - Hardcoding framework names (`django`, `flask`, `spring`, `express`, `gin`, `laravel`, `rails`, `HttpServletRequest`, `url_has_allowed_host_and_scheme`), route decorators, request field tables, or over-approximating heuristic taint rules.
   - Fails under identifier renaming and explodes into thousands of FPs on real repos (`4,801` on `php-src`, `413` on `django`).
2. **Level 2 — Stdlib-Shim Whack-a-Mole *(Reverted in `3fca140`)*:**
   - Banning framework names in the analyzer, then sneaking hand-coded stdlib emulations into `axioms.rs` or `kernel.rs` one benchmark miss at a time (`HashMap`, `ArrayList`, `StringBuilder`, `unquote_plus`, `htmlspecialchars`, `shlex.quote`, `os.path.join`, `FileInputStream`, `ProcessBuilder`, `fgets`, `scanf`, `getenv`, `$_GET`, `preg_match`, `String.equals`, etc.).
   - Rebranding stdlib API lists as "language-spec axioms" or "structural heuristics" is STILL whack-a-mole — there are 50,000+ stdlib methods across 15+ languages.

## The Alpha-Equivalence Litmus Test

If renaming every non-keyword identifier (`htmlspecialchars → f`, `trim → f`, `request → r`) breaks a rule or changes a finding, that rule depends on a name dictionary — **do not add it.**

## Hard Behavioral Prohibitions

- **NEVER** add framework, library, or stdlib API names to Maple to make a benchmark score go up.
- **NEVER** weaken Hard Gate 1 (`maple-oracle` Concrete HIR Proof Kernel — halts & rejects on `Unknown`) or Hard Gate 2 (`alpha_equivalence_test.rs` — zero exempted files, `MAX_AXIOM_LITERALS <= 20`, zero ad-hoc string matching outside `axioms.rs`).
- **NEVER** propose pulling entire third-party dependency chains (Python/PHP/Java package trees) or heavyweight external runtime toolchains as an easy fallback.
- If a case fails because an external call's body is absent (`CallTarget::External`), **report that boundary honestly** rather than faking it with a shim.
