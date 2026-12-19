---
trigger: always_on
description: Post-HIR architectural roadmap for Maple (P2/P3 first via Normalized CFG + Constructive Witnesses, P1 external seam parked)
---

# Maple Post-HIR Architectural Direction

Maple proves vulnerabilities via **Constructive Witnesses $(E, \pi, x)$** — a real structural entry point $E$, a feasible path $\pi$, and a concrete input $x$ verified by an independent formal oracle (Hard Gate 1).

## First-Principles Primitive Split

- **Primitive 3 (Value / Domain / Bounds) — 100% Host-Language Intrinsic:**
  - OOB indexing (`a[i]`), div/mod by zero, null deref (`*p` / unguarded `T?` / `Option<T>`), fixed-width integer overflow, sign/truncation bugs.
  - Fault oracle $\Phi$ comes purely from host-language operational semantics (`HirType` + `LanguageSemantics`). Zero API names required.
- **Primitive 2 (Typestate / Lifecycle) — Intrinsic Half First:**
  - UAF (`free`/`delete` → use), double-free/double-delete, uninitialized read, dangling stack pointer escape (`return &local`), and **asymmetric path-invariant leaks** (e.g., 4 exits release `r` via `goto cleanup`/`defer`/`with`/`using`, 1 error exit forgets).
- **Primitive 1 (Dataflow + Grammar Breakout) — Intentionally Parked:**
  - Guest grammar breakout on constructed strings is mechanically provable via Ironoak's SQL/HTML/Bash parsers, but opaque external sanitizer/sink calls (`CallTarget::External`) hit the alpha-equivalence wall on isolated files.
  - Keep a clean `CallTarget::External` boundary seam in the post-HIR IR; do **not** invent P1 heuristics or stdlib shims while P1's external-contract primitive is being designed.
- **Primitive 4 (Static Config Posture):** Intentionally decoupled from $(E, \pi, x)$.

## Target Post-HIR Architecture (Build This Next)

Ironoak (`deeff49c+`) now provides the complete compiler-frontend contract (`ironoak-hir` + `ironoak-ir::WorkspaceIr`). Build Maple's next layer cleanly on top of it:

1. **Pin & Consume Ironoak's Hardened Contract:**
   - Structural entry discovery from `WorkspaceIr` (`CallTarget::Internal`/`Ambiguous`/`External`, `resolved_callers_by_sym`) + `HirVisibility`/`is_exported`/`is_extern`/`is_static` — zero framework heuristics.
   - Types & semantics from `ironoak_hir::{HirType, parse_type, LanguageSemantics}`.
2. **Normalized Post-HIR CFG (100% Language-Neutral):**
   - Lower `HirFn` across all 15 procedural modes into explicit Basic Blocks with:
     - Explicit `Goto`/`Label` edges (C/C++/Go/C#/PHP),
     - Explicit LIFO `Defer` (Go/Swift) and `ScopedResource` (`With`/`Using`/`Lock`/`Fixed`) / `Try.resources` / `finally` cleanup edges on **every** exit,
     - Explicit `Internal(fn_id)` vs `External(module, sym)` call tags from `WorkspaceIr`,
     - Explicit `HirType`, fixed `array_dims`, `SizeOf`, `Slice`, `Range`, `Delete`, and `HirParamMode` (`ByRef`/`ByMutRef`/`Out`) facts.
3. **Backward Fault-Driven Witness Synthesis (P3 + Intrinsic P2):**
   - Start from candidate fault sites in the Normalized CFG, walk backward through CFG + `WorkspaceIr` callers to structural entry $E$, solve branch constraints for concrete input $x$, and verify $(E, \pi, x)$ on **Hard Gate 1** (Concrete HIR Proof Kernel).
4. **Upstream Frontend Fixes Stay in Ironoak:**
   - Any missing grammar production, type classification, or HIR lowering gap gets fixed upstream in `ironoak-sec/ironoak`, never hacked around in Maple.
