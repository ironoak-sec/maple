# Maple v3 Architecture — Constructive Witness `(E, pi, x)` SAST

This document explains the mathematical model, crate boundaries, formal oracles, and roadmap for **Maple v3**.

---

## 1. The Core Inversion: From Over-Approximation to Constructive Proof

Traditional SAST tries to answer a **universal** question: *"Can I prove this program has NO bugs?"* Because Rice's Theorem makes universal verification undecidable, traditional engines over-approximate (`may-taint`, `may-alias`, `may-overflow`). Whenever real production code uses an idiom the engine did not anticipate, over-approximation emits a **false positive**, trapping engineering teams in an endless whack-a-mole loop of framework-specific rules and suppressions.

Maple v3 inverts the problem — the exact architectural shift that allowed automated theorem provers (e.g., AlphaProof + Lean) to solve competition mathematics:

> **Separate *Search* (finding a candidate proof) from *Verification* (checking the proof in a formal oracle).**

```mermaid
flowchart TB
    subgraph ProofBoundary["Compile-Time Enforced Proof Boundary"]
        direction LR
        Prover["maple-prover\n(Untrusted Search)\nCannot construct VerifiedWitness"]
        Oracle["maple-oracle\n(Trusted Formal Kernel O_lang)\nHolds OracleMint capability"]
        Finding["maple_core::Finding\nRequires VerifiedWitness(E, pi, x)"]

        Prover -->|"Candidate (E, pi, x)"| Oracle
        Oracle -->|"Pass: mint()"| Finding
        Oracle -->|"Fail: None"| Refuted["Refuted Candidate\n(Counted, Never Reported)"]
    end
```

### Why This Changes the Scaling Law

1. **False positives are bounded by the oracle, not the searcher.** If `maple-prover` explores a wild candidate path or tries an aggressive heuristic, `maple-oracle` refuses to mint a `VerifiedWitness` unless the concrete witness `(E, pi, x)` actually violates `O_lang`.
2. **Recall scales monotonically.** Upgrading search (deeper interprocedural slicing, SMT constraint solving, or `maple-nn` neural search guidance) can only discover *more* valid witnesses without breaking precision on clean repos like Django.
3. **Zero whack-a-mole rules.** Instead of listing thousands of framework quirks, every primitive is defined by an objective mathematical specification.

---

## 2. Crate Dependency Graph & Responsibilities

```mermaid
graph TD
    Core["maple-core\n(#![forbid(unsafe_code)])\nPrimitive, LangSpec, EntryPoint,\nOracleMint -> VerifiedWitness, Finding"]
    Ironoak["ironoak + ironoak-hir\n(Assembly CSTs + Pure-Syntax HIR)"]
    Graph["maple-graph\n(#![forbid(unsafe_code)])\nParallel Parse + Strict Entry Discovery E"]
    Oracle["maple-oracle\n(#![forbid(unsafe_code)])\nP1 AST/Path/Origin + P2 Typestate + P3 Arith"]
    Prover["maple-prover\n(#![forbid(unsafe_code)])\nP1/P2/P3 Candidate Synthesizers + Guard Joins"]
    NN["maple-nn\n(Pure-Assembly ARMv9 SME2 / x86 AVX2)\nFuture Neural Search Policy"]
    CLI["maple\n(#![forbid(unsafe_code)])\nFacade + CLI + Django/C Witness Suite"]

    Graph --> Core
    Graph --> Ironoak
    Oracle --> Core
    Oracle --> Ironoak
    Prover --> Core
    Prover --> Graph
    Prover --> Oracle
    Prover --> Ironoak
    CLI --> Core
    CLI --> Graph
    CLI --> Prover
```

---

## 3. Strict External Entry-Point Discovery (`E` in `maple-graph`)

A bug witness `(E, pi, x)` is only real if an attacker can actually supply `x` at an external trust boundary `E`. Maple v2 produced hundreds of false positives on Django because it treated internal database drivers (`CursorWrapper.execute`) and local developer CLI tools (`manage.py shell` reading `sys.stdin`) as public HTTP endpoints.

`maple-graph` enforces a strict boundary gate before any proving begins:

```mermaid
flowchart TD
    Fn["Function / Method in HIR"] --> Lang{"Target Language"}
    Lang -->|"C / C++"| CCheck{"main() or non-static\nexported function?"}
    CCheck -->|"Yes"| CE["EntryKind::CEntryPoint"]
    CCheck -->|"No (static helper)"| Skip1["Internal Helper (Not an Entry E)"]

    Lang -->|"Python / JS / TS / Go / Java / PHP / Ruby"| CLI{"Subclasses Command /\nBaseCommand?"}
    CLI -->|"Yes"| CLIGate{"--include-cli enabled?"}
    CLIGate -->|"No (default)"| Skip2["Skip Local CLI Tool"]
    CLIGate -->|"Yes"| CLIE["EntryKind::CliEntry"]

    CLI -->|"No"| WebCheck{"Routed in urls / route decorator /\nView HTTP method /\nreads request.{GET,POST,body,...}?"}
    WebCheck -->|"Yes"| HttpE["EntryKind::HttpHandler"]
    WebCheck -->|"No (internal method / DB driver)"| Skip3["Internal Function (Not an Entry E)"]
```

---

## 4. The Three Formal Oracles (`O_lang` in `maple-oracle`)

### Primitive 1: Dataflow + Grammar (`maple-oracle::p1`)

Instead of regex-matching SQL keywords or guessing whether string concatenation is dangerous, Maple v3 substitutes two concrete inputs — a benign value `b` and an attack payload `a` — into the symbolic template `T(•)` reaching a sink and runs **Ironoak's real pure-assembly parsers** on both:

```mermaid
flowchart LR
    T["Symbolic Template T(•)\ne.g. SELECT * FROM u WHERE name = '•'"] --> B["Render T(mapleval1)"]
    T --> A["Render T(' OR 1=1--)"]
    B --> PB["Ironoak Assembly SQL Parser\n-> AST_benign (N nodes)"]
    A --> PA["Ironoak Assembly SQL Parser\n-> AST_attack (M nodes)"]
    PB --> Diff{"Non-Interference Check:\nM > N and AST_attack != AST_benign?"}
    PA --> Diff
    Diff -->|"Yes (Grammar Breakout!)"| Mint1["Mint VerifiedWitness (P1)"]
    Diff -->|"No (Remains Safe Literal)"| Refute1["Refute (0 FPs)"]
```

| P1 Violation Class | Formal Oracle in `maple-oracle::p1` | Why Safe Code Is Refuted Automatically |
| :--- | :--- | :--- |
| `SqlInjection` (`CWE-89`) | `Ironoak-SQL-AST` (Differential SQL AST) | Parameterized `cursor.execute("... %s", [q])` has no hole in `args[0]`; `int(q)` kills string holes |
| `CommandInjection` (`CWE-78`) | `Ironoak-Bash-AST` (Differential Bash AST) | `subprocess.run(["ping", host])` has no `shell=True`; `shlex.quote` kills holes |
| `CrossSiteScripting` (`CWE-79`) | `Ironoak-HTML-AST` (Differential HTML AST) | `html.escape`, `format_html("<b>{}</b>", q)`, and `content_type="application/json"` cannot mutate HTML AST |
| `CodeInjection` (`CWE-94`) | `Ironoak-CodeEval-AST` (Python/JS AST) | Local `BaseCommand.handle` is excluded from HTTP entries; static strings have no hole |
| `PathTraversal` (`CWE-22`) | `Algebraic-Path-Confinement` | Lexical canonicalization proves whether `../../../../etc/passwd` escapes the base directory prefix; `os.path.basename` / `safe_join` prevents escape |
| `OpenRedirect` (`CWE-601`) | `RFC3986-Origin-Oracle` | Parses `(scheme, authority)` per RFC 3986; guards like `url_has_allowed_host_and_scheme` + fallback joins refute safe redirects |

### Primitive 2: Typestate / Temporal (`maple-oracle::p2`)

Executes a concrete event sequence (`Alloc`, `AllocMaybeNull`, `DeclareUninit`, `Init`, `Free`, `Deref`, `Read`) through a deterministic finite state machine gated by `LangSpec`:

```mermaid
stateDiagram-v2
    [*] --> Uninit: DeclareUninit
    [*] --> Live: Alloc / Init
    [*] --> Null: AllocMaybeNull (inject NULL)

    Uninit --> Live: Init
    Uninit --> UninitRead_VIOLATION: Read (if has_manual_memory)

    Live --> Freed: Free (if has_manual_memory)
    Live --> Live: Deref / Read (Safe)

    Null --> NullDeref_VIOLATION: Deref (if null_deref_is_corruption)
    Null --> Live: Init / Non-null guard

    Freed --> UseAfterFree_VIOLATION: Deref (if has_manual_memory)
    Freed --> DoubleFree_VIOLATION: Free (if has_manual_memory)
    Freed --> Live: Realloc / p = NULL
```

### Primitive 3: Value / Interval (`maple-oracle::p3`)

Evaluates concrete index, fixed-width arithmetic, and division operations strictly under `LangSpec`:

| Language (`LangSpec`) | Manual Memory (`P2`) | Raw NULL Corruption (`P2`) | Fixed-Width Signed Overflow (`P3`) | Negative Indexing `seq[-1]` (`P3`) | Div-by-Zero Trap (`P3`) |
| :--- | :---: | :---: | :---: | :---: | :---: |
| C / C++ | Yes | Yes | Yes (`i32`/`i64`) | **No (OOB!)** | Yes (`SIGFPE`) |
| Python / Ruby | **No** | **No** | **No (BigInt!)** | **Yes (`len + idx`)** | Yes (`ZeroDivisionError`) |
| JavaScript / TypeScript | **No** | **No** | **No (IEEE-754)** | No | **No (`Infinity`/`NaN`)** |
| Java / Kotlin / C# / Go / Rust / Swift | **No** | **No** | Yes | No | Yes |

---

## 5. Path-Sensitive Post-If Join Semantics (Why Real Django Hits 0 FPs)

Real production frameworks heavily use **guard-and-repair** patterns rather than early returns — for example, Django's `views/i18n.py::set_language`:

```python
next_url = request.POST.get("next", request.GET.get("next"))
if (next_url or request.accepts("text/html")) and not url_has_allowed_host_and_scheme(
    url=next_url, allowed_hosts={request.get_host()}, require_https=request.is_secure()
):
    next_url = request.META.get("HTTP_REFERER")
    if not url_has_allowed_host_and_scheme(url=next_url, ...):
        next_url = "/"
response = HttpResponseRedirect(next_url) if next_url else HttpResponse(status=204)
```

`maple-prover` models exact path-sensitive post-if joins across both P1 and P3:

```mermaid
flowchart TD
    In["next_url = untrusted HTTP param"] --> Cond{"not valid(next_url)?"}
    Cond -->|"True (Invalid Branch)"| Repair["Reassign / Re-validate -> next_url = '/'"]
    Cond -->|"False (Valid Branch)"| Valid["valid(next_url) == True"]
    Repair --> Join["Post-If Join:\nSafe on BOTH branches!"]
    Valid --> Join
    Join --> Sink["HttpResponseRedirect(next_url)\n-> Proven Safe (0 FPs)"]
```

---

## 6. Scaling Recall Without Breaking Precision: Search + `maple-nn`

Because `maple-oracle` is a hard mathematical gate, Maple v3 can cleanly integrate deeper proof-search engines on the left side of the oracle boundary:

```mermaid
flowchart LR
    Graph["CodeGraph\n(Whole-Repo Call Graph)"] --> Policy["maple-nn Policy\n(ARMv9 SME2 / AVX2)\nRanks High-Likelihood\n(Entry, Sink) Pairs"]
    Policy --> Search["Deep Proof Search\n(Interprocedural Slicing +\nSMT / Concrete Fuzzing)"]
    Search --> Oracle{"maple-oracle\nO_lang(E, pi, x)"}
    Oracle -->|"Verified"| Witness["VerifiedWitness\n(Guaranteed Real Bug)"]
    Oracle -->|"Refuted"| Feedback["Refutation Feedback\n(Prune Infeasible Branch)"]
```

- **Phase 1 (Shipped in v3.0):** Intra-file + 1-hop helper P1/P2/P3 constructive witnesses with Ironoak Differential AST oracles, Algebraic Path / RFC 3986 oracles, `LangSpec` P2/P3 oracles, and path-sensitive guard/repair joins (`0` FPs on `django/django/`).
- **Phase 2 (Next):** Whole-repo cross-file call-graph slicing (views → services → models/repositories), middleware/DI propagation, and SMT/symbolic constraint solving for multi-branch path conditions `pi`.
- **Phase 3 (AlphaProof Loop):** Wire `crates/maple-nn` (`ARMv9 SME2 FMOPA` / `x86_64 AVX2+FMA`, trained via `tools/wsp/`) strictly as a **search-priority / tactic policy** guiding which cross-file paths `maple-prover` explores first — never emitting unverified ML predictions as findings.
