# AGENTS.md — Maple Engineering Constitution & Specification

This document is the authoritative engineering specification for AI coding agents and contributors working on **Maple**.

---

## 1. What Maple Is

Maple is a **zero-dependency, two-stage pure-assembly neuro-symbolic polyglot SAST engine** built on [Ironoak](https://github.com/ironoak-sec/ironoak). It combines:
- **Stage 1 (Deterministic Symbolic Code — Zero ML):** Ironoak's 23-language assembly CST parser, Maple's `maple-ir` MIR lowerer, the 4 core primitive crates (`maple-dataflow`, `maple-typestate`, `maple-value`, `maple-posture`), `maple-runtime` NEON/SSE2 hot paths, `maple-invariants` whole-repo contract mining, and `maple-witness` concrete MIR execution & differential non-interference proving.
- **Stage 2 (Pure-Assembly CPU Neural Runtime — `crates/maple-nn`):** Optional local transformer triage & discovery executing in hand-written **ARMv9 `SME2` / `SME` / `I8MM` / `SDOT` / `NEON`** and **x86_64 `AVX2+FMA` / `SSE2`** assembly (`MAPLENN1`/`MAPLENN2`), paired with zero-gradient Weight-Space Programming (`tools/wsp/`).

See [docs/architecture.md](docs/architecture.md) for full stage, crate-DAG, and assembly dispatch diagrams.

### The 4 Fundamental Bug Classes

Every SAST/IaC vulnerability Maple solves reduces to **4 mathematical primitives** — never an open-ended pile of framework-specific regexes:

| Primitive | Core Question | Examples |
| :--- | :--- | :--- |
| **1. Dataflow + Grammar** | Does untrusted input reach a sink with surviving breakout chars? | SQLi, XSS, CMDi, Path Traversal, SSRF, XXE, Deser, Open Redirect, Codei, LDAPi, XPath, SSTI, CRLF |
| **2. Typestate (Temporal)** | Does an object undergo an illegal state transition over time? | UAF (free → use), Double-Free, Memory Leak, Null Deref, Unclosed Resource |
| **3. Value / Interval** | Can a numeric value violate a bounds/hardware invariant? | Buffer OOB, Integer Overflow, Divide-by-Zero |
| **4. Posture / Absence** | Is an unsafe static config present, or is a required guard missing? | Weak crypto/TLS, IAM/K8s/S3/CDK misconfig, Secrets, Missing Auth / IDOR |

---

## 2. Hard Invariants (NEVER VIOLATE)

1. **Zero Third-Party Dependencies:**
   - All 13 workspace crates depend strictly on `ironoak`, `ironoak-hir`, `ironoak-ir`, workspace crates, and Rust `std`. Never add external crates to `Cargo.toml`.
2. **`#![forbid(unsafe_code)]` on 11 of 13 Crates:**
   - Only `crates/maple-runtime/src/lib.rs` and `crates/maple-nn/src/{ffi.rs,ffi_dispatch.rs}` may invoke `unsafe` (strictly for audited `extern "C"` assembly FFI functions). All other crates and all other `maple-nn` modules MUST keep `#![forbid(unsafe_code)]`.
3. **Cross-Architecture Assembly Parity (`crates/maple-runtime` & `crates/maple-nn`):**
   - Keep AArch64 (`aarch64.S`, `nn_aarch64.S`, `nn_aarch64_sme.S`, `nn_aarch64_sme2.S`) and x86_64 (`x86_64.S`, `nn_x86_64.S`, SysV + Win64 COFF) strictly behavior-identical with zero heap allocations inside assembly.
   - Maintain exact C-ABI v3 struct sizes/offsets (`offset_of!`/`size_of!` assertions + `docs/abi.md` + `include/`).
   - Whenever touching assembly, verify native tests AND cross-compile `clang -c` checks across all macOS/Linux/Windows ARM64 & x86_64 targets.
4. **Benchmarks Are Strictly Read-Only (Zero Leakage):**
   - `ironoak-sast-bench` is **STRICTLY READ-ONLY**. Never edit corpora, ground truth, or evaluation scripts. Never overfit to benchmark filenames, variable names, or synthetic idioms, and NEVER use benchmark data in any Stage-2 model training, distillation, or WSP step.
5. **Warning-Free Builds, Clean Size Bounds & Portability:**
   - `cargo fmt --all --check`
   - `cargo clippy --workspace --all-targets -- -D warnings`
   - `cargo test --workspace --profile ci`
   - Zero `#[allow(...)]`, zero hardcoded local machine paths (`/Users/...`), and keep every production `.rs` file `<= 1,499` lines.

---

## 3. Anti-Whack-a-Mole & Anti-Benchmaxing Constitution

### What "Whack-a-Mole" Actually Means (Read Before Writing ANY Code)

**Whack-a-mole is NOT just naive regexes or `func.contains("sanitize")` hacks.** Even "smart", Red-Teamed, 200-line Rust code is **still whack-a-mole** if it solves **one library, one API shape, one template engine, or one benchmark case at a time** instead of strengthening a general compiler, IR, or grammar primitive.

You are doing **whack-a-mole** if ANY of these are true:
- **Per-library imperative code:** You see a benchmark FP/FN using Library X (`Pydantic`, `Zod`, `Blade`, `XStream`, `Jackson`, `JAX-RS`, `Laravel`, `Symfony`, `Marshmallow`, `class-validator`, `Rails validates`, `Parsedown`, `minijinja`, `ERB`, ...) and write a custom `if method_lower == "..."` branch, custom string scraper, or custom `HashSet<u16>` field on `FnBuilder` specifically for Library X.
- **Reinventing a parser with ad-hoc byte scans:** You write a hand-rolled scanner looking for `<script`, `href=`, `on*=`, `SELECT`, `;`, or quotes inside `maple-lower` instead of using **Ironoak's real assembly parser** in `maple-verify`.
- **Symptom patching (the Red-Team bloat trap):** A Red-Team bypass breaks your special-case `if` branch, so you add 50 more lines of special-case checks to patch *that* branch — instead of realizing the special-case branch shouldn't exist at all.
- **Unbounded code growth per new library:** Adding support for the N+1th framework or API requires writing N+1th imperative Rust function in `lower/` instead of either (a) working automatically via language/IR semantics, or (b) adding a 3–5 line declarative data row in `effects.rs`/`catalog.rs`.
- **Benchmark-case chasing:** You inspect a failing benchmark file and write logic shaped around that specific idiom rather than asking *"what general language, CFG, dataflow, typestate, interval, or grammar property is Maple missing?"*

#### Side-by-Side: Whack-a-Mole vs. Real Engineering

| Whack-a-Mole (REJECTED — even if Red-Teamed!) | Real First-Principles Engineering (REQUIRED) |
| :--- | :--- |
| Writing 4 separate HTML/attribute byte-scanners in `lower/` for ERB, Jinja2, Blade, and XSLT | **1** unified `verify_template_xss` in `maple-verify` that substitutes sentinels and runs **Ironoak's real HTML+JS assembly parser** |
| Writing 10 bespoke string scrapers (`compile_zod_schema_expr`, `compile_php_laravel_rule_expr`, `prescan_py_schema_classes`, `prescan_ts_class_validator_fields`, ...) | Body-driven inter-procedural IR summary synthesis, language-spec type narrowing, and general algebraic regex/charset compilation |
| Adding 6 separate `HashSet<u16>` fields to `FnBuilder`/`FlowSnapshot` (`jackson_default_typing_vars`, `safe_deser_vars`, `parsedown_safe_vars`, `xslt_unsafe_escaping_vars`, ...) | **1** generic dual-lattice typestate (`ts_must_safe` ∩ / `ts_may_unsafe` ∪) driven by compact declarative data rows in `effects.rs` |
| Checking `if method_lower.contains("streamingoutput")` to lift one Java anonymous class | Generically lifting **any** Java anonymous subclass body / return-capture via standard language semantics |
| Duplicating an API special case in both `lower/call.rs` and `lower/flat.rs` | Expressing the boundary contract once as declarative data in `effects.rs`, executed identically by both lowerers |

#### Mandatory 3-Question Litmus Test (Before Writing Any Change)
1. **Unseen-library test:** *"If a completely different library or in-house wrapper did the exact same thing with a different name, would my fix still work?"* If **no**, you are probably writing whack-a-mole — push the fix down to Ironoak grammar, IR/CFG dataflow, inter-procedural summary inference, or the differential AST prover.
2. **Data-vs-code test:** *"If this truly is an external stdlib/boundary API contract (source, sink, typestate transition, template render), can it be a 3–8 line declarative row in `effects.rs` / `catalog.rs` with ZERO new code in `lower/`?"* If **no**, stop and redesign the general primitive.
3. **Code-size test:** *"Does this change shrink or simplify the architecture, or does it bolt another bespoke `if` branch onto `lower/call.rs`?"* Never trade +200 lines of library-specific code for +5 benchmark cases.

---

### Hard Anti-Whack-a-Mole Laws

Maple MUST NEVER degenerate into a whack-a-mole pattern matcher. **The following patterns are STRICTLY FORBIDDEN and will be REJECTED on sight:**

1. **NO Framework, Library, Repo, or Benchmark Name Lists:**
   - Never hardcode framework/ORM/CMS/repo names (`django`, `laravel`, `symfony`, `wordpress`, `codeigniter`, `nextjs`, `struts`, `cakephp`, `do_action`, `apply_filters`, `beautifulsoup`, `SolvedDependency`) or benchmark identifiers (`owasp`, `juliet`, `benchproctor`, `castle`, `BenchmarkTest`, `sard_phpo`) to suppress findings or inflate scores.
2. **NO Blind Name-Based Sanitizer / Validator Guesses:**
   - Never clear `ALL_INJECTION_HAZ` (or any hazard) solely because an unknown function's name matches `starts_with("check_")`, `starts_with("is_valid")`, `starts_with("is_safe")`, `starts_with("validate")`, `contains("sanitize")`, `contains("allow")`, `contains("safe")`, etc.
   - Sanitization MUST be proven via:
     - **Body-driven IR/CFG analysis** (inter-procedural summary synthesis, universal character-checking loops with CFG dominators, closed-delimiter token synthesis), OR
     - **Exact stdlib / RFC / language-spec contracts** (e.g., `html.escape`, `int()`, `escapeshellarg`, `basename`, `realpath` + strict trailing separator), OR
     - **Exact algebraic charset compilation** (`compile_anchored_regex_charset_for_lang`, proven immutable constant string-literal collections).
3. **NO Blind Guard Method Matching Without Argument Verification:**
   - Never clear hazards on `.matches()`, `.preg_match()`, `.test()`, `.startswith()`, `.contains()`, `.includes()`, `.equals()`, or `in_array()` without verifying the actual regex pattern (anchored, no `/m`/`/x`/top-level `|`, no `.` wildcard), the actual prefix/base (canonicalized + trailing separator), or the actual immutable constant allowlist!
4. **NO Variable-Name Substring Heuristics:**
   - Never suppress sinks using variable-name substrings (`arg.contains("stream")`, `arg.contains("body")`, `callee.contains("printwriter(sw")`, `callee.contains("buf")`). Track real static/inferred types (`var_resolved_type`) and IR provenance!
5. **NO Directory/Filename String Skipping:**
   - Never suppress findings by matching path segments like `test/`, `tests/`, `spec/`, `testsuite/`, or `*_test.go`. Detect unit tests strictly from AST/type/annotation/inheritance semantics (`*testing.T`, `@Test`, `[Fact]`, `#[test]`, `@pytest.mark.*`, `TestCase` inheritance — never `@Before`/`@After` which collide with AOP!).
6. **NO Unparsed-Text `.contains(...)` Security Checks:**
   - Never scan `arg[0]` (the untrusted payload!) for safety flags (`SafeLoader`, `LIBXML_NONET`, `allowed_classes`).
   - Always strip comments/strings or inspect CST structure directly; handle escape sequences (`\x65`, `\u0065`), optional chaining (`?.`, `?[`, `?->`), JS getters/spreads/`__proto__`, and PHP comments.
7. **NO Unsound Single-Pass Multi-Byte Removals:**
   - Single-pass `replace("..", "")`, `replace("../", "")`, and `replace("\r\n", "")` are trivially bypassed (`"....//"`, `"\r\r\n\n"`, bare `"\n"`). Single-pass literal removal is sound ONLY for single-byte ASCII literals (`unesc.len() == 1 && unesc[0] < 128`) and JS/TS regex `.replace` requires `/g`.
8. **NO Heuristic Shadowing of Deterministic Sinks:**
   - Never neutralize deterministic `catalog.rs` `OP_SINK`s via Layer-4 RTA, bare leaf-name import collisions, open-world CHA, subclassable types, variadic callees, or bare class-method shadowing in Python/PHP/JS/Ruby. Require proven `exact_closed_world_calls`.
9. **NO Recall-Weakening Shortcuts to Pad FP Numbers:**
   - Never remove real security sinks (`File.Exists`/`os.path.exists` existence oracles, loopback dynamic-port SSRF, whole-payload constructors) to lower FP counts. Fix FPs via sound containment, origin, or dataflow proofs.
10. **UTF-8 Safety Everywhere:**
    - Never slice `&str[byte_idx..]` at an unverified byte index and NEVER cast raw UTF-8 bytes via `b[i] as char` (Latin-1 corruption!). Match on `&[u8]` or slice at ASCII/verified `is_char_boundary` offsets.
11. **NO Silent Fallthrough Preservation on Rejected Transforms & NO Cross-Function Local Constant Leakage:**
    - When a string/charset/sanitizer transform (e.g., `.replace(pat, repl)` / `re.sub`) is rejected because `repl` re-introduces previously stripped bytes or is dynamic, **NEVER** just return `None` and fall through to `OP_COPY` (which copies prior `OP_SANITIZE` hazard clears and `var_stripped_chars`!). Re-base from pre-sanitized provenance (`var_pre_strip_var`) and algebraically widen the surviving charset.
    - When proving path containment (`is_relative_to` / `startsWith`), reject **all** root & relative-dot bases (`"/"`, `"\\"`, `"C:\\"`, `"C:/"`, `"."`, `"./"`, `".."`, `"../"`, and local `base = Path("/")` variables), not just `"/"`.
    - File-level constant prescans (`module_const_strs`) MUST NEVER capture method-local indented `const`/`final` declarations or keep conflicting multi-definition constants across sibling functions.
12. **Lexical Literal Exactness & Relational Confinement Taint Transfer:**
    - Never validate a quoted string literal using bare `starts_with(q) && ends_with(q)` (which matches `"/var/uploads" + attacker + "/"` and `#"a"# + u + #"/"#`!): walk the interior bytes respecting escapes and reject premature closing delimiters or overlapping prefix/suffix lengths.
    - Raw-literal syntax is strictly language-specific: `"""..."""` is raw in Kotlin/C# ONLY, NEVER in Python/Java/Swift (which require `r"""..."""` or `#"""..."""#`).
    - Relational path confinement (`canonical(join(B, U)).startsWith(B + sep)`) proves `cand ⊆ B`, NOT that `B` itself is untainted: when `B` is a typed directory parameter (`File`/`Path`/`URL`), transfer `B`'s taint onto `cand` (`cand := sanitize(cand, HAZ_PATH) ⊔ B`) so inter-procedural callers passing attacker-controlled `File(rawDir)` STILL fire Path Traversal!
13. **Strict Layer Separation (`ironoak-hir` vs. `maple-lower` vs. `maple-verify`):**
    - **`ironoak-hir` (upstream in Ironoak) MUST contain ZERO security logic** (no taint, sinks, sanitizers, rules, or library names). Its single universal CST→HIR engine (`roles.rs` + `universal.rs`, plus `flat.rs` strictly for Ironoak's 3 balanced-token-tree grammars: Kotlin, Swift, Ruby) ONLY lowers Ironoak CSTs into the universal 18-type `HirFile` (including exact string/regex unescaping).
    - **`crates/maple-lower/src/compiler.rs` MUST contain ZERO raw CST (`NodeRef`) code and ZERO third-party library `if`-trees.** It compiles `ironoak_hir::HirFile` into `MapleInst` Micro-IR using language-agnostic semantics ONLY.
    - All external API boundary contracts (`Source`, `Sink`, `Sanitizer`, `Typestate`, `Template`, `Direct`) MUST live as compact **declarative static data tables** in `crates/maple-lower/src/catalog.rs` — NEVER as imperative `if`-ladders.
14. **ZERO Ad-Hoc HTML/XML/SQL/Shell Template Byte-Scanners in `maple-lower`:**
    - Never hand-roll byte/substring scanners in `maple-lower` to check `<script>`, `<style>`, `href=`, `on*=`, or HTML/SQL/Bash breakout contexts for ERB, Jinja, Blade, XSLT, or any other template engine.
    - ALL template XSS/injection proofs MUST flow through the single unified Ironoak-backed verifier in `crates/maple-verify/src/secondary.rs` (`verify_template_xss`, `verify_html_sink`, `prove_differential_ast`).
15. **No Monolith Creep:**
    - Keep Ironoak's `crates/hir/src/{roles.rs,universal.rs}` purely structural and cross-language (never add per-language copy-pasted CST walkers), keep `crates/maple-lower/src/` strictly HIR-based and language-agnostic, and keep every production `.rs` file `<= 1,499` lines. Never bolt per-library `if` branches onto the compiler.

---

## 4. The First-Principles Engineering Ladder

When diagnosing ANY false negative (FN) or false positive (FP), fix it at the **lowest, most general layer** in this exact order:

1. **Syntax / Parse Drop → Fix Ironoak (`grammars/<lang>/src/lib.rs`)**:
   - If a valid language construct fails to parse or produces `(ERROR)` nodes, add the standard ISO/spec grammar production to Ironoak (zero repo-specific hacks, DoS-bounded ABI v4).
2. **CST Normalization / Unescaping Drop → Fix Pure-Syntax Frontend (`crates/hir/src/{roles.rs,universal.rs}` or `unescape.rs`)**:
   - If Ironoak parsed the construct cleanly but `HirFile` lost a statement, call, closure, type, or literal unescape, fix that one language's pure-syntax frontend (ZERO security logic!).
3. **Dataflow / CFG / Guard / Typestate / Linking Loss → Fix Language-Agnostic Compiler (`crates/maple-lower/src/{compiler.rs,linker.rs,charset.rs,catalog.rs}`)**:
   - Fix HIR→Micro-IR lowering once across **all 14 languages**, improve algebraic `charset.rs`, tighten closed-world `linker.rs`, or add a 3–8 line declarative row in `catalog.rs`.
4. **Inter-Procedural / Runtime Precision → Fix Runtime & Engine (`crates/maple-runtime` + `crates/maple/src/engine.rs`)**:
   - Improve CFG fixed-point solving, assembly Kleene summary composition, and parallel 8 MiB execution.
5. **Breakout / Containment / Origin / Template Proof → Fix Ironoak Provers (`crates/maple-verify/src/secondary.rs`)**:
   - Strengthen the 7-grammar Ironoak Differential AST Prover, `verify_template_xss`, Path Containment Prover, and RFC 3986/WHATWG URL Origin Prover.

---

## 5. Mandatory Red-Team Verification Gate (Every Change)

Every new sanitizer, guard, charset rule, prover rule, lowering rule, or shadowing rule MUST ship with unit + end-to-end tests proving **BOTH**:
- **Soundness (Exploit / Bypass PoCs MUST STILL FIRE):**
  - Try concrete payloads: multiline `/m`, `/x`, `/y` (JS sticky), `/A` (PHP `PCRE_ANCHORED`), `preg_match(..., $offset)` 5th arg, `std::regex::egrep`/`basic`/`multiline`, `REG_NEWLINE`, `^a|b$`, `$` trailing `\n`, `....//`, `\r\r\n\n`, `.replace("\r","").replace("\n","").replace("a","\r")`, `for (char c : data) { if (c == '\r') out += "\n"; ... }`, `[hex].pack("H*")`, `render inline: "<%=  raw(x) %>"` / `<%-= x %>` / `<% _erbout << x %>` / `<a href='<%= h(x) %>'>`, `{{ x |  safe }}` / `<a href=" {{ x }}">` / `set_auto_escape_callback`, `Blade::render('<a href="{{ $url }}">x</a>', ...)` / `Blade::render('<script>{{ $x }}</script>', ...)` / `Blade::render('<?php echo $x; ?>', ...)`, XSLT `<a href="{$url}">` / `<script><xsl:value-of select="$x"/></script>` / `<xsl:attribute name="href">` without `disable-output-escaping`, XStream `allowTypesByWildcard(new String[]{"**"})` / `allowTypesByRegExp(new String[]{".*"})`, retroactive/one-branch `preg_match('#^(asc|desc)$#', $data)` after `preg_replace('/[^a-z\n]/', '', $x)`, conditional `ini_set('yaml.decode_php', '0')` after `ini_set('yaml.decode_php', '1')`, early `return Ok(())` before regex validator, `canon.to_string_lossy().starts_with("/var/uploads")`, `upload_path.file_name()` (multipart), `/var/www/uploads_secret` (prefix-boundary), `"/var/uploads" + attacker + "/"`, `C:\` / `./` / `../` / `base = Path("/")`, inter-procedural `writeUnder(entry, File(rawDir))`, Kotlin `"""\\."""` vs Python `"""\\."""`, `//evil.com`, `/\evil.com`, `file://allowed.com/etc/passwd`, `http://127.0.0.1:{port}`, `https://:8080/`, `new URI("https", "allowed.example", raw, null, null)` + `u.getHost().equals("allowed.example")` -> `sendRedirect(raw)`, `jsonschema.validate(raw, {"pattern": "^[a-zA-Z0-9]+$", "description": "'enum'"})`, `setHeader("Set-Cookie", getHeader("Set-Cookie") + "; Path=/, sid=" + tok)`, TS `@Matches(/^[a-z]+$/, { groups: ['admin'] })` / `@Matches("^[a-z]+$", "m")` / `validateSync(otherObj)`, `flag && z.string().regex(/^[a-z]+$/).parse(raw)` / `z.string().regex(...).transform(...).parse(raw)` / `.catch(raw)`, PHP `$this->data = intval($this->data) . $_GET['x']` / `return; $this->data = intval($this->data)` / `$cond && ($this->data = intval($this->data))`, `str_replace("\n", "", addslashes($_GET['x']))` into `system("cat '$t'")` or XPath, SQL comment breakout `-- $hole` with `\n`, `C:\dir\x:ads`, mutated collections (`append`/`push`/`+=`/`\array_push`/`array_splice`), local shadowing, cross-function local `const` collision, dynamic `shell` options, `execFile("ls", [u], getOpts(() => ({ shell: true })))`, `execFile("ls", [u], (function(){ return { shell: true }; })())`, Bash `[[ "$x" =~ "$re" ]]` / `[[ "$_auth" == "*@*" ]]` / `^https?://.*$` + `sed` spoofing, PHP `new class("safe") { public function get() { $this->v = $_GET['x']; return $this->v; } }` / sink inside getter, Python `["safe", [y for y in [raw]]]` & `{"a": "safe", "b": [y for y in [raw]]}`, JS `[raw].map((_, __, arr) => arr[0])`, `env -S`, `arg[0]` smuggling, `static_cast<char>`, PHP `$arr += $_GET`, De Morgan `!(valid(x) || is_admin)`.
- **Precision (Provably Safe Cases MUST BE SUPPRESSED):**
  - Verify the general theorem cleanly proves safety without framework/benchmark names.

---

## 6. Repository Map & Commands (13 Zero-Dep Crates + WSP Toolkit)

| Path | Purpose |
| :--- | :--- |
| `crates/maple-abi` | `#![no_std]`, `#![forbid(unsafe_code)]` C-ABI v3 structs, capability/typestate masks, `MapleCharSet128`, 21-opcode Micro-IR |
| `crates/maple-runtime` | Hand-written AArch64 NEON & x86_64 SSE2 (+ Win64 COFF) assembly hot paths (`maple_solve_cfg`, `maple_compose_summaries`, `maple_index_lines`, `maple_scan_bytes`, `maple_infer_int8`) |
| `crates/maple-nn` | 100% pure-assembly CPU transformer runtime (`ARMv9 SME2 F16F32 FMOPA`, `SME`, `I8MM SMMLA`, `SDOT`, `NEON`, `x86_64 AVX2+FMA`, `SSE2`), `MAPLENN1`/`MAPLENN2` loader, embedded BPE tokenizer, `[CLS]`-only final-layer pruning |
| `crates/maple-ir` | `#![forbid(unsafe_code)]` universal `ironoak-hir → MIR` CFG lowerer |
| `crates/maple-lower` | `#![forbid(unsafe_code)]` declarative SAST + IaC/CDK/Dockerfile catalog (`catalog.rs`), regex-to-`CharSet128` algebra, boundary specs |
| `crates/maple-dataflow` | `#![forbid(unsafe_code)]` Primitive 1: inter-procedural taint, summary extraction, 7-grammar Ironoak Differential AST prover, Path/URL origin provers |
| `crates/maple-typestate` | `#![forbid(unsafe_code)]` Primitive 2: temporal memory/resource/protocol typestate |
| `crates/maple-value` | `#![forbid(unsafe_code)]` Primitive 3: intervals, linear constraints, string/SMT bounds |
| `crates/maple-posture` | `#![forbid(unsafe_code)]` Primitive 4: imperative AWS CDK v2 + declarative IaC (HCL/K8s/CFN/ARM/Docker/Ansible) & static polyglot analyzers |
| `crates/maple-invariants` | `#![forbid(unsafe_code)]` whole-repo return-check, lock-dominance, and lifecycle contract miner |
| `crates/maple-witness` | `#![forbid(unsafe_code)]` under-approximating Concrete MIR Witness VM + Differential Failure-Injection Non-Interference |
| `crates/maple-mir` | `#![forbid(unsafe_code)]` unified Stage-1 MIR interprocedural solver orchestrating Primitives 1–4, invariants, and concrete witnesses |
| `crates/maple` | `#![forbid(unsafe_code)]` parallel repo scanner, Stage-1→Stage-2 LPT work-stealing bridge (`nn_triage.rs`, `nn_discover.rs`), `.ioq` bridge, SARIF 2.1.0, CLI |
| `tools/wsp/` | Zero-gradient Weight-Space Programming toolkit (analytic SAST transformer compiler + basin-aware SLERP/TIES weight-space surgeon + null-space spurious-bias orthogonalizer) |

```sh
cargo fmt --all --check
cargo clippy --workspace --all-targets -- -D warnings
cargo test --workspace --profile ci
PYTHONPATH=tools/wsp python3 -m unittest discover -s tools/wsp -p 'test_*.py' -v
cargo build --release -p maple --bin maple
```
