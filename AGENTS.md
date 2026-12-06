# AGENTS.md — Maple Engineering Constitution & Specification

This document is the authoritative engineering specification for AI coding agents and contributors working on **Maple**.

---

## 1. What Maple Is

Maple is a **zero-dependency, hand-written assembly-powered polyglot SAST engine** built on [Ironoak](https://github.com/ironoak-sec/ironoak). It combines Ironoak's 23-language assembly CST parser with Maple's own AArch64 NEON (`aarch64.S`) and x86_64 SSE2 (`x86_64.S`) dataflow, typestate, and INT8 inference runtime.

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
   - The workspace depends strictly on `ironoak`, `ironoak-ir`, workspace crates (`maple-abi`, `maple-runtime`, `maple-lower`, `maple-verify`), and Rust `std`. Never add external crates to `Cargo.toml`.
2. **`#![forbid(unsafe_code)]` Outside `maple-runtime`:**
   - Only `crates/maple-runtime` may invoke `unsafe` (strictly for its 5 audited `extern "C"` assembly FFI functions). All other crates MUST keep `#![forbid(unsafe_code)]`.
3. **AArch64 & x86_64/Win64 Assembly Parity (`crates/maple-runtime`):**
   - `aarch64.S` (Mach-O & ELF) and `x86_64.S` (SysV Mach-O/ELF + Win64 COFF thunks) MUST remain strictly behavior-identical with zero heap allocations inside assembly.
   - Maintain exact C-ABI v3 struct sizes/offsets (`offset_of!`/`size_of!` assertions + `docs/abi.md` + `include/`).
   - Whenever touching `crates/maple-runtime`, verify BOTH native tests AND Rosetta `cargo test -p maple-runtime --target x86_64-apple-darwin --profile ci`.
4. **Benchmarks Are Strictly Read-Only:**
   - `/Users/tom/ironoak-sast-bench` is **STRICTLY READ-ONLY**. Never edit corpora, ground truth, or evaluation scripts. Never overfit to benchmark filenames, variable names, or synthetic idioms.
5. **Warning-Free Builds, Formatting & Rust 1.100+ CI Hygiene:**
   - `cargo fmt --all --check`
   - `cargo clippy --workspace --profile ci --all-targets -- -D warnings`
   - `cargo test --workspace --profile ci`
   - Note: CI runs newer stable Rust (1.100+), which enforces strict `clippy::needless_range_loop`, `clippy::needless_bool`, and manifest lints — avoid `for i in 0..n { a[i] }` single-slice loops and trailing `if cond { return true; } false` guards.

---

## 3. Anti-Whack-a-Mole & Anti-Benchmaxing Constitution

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
13. **ZERO Third-Party Library / Framework `if`-Trees in `maple-lower/src/lower/`:**
    - The compiler lowerer (`crates/maple-lower/src/lower/`) implements **language semantics ONLY** (control flow, scopes, closures, containers/fields, string/format composition, branch predicates, calls/returns).
    - **NEVER** write imperative Rust AST/string-scraping branches for third-party frameworks or libraries (`Pydantic`, `DRF`, `Marshmallow`, `jsonschema`, `Zod`, `class-validator`, `Laravel`, `Symfony`, `Blade`, `Parsedown`, `Rails`, `Jackson`, `XStream`, `SnakeYAML`, `PolicyFactory`, `JAX-RS`, `StreamingOutput`, `defusedxml`, `ERB`, `Jinja2`, `minijinja`, etc.) inside `lower/`.
    - Any external API boundary contract (`Source`, `Sink`, `Typestate`, `Sanitize`, `Propagate`, `TemplateRender`, `ParameterizedSink`) MUST live as compact, auditable **declarative data** in `crates/maple-lower/src/effects.rs` or `crates/maple-lower/src/catalog.rs` (shared identically by CST and balanced-token lowerers) — NEVER as bespoke imperative code in `lower_call_expr`.
14. **ZERO Ad-Hoc HTML/XML/SQL/Shell Template Byte-Scanners in `maple-lower`:**
    - Never hand-roll byte/substring scanners in `maple-lower` to check `<script>`, `<style>`, `href=`, `on*=`, or HTML/SQL/Bash breakout contexts for ERB, Jinja, Blade, XSLT, or any other template engine.
    - ALL template XSS/injection proofs MUST flow through the single unified Ironoak-backed verifier in `crates/maple-verify/src/secondary.rs` (`verify_template_xss`, `verify_html_sink`, `prove_differential_ast`).
15. **Modular Compiler Hygiene (No 50k-Line Monoliths):**
    - Keep `crates/maple-lower/src/lower/` cleanly separated by compiler phase (`mod.rs`, `builder.rs`, `stmt.rs`, `expr.rs`, `call.rs`, `guards.rs`, `bash.rs`, `flat.rs`, `helpers.rs`), with shared declarative effect dispatch in `effects.rs`. Never dump unrelated features into a single giant recursive function.

---

## 4. The First-Principles Engineering Ladder

When diagnosing ANY false negative (FN) or false positive (FP), fix it at the **lowest, most general layer** in this exact order:

1. **Syntax / Parse Drop → Fix Ironoak (`/Users/tom/asast/grammars/<lang>/src/lib.rs`)**:
   - If a valid language construct fails to parse or produces `(ERROR)` nodes, add the standard ISO/spec grammar production to Ironoak (zero repo-specific hacks, DoS-bounded ABI v4).
2. **Dataflow / Control-Flow / Type Loss → Fix Lowering & Linker (`crates/maple-lower/src/{lower.rs,linker.rs,charset.rs,catalog.rs}`)**:
   - Fix CST/flat lowering, SSA/copy-alias propagation, hybrid lambda lifting, async/closure/container/field flow, typed scalar narrowing (compile/runtime-enforced types ONLY — never erased Python/TS hints!), exact closed-world linking, and algebraic regex/guard compilation.
3. **Inter-Procedural / Typestate / Interval Precision → Fix Runtime & Engine (`crates/maple-runtime` + `crates/maple/src/engine.rs`)**:
   - Improve CFG dominators, dual-lattice MUST-free + MAY-taint typestate, interval/bounds checks, body-driven summary synthesis, and bounded 2-hop sibling context discovery.
4. **Breakout / Containment / Origin Proof → Fix Grammar & Algebraic Provers (`crates/maple-verify/src/secondary.rs`)**:
   - Strengthen the 7-grammar Ironoak Differential AST Prover (`SQL`, `HTML+JS`, `Bash`, `Python`, `JavaScript`, `PHP`, `Ruby`), Path Containment Prover, and RFC 3986/WHATWG URL Origin Prover.

---

## 5. Mandatory Red-Team Verification Gate (Every Change)

Every new sanitizer, guard, charset rule, prover rule, lowering rule, or shadowing rule MUST ship with unit + end-to-end tests proving **BOTH**:
- **Soundness (Exploit / Bypass PoCs MUST STILL FIRE):**
  - Try concrete payloads: multiline `/m`, `/x`, `/y` (JS sticky), `/A` (PHP `PCRE_ANCHORED`), `preg_match(..., $offset)` 5th arg, `std::regex::egrep`/`basic`/`multiline`, `REG_NEWLINE`, `^a|b$`, `$` trailing `\n`, `....//`, `\r\r\n\n`, `.replace("\r","").replace("\n","").replace("a","\r")`, `for (char c : data) { if (c == '\r') out += "\n"; ... }`, `[hex].pack("H*")`, `render inline: "<%=  raw(x) %>"` / `<%-= x %>` / `<% _erbout << x %>` / `<a href='<%= h(x) %>'>`, `{{ x |  safe }}` / `<a href=" {{ x }}">` / `set_auto_escape_callback`, `Blade::render('<a href="{{ $url }}">x</a>', ...)` / `Blade::render('<script>{{ $x }}</script>', ...)` / `Blade::render('<?php echo $x; ?>', ...)`, XSLT `<a href="{$url}">` / `<script><xsl:value-of select="$x"/></script>` / `<xsl:attribute name="href">` without `disable-output-escaping`, XStream `allowTypesByWildcard(new String[]{"**"})` / `allowTypesByRegExp(new String[]{".*"})`, retroactive/one-branch `preg_match('#^(asc|desc)$#', $data)` after `preg_replace('/[^a-z\n]/', '', $x)`, conditional `ini_set('yaml.decode_php', '0')` after `ini_set('yaml.decode_php', '1')`, early `return Ok(())` before regex validator, `canon.to_string_lossy().starts_with("/var/uploads")`, `upload_path.file_name()` (multipart), `/var/www/uploads_secret` (prefix-boundary), `"/var/uploads" + attacker + "/"`, `C:\` / `./` / `../` / `base = Path("/")`, inter-procedural `writeUnder(entry, File(rawDir))`, Kotlin `"""\\."""` vs Python `"""\\."""`, `//evil.com`, `/\evil.com`, `file://allowed.com/etc/passwd`, `http://127.0.0.1:{port}`, `https://:8080/`, `new URI("https", "allowed.example", raw, null, null)` + `u.getHost().equals("allowed.example")` -> `sendRedirect(raw)`, `jsonschema.validate(raw, {"pattern": "^[a-zA-Z0-9]+$", "description": "'enum'"})`, `setHeader("Set-Cookie", getHeader("Set-Cookie") + "; Path=/, sid=" + tok)`, TS `@Matches(/^[a-z]+$/, { groups: ['admin'] })` / `@Matches("^[a-z]+$", "m")` / `validateSync(otherObj)`, `flag && z.string().regex(/^[a-z]+$/).parse(raw)` / `z.string().regex(...).transform(...).parse(raw)` / `.catch(raw)`, PHP `$this->data = intval($this->data) . $_GET['x']` / `return; $this->data = intval($this->data)` / `$cond && ($this->data = intval($this->data))`, `str_replace("\n", "", addslashes($_GET['x']))` into `system("cat '$t'")` or XPath, SQL comment breakout `-- $hole` with `\n`, `C:\dir\x:ads`, mutated collections (`append`/`push`/`+=`/`\array_push`/`array_splice`), local shadowing, cross-function local `const` collision, dynamic `shell` options, `execFile("ls", [u], getOpts(() => ({ shell: true })))`, `execFile("ls", [u], (function(){ return { shell: true }; })())`, Bash `[[ "$x" =~ "$re" ]]` / `[[ "$_auth" == "*@*" ]]` / `^https?://.*$` + `sed` spoofing, PHP `new class("safe") { public function get() { $this->v = $_GET['x']; return $this->v; } }` / sink inside getter, Python `["safe", [y for y in [raw]]]` & `{"a": "safe", "b": [y for y in [raw]]}`, JS `[raw].map((_, __, arr) => arr[0])`, `env -S`, `arg[0]` smuggling, `static_cast<char>`, PHP `$arr += $_GET`, De Morgan `!(valid(x) || is_admin)`.
- **Precision (Provably Safe Cases MUST BE SUPPRESSED):**
  - Verify the general theorem cleanly proves safety without framework/benchmark names.

---

## 6. Repository Map & Commands

| Crate | Purpose |
| :--- | :--- |
| `crates/maple-abi` | `#![no_std]`, `#![forbid(unsafe_code)]` C-ABI v3 structs, 64-bit capability/typestate masks, 128-bit `MapleCharSet128`, 21-opcode Micro-IR, `MapleMnetView` (`MNET0003`) |
| `crates/maple-runtime` | Hand-written AArch64 NEON & x86_64 SSE2 (+ Win64 COFF) assembly hot paths (`maple_solve_cfg`, `maple_compose_summaries`, `maple_index_lines`, `maple_scan_bytes`, `maple_infer_int8`) |
| `crates/maple-lower` | `#![forbid(unsafe_code)]` polyglot CST/flat → Micro-IR lowerer, regex-to-`CharSet128` compiler, exact closed-world linker, stdlib catalog, embedded INT8 MNet classifier |
| `crates/maple-verify` | `#![forbid(unsafe_code)]` 7-grammar Ironoak Differential AST Prover, Path Containment & URL Origin provers, polyglot static analyzers, unified imperative (CDK v2) + declarative IaC property graph |
| `crates/maple` | `#![forbid(unsafe_code)]` parallel scanner orchestrator, 3-pass inter-procedural solver, body-driven summary provers, `.ioq` bridge, SARIF 2.1.0, CLI |

```sh
cargo fmt --all --check
cargo clippy --workspace --profile ci --all-targets -- -D warnings
cargo test --workspace --profile ci
cargo test -p maple-runtime --target x86_64-apple-darwin --profile ci
cargo build --release -p maple --bin maple
```
