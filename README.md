# Maple

**Zero-dependency, hand-written assembly-powered polyglot SAST engine built on [Ironoak](https://github.com/ironoak-sec/ironoak).**

Maple pairs Ironoak's 23-language assembly CST engine with its own hand-written **AArch64 NEON** (`aarch64.S`) and **x86_64 SSE2** (`x86_64.S`) SAST runtime to deliver fast, high-precision polyglot static security analysis — including inter-procedural cross-file taint tracking, dual-lattice MUST-free + MAY-taint memory safety, constant-folding dead-branch elimination, key-sensitive container modeling, **7-grammar Ironoak Differential AST proofs** (`SQL`, `HTML+JS`, `Bash`, `Python`, `JavaScript`, `PHP`, `Ruby`), algebraic Path Containment & RFC 3986/WHATWG URL Origin proofs, body-driven closed-delimiter sanitizer synthesis, unified imperative + declarative IaC security analysis, and native **SARIF 2.1.0** output.

## The 4 Fundamental Bug Classes

When you zoom all the way out, every SAST/IaC bug falls into just 4 primitives:

| Primitive | Core Question | Examples |
| :--- | :--- | :--- |
| **1. Dataflow + Grammar** | Does untrusted input reach a sink with surviving breakout chars? | SQLi, XSS, CMDi, Path, SSRF, XXE, Deser, Redirect |
| **2. Typestate (Temporal)** | Does an object undergo an illegal state transition over time? | UAF (free → use), Double-Free, Memory Leak, Null Deref |
| **3. Value / Interval** | Can a numeric value violate a bounds/hardware invariant? | Buffer OOB, Integer Overflow, Divide-by-Zero |
| **4. Posture / Absence** | Is an unsafe static config present, or is a required guard missing? | Weak crypto/TLS, IAM/K8s/S3 misconfig, Secrets, Missing Auth / IDOR |

## Architecture

Maple is structured as a zero-dependency 5-crate workspace:

```
ironoak (assembly CST engine, 23 languages, zero-alloc arenas)
   │
   ▼
crates/maple-abi       — #![no_std], #![forbid(unsafe_code)] C-ABI v3 structs, 64-bit capability
                         + dual-lattice typestate bitmasks, 128-bit ASCII MapleCharSet128 lattice,
                         256-bit dual-SIMD MapleSlot, 21-opcode Micro-IR, and MapleMnetView (MNET0003)
   │
   ├──► crates/maple-runtime  — Hand-written AArch64 NEON & x86_64 SSE2 (+ Win64 COFF) assembly
   │                            runtime (maple_solve_cfg, maple_compose_summaries,
   │                            maple_index_lines, maple_scan_bytes, maple_infer_int8)
   ├──► crates/maple-lower    — #![forbid(unsafe_code)] direct polyglot CST -> Micro-IR CFG
   │                            lowerer, bidirectional IR ValueGraph evaluator, Regex-to-CharSet128
   │                            compiler, C/C++ #ifdef/#elif/#else CFG arm lowering, relational
   │                            guards, unified typestate, RTA/CHA/inheritance linker, and embedded
   │                            INT8 graph/API/config classifier (api_role_v3.mnet)
   ├──► crates/maple-verify   — #![forbid(unsafe_code)] 7-grammar Ironoak Differential AST Prover
   │                            (SQL, HTML+JS, Bash, Python, JS, PHP, Ruby), algebraic Path
   │                            Containment & RFC 3986/WHATWG URL Origin provers, polyglot static
   │                            analyzers (ASM/HTML/SQL/JSON/TOML), & unified imperative (AWS CDK v2)
   │                            + declarative IaC property graph
   └──► crates/maple          — #![forbid(unsafe_code)] parallel scanner orchestrator, 3-pass
                                inter-procedural solver with body-driven closed-delimiter synthesis
                                & pure-IR file-inclusion containment, .ioq rule bridge, SARIF 2.1.0,
                                & CLI
```

## Highlights

- **Zero third-party dependencies:** Depends strictly on `ironoak`, `ironoak-ir`, workspace crates, and Rust `std`. `#![forbid(unsafe_code)]` is enforced on 4 of 5 crates; only `maple-runtime`'s 5 audited `extern "C"` assembly FFI calls use `unsafe`.
- **Hand-written assembly hot paths (`maple-runtime`, ABI v3):**
  - `maple_index_lines`: 16-byte vectorized NEON/SSE2 newline offset indexer paired with O(log L) binary-search `(line, col)` resolution.
  - `maple_scan_bytes`: 16-byte vectorized SIMD multi-needle prefilter for fast file tagging.
  - `maple_solve_cfg`: 256-bit dual-SIMD 3-plane fixed-point solver (`MapleCharSet128` 128-bit ASCII metacharacter lattice + 64-bit micro-symbolic constant/key lane + 64-bit source/hazard/dual-lattice MUST-free & MAY-taint typestate lane) with constant folding, dead-branch pruning (`OP_BRANCH_CONST`), integer bounds/division checking (`OP_INT_CHECK`), key-sensitive container slots, relational projection guards (`OP_CHARSET_GUARD`), and unified typestate (`OP_TYPESTATE`).
  - `maple_compose_summaries`: Transitive Kleene bit-matrix + `param_charset_out` + `param_typestate_out` summary composition across arbitrary cross-file call depths and mutual recursion.
  - `maple_infer_int8`: L1-cache-resident INT8 sparse-feature MLP (`MNET0003`, `api_role_v3.mnet`) executing in NEON (`smull`/`smlal2`) / SSE2 (`pmaddwd`) for repo-wide call-graph role inference (`AssertionGuard`, `NonnullContract`, `FrameworkSinkWrapper`, distributional config-secret outlier detection, and unseen external API roles).
- **Primitive #1 (`Dataflow + Grammar`) Provers (`maple-verify` + `maple-lower`):**
  - **Bidirectional IR `ValueGraph`:** Demand-driven backward & cross-call-boundary symbolic template evaluation over existing Maple IR (`MERGE_STR_CONCAT` + `OP_KILL`) with phi-node multi-branch soundness.
  - **7-Grammar Ironoak Differential AST Prover:** Parses baseline vs. concrete witness-substituted sink strings with Ironoak's real assembly parsers (`SQL`, `HTML+JS`, `Bash`, `Python`, `JavaScript`, `PHP`, `Ruby`) to prove AST invariance or emit exact escaping witness characters.
  - **Algebraic Path Containment & RFC 3986 / WHATWG URL Origin Provers:** Proves POSIX/Win32 directory confinement (including pure-IR PHP `require`/`include` file-inclusion containment) and SSRF/Open-Redirect origin invariance (preserving raw HTTP header CRLF response-splitting soundness).
  - **Body-Driven Closed-Delimiter Token Synthesis:** Proves concrete (`'"' + replace('"', '""') + '"'`) and symbolic (`D . str_replace(D, D . D, x) . D`) quote-escaping wrappers safe directly from their IR bodies without hardcoded ORM name lists.
- **Zero-build cross-file Heap, Closure, RTA & Interface CHA Graph:** Tracks constructor field storage, inherited `self`/`super` dispatch, unique-concrete-method static devirtualization (RTA), `implements`/`extends`/`impl Trait` CHA dispatch, keyword-argument remapping, transitive `noreturn` CFG pruning, and C/C++ `#ifdef`/`#elif`/`#else`/`#endif` mutually exclusive CFG arms.
- **Unified IaC property graph:** Analyzes imperative AWS CDK v2 (TypeScript, JavaScript, Python with variable resolution, nested kwargs, and post-construction mutators) alongside declarative Dockerfile, multi-cloud Terraform HCL (AWS/Azure/GCP/K8s/`module`), Kubernetes YAML, CloudFormation YAML/JSON, Azure ARM JSON, Docker Compose YAML, and Ansible YAML.
- **Custom `.ioq` rules:** Evaluate declarative Ironoak IR query/taint rule packs at runtime via `--rules`.
- **23 built-in languages:** Systems (`asm`, `c`, `cpp`, `rust`, `go`, `swift`), Application (`python`, `typescript`, `javascript`, `java`, `kotlin`, `csharp`, `php`, `php_only`, `ruby`), Shell/Query/Markup/IaC (`bash`, `sql`, `html`, `json`, `toml`, `hcl`, `yaml`, `dockerfile`).

## Quick Start

```sh
# Build Maple (requires clang on PATH to assemble maple-runtime)
cargo build --profile ci

# Scan a repository and print terminal diagnostics
cargo run --profile ci -- scan ./path/to/repo

# Emit SARIF 2.1.0 with CWE tags and inter-procedural taint codeFlows
cargo run --profile ci -- scan ./path/to/repo --format sarif --output maple.sarif

# Scan only AWS CDK v2 TypeScript & Python files
cargo run --profile ci -- scan ./infra --pack aws-cdk --lang typescript,python

# Scan declarative IaC (Terraform HCL, Kubernetes YAML, CloudFormation)
cargo run --profile ci -- scan ./deploy --pack iac,dockerfile

# Combine built-in rules with custom Ironoak .ioq rules and fail CI on High/Critical
cargo run --profile ci -- scan ./src --rules ./security.ioq --fail-on high

# List all 105 built-in rules and CWE mappings
cargo run --profile ci -- rules
```

## Rule Packs

| Pack | Rules | Scope | Highlights |
| :--- | :---: | :--- | :--- |
| `sast` | 67 | Polyglot application, systems C/C++, & static ASM/HTML/SQL/JSON/TOML | Inter-procedural CFG taint for SQLi, CMDi, XSS, Path Traversal, SSRF, Unsafe Deserialization, XXE, LDAPi, XPathi, Code Injection, Open Redirect, Header/Log Injection, SSTI, Trust Boundary + C/C++ memory safety (Null Deref, UAF, Double Free, Buffer Overflow, OOB, Format String, Int Overflow, Div-by-Zero, Uninit, Checked-Return, Leaks, Tempfile) + Weak Crypto/PRNG/TLS/Cookies/Secrets + static ASM/HTML/SQL/JSON/TOML checks |
| `aws-cdk` | 15 | AWS CDK v2 (`aws-cdk-lib` / `aws_cdk`) | S3 public access / unencrypted / no SSL, EC2 SG `0.0.0.0/0`, IAM wildcards & `AnyPrincipal`, RDS public/unencrypted, hardcoded secrets, KMS rotation, EBS/EFS/SQS/SNS/DynamoDB/Kinesis encryption, unauth Lambda URL / API GW, CloudFront/ALB HTTP & TLS 1.0, privileged ECS/CodeBuild & IMDSv1, EKS/ECR, Cognito/CloudTrail |
| `dockerfile` | 11 | Container images (`Dockerfile`) | Baked secrets (`ENV`/`ARG`/`COPY`), `curl \| sh`, TLS bypass, `USER root` / `NOPASSWD`, `chmod 777`/setuid, remote `ADD`, `:latest` tags, unpinned base images & package hygiene |
| `iac` | 12 | Terraform HCL, Kubernetes YAML, CloudFormation YAML/JSON, Azure ARM, Compose, Ansible | Open `0.0.0.0/0` ingress, privileged/root containers & host namespaces, unencrypted storage, public buckets/databases, wildcard IAM/RBAC, cleartext HTTP / weak TLS, GitHub Actions expression injection |
| `ioq` | Custom | `--rules *.ioq` | Declarative pattern & taint-flow rules evaluated over `ironoak-ir` |

## Safety & Verification

- `#![forbid(unsafe_code)]` is enforced at crate root on `maple-abi`, `maple-lower`, `maple-verify`, and `maple` (both `lib.rs` and `main.rs`).
- Only `maple-runtime` contains `unsafe`, strictly scoped to the 5 audited `extern "C"` assembly entrypoints verified by compile-time `size_of!` / `offset_of!` assertions and randomized differential fuzzing against a test-only Rust reference oracle (see [docs/abi.md](docs/abi.md)).

## Development

```sh
cargo fmt --all --check
cargo clippy --workspace --profile ci --all-targets -- -D warnings
cargo test --workspace --profile ci
```

## License

MIT — see [LICENSE](LICENSE).
