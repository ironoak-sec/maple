# Maple

**Zero-dependency, hand-written assembly-powered polyglot SAST engine built on [Ironoak](https://github.com/ironoak-sec/ironoak).**

Maple pairs Ironoak's 23-language assembly CST engine with its own hand-written **AArch64 NEON** (`aarch64.S`) and **x86_64 SSE2** (`x86_64.S`) SAST runtime to deliver fast, high-precision polyglot static security analysis — including inter-procedural cross-file taint tracking, constant-folding dead-branch elimination, key-sensitive container modeling, secondary SQL/HTML/Bash AST sink verification, unified imperative + declarative IaC security analysis, and native **SARIF 2.1.0** output.

## Architecture

Maple is structured as a zero-dependency 5-crate workspace:

```
ironoak (assembly CST engine, 23 languages, zero-alloc arenas)
   │
   ▼
crates/maple-abi       — #![no_std], #![forbid(unsafe_code)] C-ABI structs, 64-bit capability
                         lattice bitmasks, 128-bit dual-lane state encoding, 16-byte Micro-IR
   │
   ├──► crates/maple-runtime  — Hand-written AArch64 NEON & x86_64 SSE2 assembly runtime
   │                            (maple_solve_cfg, maple_compose_summaries, maple_index_lines,
   │                             maple_scan_bytes) + safe Rust host & reusable SolverScratch
   ├──► crates/maple-lower    — #![forbid(unsafe_code)] direct polyglot CST -> Micro-IR CFG
   │                            lowerer, 21-rule SAST catalog, 4-layer cross-file call-graph
   │                            linker & iterative Tarjan SCC topological sorter
   ├──► crates/maple-verify   — #![forbid(unsafe_code)] secondary Ironoak SQL/HTML/Bash sink
   │                            AST verifier + unified imperative (AWS CDK v2) & declarative
   │                            (Dockerfile, Terraform HCL, Kubernetes, CloudFormation) IaC graph
   └──► crates/maple          — #![forbid(unsafe_code)] parallel scanner orchestrator, 3-pass
                                inter-procedural solver, .ioq rule bridge, SARIF 2.1.0, & CLI
```

## Highlights

- **Zero third-party dependencies:** Depends strictly on `ironoak`, `ironoak-ir`, workspace crates, and Rust `std`.
- **Hand-written assembly hot paths (`maple-runtime`):**
  - `maple_index_lines`: 16-byte vectorized NEON/SSE2 newline offset indexer paired with O(log L) binary-search `(line, col)` resolution.
  - `maple_scan_bytes`: 16-byte vectorized SIMD multi-needle prefilter for fast file tagging.
  - `maple_solve_cfg`: 128-bit dual-lane (taint bitmask + tagged 56-bit constant) CFG fixed-point solver with constant folding, infeasible-branch pruning (`OP_BRANCH_CONST`), key-sensitive container slots (`OP_STORE_KEY` / `OP_LOAD_KEY`), and hazard-specific bitmask sanitizers.
  - `maple_compose_summaries`: Transitive Kleene bit-matrix composition across arbitrary cross-file call depths and mutual recursion.
- **3-pass inter-procedural engine:** Bottom-up Tarjan SCC summary extraction -> fixed-point Kleene summary closure -> caller/callee hit collection with cross-file `codeFlows`.
- **Secondary Ironoak sink AST verification (`maple-verify`):** Re-parses reconstructed SQL, HTML, and Bash sink templates with Ironoak's assembly parsers to suppress inert false positives (e.g., SQL comments, single-quoted Bash arguments) and catch HTML escape bypasses in `<script>`, `<style>`, `on*`, and `href`/`src` contexts.
- **Unified IaC property graph:** Analyzes imperative AWS CDK v2 (TypeScript, JavaScript, Python with local variable resolution and post-construction mutator tracking) alongside declarative Dockerfile, Terraform HCL, Kubernetes YAML, and CloudFormation YAML/JSON.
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

# List all 49 built-in rules and CWE mappings
cargo run --profile ci -- rules
```

## Rule Packs

| Pack | Rules | Scope | Highlights |
| :--- | :---: | :--- | :--- |
| `sast` | 21 | Polyglot application code | Inter-procedural CFG taint for SQLi (CWE-89), CMDi (CWE-78), XSS (CWE-79), Path Traversal (CWE-22), SSRF (CWE-918), Unsafe Deserialization (CWE-502), XXE (CWE-611), LDAPi (CWE-90), XPathi (CWE-643), Code Injection (CWE-94), Open Redirect (CWE-601), Header/Log Injection, SSTI, Trust Boundary + Weak Cipher/Hash/PRNG, TLS Bypass, Insecure Cookie, Hardcoded Secrets |
| `aws-cdk` | 15 | AWS CDK v2 (`aws-cdk-lib` / `aws_cdk`) | S3 public access / unencrypted / no SSL, EC2 SG `0.0.0.0/0`, IAM wildcards & `AnyPrincipal`, RDS public/unencrypted, hardcoded secrets, KMS rotation, EBS/EFS/SQS/SNS/DynamoDB/Kinesis encryption, unauth Lambda URL / API GW, CloudFront/ALB HTTP & TLS 1.0, privileged ECS/CodeBuild & IMDSv1, EKS/ECR, Cognito/CloudTrail |
| `dockerfile` | 7 | Container images (`Dockerfile`) | Baked secrets (`ENV`/`ARG`/`COPY`), `curl \| sh`, TLS bypass, `USER root` / `NOPASSWD`, `chmod 777`/setuid, remote `ADD`, `:latest` tags |
| `iac` | 6 | Terraform HCL, Kubernetes YAML, CloudFormation YAML/JSON | Open `0.0.0.0/0` ingress, privileged/root containers & host namespaces, unencrypted storage, public buckets/databases, wildcard IAM/RBAC, cleartext HTTP / weak TLS |
| `ioq` | Custom | `--rules *.ioq` | Declarative pattern & taint-flow rules evaluated over `ironoak-ir` |

## Safety & Verification

- `#![forbid(unsafe_code)]` is enforced at crate root on `maple-abi`, `maple-lower`, `maple-verify`, and `maple` (both `lib.rs` and `main.rs`).
- Only `maple-runtime` contains `unsafe`, strictly scoped to the 4 audited `extern "C"` assembly entrypoints verified by compile-time `size_of!` / `offset_of!` assertions and randomized differential fuzzing against a test-only Rust reference oracle (see [docs/abi.md](docs/abi.md)).

## Development

```sh
cargo fmt --all --check
cargo clippy --workspace --profile ci --all-targets -- -D warnings
cargo test --workspace --profile ci
```

## License

MIT — see [LICENSE](LICENSE).
