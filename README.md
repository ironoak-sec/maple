# Maple

**Zero-dependency, two-stage pure-assembly neuro-symbolic polyglot SAST engine built on [Ironoak](https://github.com/ironoak-sec/ironoak).**

Maple pairs Ironoak's 23-language hand-written assembly CST parser with a deterministic **Stage 1** formal MIR analysis & concrete witness engine and an optional **Stage 2** 100% pure-assembly CPU neural verifier (**ARMv9 `SME2` / `SME` / `I8MM` / `SDOT` / `NEON`** and **x86_64 `AVX2+FMA` / `SSE2`** — zero PyTorch, zero ONNX, zero external runtime dependencies).

For deep architectural diagrams, hardware kernel benchmarks, and Weight-Space Programming (WSP) details, see **[docs/architecture.md](docs/architecture.md)**.

---

## How the Two Stages Work

```mermaid
flowchart LR
    A["Source Code (23 Languages)"] --> B["Ironoak ASM CST -> HIR -> maple-ir MIR"]
    subgraph S1["Stage 1 — Pure Deterministic Code (Zero ML)"]
        B --> C["4 Core Primitive Engines + Whole-Repo Invariant Mining"]
        C --> D["maple-witness: Concrete MIR VM & Differential Non-Interference"]
    end
    D -->|"Proven Witness / Deterministic P1, P2, P4"| F["Final Findings (SARIF 2.1.0 / JSON / CLI)"]
    D -->|"Unproven Over-Approximating Candidate"| E
    subgraph S2["Stage 2 — Pure-Assembly CPU Neural Runtime (maple-nn, Optional)"]
        E["29-Line Focused AST Window + LPT Work-Stealing -> ARMv9 SME2 / x86 AVX2 Transformer"]
    end
    E -->|"p_vuln >= threshold"| F
```

1. **Stage 1 (100% Pure Deterministic Code — Zero ML):**
   - Lowers Ironoak CSTs into a unified polyglot MIR (`maple-ir`) and solves the **4 core security primitives** across dedicated crates (`maple-dataflow`, `maple-typestate`, `maple-value`, `maple-posture`), plus whole-repo invariant mining (`maple-invariants`) and concrete execution/non-interference proving (`maple-witness`).
   - Findings with concrete `[Maple-VM witness:]` / CEGAR proofs or deterministic taint, crypto, or IaC/posture rules **bypass Stage 2 untouched**.
2. **Stage 2 (100% Pure-Assembly CPU Neural Judge — `crates/maple-nn`, Optional):**
   - Activated via `--nn-model <FILE.maplenn>` (and/or `--nn-discover-model` for 12-class AST discovery).
   - Evaluates unproven memory, numeric, and return-check alerts on a tight 29-line focused AST window (`>>> ` marker) using hand-written **ARMv9 `SME2 F16F32 FMOPA`**, **`SME`**, **`I8MM SMMLA`**, **`SDOT`**, **`NEON`**, and **x86_64 `AVX2+FMA` / `SSE2`** assembly (`1.24–3.38 ms/prompt` on Apple Silicon; zero heap allocations inside the forward pass).
   - Accepts distilled `MAPLENN2 Q4_0` models (e.g., `36.4 MB` 2-layer / `44.9 MB` 4-layer / `79.0 MB` 12-layer students), zero-gradient **WSP** weight-space-merged models, or `3.3 MiB` hand-programmed zero-gradient analytic circuits ([tools/wsp/README.md](tools/wsp/README.md)).

---

## Workspace Architecture (13 Zero-Dependency Crates)

| Layer | Crates | Role |
| :--- | :--- | :--- |
| **ABI & Assembly** | `maple-abi` (`#![no_std]`), `maple-runtime`, `maple-nn` | C-ABI v3 structs & masks; NEON/SSE2 CFG/summary/INT8 runtime; ARMv9 SME2/SME/I8MM/SDOT & x86 AVX2+FMA transformer engine (`MAPLENN1`/`MAPLENN2`) |
| **Frontend & Catalog** | `maple-ir`, `maple-lower` | Polyglot `ironoak-hir` → MIR CFG lowerer; declarative SAST & IaC/CDK/Dockerfile catalog |
| **Primitives 1–4** | `maple-dataflow`, `maple-typestate`, `maple-value`, `maple-posture` | Inter-procedural taint/summaries + 7-grammar Ironoak Differential AST prover, temporal typestate, interval/SMT bounds, imperative AWS CDK v2 + declarative IaC/static polyglot posture |
| **Proof & Invariants** | `maple-witness`, `maple-invariants`, `maple-mir` | Concrete MIR Witness VM + Differential Failure-Injection Non-Interference, whole-repo contract mining, and unified Stage-1 MIR fixed-point solver |
| **Host CLI & WSP** | `maple`, `tools/wsp/` | Parallel repo scanner, LPT work-stealing Stage-2 triage/discovery bridge, `.ioq` custom rule runner, SARIF 2.1.0, `--verbose` neural telemetry, and zero-gradient Weight-Space Programming toolkit |

- **Zero third-party Rust dependencies:** Every crate depends strictly on `ironoak`, `ironoak-hir`, `ironoak-ir`, workspace crates, and Rust `std`.
- **Memory safety:** `#![forbid(unsafe_code)]` is enforced on **11 of 13 crates**. Only `maple-runtime` and `maple-nn/src/ffi*.rs` contain audited `extern "C"` assembly FFI entrypoints.

---

## Quick Start

```sh
# Build Maple (requires clang on PATH to assemble maple-runtime and maple-nn)
cargo build --release -p maple --bin maple

# Stage 1 deterministic scan (terminal diagnostics)
./target/release/maple scan ./path/to/repo

# Stage 1 + Stage 2 pure-assembly neural verification with live latency telemetry
./target/release/maple scan ./path/to/repo \
  --nn-model ./sast-2l-ens22b-q4.maplenn \
  --nn-threshold 0.02 \
  --verbose

# Emit SARIF 2.1.0 with CWE tags and inter-procedural taint codeFlows
./target/release/maple scan ./path/to/repo --format sarif --output maple.sarif

# Scan imperative AWS CDK v2 or declarative IaC / Dockerfiles
./target/release/maple scan ./infra --pack aws-cdk --lang typescript,python
./target/release/maple scan ./deploy --pack iac,dockerfile

# Combine built-in rules with custom Ironoak .ioq rules and fail CI on High/Critical
./target/release/maple scan ./src --rules ./security.ioq --fail-on high

# List all 115 built-in rules and CWE mappings
./target/release/maple rules
```

---

## Rule Packs

| Pack | Rules | Scope | Highlights |
| :--- | :---: | :--- | :--- |
| `sast` | 77 | Polyglot application, systems C/C++, & static ASM/HTML/SQL/JSON/TOML | Inter-procedural CFG taint (SQLi, CMDi, XSS, Path Traversal, SSRF, Deser, XXE, LDAPi, XPathi, Codei, Open Redirect, Header/Log Injection, SSTI, Trust Boundary), C/C++ memory & numeric safety (Null Deref, UAF, Double Free, Buffer Overflow, OOB, Format String, Int Overflow, Div-by-Zero, Uninit, `CWE-252` Unchecked Return, `CWE-253` Wrong Return Check, `CWE-628` Swapped Arguments, Leaks, Tempfile), Credentials (`CWE-522`/`CWE-798`), Weak Crypto/PRNG/TLS/Cookies, AuthZ/Concurrency/Complexity/Desync |
| `aws-cdk` | 15 | AWS CDK v2 (`aws-cdk-lib` / `aws_cdk`) | S3 public/unencrypted/no-SSL, EC2 SG `0.0.0.0/0`, IAM wildcards, RDS, secrets, KMS, EBS/EFS/SQS/SNS/DynamoDB/Kinesis, Lambda/API GW, CloudFront/ALB, ECS/EKS/ECR |
| `dockerfile` | 11 | Container images (`Dockerfile`) | Baked secrets, `curl \| sh`, TLS bypass, `USER root` / `NOPASSWD`, `chmod 777`/setuid, remote `ADD`, `:latest` & unpinned images |
| `iac` | 12 | Terraform HCL, Kubernetes YAML, CloudFormation, Azure ARM, Compose, Ansible | Open `0.0.0.0/0` ingress, privileged/root pods, unencrypted storage, public buckets/DBs, wildcard IAM/RBAC, cleartext HTTP / weak TLS, GitHub Actions injection |
| `ioq` | Custom | `--rules *.ioq` | Declarative pattern & taint-flow rules evaluated over `ironoak-ir` |

---

## Development & Verification

```sh
cargo fmt --all --check
cargo clippy --workspace --all-targets -- -D warnings
cargo test --workspace --profile ci
PYTHONPATH=tools/wsp python3 -m unittest discover -s tools/wsp -p 'test_*.py' -v
```

See [docs/abi.md](docs/abi.md) for C-ABI v3 runtime layout guarantees and [docs/architecture.md](docs/architecture.md) for full stage and assembly specifications.

## License

MIT — see [LICENSE](LICENSE).
