# Maple

**Zero-dependency polyglot SAST engine powered by [Ironoak](https://github.com/ironoak-sec/ironoak).**

Maple builds on Ironoak's hand-written assembly CST engine (23 built-in language modes) and `ironoak-ir`'s Unified Semantic IR, per-function CFG/taint analysis, and `.ioq` rule DSL to provide fast, high-precision static security analysis with native **SARIF 2.1.0** output.

```
ironoak (assembly CST engine, 23 languages, zero-alloc arenas)
   │
   ▼
ironoak-ir (Unified Semantic IR, per-function CFG, intra taint, .ioq DSL)
   │
   ▼
maple (Polyglot SAST, static AWS CDK v2, Dockerfile, custom .ioq rules, SARIF 2.1.0)
```

## Highlights

- **Zero third-party dependencies:** Depends strictly on `ironoak`, `ironoak-ir`, and Rust `std`.
- **23 built-in languages:** Systems (`asm`, `c`, `cpp`, `rust`, `go`, `swift`), Application (`python`, `typescript`, `javascript`, `java`, `kotlin`, `csharp`, `php`, `php_only`, `ruby`), Shell/Query/Markup/IaC (`bash`, `sql`, `html`, `json`, `toml`, `hcl`, `yaml`, `dockerfile`).
- **Static AWS CDK v2 security analysis (`aws-cdk` pack):** Inspects TypeScript (`aws-cdk-lib`) and Python (`aws_cdk`) infrastructure code directly from source — no `cdk synth` required.
- **CFG-based taint tracking (`sast` pack):** Intra-procedural dataflow with sanitizer awareness and SARIF `codeFlows` traces.
- **Container security (`dockerfile` pack):** High-precision checks for baked secrets, `curl | sh`, disabled TLS verification, `USER root` / `NOPASSWD`, insecure permissions, remote `ADD`, and `:latest` tags.
- **Custom `.ioq` rules:** Load declarative Ironoak IR query/taint rule packs at runtime via `--rules`.
- **Native SARIF 2.1.0:** Drop-in compatible with GitHub Code Scanning and [`ironoak-sast-bench`](https://github.com/ironoak-sec/ironoak-sast-bench).

## Quick Start

```sh
# Build Maple
cargo build --profile ci

# Scan a repository and print terminal diagnostics
cargo run --profile ci -- scan ./path/to/repo

# Emit SARIF 2.1.0 with CWE tags and taint codeFlows
cargo run --profile ci -- scan ./path/to/repo --format sarif --output maple.sarif

# Scan only AWS CDK v2 TypeScript & Python files
cargo run --profile ci -- scan ./infra --pack aws-cdk --lang typescript,python

# Combine built-in rules with custom Ironoak .ioq rules and fail CI on High/Critical
cargo run --profile ci -- scan ./src --rules ./security.ioq --fail-on high

# List all built-in rules and CWE mappings
cargo run --profile ci -- rules
```

## Rule Packs

| Pack | Scope | Highlights |
| :--- | :--- | :--- |
| `sast` | Polyglot application code | CFG taint SQLi (CWE-89), Command Injection (CWE-78), XSS (CWE-79), SSRF (CWE-918), Unsafe Deserialization (CWE-502), Weak Cipher/ECB (CWE-327), Weak Hash (CWE-328), TLS Bypass (CWE-295), Hardcoded Secrets (CWE-798) |
| `aws-cdk` | AWS CDK v2 (`aws-cdk-lib` / `aws_cdk`) | S3 public access / unencrypted / no SSL, EC2 SG `0.0.0.0/0`, IAM wildcards & `AnyPrincipal`, RDS public/unencrypted, hardcoded secrets, KMS rotation, SQS/SNS/EFS/EBS/DynamoDB/Kinesis encryption, unauth Lambda URL / API GW, CloudFront/ALB HTTP & TLS 1.0, privileged ECS/CodeBuild & IMDSv1, EKS/ECR, Cognito/CloudTrail |
| `dockerfile` | Container images (`Dockerfile`) | Secrets in `ENV`/`ARG`/`COPY`, `curl \| sh`, TLS verification disabled, `USER root` & `NOPASSWD`, `chmod 777`/setuid, remote `ADD`, `:latest` base images |
| `ioq` | Custom user rules (`--rules *.ioq`) | Declarative pattern & taint-flow rules evaluated over `ironoak-ir` |

## Benchmarking with `ironoak-sast-bench`

Maple emits standard SARIF 2.1.0 reports with CWE tags and can be scored directly with [`ironoak-sast-bench`](https://github.com/ironoak-sec/ironoak-sast-bench):

```sh
cd /path/to/ironoak-sast-bench
maple scan corpora/ironoak_aws_cdk --format sarif --output maple.sarif
python3 scripts/evaluate.py --tool maple --sarif maple.sarif --tracks ironoak_aws_cdk
```

## Development

```sh
cargo fmt --all --check
cargo clippy --all-targets -- -D warnings
cargo test --profile ci
```

## License

MIT — see [LICENSE](LICENSE).
