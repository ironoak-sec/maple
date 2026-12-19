# Maple Architecture — Two-Stage Pure-Assembly Neuro-Symbolic SAST

Maple is a **zero-dependency, two-stage polyglot SAST engine** built over [Ironoak](https://github.com/ironoak-sec/ironoak)'s 23-language assembly CST parser. It combines:

- **Stage 1 (100% Deterministic Symbolic Code — Zero ML):** Hand-written assembly CST parsing, unified MIR lowering, 4 core formal primitive engines (`dataflow`, `typestate`, `value`, `posture`), whole-repo invariant mining, and an under-approximating Concrete MIR Witness VM.
- **Stage 2 (100% Pure-Assembly CPU Neural Runtime — Zero PyTorch/ONNX/C++):** Optional local transformer verification & discovery (`crates/maple-nn`) executing in hand-written **ARMv9 `SME2` / `SME` / `I8MM` / `SDOT` / `NEON`** and **x86_64 `AVX2+FMA` / `SSE2`** assembly — supporting both distilled models (`36.4–79.0 MB` `MAPLENN2 Q4_0`) and zero-gradient **Weight-Space Programmed (WSP)** circuits (`3.3 MiB`).

---

## 1. End-to-End Two-Stage Pipeline

Stage 1 performs all deterministic parsing, formal dataflow/typestate/value/posture analysis, and concrete witness proving. Any finding backed by a formal proof (`[Maple-VM witness:]`, `Maple-CEGAR witness`, differential AST proof) or deterministic P1/P2/P4 rule **bypasses Stage 2 untouched**. Stage 2 only judges unproven, over-approximating memory, numeric, and return-check candidates (or optionally runs in discovery mode via `--nn-discover-model`).

```mermaid
flowchart TD
    SRC["Source Repository (23 Languages)"] --> PARSE["Ironoak Assembly CST Parser (aarch64.S / x86_64.S)"]
    PARSE --> HIR["ironoak-hir: Pure-Syntax Universal HIR (Zero Security Logic)"]
    HIR --> MIR["maple-ir: Polyglot MIR CFG Lowerer (SSA/Locals, C Multi-Word Types, Fn-Ptrs)"]

    subgraph S1["Stage 1 — 100% Pure Deterministic Code (Zero ML)"]
        MIR --> PRIM["4 Core Primitive Crates (maple-dataflow, typestate, value, posture)"]
        MIR --> INV["maple-invariants: Whole-Repo Return-Check, Lock-Dominance & Lifecycle Mining"]
        PRIM --> ENGINE["maple-mir: Interprocedural Fixed-Point Solver"]
        INV --> ENGINE
        ENGINE --> WIT["maple-witness: Concrete MIR Witness VM & Differential Failure-Injection Non-Interference"]
    end

    WIT -->|"Refuted (Sound)"| DROP1["Dropped Before Stage 2"]
    WIT -->|"Proven Witness OR Deterministic P1/P2/P4 Rule"| BYPASS["Stage-2 Bypass Gate (100% Preserved)"]
    WIT -->|"Unproven Over-Approximating Candidate (Memory / Numeric / Return-Check)"| GATE{"Stage 2 Enabled? (--nn-model)"}

    GATE -->|"No (Stage 1 Only)"| OUT
    GATE -->|"Yes"| WIN["Focused 29-Line AST Window + '>>> ' Marker + Prompt Deduplication"]

    subgraph S2["Stage 2 — 100% Pure-Assembly CPU Neural Runtime (maple-nn)"]
        WIN --> LPT["LPT Length-Sorted Lock-Free Work-Stealing Scheduler (AtomicUsize)"]
        LPT --> ASM["Pure-Assembly Transformer Forward Pass (ARMv9 SME2 F16F32 / SMMLA / SDOT / x86 AVX2+FMA)"]
        ASM --> THR{"p_vuln >= threshold?"}
    end

    THR -->|"Yes"| KEEP["Kept + Tagged [Maple-NN: p=...]"]
    THR -->|"No"| FILTER["Filtered as Static Over-Approximation FP"]

    BYPASS --> OUT["Final Findings (SARIF 2.1.0 / JSON / Terminal + --verbose Telemetry)"]
    KEEP --> OUT
    SRC -.->|"Optional --nn-discover-model"| DISC["Stage 2A: 12-Class Pure-Assembly AST Discovery"]
    DISC -.-> OUT
```

### Stage 1 vs. Stage 2 Responsibilities

| Aspect | Stage 1 (Deterministic Symbolic) | Stage 2 (Pure-Assembly Neural Judge) |
| :--- | :--- | :--- |
| **Execution Substrate** | Rust + `maple-runtime` NEON/SSE2 ASM + Ironoak ASM | Rust (`#![forbid(unsafe_code)]` except `ffi*.rs`) + `maple-nn` SME2/SME/I8MM/SDOT/AVX2 ASM |
| **External Dependencies** | Zero third-party crates | Zero third-party crates (no PyTorch, ONNX, BLAS, or C++) |
| **Scope** | All 23 languages, all 9 security primitives, all 77 SAST + 38 IaC/CDK/Dockerfile rules | Strictly unproven candidates in `STAGE2_ELIGIBLE_RULES` (memory, numeric, `CWE-252` unchecked-return, `CWE-253` wrong-return-check) |
| **Guarantee** | Concrete `[Maple-VM witness:]` & deterministic P1/P2/P4 proofs are never overridden | Eliminates static over-approximation FPs at `1.24–3.38 ms/prompt` (or `0.08 ms/prompt` for WSP analytic) |
| **Opt-in Control** | Always active | Activated via `--nn-model <FILE.maplenn>` (`--nn-threshold <F>`) and/or `--nn-discover-model` |

---

## 2. 13-Crate Zero-Dependency Workspace DAG

`#![forbid(unsafe_code)]` is enforced at crate root on **11 of 13 crates**. Only `crates/maple-runtime/src/lib.rs` and `crates/maple-nn/src/{ffi.rs,ffi_dispatch.rs}` contain audited `extern "C"` assembly FFI bindings.

```mermaid
flowchart LR
    ABI["maple-abi (#![no_std])"]

    ABI --> RT["maple-runtime (ASM: NEON / SSE2)"]
    ABI --> LOWER["maple-lower (Rule Catalog, Boundaries)"]
    ABI --> IR["maple-ir (HIR -> MIR CFG Lowerer)"]
    ABI --> POST["maple-posture (P4: IaC, CDK, Docker, Static Polyglot)"]

    IR --> VAL["maple-value (P3: Intervals & SMT)"]
    IR --> INV["maple-invariants (Whole-Repo Mining)"]

    IR --> WIT["maple-witness (Concrete MIR VM)"]
    VAL --> WIT

    LOWER --> TS["maple-typestate (P2: Temporal Protocols)"]
    IR --> TS
    VAL --> TS

    LOWER --> DF["maple-dataflow (P1: Interproc Taint & Summaries)"]
    IR --> DF
    VAL --> DF

    DF --> MIR["maple-mir (Stage 1 Orchestrator)"]
    TS --> MIR
    VAL --> MIR
    INV --> MIR
    WIT --> MIR

    NN["maple-nn (Stage 2 ASM: SME2 / SME / I8MM / SDOT / AVX2)"]

    RT --> CLI["maple (CLI, Parallel Orchestrator, SARIF 2.1.0)"]
    POST --> CLI
    MIR --> CLI
    NN --> CLI
```

---

## 3. Stage 2 Pure-Assembly Runtime (`crates/maple-nn`)

`maple-nn` parses self-contained `MAPLENN1` (`Q8_0_F32`, 36 bytes/32 weights) and `MAPLENN2` (`Q4_0_F32`, 20 bytes/32 weights) files containing both the quantized transformer weights and the embedded GPT-2/UniXcoder BPE tokenizer. Every tensor operation executes in hand-written assembly with zero heap allocations inside the forward pass (reusable per-worker `NnScratch`).

```mermaid
flowchart TD
    IN["Prompt Text -> Embedded BPE Tokenizer -> token_ids (seq_len <= 256)"] --> EMB["Embedding Lookup (Q4_0 / Q8_0) + LayerNorm"]
    EMB --> LOOP["Transformer Layers 0 .. L-2 (Full seq_len)"]

    subgraph DISPATCH["Runtime ISA Dispatch (Zero External Deps)"]
        CPU{"Host CPU ISA?"}
        CPU -->|"macOS / Linux ARMv9 FEAT_SME2 + SME_F16F32 (SVL=64B)"| SME2["nn_aarch64_sme2.S: F16F32 FMOPA 32x32 + 4-Vec mova + Non-Streaming NEON4 Softmax/GELU"]
        CPU -->|"ARMv9 FEAT_SME + SME_F32F32"| SME["nn_aarch64_sme.S: F32F32 FMOPA 32x32 (Zero Mid-K Drain)"]
        CPU -->|"ARMv8.6 FEAT_I8MM"| SMMLA["nn_aarch64.S: I8MM SMMLA Q4xQ8 / Q8xQ8"]
        CPU -->|"ARMv8.2 FEAT_DotProd (or seq_len == 1)"| SDOT["nn_aarch64.S: SDOT Q4xQ8 / Q8xQ8"]
        CPU -->|"ARMv8.0 Baseline"| NEON["nn_aarch64.S: NEON FP32"]
        CPU -->|"x86_64 AVX2 + FMA (SysV & Win64 COFF)"| AVX2["nn_x86_64.S: vpmaddubsw / vpmaddwd / vfmadd231ps"]
        CPU -->|"x86_64 Baseline (SysV & Win64 COFF)"| SSE2["nn_x86_64.S: SSE2 FP32"]
    end

    LOOP --> DISPATCH
    LOOP --> LAST["Final Layer L-1: Algorithmic [CLS]-Only Pruning"]
    LAST -->|"Full K, V; Row-0 Only Q, attn_cls_f32, Wo, Fused AddLN, FF1, GELU, FF2, AddLN (Bit-Exact!)"| HEAD["[CLS] Classifier Head (SDOT / MatVec) -> Calibrated p_vuln"]
```

### Key Hardware & Algorithmic Optimizations (`crates/maple-nn`)

1. **ARMv9 `SME2` + `SME_F16F32` `FMOPA` (`asm/nn_aarch64_sme2.S`):** Dequantizes `Q4_0` (4-bit mantissa) losslessly into FP16 (`K_TILE = 24` blocks = 768 floats resident in 48 KB L1d), accumulates across the entire `K` dimension in FP32 `za0..za3` with **zero mid-K drains**, drains 4 ZA rows per instruction via `mova {z0.s-z3.s}`, and exits streaming mode (`9.2 ns`) for 4-way non-streaming NEON softmax & GELU (`1.56×` faster attention).
2. **Algorithmic Last-Layer `[CLS]`-Only Pruning (`src/engine.rs`):** Because the RoBERTa classifier head only reads token `0` (`[CLS]`), the final transformer layer prunes rows `1..seq_len-1` of `Q`, attention (`maple_nn_attn_cls_f32`), `Wo`, `FF1`, `GELU`, `FF2`, and both `AddResidual+LayerNorm` passes — cutting `~20%` of 4L FLOPs and `~35%` of 2L FLOPs with `0.0` bit-exact mathematical equivalence.
3. **Fused `AddResidual + LayerNorm` (`maple_nn_add_layernorm_f32`)** and **`SDOT` fast path for `seq_len == 1`** (empirically `1.6×` faster than `SMMLA` and `4.0×` faster than `F32` for single-row projections).
4. **LPT Lock-Free Work-Stealing (`crates/maple/src/nn_triage.rs`, `nn_discover.rs`):** Sorts unique prompts by byte-length descending (Longest Processing Time first) and dispatches via a single `AtomicUsize::fetch_add`, eliminating tail stragglers across mixed 60–256 token AST windows.
5. **Cross-Platform Assembly Parity:** Verified across **14 `clang -c` targets** (`aarch64-{apple-darwin,unknown-linux-gnu,unknown-linux-musl}` × `{base, sme, sme2}` + `x86_64-{apple-darwin,unknown-linux-gnu,unknown-linux-musl,pc-windows-msvc,pc-windows-gnu}`).

### Measured Apple M5 Pro Pure-Assembly Throughput (`--release`)

| Model / Backend | Size | `seq=128` (1 Thread) | `seq=128` (12 Threads) | `seq=256` (1 Thread) | `seq=256` (12 Threads) |
| :--- | :---: | :---: | :---: | :---: | :---: |
| 4L `Q4_0` — Before (`SMMLA_FULL`) | `44.9 MB` | `27.20 ms` | `4.07 ms/slice` *(8t)* | `63.19 ms` | `9.68 ms/slice` *(8t)* |
| 4L `Q4_0` — `SMMLA_CLS` | `44.9 MB` | `21.19 ms` | `2.69 ms/slice` | `48.86 ms` | `6.99 ms/slice` |
| 4L `Q4_0` — `SME_FMOPA_F32_CLS` | `44.9 MB` | `10.03 ms` (`2.68×`) | `3.26 ms/slice` | `17.28 ms` (`3.65×`) | `6.06 ms/slice` |
| **4L `Q4_0` — `SME2_F16F32_CLS` (Default)** | **`44.9 MB`** | **`6.63 ms` (`4.05×`)** | **`2.75 ms/slice`** | **`12.99 ms` (`4.66×`)** | **`4.75 ms/slice`** |
| **2L `Q4_0` — `Ens22B→2L` (`SME2_F16F32_CLS`)** | **`36.4 MB`** | — | **`1.24–1.30 ms/prompt`** *(CASTLE live)* | — | — |
| **WSP v2 Analytic (`H=64, L=3`, 0-grad)** | **`3.3 MiB`** | — | **`0.08 ms/prompt`** *(CASTLE live)* | — | — |

---

## 4. Model Distillation & Weight-Space Programming (`tools/wsp/`)

Maple supports **three** distinct, benchmark-leakage-free paths for producing `.maplenn` weights — all running on the exact same pure-assembly runtime:

```mermaid
flowchart LR
    subgraph TRAIN["Path A — Multi-Teacher Offline Distillation (Zero Benchmark Data)"]
        T14["Qwen/Qwen2.5-Coder-14B (14.13B QLoRA, 0.8861 Val / 0.8748 Test AUC)"]
        T7["Qwen/Qwen2.5-Coder-7B (7.15B LoRA, 0.8796 Val / 0.8653 Test AUC)"]
        T14 --> ENS["21.85B Ensemble Soft Logits (0.8901 Val AUC)"]
        T7 --> ENS
        ENS -->|"KL + CE + Post-Hoc T* Calibration folded into out_proj"| STU["MAPLENN2 Q4_0 Students: 2L (36.4 MB), 4L (44.9 MB), 12L (79.0 MB)"]
    end

    subgraph WSP_EDIT["Path B — Zero-Gradient Weight-Space Surgery (tools/wsp/wsp_weight_surgeon.py)"]
        STU --> BASIN["Basin-Aware Head-Coherence Gate (cos > 0.50) + SLERP / TIES Sign-Consensus Fusion"]
        BASIN --> SVD["SVD Spectral Denoising + Null-Space Spurious-Bias Projection W'(I - U U^T)"]
        SVD --> MERGED["WSP-Merged MAPLENN2 Q4_0"]
    end

    subgraph WSP_PROG["Path C — Zero-Gradient Analytic Circuit Compiler (tools/wsp/wsp_analytic_circuit.py)"]
        SPEC["Orthogonal Claim / Guard / Sink Subspaces + 2D Sinusoidal Focus-Proximity + 14 GELU Conjunction Gates"] -->|"Direct Weight Synthesis (0 Training Steps)"| ANALYTIC["sast-wsp-analytic-v2.maplenn (3.3 MiB, 0.08 ms/prompt)"]
    end

    STU --> RT["crates/maple-nn Pure-Assembly Runtime"]
    MERGED --> RT
    ANALYTIC --> RT
```

---

## 5. Verification Commands

```sh
cargo fmt --all --check
cargo clippy --workspace --all-targets -- -D warnings
cargo test --workspace --profile ci
PYTHONPATH=tools/wsp python3 -m unittest discover -s tools/wsp -p 'test_*.py' -v
cargo build --release -p maple --bin maple
```
