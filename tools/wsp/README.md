# Maple Weight-Space Programming (WSP) Toolkit

Zero-gradient, pure Python + NumPy toolkit for reading, interpreting, compiling,
editing, denoising, and fusing `MAPLENN1` (`Q8_0_F32`) and `MAPLENN2` (`Q4_0_F32`)
Transformer weights directly — with **zero PyTorch, zero training loops, and zero
benchmark data used during construction or merging**.

## Modules

| File | Purpose |
| :--- | :--- |
| `maplenn_io.py` | Bidirectional `MAPLENN1`/`MAPLENN2` reader/writer, vectorized `Q8_0`/`Q4_0` quantizer/dequantizer matching `crates/maple-nn/src/format.rs`, pure-Python GPT-2/UniXcoder BPE tokenizer, and exact Q8-activation RoBERTa forward pass with activation tracing |
| `wsp_analytic_circuit.py` | **WSP v2 Deliverable 1:** Focus-Proximity Analytic Zero-Gradient SAST Transformer Compiler (`H=64, L=3, A=4, FF=256, num_labels=2`, `MAPLENN2 Q4_0`, `3.45 MB`). Uses an antisymmetric orthogonal residual stream, 2D sinusoidal positional encoding with `|Δpos| <= 18` focus-line proximity attention, `CH_CLM_UNCHECKED` (`CWE-252`), and 14 saturated GELU conjunction gates |
| `wsp_weight_surgeon.py` | **WSP v2 Deliverable 2:** Weight-space interpreter, exact round-trip verifier, basin-aware head-coherent SLERP+TIES fusion, SVD spectral denoising, zero-gradient null-space spurious-bias orthogonalization (`--orthogonalize-spurious`), and `--merge-ens22b` (`Qwen-14B + Qwen-7B` 2L/4L/12L) fusion recipe |
| `bench_wsp.py` | Evaluation-only runner invoking `target/release/maple` on `CASTLE-C250`, `owasp_java`, and `owasp_python` (never imported by WSP builders) |
| `test_wsp.py` | Unit tests covering Q8/Q4 round-trips, SLERP/TIES/SVD math, basin-aware head gating, exact null-space orthogonalization (`||W'_out U_k|| < 1e-5`), `--merge-ens22b`, zero-benchmark-data hygiene, and 16/16 analytic focus-proximity probes |

## Usage

```sh
# 1. Unit tests
PYTHONPATH=tools/wsp python3 -m unittest discover -s tools/wsp -p 'test_*.py' -v

# 2. Deliverable 1: Compile WSP v2 focus-proximity analytic SAST Transformer (< 4 MB)
python3 tools/wsp/wsp_analytic_circuit.py

# 3. Deliverable 2: Round-trip check, weight interpretation, & basin-aware SLERP+TIES fusion
python3 tools/wsp/wsp_weight_surgeon.py --mode all --anchor-12l-qwen --method slerp_ties

# 4. Null-space spurious-bias orthogonalization on synthetic boilerplate-only pairs
python3 tools/wsp/wsp_weight_surgeon.py --orthogonalize-spurious --spurious-k 4 \
  --spurious-input ~/Downloads/sast-4l-qwen7b-clean-q4.maplenn \
  --spurious-output ~/Downloads/sast-4l-qwen7b-clean-orth-q4.maplenn

# 5. Fuse Ens22B (Qwen-14B + Qwen-7B) 2L/4L/12L students
python3 tools/wsp/wsp_weight_surgeon.py --merge-ens22b --ens22b-dir ~/Downloads
```
