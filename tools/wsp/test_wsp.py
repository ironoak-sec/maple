"""Unit tests for the Ironoak/Maple Weight-Space Programming (WSP) toolkit.

Zero benchmark data used: all tests verify binary format round-trips, pure-NumPy
forward pass exactness, analytic Transformer circuit gates, and TIES/SLERP/SVD math.
"""

from __future__ import annotations

from pathlib import Path
import tempfile
import unittest

import numpy as np

from maplenn_io import (
    BpeTokenizer,
    FORMAT_VERSION_V1,
    FORMAT_VERSION_V2,
    LayerF32,
    MAGIC_V1,
    MAGIC_V2,
    MapleNnModel,
    ModelConfig,
    QUANT_Q4_0_F32,
    QUANT_Q8_0_F32,
    dequantize_q4_0,
    dequantize_q8_0,
    format_ast_sast_input,
    forward_tokens,
    quantize_q4_0,
    quantize_q8_0,
    read_maplenn,
    write_maplenn,
)
from wsp_analytic_circuit import (
    CH_REG_IF_CMP,
    CH_REG_NULL_GUARD,
    build_analytic_sast_model,
    run_unit_probes,
)
from wsp_weight_surgeon import (
    compute_spurious_basis,
    cosine_sim,
    decision_vector,
    default_synthetic_boilerplate_pairs,
    discover_ens22b_recipes,
    fuse_models_wsp,
    orthogonalize_spurious_directions,
    run_ens22b_merge,
    slerp_tensor,
    spectral_stats,
    svd_spectral_denoise,
    ties_merge_tensors,
)


def _make_tiny_model(seed: int, quant_type: int) -> MapleNnModel:
    rng = np.random.default_rng(seed)
    cfg = ModelConfig(
        vocab_size=64,
        max_pos=34,
        hidden_size=32,
        num_layers=2,
        num_heads=4,
        intermediate_size=64,
        num_labels=2,
        padding_idx=1,
        bos_id=0,
        eos_id=2,
        unk_id=3,
        layer_norm_eps=1e-5,
    )
    vocab = ["<s>", "<pad>", "</s>", "<unk>"] + [f"t{i}" for i in range(60)]
    merges = []
    layers = []
    for _ in range(cfg.num_layers):
        layers.append(
            LayerF32(
                wq=rng.normal(0, 0.2, (32, 32)).astype(np.float32),
                bq=rng.normal(0, 0.05, (32,)).astype(np.float32),
                wk=rng.normal(0, 0.2, (32, 32)).astype(np.float32),
                bk=rng.normal(0, 0.05, (32,)).astype(np.float32),
                wv=rng.normal(0, 0.2, (32, 32)).astype(np.float32),
                bv=rng.normal(0, 0.05, (32,)).astype(np.float32),
                wo=rng.normal(0, 0.2, (32, 32)).astype(np.float32),
                bo=rng.normal(0, 0.05, (32,)).astype(np.float32),
                attn_ln_w=np.ones(32, dtype=np.float32),
                attn_ln_b=np.zeros(32, dtype=np.float32),
                ff1_w=rng.normal(0, 0.2, (64, 32)).astype(np.float32),
                ff1_b=rng.normal(0, 0.05, (64,)).astype(np.float32),
                ff2_w=rng.normal(0, 0.2, (32, 64)).astype(np.float32),
                ff2_b=rng.normal(0, 0.05, (32,)).astype(np.float32),
                ff_ln_w=np.ones(32, dtype=np.float32),
                ff_ln_b=np.zeros(32, dtype=np.float32),
            )
        )
    return MapleNnModel(
        magic=MAGIC_V2 if quant_type == QUANT_Q4_0_F32 else MAGIC_V1,
        version=FORMAT_VERSION_V2 if quant_type == QUANT_Q4_0_F32 else FORMAT_VERSION_V1,
        quant_type=quant_type,
        config=cfg,
        vocab=vocab,
        merges=merges,
        raw_tokenizer_blob=b"",
        word_embeddings=rng.normal(0, 0.3, (64, 32)).astype(np.float32),
        position_embeddings=rng.normal(0, 0.1, (34, 32)).astype(np.float32),
        token_type_embeddings=rng.normal(0, 0.05, (32,)).astype(np.float32),
        emb_ln_w=np.ones(32, dtype=np.float32),
        emb_ln_b=np.zeros(32, dtype=np.float32),
        layers_f32=layers,
        cls_dense_w=rng.normal(0, 0.2, (32, 32)).astype(np.float32),
        cls_dense_b=rng.normal(0, 0.05, (32,)).astype(np.float32),
        cls_out_w=rng.normal(0, 0.4, (2, 32)).astype(np.float32),
        cls_out_b=np.array([0.1, -0.1], dtype=np.float32),
    )


class TestMaplennIo(unittest.TestCase):
    def test_q8_and_q4_exact_round_trip(self) -> None:
        rng = np.random.default_rng(7)
        x = rng.normal(0, 1.0, (16, 64)).astype(np.float32)
        q8_1 = quantize_q8_0(x)
        dq8_1 = dequantize_q8_0(q8_1, 16, 64)
        q8_2 = quantize_q8_0(dq8_1)
        dq8_2 = dequantize_q8_0(q8_2, 16, 64)
        np.testing.assert_allclose(dq8_1, dq8_2, atol=1e-6)

        q4_1 = quantize_q4_0(x)
        dq4_1 = dequantize_q4_0(q4_1, 16, 64)
        q4_2 = quantize_q4_0(dq4_1)
        dq4_2 = dequantize_q4_0(q4_2, 16, 64)
        np.testing.assert_allclose(dq4_1, dq4_2, atol=1e-6)

    def test_q4_lossless_on_integer_multiples(self) -> None:
        # Exact integer grid [-7..7] * 0.25 must quantize with ZERO error!
        grid = np.zeros((2, 64), dtype=np.float32)
        grid[0, 0] = 1.75
        grid[0, 5] = -0.50
        grid[0, 32] = -1.75
        grid[0, 37] = 0.50
        grid[1, 10] = 1.0
        dq = dequantize_q4_0(quantize_q4_0(grid), 2, 64)
        np.testing.assert_allclose(grid, dq, atol=1e-7)

    def test_file_round_trip_q8_and_q4(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            for qt in (QUANT_Q8_0_F32, QUANT_Q4_0_F32):
                m = _make_tiny_model(123 + qt, qt)
                p1 = Path(td) / f"m_{qt}_a.maplenn"
                p2 = Path(td) / f"m_{qt}_b.maplenn"
                write_maplenn(p1, m, quant_type=qt)
                m1 = read_maplenn(p1, dequantize=True)
                write_maplenn(p2, m1, quant_type=qt)
                m2 = read_maplenn(p2, dequantize=True)
                np.testing.assert_allclose(m1.word_embeddings, m2.word_embeddings, atol=1e-6)
                l1, pr1, _ = forward_tokens(m1, [0, 4, 5, 6, 2])
                l2, pr2, _ = forward_tokens(m2, [0, 4, 5, 6, 2])
                np.testing.assert_allclose(l1, l2, atol=1e-5)
                np.testing.assert_allclose(pr1, pr2, atol=1e-5)
                self.assertTrue(np.all(np.isfinite(l1)))

    def test_format_ast_sast_input_matches_focus_marker(self) -> None:
        base = "int f() {\n  if (p == NULL) return 0;\n}"
        focused = "int f() {\n>>>   if (p == NULL) return 0;\n}"
        p_base = format_ast_sast_input("c", "maple/null-deref", base)
        p_foc = format_ast_sast_input("c", "maple/null-deref", focused)
        self.assertEqual(p_base.splitlines()[0], p_foc.splitlines()[0])
        self.assertIn("[CLAIM:null_deref]", p_foc)
        self.assertIn(">>>", p_foc)
        p_unck = format_ast_sast_input("c", "maple/unchecked-return", focused)
        self.assertIn("[CLAIM:unchecked_return]", p_unck)


class TestWeightSpaceOperators(unittest.TestCase):
    def test_slerp_preserves_norm_and_endpoints(self) -> None:
        rng = np.random.default_rng(11)
        a = rng.normal(0, 1.0, (16, 16)).astype(np.float32)
        b = rng.normal(0, 1.0, (16, 16)).astype(np.float32)
        np.testing.assert_allclose(slerp_tensor(a, b, 0.0), a, atol=1e-5)
        np.testing.assert_allclose(slerp_tensor(a, b, 1.0), b, atol=1e-5)
        mid = slerp_tensor(a, b, 0.5)
        expected_norm = 0.5 * (np.linalg.norm(a) + np.linalg.norm(b))
        self.assertAlmostEqual(float(np.linalg.norm(mid)), float(expected_norm), places=4)

    def test_ties_resolves_sign_consensus(self) -> None:
        base = np.zeros((2, 2), dtype=np.float32)
        m1 = np.array([[2.0, -3.0], [1.0, 0.0]], dtype=np.float32)
        m2 = np.array([[2.0, -3.0], [-0.1, 0.0]], dtype=np.float32)
        m3 = np.array([[-0.5, 0.2], [1.0, 0.0]], dtype=np.float32)
        merged = ties_merge_tensors([base, m1, m2, m3], [0.1, 0.4, 0.4, 0.1], density=1.0, base_idx=0)
        # With base weight 0.1, non-base task-vector weight is 0.9:
        # [0,0]: +2.0 * 0.9 = +1.8, [0,1]: -3.0 * 0.9 = -2.7, [1,0]: +1.0 * 0.9 = +0.9
        self.assertGreater(merged[0, 0], 1.5)
        self.assertLess(merged[0, 1], -2.5)
        self.assertGreater(merged[1, 0], 0.5)
        # Critical regression test: single task vector with w_base=0.8 must NOT overwrite base!
        b2 = np.zeros((2, 2), dtype=np.float32)
        t2 = np.ones((2, 2), dtype=np.float32)
        m_scaled = ties_merge_tensors([b2, t2], [0.8, 0.2], density=1.0, base_idx=0)
        np.testing.assert_allclose(m_scaled, np.full((2, 2), 0.2, dtype=np.float32), atol=1e-5)

    def test_svd_spectral_denoise_recovers_low_rank_signal(self) -> None:
        rng = np.random.default_rng(29)
        u = rng.normal(0, 1.0, (64, 4))
        v = rng.normal(0, 1.0, (4, 64))
        with np.errstate(over="ignore", divide="ignore", invalid="ignore"):
            clean = (u @ v).astype(np.float32)
        noisy = clean + rng.normal(0, 0.02, (64, 64)).astype(np.float32)
        denoised, info = svd_spectral_denoise(noisy, use_gd=True)
        self.assertEqual(info["kept_rank"], 4)
        self.assertLess(np.linalg.norm(denoised - clean), np.linalg.norm(noisy - clean))
        st = spectral_stats(clean)
        self.assertLessEqual(st["rank_99"], 4)

    def test_fuse_models_wsp_produces_finite_norm_preserved_model(self) -> None:
        m0 = _make_tiny_model(1, QUANT_Q4_0_F32)
        m1 = _make_tiny_model(2, QUANT_Q4_0_F32)
        m2 = _make_tiny_model(3, QUANT_Q4_0_F32)
        # Put m1/m2 close to m0 (same basin)
        m1.cls_out_w = (m0.cls_out_w + 0.05 * m1.cls_out_w).astype(np.float32)
        m2.cls_out_w = (m0.cls_out_w + 0.05 * m2.cls_out_w).astype(np.float32)
        merged, meta = fuse_models_wsp([m0, m1, m2], [0.5, 0.3, 0.2], method="slerp_ties", basin_aware_head=False)
        self.assertGreater(meta["head_norm_restore_factor"], 0.99)
        self.assertGreater(cosine_sim(decision_vector(merged), decision_vector(m0)), 0.95)
        logits, probs, _ = forward_tokens(merged, [0, 4, 5, 2])
        self.assertTrue(np.all(np.isfinite(logits)))
        self.assertAlmostEqual(float(np.sum(probs)), 1.0, places=5)

    def test_basin_aware_head_excludes_orthogonal_heads(self) -> None:
        m0 = _make_tiny_model(10, QUANT_Q4_0_F32)
        m1 = _make_tiny_model(11, QUANT_Q4_0_F32)  # independent random head (cos ~= 0)
        m2 = _make_tiny_model(10, QUANT_Q4_0_F32)  # aligned head (cos ~= 1)
        m2.cls_dense_w = (m0.cls_dense_w * 1.05).astype(np.float32)
        merged, meta = fuse_models_wsp(
            [m0, m1, m2], [0.5, 0.25, 0.25],
            method="slerp_ties",
            basin_aware_head=True,
            head_cos_threshold=0.50,
            model_names=["anchor", "ortho", "aligned"],
        )
        self.assertEqual(meta["head_indices_merged"], [0, 2])
        self.assertGreater(cosine_sim(merged.cls_dense_w, m0.cls_dense_w), 0.99)

    def test_orthogonalize_spurious_exact_nullspace(self) -> None:
        m = _make_tiny_model(42, QUANT_Q4_0_F32)
        # Expand tiny model context window & include ASCII chars so boilerplate diffs fall inside seq.
        rng = np.random.default_rng(99)
        m.config = ModelConfig(
            vocab_size=m.config.vocab_size,
            max_pos=130,
            hidden_size=32,
            num_layers=2,
            num_heads=4,
            intermediate_size=64,
            num_labels=2,
            padding_idx=1,
            bos_id=0,
            eos_id=2,
            unk_id=3,
            layer_norm_eps=1e-5,
        )
        m.position_embeddings = rng.normal(0, 0.1, (130, 32)).astype(np.float32)
        chars = list("abcdefghijklmnopqrstuvwxyz0123456789_=(){}[]:;,.<>+-/* \n")
        for idx, ch in enumerate(chars):
            if 4 + idx < len(m.vocab):
                m.vocab[4 + idx] = ch
        orig_w = m.cls_out_w.copy()
        pairs = [
            ("c", "maple/null-deref", "int a=1;", "int long_var=1;"),
            ("c", "maple/buffer-overflow", "strcpy(b,s);", "/* note */ strcpy(b,s);"),
            ("c", "maple/unchecked-return", "scanf(x);", "int z; scanf(x);"),
            ("c", "maple/int-overflow", "malloc(n);", "calloc(n,1);"),
            ("c", "maple/cmdi", "system(c);", "system(command);"),
        ]
        u_k, b_info = compute_spurious_basis(m, pairs=pairs, k=3, max_seq_len=128, quantize_activations=True)
        self.assertEqual(u_k.shape, (32, 3))
        self.assertTrue(b_info["zero_benchmark_data"])
        np.testing.assert_allclose(u_k.T @ u_k, np.eye(3), atol=1e-12)

        m_orth, meta = orthogonalize_spurious_directions(
            m, pairs=pairs, k=3, max_seq_len=128, quantize_activations=True
        )
        # Input model is never mutated.
        np.testing.assert_array_equal(m.cls_out_w, orig_w)
        # Exact orthogonality: ||W'_out U_k|| < 1e-5 in both f64 and stored f32!
        self.assertLess(meta["orthogonality_err_f64"], 1e-12)
        self.assertLess(meta["orthogonality_err_f32"], 1e-5)
        err = float(np.linalg.norm(m_orth.cls_out_w.astype(np.float64) @ u_k))
        self.assertLess(err, 1e-5)
        # Orthogonal complement component is preserved verbatim.
        p_perp = np.eye(32) - u_k @ u_k.T
        np.testing.assert_allclose(
            m_orth.cls_out_w.astype(np.float64) @ p_perp,
            orig_w.astype(np.float64) @ p_perp,
            atol=1e-6,
        )
        logits, probs, _ = forward_tokens(m_orth, [0, 4, 5, 2])
        self.assertTrue(np.all(np.isfinite(logits)))
        self.assertAlmostEqual(float(np.sum(probs)), 1.0, places=5)
        self.assertGreaterEqual(len(default_synthetic_boilerplate_pairs()), 8)

    def test_orthogonalize_spurious_on_real_4l_head_in_memory(self) -> None:
        src = Path.home() / "Downloads" / "sast-4l-qwen7b-clean-q4.maplenn"
        if not src.exists():
            self.skipTest("real 4L model not present")
        m = read_maplenn(str(src), dequantize=True)
        u_k, _ = compute_spurious_basis(m, k=4, max_seq_len=128, quantize_activations=True)
        self.assertEqual(u_k.shape, (m.config.hidden_size, 4))
        m_orth, meta = orthogonalize_spurious_directions(m, k=4, max_seq_len=128, quantize_activations=True)
        self.assertLess(meta["orthogonality_err_f64"], 1e-12)
        self.assertLess(meta["orthogonality_err_f32"], 1e-5)
        self.assertLess(float(np.linalg.norm(m_orth.cls_out_w.astype(np.float64) @ u_k)), 1e-5)

    def test_ens22b_merge_recipe_discovery_and_end_to_end(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            d = Path(td)
            # Empty dir exits gracefully with zero fused models.
            empty = run_ens22b_merge(d, arch="all")
            self.assertEqual(empty["status"], "no_ens22b_models_found")
            self.assertEqual(empty["fused"], [])

            # Create synthetic 2L Ens22B + 2L anchor-like checkpoints + decoy already-merged file.
            m_ens = _make_tiny_model(100, QUANT_Q4_0_F32)
            m_anc = _make_tiny_model(100, QUANT_Q4_0_F32)
            m_anc.cls_dense_w = (m_ens.cls_dense_w * 1.03).astype(np.float32)
            write_maplenn(d / "sast-2l-ens22b-q4.maplenn", m_ens, quant_type=QUANT_Q4_0_F32)
            write_maplenn(d / "sast-2l-qwen14b-alt-q4.maplenn", m_anc, quant_type=QUANT_Q4_0_F32)
            write_maplenn(d / "sast-2l-ens22b-wsp-merged-q4.maplenn", m_ens, quant_type=QUANT_Q4_0_F32)

            recipes = discover_ens22b_recipes(d, arch="all")
            self.assertEqual(list(recipes.keys()), [2])
            self.assertEqual(
                [n for n, _ in recipes[2]],
                ["sast-2l-ens22b-q4", "sast-2l-qwen14b-alt-q4"],
            )

            dry = run_ens22b_merge(d, arch="2l", dry_run=True)
            self.assertEqual(dry["status"], "ok")
            self.assertTrue(dry["fused"][0]["dry_run"])

            out_d = d / "out"
            out_d.mkdir()
            res = run_ens22b_merge(d, arch="2l", out_dir=out_d, orthogonalize_spurious=True, spurious_k=2)
            self.assertEqual(res["status"], "ok")
            out_file = Path(res["fused"][0]["output"])
            self.assertTrue(out_file.exists())
            reloaded = read_maplenn(out_file, dequantize=True)
            self.assertEqual(reloaded.config.num_layers, 2)
            self.assertLess(res["fused"][0]["meta"]["spurious_orthogonalization"]["orthogonality_err_f32"], 1e-5)

    def test_zero_benchmark_data_hygiene(self) -> None:
        wsp_dir = Path(__file__).resolve().parent
        forbidden = (
            "bench_wsp",
            "ironoak-sast-bench",
            "castle_c250",
            "CASTLE-C250",
            "owasp-benchmark",
            "benchproctor",
            "libevent",
            "juliet",
            "import evaluate",
        )
        for fname in ("maplenn_io.py", "wsp_analytic_circuit.py", "wsp_weight_surgeon.py"):
            txt = (wsp_dir / fname).read_text(encoding="utf-8")
            for term in forbidden:
                self.assertNotIn(term, txt, msg=f"forbidden benchmark reference {term!r} in {fname}")


class TestAnalyticCircuit(unittest.TestCase):
    def test_analytic_sast_model_size_and_gates(self) -> None:
        vocab_src = Path.home() / "Downloads" / "sast-4l-qwen7b-clean-q4.maplenn"
        if not vocab_src.exists():
            self.skipTest("vocab source model not present")
        model, meta = build_analytic_sast_model(str(vocab_src))
        with tempfile.TemporaryDirectory() as td:
            out_p = Path(td) / "analytic_v2.maplenn"
            sz = write_maplenn(out_p, model, quant_type=QUANT_Q4_0_F32)
            self.assertLess(sz, 4_000_000)
            reloaded = read_maplenn(out_p, dequantize=True)
            probes = run_unit_probes(reloaded, meta)
            self.assertGreaterEqual(len(probes), 16)
            for r in probes:
                self.assertTrue(np.isfinite(r["prob_vuln"]))
                pred = "vuln" if r["prob_vuln"] >= 0.5 else "safe"
                self.assertEqual(pred, r["expect"], msg=f"probe failed: {r}")

            # Verify focus-line proximity attenuation directly on reloaded Q4_0 weights.
            tok = BpeTokenizer(reloaded.vocab, reloaded.merges, reloaded.config)
            near_code = "void f(int *q, int *p) {\n  if (q == NULL) return;\n  a = 1;\n>>>  *p = 42;\n}"
            far_code = (
                "void f(int *q, int *p) {\n  if (q == NULL) return;\n"
                + "".join("  a = 1;\n" for _ in range(12))
                + ">>>  *p = 42;\n}"
            )
            near_ids = tok.encode(format_ast_sast_input("c", "maple/null-deref", near_code), max_seq_len=256)
            far_ids = tok.encode(format_ast_sast_input("c", "maple/null-deref", far_code), max_seq_len=256)
            _, p_near, tr_near = forward_tokens(reloaded, near_ids, quantize_activations=True, return_trace=True)
            _, p_far, tr_far = forward_tokens(reloaded, far_ids, quantize_activations=True, return_trace=True)
            self.assertLess(float(p_near[1]), 0.15)
            self.assertGreater(float(p_far[1]), 0.75)
            self.assertGreater(float(tr_near["layers"][1]["x_after_attn_cls"][CH_REG_NULL_GUARD]), 1.0)
            self.assertLess(abs(float(tr_far["layers"][1]["x_after_attn_cls"][CH_REG_NULL_GUARD])), 0.05)
            self.assertGreater(float(tr_near["layers"][1]["x_after_attn_cls"][CH_REG_IF_CMP]), 1.0)
            self.assertLess(abs(float(tr_far["layers"][1]["x_after_attn_cls"][CH_REG_IF_CMP])), 0.05)

            # Graceful fallback when no `>>>` marker exists.
            nofoc_code = "void f(int *p) {\n  if (p == NULL) return;\n  *p = 42;\n}"
            nf_ids = tok.encode(format_ast_sast_input("c", "maple/null-deref", nofoc_code), max_seq_len=256)
            _, p_nf, _ = forward_tokens(reloaded, nf_ids, quantize_activations=True)
            self.assertLess(float(p_nf[1]), 0.20)


if __name__ == "__main__":
    unittest.main()
