#![forbid(unsafe_code)]

use std::time::Instant;

use crate::{
    BpeTokenizer, LayerWeights, MAGIC, MapleNnModel, ModelConfig, ModelWeights, NnError,
    Q8_BLOCK_BYTES, Q8_BLOCK_ELEMS, TokenizerBlob, build_gpt2_byte_to_unicode, ffi,
    format::{
        MAGIC_V2, Q4_BLOCK_BYTES, Q4_BLOCK_ELEMS, QUANT_Q4_0_F32, QUANT_Q8_0_F32, quantize_q4_0,
        write_maplenn_q4,
    },
    format_ast_sast_input, format_discover_ast_input, parse_maplenn1, quantize_q8_0,
    write_maplenn1,
};

struct Rng(u64);

impl Rng {
    fn new(seed: u64) -> Self {
        Self(seed.max(1))
    }

    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }

    fn next_f32(&mut self, scale: f32) -> f32 {
        let u = (self.next_u64() >> 40) as f32 / (1u32 << 24) as f32;
        (u * 2.0 - 1.0) * scale
    }

    fn vec_f32(&mut self, len: usize, scale: f32) -> Vec<f32> {
        (0..len).map(|_| self.next_f32(scale)).collect()
    }

    fn mat_q8(&mut self, rows: usize, cols: usize, scale: f32) -> Vec<u8> {
        let raw = self.vec_f32(rows * cols, scale);
        quantize_q8_0(&raw, rows, cols).expect("valid q8 dims")
    }

    fn mat_q4(&mut self, rows: usize, cols: usize, scale: f32) -> Vec<u8> {
        let raw = self.vec_f32(rows * cols, scale);
        quantize_q4_0(&raw, rows, cols).expect("valid q4 dims")
    }
}

fn dequant_q4_row_f64(mat: &[u8], row: usize, cols: usize) -> Vec<f64> {
    let blocks_per_row = cols / Q4_BLOCK_ELEMS;
    let row_bytes = blocks_per_row * Q4_BLOCK_BYTES;
    let base = row * row_bytes;
    let mut out = vec![0.0_f64; cols];
    for b in 0..blocks_per_row {
        let off = base + b * Q4_BLOCK_BYTES;
        let scale = f32::from_le_bytes([mat[off], mat[off + 1], mat[off + 2], mat[off + 3]]) as f64;
        for k in 0..16 {
            let byte = mat[off + 4 + k];
            let lo = i32::from(byte & 0x0F) - 8;
            let hi = i32::from(byte >> 4) - 8;
            out[b * Q4_BLOCK_ELEMS + k] = scale * f64::from(lo);
            out[b * Q4_BLOCK_ELEMS + k + 16] = scale * f64::from(hi);
        }
    }
    out
}

fn dequant_quant_row_f64(mat: &[u8], row: usize, cols: usize, quant_type: u32) -> Vec<f64> {
    if quant_type == QUANT_Q4_0_F32 {
        dequant_q4_row_f64(mat, row, cols)
    } else {
        dequant_q8_row_f64(mat, row, cols)
    }
}

fn dequant_q8_row_f64(mat: &[u8], row: usize, cols: usize) -> Vec<f64> {
    let blocks_per_row = cols / Q8_BLOCK_ELEMS;
    let row_bytes = blocks_per_row * Q8_BLOCK_BYTES;
    let base = row * row_bytes;
    let mut out = Vec::with_capacity(cols);
    for b in 0..blocks_per_row {
        let off = base + b * Q8_BLOCK_BYTES;
        let scale = f32::from_le_bytes([mat[off], mat[off + 1], mat[off + 2], mat[off + 3]]) as f64;
        for j in 0..Q8_BLOCK_ELEMS {
            let q = mat[off + 4 + j] as i8;
            out.push(scale * f64::from(q));
        }
    }
    out
}

fn ref_layernorm_f64(
    src: &[f64],
    gamma: &[f32],
    beta: &[f32],
    rows: usize,
    dim: usize,
    eps: f64,
) -> Vec<f64> {
    let mut out = vec![0.0; rows * dim];
    for r in 0..rows {
        let s = &src[r * dim..(r + 1) * dim];
        let mean: f64 = s.iter().sum::<f64>() / dim as f64;
        let var: f64 = s.iter().map(|x| (x - mean) * (x - mean)).sum::<f64>() / dim as f64;
        let inv_std = 1.0 / (var + eps).sqrt();
        for c in 0..dim {
            out[r * dim + c] = (s[c] - mean) * inv_std * f64::from(gamma[c]) + f64::from(beta[c]);
        }
    }
    out
}

fn ref_quant_matmul_f64(
    act: &[f64],
    w_q: &[u8],
    bias: Option<&[f32]>,
    seq_len: usize,
    in_dim: usize,
    out_dim: usize,
    quant_type: u32,
) -> Vec<f64> {
    let mut out = vec![0.0; seq_len * out_dim];
    for o in 0..out_dim {
        let w_row = dequant_quant_row_f64(w_q, o, in_dim, quant_type);
        let b = bias.map_or(0.0, |bs| f64::from(bs[o]));
        for t in 0..seq_len {
            let a_row = &act[t * in_dim..(t + 1) * in_dim];
            let dot: f64 = a_row.iter().zip(&w_row).map(|(a, w)| a * w).sum();
            out[t * out_dim + o] = dot + b;
        }
    }
    out
}

fn ref_q8_matmul_f64(
    act: &[f64],
    w_q8: &[u8],
    bias: Option<&[f32]>,
    seq_len: usize,
    in_dim: usize,
    out_dim: usize,
) -> Vec<f64> {
    ref_quant_matmul_f64(act, w_q8, bias, seq_len, in_dim, out_dim, QUANT_Q8_0_F32)
}

fn ref_gelu_f64(x: f64) -> f64 {
    let c = (2.0_f64 / std::f64::consts::PI).sqrt();
    0.5 * x * (1.0 + (c * (x + 0.044715 * x * x * x)).tanh())
}

fn ref_attn_f64(
    q: &[f64],
    k: &[f64],
    v: &[f64],
    seq_len: usize,
    num_heads: usize,
    head_dim: usize,
) -> Vec<f64> {
    let hidden = num_heads * head_dim;
    let inv_sqrt_d = 1.0 / (head_dim as f64).sqrt();
    let mut out = vec![0.0; seq_len * hidden];
    for h in 0..num_heads {
        let h_off = h * head_dim;
        for i in 0..seq_len {
            let mut scores = vec![0.0; seq_len];
            let mut max_s = f64::NEG_INFINITY;
            for (j, score) in scores.iter_mut().enumerate() {
                let mut dot = 0.0;
                for d in 0..head_dim {
                    dot += q[i * hidden + h_off + d] * k[j * hidden + h_off + d];
                }
                *score = dot * inv_sqrt_d;
                if *score > max_s {
                    max_s = *score;
                }
            }
            let mut sum_p = 0.0;
            for s in &mut scores {
                *s = (*s - max_s).exp();
                sum_p += *s;
            }
            for (j, &p) in scores.iter().enumerate() {
                let w = p / sum_p;
                for d in 0..head_dim {
                    out[i * hidden + h_off + d] += w * v[j * hidden + h_off + d];
                }
            }
        }
    }
    out
}

#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
fn ref_quantize_q8_row_f64(row: &[f64]) -> (Vec<f64>, Vec<u8>) {
    let mut bytes = Vec::with_capacity((row.len() / Q8_BLOCK_ELEMS) * Q8_BLOCK_BYTES);
    let mut dq = Vec::with_capacity(row.len());
    for block in row.chunks_exact(Q8_BLOCK_ELEMS) {
        let mut max_abs = 0.0_f32;
        for &v in block {
            max_abs = max_abs.max((v as f32).abs());
        }
        let scale = if max_abs == 0.0 { 0.0 } else { max_abs / 127.0 };
        let inv_scale = if scale == 0.0 { 0.0 } else { 1.0 / scale };
        bytes.extend_from_slice(&scale.to_le_bytes());
        for &v in block {
            let q = ((v as f32) * inv_scale).round().clamp(-127.0, 127.0) as i8;
            bytes.push(q as u8);
            dq.push(f64::from(scale) * f64::from(q));
        }
    }
    (dq, bytes)
}

#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
fn ref_quant_q8_matmul_f64(
    act: &[f64],
    w_q: &[u8],
    bias: Option<&[f32]>,
    seq_len: usize,
    in_dim: usize,
    out_dim: usize,
    quant_type: u32,
) -> Vec<f64> {
    let mut a_dq = Vec::with_capacity(seq_len * in_dim);
    for t in 0..seq_len {
        let (row_dq, _) = ref_quantize_q8_row_f64(&act[t * in_dim..(t + 1) * in_dim]);
        a_dq.extend_from_slice(&row_dq);
    }
    ref_quant_matmul_f64(&a_dq, w_q, bias, seq_len, in_dim, out_dim, quant_type)
}

#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
fn ref_forward_q8_act_f64(
    cfg: &ModelConfig,
    w: &ModelWeights,
    token_ids: &[u32],
    quant_type: u32,
) -> Vec<f64> {
    let seq_len = token_ids.len();
    let h = cfg.hidden_size;
    let inter = cfg.intermediate_size;
    let eps = f64::from(cfg.layer_norm_eps);

    let mut x = vec![0.0_f64; seq_len * h];
    for (t, &tid) in token_ids.iter().enumerate() {
        let w_row = dequant_quant_row_f64(&w.word_embeddings, tid as usize, h, quant_type);
        let pid = cfg.padding_idx as usize + 1 + t;
        for c in 0..h {
            x[t * h + c] = w_row[c]
                + f64::from(w.position_embeddings[pid * h + c])
                + f64::from(w.token_type_embeddings[c]);
        }
    }
    x = ref_layernorm_f64(&x, &w.emb_ln_w, &w.emb_ln_b, seq_len, h, eps);

    for layer in &w.layers {
        let q = ref_quant_q8_matmul_f64(&x, &layer.wq, Some(&layer.bq), seq_len, h, h, quant_type);
        let k = ref_quant_q8_matmul_f64(&x, &layer.wk, Some(&layer.bk), seq_len, h, h, quant_type);
        let v = ref_quant_q8_matmul_f64(&x, &layer.wv, Some(&layer.bv), seq_len, h, h, quant_type);
        let attn = ref_attn_f64(&q, &k, &v, seq_len, cfg.num_heads, cfg.head_dim());
        let proj =
            ref_quant_q8_matmul_f64(&attn, &layer.wo, Some(&layer.bo), seq_len, h, h, quant_type);
        for (xi, pi) in x.iter_mut().zip(&proj) {
            *xi += *pi;
        }
        x = ref_layernorm_f64(&x, &layer.attn_ln_w, &layer.attn_ln_b, seq_len, h, eps);

        let mut ffn = ref_quant_q8_matmul_f64(
            &x,
            &layer.ff1_w,
            Some(&layer.ff1_b),
            seq_len,
            h,
            inter,
            quant_type,
        );
        for v in &mut ffn {
            *v = ref_gelu_f64(*v);
        }
        let ffn_out = ref_quant_q8_matmul_f64(
            &ffn,
            &layer.ff2_w,
            Some(&layer.ff2_b),
            seq_len,
            inter,
            h,
            quant_type,
        );
        for (xi, fi) in x.iter_mut().zip(&ffn_out) {
            *xi += *fi;
        }
        x = ref_layernorm_f64(&x, &layer.ff_ln_w, &layer.ff_ln_b, seq_len, h, eps);
    }

    let mut cls = ref_quant_q8_matmul_f64(
        &x[..h],
        &w.cls_dense_w,
        Some(&w.cls_dense_b),
        1,
        h,
        h,
        quant_type,
    );
    for v in &mut cls {
        *v = v.tanh();
    }
    let mut logits = vec![0.0_f64; cfg.num_labels];
    for (o, slot) in logits.iter_mut().enumerate() {
        let mut dot = f64::from(w.cls_out_b[o]);
        for (c, &xc) in cls.iter().enumerate() {
            dot += xc * f64::from(w.cls_out_w[o * h + c]);
        }
        *slot = dot;
    }
    logits
}

fn ref_forward_f64(
    cfg: &ModelConfig,
    w: &ModelWeights,
    token_ids: &[u32],
    quant_type: u32,
) -> Vec<f64> {
    let seq_len = token_ids.len();
    let h = cfg.hidden_size;
    let inter = cfg.intermediate_size;
    let eps = f64::from(cfg.layer_norm_eps);

    let mut x = vec![0.0_f64; seq_len * h];
    for (t, &tid) in token_ids.iter().enumerate() {
        let w_row = dequant_quant_row_f64(&w.word_embeddings, tid as usize, h, quant_type);
        let pid = cfg.padding_idx as usize + 1 + t;
        for c in 0..h {
            x[t * h + c] = w_row[c]
                + f64::from(w.position_embeddings[pid * h + c])
                + f64::from(w.token_type_embeddings[c]);
        }
    }
    x = ref_layernorm_f64(&x, &w.emb_ln_w, &w.emb_ln_b, seq_len, h, eps);

    for layer in &w.layers {
        let q = ref_quant_matmul_f64(&x, &layer.wq, Some(&layer.bq), seq_len, h, h, quant_type);
        let k = ref_quant_matmul_f64(&x, &layer.wk, Some(&layer.bk), seq_len, h, h, quant_type);
        let v = ref_quant_matmul_f64(&x, &layer.wv, Some(&layer.bv), seq_len, h, h, quant_type);
        let attn = ref_attn_f64(&q, &k, &v, seq_len, cfg.num_heads, cfg.head_dim());
        let proj =
            ref_quant_matmul_f64(&attn, &layer.wo, Some(&layer.bo), seq_len, h, h, quant_type);
        for (xi, pi) in x.iter_mut().zip(&proj) {
            *xi += *pi;
        }
        x = ref_layernorm_f64(&x, &layer.attn_ln_w, &layer.attn_ln_b, seq_len, h, eps);

        let mut ffn = ref_quant_matmul_f64(
            &x,
            &layer.ff1_w,
            Some(&layer.ff1_b),
            seq_len,
            h,
            inter,
            quant_type,
        );
        for v in &mut ffn {
            *v = ref_gelu_f64(*v);
        }
        let ffn_out = ref_quant_matmul_f64(
            &ffn,
            &layer.ff2_w,
            Some(&layer.ff2_b),
            seq_len,
            inter,
            h,
            quant_type,
        );
        for (xi, fi) in x.iter_mut().zip(&ffn_out) {
            *xi += *fi;
        }
        x = ref_layernorm_f64(&x, &layer.ff_ln_w, &layer.ff_ln_b, seq_len, h, eps);
    }

    let mut cls = ref_quant_matmul_f64(
        &x[..h],
        &w.cls_dense_w,
        Some(&w.cls_dense_b),
        1,
        h,
        h,
        quant_type,
    );
    for v in &mut cls {
        *v = v.tanh();
    }
    let mut logits = vec![0.0_f64; cfg.num_labels];
    for (o, slot) in logits.iter_mut().enumerate() {
        let mut dot = f64::from(w.cls_out_b[o]);
        for (c, &xc) in cls.iter().enumerate() {
            dot += xc * f64::from(w.cls_out_w[o * h + c]);
        }
        *slot = dot;
    }
    logits
}

fn build_synthetic_model_with_quant(
    cfg: &ModelConfig,
    seed: u64,
    quant_type: u32,
) -> (TokenizerBlob, ModelWeights) {
    let mut rng = Rng::new(seed);
    let h = cfg.hidden_size;
    let inter = cfg.intermediate_size;
    let mut vocab = vec![
        "<s>".to_string(),
        "<pad>".to_string(),
        "</s>".to_string(),
        "<unk>".to_string(),
        "a".to_string(),
        "b".to_string(),
        "ab".to_string(),
        "Ġ".to_string(),
        "fn".to_string(),
        "Ġfn".to_string(),
    ];
    while vocab.len() < cfg.vocab_size {
        vocab.push(format!("tok{}", vocab.len()));
    }
    vocab.truncate(cfg.vocab_size);
    let merges = vec![
        ("a".to_string(), "b".to_string()),
        ("Ġ".to_string(), "fn".to_string()),
    ];
    let tokenizer = TokenizerBlob { vocab, merges };
    let mat = |r: &mut Rng, rows: usize, cols: usize, scale: f32| -> Vec<u8> {
        if quant_type == QUANT_Q4_0_F32 {
            r.mat_q4(rows, cols, scale)
        } else {
            r.mat_q8(rows, cols, scale)
        }
    };

    let mut layers = Vec::with_capacity(cfg.num_layers);
    for _ in 0..cfg.num_layers {
        let ln_scale = (0..h).map(|_| 0.9 + rng.next_f32(0.2)).collect();
        let ff_ln_scale = (0..h).map(|_| 0.9 + rng.next_f32(0.2)).collect();
        layers.push(LayerWeights {
            wq: mat(&mut rng, h, h, 0.25),
            bq: rng.vec_f32(h, 0.05),
            wk: mat(&mut rng, h, h, 0.25),
            bk: rng.vec_f32(h, 0.05),
            wv: mat(&mut rng, h, h, 0.25),
            bv: rng.vec_f32(h, 0.05),
            wo: mat(&mut rng, h, h, 0.25),
            bo: rng.vec_f32(h, 0.05),
            attn_ln_w: ln_scale,
            attn_ln_b: rng.vec_f32(h, 0.05),
            ff1_w: mat(&mut rng, inter, h, 0.2),
            ff1_b: rng.vec_f32(inter, 0.05),
            ff2_w: mat(&mut rng, h, inter, 0.2),
            ff2_b: rng.vec_f32(h, 0.05),
            ff_ln_w: ff_ln_scale,
            ff_ln_b: rng.vec_f32(h, 0.05),
        });
    }

    let weights = ModelWeights {
        word_embeddings: mat(&mut rng, cfg.vocab_size, h, 0.3),
        position_embeddings: rng.vec_f32(cfg.max_pos * h, 0.1),
        token_type_embeddings: rng.vec_f32(h, 0.05),
        emb_ln_w: (0..h).map(|_| 0.9 + rng.next_f32(0.2)).collect(),
        emb_ln_b: rng.vec_f32(h, 0.05),
        layers,
        cls_dense_w: mat(&mut rng, h, h, 0.2),
        cls_dense_b: rng.vec_f32(h, 0.05),
        cls_out_w: rng.vec_f32(cfg.num_labels * h, 0.2),
        cls_out_b: rng.vec_f32(cfg.num_labels, 0.1),
    };
    (tokenizer, weights)
}

fn build_synthetic_model(cfg: &ModelConfig, seed: u64) -> (TokenizerBlob, ModelWeights) {
    build_synthetic_model_with_quant(cfg, seed, QUANT_Q8_0_F32)
}

fn max_abs_diff(actual: &[f32], expected: &[f64]) -> f64 {
    assert_eq!(actual.len(), expected.len());
    actual
        .iter()
        .zip(expected)
        .map(|(&a, &e)| (f64::from(a) - e).abs())
        .fold(0.0_f64, f64::max)
}

fn cosine_similarity(actual: &[f32], expected: &[f64]) -> f64 {
    assert_eq!(actual.len(), expected.len());
    let mut dot = 0.0_f64;
    let mut na = 0.0_f64;
    let mut nb = 0.0_f64;
    for (&a, &e) in actual.iter().zip(expected) {
        let af = f64::from(a);
        dot += af * e;
        na += af * af;
        nb += e * e;
    }
    if na == 0.0 || nb == 0.0 {
        return 1.0;
    }
    dot / (na.sqrt() * nb.sqrt())
}

#[test]
fn kernel_gelu_and_tanh_accuracy_and_extremes() {
    let mut xs: Vec<f32> = (0..=2000).map(|i| -10.0 + (i as f32) * 0.01).collect();
    // 2001 elements tests vector loop + scalar tail.
    let mut gelu_buf = xs.clone();
    ffi::gelu_f32(&mut gelu_buf);
    let gelu_ref: Vec<f64> = xs.iter().map(|&x| ref_gelu_f64(f64::from(x))).collect();
    let gelu_err = max_abs_diff(&gelu_buf, &gelu_ref);
    assert!(gelu_err < 1e-4, "gelu max abs error too large: {gelu_err}");

    ffi::tanh_f32(&mut xs);
    let tanh_ref: Vec<f64> = (0..=2000)
        .map(|i| (-10.0_f64 + (i as f64) * 0.01).tanh())
        .collect();
    let tanh_err = max_abs_diff(&xs, &tanh_ref);
    assert!(tanh_err < 1e-4, "tanh max abs error too large: {tanh_err}");
    eprintln!("ERR gelu={gelu_err:.3e} tanh={tanh_err:.3e}");

    let mut extremes = vec![-50.0_f32, -0.0, 0.0, 50.0, -15.0];
    let mut extremes_g = extremes.clone();
    ffi::tanh_f32(&mut extremes);
    assert!((extremes[0] + 1.0).abs() < 1e-6);
    assert_eq!(extremes[1].to_bits(), (-0.0_f32).to_bits());
    assert_eq!(extremes[2].to_bits(), 0.0_f32.to_bits());
    assert!((extremes[3] - 1.0).abs() < 1e-6);
    assert!((extremes[4] + 1.0).abs() < 1e-6);

    ffi::gelu_f32(&mut extremes_g);
    assert!(extremes_g[0].abs() < 1e-6);
    assert_eq!(extremes_g[2], 0.0);
    assert!((extremes_g[3] - 50.0).abs() < 1e-4);
    assert!(extremes_g[4].abs() < 1e-6);
}

#[test]
fn kernel_embed_lookup_matches_f64() {
    let vocab = 8;
    let hidden = 64;
    let max_pos = 16;
    let pad_idx = 1;
    let mut rng = Rng::new(42);
    let mut word_q8 = rng.mat_q8(vocab, hidden, 0.5);
    // Explicitly stamp extreme i8 values (-128, -1, 0, 1, 127) into row 3 block 0.
    let row_bytes = (hidden / Q8_BLOCK_ELEMS) * Q8_BLOCK_BYTES;
    let r3 = 3 * row_bytes;
    word_q8[r3..r3 + 4].copy_from_slice(&0.125_f32.to_le_bytes());
    word_q8[r3 + 4] = (-128i8) as u8;
    word_q8[r3 + 5] = (-1i8) as u8;
    word_q8[r3 + 6] = 0;
    word_q8[r3 + 7] = 1;
    word_q8[r3 + 8] = 127;

    let pos_f32 = rng.vec_f32(max_pos * hidden, 0.3);
    let type0_f32 = rng.vec_f32(hidden, 0.2);
    let tokens = [0u32, 3, 7, 2, 1, 5, 4];
    let mut out = vec![0.0_f32; tokens.len() * hidden];
    ffi::embed_lookup_q8(
        &mut out, &word_q8, &pos_f32, &type0_f32, &tokens, hidden, pad_idx,
    );

    let mut expected = vec![0.0_f64; tokens.len() * hidden];
    for (t, &tid) in tokens.iter().enumerate() {
        let w = dequant_q8_row_f64(&word_q8, tid as usize, hidden);
        let pid = pad_idx as usize + 1 + t;
        for c in 0..hidden {
            expected[t * hidden + c] =
                w[c] + f64::from(pos_f32[pid * hidden + c]) + f64::from(type0_f32[c]);
        }
    }
    let err = max_abs_diff(&out, &expected);
    assert!(err < 1e-6, "embed_lookup max error: {err}");
}

#[test]
fn kernel_layernorm_out_of_place_and_in_place() {
    let mut rng = Rng::new(7);
    for (rows, dim) in [(3usize, 13usize), (5, 64), (2, 1)] {
        let mut src = rng.vec_f32(rows * dim, 3.0);
        // Shift row 0 by a large constant to stress two-pass variance.
        for v in &mut src[..dim] {
            *v += 1000.0;
        }
        // Make last row constant when rows > 1 to stress eps handling.
        if rows > 1 {
            for v in &mut src[(rows - 1) * dim..] {
                *v = 7.25;
            }
        }
        let gamma = rng.vec_f32(dim, 1.5);
        let beta = rng.vec_f32(dim, 0.5);
        let eps = 1e-5_f32;
        let src_f64: Vec<f64> = src.iter().map(|&x| f64::from(x)).collect();
        let expected = ref_layernorm_f64(&src_f64, &gamma, &beta, rows, dim, f64::from(eps));

        let mut dst = vec![0.0_f32; rows * dim];
        ffi::layernorm_f32(&mut dst, &src, &gamma, &beta, rows, dim, eps);
        let err_oop = max_abs_diff(&dst, &expected);
        assert!(
            err_oop < 1e-3,
            "layernorm oop ({rows}x{dim}) err: {err_oop}"
        );

        let mut inplace = src.clone();
        ffi::layernorm_f32_in_place(&mut inplace, &gamma, &beta, rows, dim, eps);
        assert_eq!(inplace, dst);
    }
}

#[test]
fn kernel_q8_matmul_all_tile_and_tail_paths() {
    let mut rng = Rng::new(99);
    for (seq_len, in_dim, out_dim, use_bias) in [
        (8, 64, 6, true),
        (9, 64, 7, true),
        (5, 32, 1, false),
        (1, 32, 5, true),
        (3, 96, 4, false),
    ] {
        let act = rng.vec_f32(seq_len * in_dim, 1.5);
        let mut w_q8 = rng.mat_q8(out_dim, in_dim, 0.5);
        // Inject -128 and +127 in the first block.
        w_q8[4] = (-128i8) as u8;
        w_q8[5] = 127;
        let bias = use_bias.then(|| rng.vec_f32(out_dim, 0.4));

        let mut out = vec![0.0_f32; seq_len * out_dim];
        ffi::q8_matmul_f32(
            &mut out,
            &act,
            &w_q8,
            bias.as_deref(),
            seq_len,
            in_dim,
            out_dim,
        );
        let act_f64: Vec<f64> = act.iter().map(|&x| f64::from(x)).collect();
        let expected =
            ref_q8_matmul_f64(&act_f64, &w_q8, bias.as_deref(), seq_len, in_dim, out_dim);
        let err = max_abs_diff(&out, &expected);
        assert!(
            err < 1e-4,
            "q8_matmul ({seq_len}x{in_dim}x{out_dim}, bias={use_bias}) err: {err}"
        );
    }
}

#[test]
fn kernel_attn_add_residual_and_matvec() {
    let mut rng = Rng::new(123);
    for (seq_len, num_heads, head_dim, scale) in [
        (11usize, 4usize, 16usize, 1.2_f32),
        (5, 3, 7, 1.0),
        (6, 2, 8, 12.0), // large logits stress softmax stability
    ] {
        let hidden = num_heads * head_dim;
        let q = rng.vec_f32(seq_len * hidden, scale);
        let k = rng.vec_f32(seq_len * hidden, scale);
        let v = rng.vec_f32(seq_len * hidden, 1.5);
        let mut out = vec![0.0_f32; seq_len * hidden];
        let mut scores = vec![0.0_f32; seq_len];
        ffi::attn_f32(
            &mut out,
            &q,
            &k,
            &v,
            &mut scores,
            ffi::AttnShape {
                seq_len,
                num_heads,
                head_dim,
            },
        );
        let q64: Vec<f64> = q.iter().map(|&x| f64::from(x)).collect();
        let k64: Vec<f64> = k.iter().map(|&x| f64::from(x)).collect();
        let v64: Vec<f64> = v.iter().map(|&x| f64::from(x)).collect();
        let expected = ref_attn_f64(&q64, &k64, &v64, seq_len, num_heads, head_dim);
        let err = max_abs_diff(&out, &expected);
        assert!(
            err < 1e-4,
            "attn ({seq_len}, {num_heads}, {head_dim}, scale={scale}) err: {err}"
        );
    }

    for len in [0usize, 1, 3, 4, 17] {
        let mut dst = rng.vec_f32(len, 2.0);
        let res = rng.vec_f32(len, 2.0);
        let expected: Vec<f64> = dst
            .iter()
            .zip(&res)
            .map(|(&a, &b)| f64::from(a) + f64::from(b))
            .collect();
        ffi::add_residual_f32(&mut dst, &res);
        assert!(max_abs_diff(&dst, &expected) < 1e-6);
    }

    for (in_dim, out_dim, use_bias) in [(13usize, 5usize, true), (64, 2, false)] {
        let x = rng.vec_f32(in_dim, 1.5);
        let w = rng.vec_f32(out_dim * in_dim, 0.5);
        let b = use_bias.then(|| rng.vec_f32(out_dim, 0.25));
        let mut out = vec![0.0_f32; out_dim];
        ffi::matvec_f32(&mut out, &x, &w, b.as_deref(), in_dim, out_dim);
        let mut expected = vec![0.0_f64; out_dim];
        for (o, slot) in expected.iter_mut().enumerate() {
            let mut sum = b.as_ref().map_or(0.0, |bs| f64::from(bs[o]));
            for c in 0..in_dim {
                sum += f64::from(x[c]) * f64::from(w[o * in_dim + c]);
            }
            *slot = sum;
        }
        assert!(max_abs_diff(&out, &expected) < 1e-5);
    }
}

#[test]
fn full_synthetic_roberta_matches_f64_reference_and_reuses_scratch() {
    let cfg = ModelConfig {
        vocab_size: 64,
        max_pos: 32,
        hidden_size: 64,
        num_layers: 2,
        num_heads: 4,
        intermediate_size: 128,
        num_labels: 2,
        padding_idx: 1,
        bos_id: 0,
        eos_id: 2,
        unk_id: 3,
        layer_norm_eps: 1e-5,
    };
    let (tok, weights) = build_synthetic_model(&cfg, 0xCAFE_BABE_1234_5678);
    let blob = write_maplenn1(&cfg, &tok, &weights).expect("serialize MAPLENN1");
    let model = MapleNnModel::from_bytes(&blob).expect("parse MAPLENN1");
    assert_eq!(model.config(), &cfg);

    let mut scratch = model.new_scratch(16);
    for seq in [
        &[0u32][..],
        &[0, 4, 6, 9, 2][..],
        &[0, 5, 7, 8, 12, 33, 63, 19, 11, 14, 15, 2][..],
    ] {
        let res = model
            .classify_tokens(seq, &mut scratch)
            .expect("classify_tokens");
        let ref_logits = ref_forward_f64(&cfg, &weights, seq, QUANT_Q8_0_F32);
        let max_err = max_abs_diff(&res.logits, &ref_logits);
        let cos = cosine_similarity(&res.logits, &ref_logits);
        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        {
            let ref_q8_logits = ref_forward_q8_act_f64(&cfg, &weights, seq, QUANT_Q8_0_F32);
            let q8_err = max_abs_diff(&res.logits, &ref_q8_logits);
            eprintln!(
                "ERR full_roberta seq_len={} max_err_vs_f64={max_err:.3e} max_err_vs_q8act={q8_err:.3e} cos={cos:.6}",
                seq.len()
            );
            if !ffi::has_sme_fmopa() || seq.len() == 1 {
                assert!(
                    q8_err < 1e-5,
                    "seq_len={} max logit err vs q8act={q8_err}, asm={:?}, q8ref={:?}",
                    seq.len(),
                    res.logits,
                    ref_q8_logits
                );
            } else {
                // FMOPA uses exact f32 activations for seq_len > 1 while seq_len == 1 uses SDOT.
                let tp = model
                    .classify_tokens_for_throughput(seq, &mut scratch)
                    .expect("classify_tokens_for_throughput");
                let tp_err = max_abs_diff(&tp.logits, &ref_q8_logits);
                assert!(
                    tp_err < 1e-5,
                    "seq_len={} throughput err vs q8act={tp_err}, asm={:?}, q8ref={:?}",
                    seq.len(),
                    tp.logits,
                    ref_q8_logits
                );
                assert!(
                    q8_err < 2e-2,
                    "seq_len={} fmopa vs q8act={q8_err}",
                    seq.len()
                );
            }
            assert!(
                max_err < 2e-2,
                "seq_len={} max logit err vs f64={max_err}, asm={:?}, f64={:?}",
                seq.len(),
                res.logits,
                ref_logits
            );
            assert!(
                cos > 0.999,
                "seq_len={} cosine similarity too low: {cos}",
                seq.len()
            );
        }
        #[cfg(not(all(target_arch = "aarch64", target_os = "macos")))]
        {
            eprintln!(
                "ERR full_roberta seq_len={} max_err_vs_f64={max_err:.3e} cos={cos:.6}",
                seq.len()
            );
            assert!(
                max_err < 1e-3,
                "seq_len={} max logit err={max_err}, asm={:?}, f64={:?}",
                seq.len(),
                res.logits,
                ref_logits
            );
        }
        let ref_max = ref_logits[0].max(ref_logits[1]);
        let ref_e0 = (ref_logits[0] - ref_max).exp();
        let ref_e1 = (ref_logits[1] - ref_max).exp();
        let ref_prob = ref_e1 / (ref_e0 + ref_e1);
        assert!((f64::from(res.prob_vuln) - ref_prob).abs() < 1e-2);
        assert_eq!(res.label, usize::from(ref_logits[1] > ref_logits[0]));
        assert_eq!(res, model.classify_tokens(seq, &mut scratch).unwrap());
    }

    let prompt = format_ast_sast_input("c", "CWE-120", "ab fn");
    let text_res = model
        .classify_text(&prompt, &mut scratch)
        .expect("classify_text");
    assert_eq!(text_res.logits.len(), 2);
    assert!(text_res.prob_vuln.is_finite());
}

#[test]
fn tokenizer_gpt2_table_merges_and_truncation() {
    let table = build_gpt2_byte_to_unicode();
    let mut seen = std::collections::HashSet::new();
    for &ch in &table {
        assert!(seen.insert(ch));
    }
    assert_eq!(table[b' ' as usize], 'Ġ');
    assert_eq!(table[b'\n' as usize], 'Ċ');
    assert_eq!(table[b'a' as usize], 'a');

    let cfg = ModelConfig {
        vocab_size: 16,
        max_pos: 32,
        hidden_size: 32,
        num_layers: 0,
        num_heads: 4,
        intermediate_size: 32,
        num_labels: 2,
        padding_idx: 1,
        bos_id: 0,
        eos_id: 2,
        unk_id: 3,
        layer_norm_eps: 1e-5,
    };
    let blob = TokenizerBlob {
        vocab: vec![
            "<s>".into(),
            "<pad>".into(),
            "</s>".into(),
            "<unk>".into(),
            "a".into(),
            "b".into(),
            "ab".into(),
            "c".into(),
            "abc".into(),
            "Ġ".into(),
            "Ġab".into(),
            "'s".into(),
            "Ġ'".into(),
            "s".into(),
            "Ġc".into(),
            "Ġabc".into(),
        ],
        merges: vec![
            ("a".into(), "b".into()),
            ("ab".into(), "c".into()),
            ("Ġ".into(), "ab".into()),
            ("Ġab".into(), "c".into()),
            ("'".into(), "s".into()),
        ],
    };
    let tok = BpeTokenizer::from_blob(&blob, &cfg);
    assert_eq!(tok.encode("abc ab", 16), vec![0, 8, 10, 2]);
    assert_eq!(tok.encode("abc ab", 3), vec![0, 8, 2]);
    assert_eq!(tok.encode("abc ab", 1), vec![0]);
    assert_eq!(tok.encode("abc ab", 0), Vec::<u32>::new());
    // Contraction "'s" merges to id 11; " z" encodes as ["Ġ" (id 9), "z" (unk=3)].
    assert_eq!(tok.encode("abc's z", 16), vec![0, 8, 11, 9, 3, 2]);
    // Multi-whitespace splits before the final space attached to "ab".
    assert_eq!(tok.encode("a  ab", 16), vec![0, 4, 9, 10, 2]);
}

#[test]
fn maplenn1_roundtrip_and_malformed_header_rejection() {
    let cfg = ModelConfig {
        vocab_size: 16,
        max_pos: 16,
        hidden_size: 32,
        num_layers: 1,
        num_heads: 4,
        intermediate_size: 32,
        num_labels: 2,
        padding_idx: 1,
        bos_id: 0,
        eos_id: 2,
        unk_id: 3,
        layer_norm_eps: 1e-5,
    };
    let (tok, weights) = build_synthetic_model(&cfg, 11);
    let bytes = write_maplenn1(&cfg, &tok, &weights).unwrap();
    assert_eq!(&bytes[..8], MAGIC);

    let parsed = parse_maplenn1(&bytes).unwrap();
    assert_eq!(parsed.config, cfg);
    assert_eq!(parsed.tokenizer, tok);
    assert_eq!(parsed.weights.word_embeddings, weights.word_embeddings);
    assert_eq!(parsed.weights.cls_out_b, weights.cls_out_b);

    // Truncated header.
    assert!(matches!(
        parse_maplenn1(&bytes[..16]),
        Err(NnError::InvalidFormat(_))
    ));
    // Bad magic.
    let mut bad = bytes.clone();
    bad[0] = b'X';
    assert!(matches!(
        parse_maplenn1(&bad),
        Err(NnError::InvalidFormat(_))
    ));
    // Bad version.
    let mut bad = bytes.clone();
    bad[8..12].copy_from_slice(&2u32.to_le_bytes());
    assert!(matches!(
        parse_maplenn1(&bad),
        Err(NnError::InvalidFormat(_))
    ));
    // Bad quant_type.
    let mut bad = bytes.clone();
    bad[12..16].copy_from_slice(&99u32.to_le_bytes());
    assert!(matches!(
        parse_maplenn1(&bad),
        Err(NnError::InvalidFormat(_))
    ));
    // Non-multiple-of-32 hidden size.
    let mut bad = bytes.clone();
    bad[24..28].copy_from_slice(&36u32.to_le_bytes());
    assert!(matches!(
        parse_maplenn1(&bad),
        Err(NnError::InvalidFormat(_))
    ));
    // Huge num_layers must fail cleanly without OOM.
    let mut bad = bytes.clone();
    bad[28..32].copy_from_slice(&u32::MAX.to_le_bytes());
    assert!(matches!(
        parse_maplenn1(&bad),
        Err(NnError::InvalidFormat(_))
    ));
    // Zero layer_norm_eps.
    let mut bad = bytes.clone();
    bad[60..64].copy_from_slice(&0.0_f32.to_le_bytes());
    assert!(matches!(
        parse_maplenn1(&bad),
        Err(NnError::InvalidFormat(_))
    ));
    // Truncated payload.
    assert!(matches!(
        parse_maplenn1(&bytes[..bytes.len() - 1]),
        Err(NnError::InvalidFormat(_))
    ));
    // Trailing garbage in tokenizer blob.
    let mut bad = bytes.clone();
    let blob_len = u32::from_le_bytes([bad[64], bad[65], bad[66], bad[67]]);
    bad[64..68].copy_from_slice(&(blob_len + 1).to_le_bytes());
    assert!(matches!(
        parse_maplenn1(&bad),
        Err(NnError::InvalidFormat(_))
    ));
}

#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
#[test]
fn kernel_sdot_quantize_and_q8_q8_matmul_exact_and_tails() {
    let mut rng = Rng::new(0x5D07_BEEF);
    // Test quantize_act_q8 against Rust reference, including zero block and -0.0.
    let mut src = rng.vec_f32(5 * 64, 3.5);
    for v in &mut src[64..96] {
        *v = if *v < 0.0 { -0.0 } else { 0.0 };
    }
    let q_bytes = 5 * (64 / Q8_BLOCK_ELEMS) * Q8_BLOCK_BYTES;
    let mut dst_asm = vec![0u8; q_bytes];
    ffi::quantize_act_q8(&mut dst_asm, &src, 5, 64);
    let dst_ref = quantize_q8_0(&src, 5, 64).expect("ref quantize_q8_0");
    for b in 0..(5 * 2) {
        let off = b * Q8_BLOCK_BYTES;
        let sa = f32::from_le_bytes(dst_asm[off..off + 4].try_into().unwrap());
        let sr = f32::from_le_bytes(dst_ref[off..off + 4].try_into().unwrap());
        assert!((sa - sr).abs() <= 1e-7, "block {b} scale asm={sa} ref={sr}");
        for j in 0..Q8_BLOCK_ELEMS {
            let qa = dst_asm[off + 4 + j] as i8;
            let qr = dst_ref[off + 4 + j] as i8;
            assert!(
                (i32::from(qa) - i32::from(qr)).abs() <= 1,
                "block {b} elem {j} qa={qa} qr={qr}"
            );
            assert!(
                (-127..=127).contains(&qa),
                "block {b} elem {j} out of range: {qa}"
            );
        }
    }
    // Zero block must have exact 0.0 scale and zero quants.
    assert_eq!(
        &dst_asm[2 * Q8_BLOCK_BYTES..3 * Q8_BLOCK_BYTES],
        &[0u8; Q8_BLOCK_BYTES]
    );

    // Test all o4/o1 x t4/t1 tile and tail combinations against exact Q8xQ8 f64 reference.
    for (seq_len, in_dim, out_dim, use_bias) in [
        (8, 64, 8, true),
        (9, 64, 7, true),
        (5, 32, 1, false),
        (1, 32, 5, true),
        (4, 96, 4, false),
        (7, 128, 11, true),
    ] {
        let act = rng.vec_f32(seq_len * in_dim, 1.5);
        let mut act_q8 = vec![0u8; seq_len * (in_dim / Q8_BLOCK_ELEMS) * Q8_BLOCK_BYTES];
        ffi::quantize_act_q8(&mut act_q8, &act, seq_len, in_dim);
        let mut w_q8 = rng.mat_q8(out_dim, in_dim, 0.5);
        w_q8[4] = (-128i8) as u8;
        w_q8[5] = 127;
        let bias = use_bias.then(|| rng.vec_f32(out_dim, 0.4));

        let mut out = vec![0.0_f32; seq_len * out_dim];
        ffi::q8_q8_matmul_f32(
            &mut out,
            &act_q8,
            &w_q8,
            bias.as_deref(),
            ffi::MatMulShape {
                seq_len,
                in_dim,
                out_dim,
            },
        );
        let mut expected = vec![0.0_f64; seq_len * out_dim];
        for o in 0..out_dim {
            let w_row = dequant_q8_row_f64(&w_q8, o, in_dim);
            let b = bias.as_ref().map_or(0.0, |bs| f64::from(bs[o]));
            for t in 0..seq_len {
                let a_row = dequant_q8_row_f64(&act_q8, t, in_dim);
                let dot: f64 = a_row.iter().zip(&w_row).map(|(a, w)| a * w).sum();
                expected[t * out_dim + o] = dot + b;
            }
        }
        let err = max_abs_diff(&out, &expected);
        assert!(
            err < 1e-4,
            "q8_q8_matmul ({seq_len}x{in_dim}x{out_dim}, bias={use_bias}) err: {err}"
        );
    }
}

#[test]
fn bench_unixcoder_12l_768h_seq128() {
    let cfg = ModelConfig {
        vocab_size: 64,
        max_pos: 132,
        hidden_size: 768,
        num_layers: 12,
        num_heads: 12,
        intermediate_size: 3072,
        num_labels: 2,
        padding_idx: 1,
        bos_id: 0,
        eos_id: 2,
        unk_id: 3,
        layer_norm_eps: 1e-5,
    };
    let (tok, weights) = build_synthetic_model(&cfg, 0x1234_5678_9ABC_DEF0);
    let blob = write_maplenn1(&cfg, &tok, &weights).expect("serialize 12L model");
    let model = MapleNnModel::from_bytes(&blob).expect("parse 12L model");
    let mut scratch = model.new_scratch(128);
    let tokens: Vec<u32> = (0..128)
        .map(|i| {
            if i == 0 {
                0
            } else if i == 127 {
                2
            } else {
                4 + (i % 60) as u32
            }
        })
        .collect();

    // Warmup + single-core timed forward passes (report best and median of 5).
    let warm = model
        .classify_tokens(&tokens, &mut scratch)
        .expect("warmup");
    let mut samples = [0.0_f64; 5];
    let mut res = warm.clone();
    for slot in &mut samples {
        let t0 = Instant::now();
        res = model.classify_tokens(&tokens, &mut scratch).expect("bench");
        *slot = t0.elapsed().as_secs_f64() * 1000.0;
    }
    samples.sort_by(f64::total_cmp);
    let single_best_ms = samples[0];
    let single_med_ms = samples[2];
    assert_eq!(warm, res);
    assert!(res.logits[0].is_finite() && res.logits[1].is_finite());
    assert!((0.0..=1.0).contains(&res.prob_vuln));
    eprintln!(
        "BENCH 12L/768H/12A/3072FFN/seq=128 single_core_median_ms={single_med_ms:.2} best_ms={single_best_ms:.2} logits={:?} prob_vuln={:.4}",
        res.logits, res.prob_vuln
    );

    // Multi-core (8-thread) throughput benchmark.
    let threads = 8usize;
    let expected = &res;
    let t_multi = Instant::now();
    std::thread::scope(|s| {
        for _ in 0..threads {
            let m = &model;
            let toks = &tokens;
            s.spawn(move || {
                let mut sc = m.new_scratch(128);
                let out = m.classify_tokens(toks, &mut sc).expect("thread classify");
                assert_eq!(&out, expected);
            });
        }
    });
    let wall_ms = t_multi.elapsed().as_secs_f64() * 1000.0;
    let per_snippet_ms = wall_ms / threads as f64;
    eprintln!(
        "BENCH 12L/768H/12A/3072FFN/seq=128 multi_core_{threads}t wall_ms={wall_ms:.2} effective_ms_per_snippet={per_snippet_ms:.2}"
    );

    #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
    {
        // Per-kernel breakdown for one 12L pass.
        let mut act_f = vec![0.25_f32; 128 * 3072];
        let mut act_q = vec![0u8; 128 * (3072 / 32) * 36];
        let w_q = vec![0u8; 768 * (3072 / 32) * 36];
        let mut out_f = vec![0.0_f32; 128 * 3072];
        let mut q_b = vec![0.1_f32; 128 * 768];
        let k_b = vec![0.1_f32; 128 * 768];
        let v_b = vec![0.1_f32; 128 * 768];
        let mut sc_b = vec![0.0_f32; 128];
        let g_b = vec![1.0_f32; 768];
        let b_b = vec![0.0_f32; 768];

        // Warmup
        ffi::quantize_act_q8(&mut act_q[..128 * 24 * 36], &act_f[..128 * 768], 128, 768);
        ffi::q8_q8_matmul_f32(
            &mut out_f[..128 * 768],
            &act_q[..128 * 24 * 36],
            &w_q[..768 * 24 * 36],
            None,
            ffi::MatMulShape {
                seq_len: 128,
                in_dim: 768,
                out_dim: 768,
            },
        );

        let t = Instant::now();
        for _ in 0..48 {
            ffi::quantize_act_q8(&mut act_q[..128 * 24 * 36], &act_f[..128 * 768], 128, 768);
        }
        for _ in 0..12 {
            ffi::quantize_act_q8(&mut act_q, &act_f, 128, 3072);
        }
        let quant_ms = t.elapsed().as_secs_f64() * 1000.0;

        let t = Instant::now();
        for _ in 0..48 {
            ffi::q8_q8_matmul_f32(
                &mut out_f[..128 * 768],
                &act_q[..128 * 24 * 36],
                &w_q[..768 * 24 * 36],
                None,
                ffi::MatMulShape {
                    seq_len: 128,
                    in_dim: 768,
                    out_dim: 768,
                },
            );
        }
        let mm_qkv_ms = t.elapsed().as_secs_f64() * 1000.0;

        let t = Instant::now();
        for _ in 0..12 {
            ffi::q8_q8_matmul_f32(
                &mut out_f[..128 * 3072],
                &act_q[..128 * 24 * 36],
                &w_q[..3072 * 24 * 36],
                None,
                ffi::MatMulShape {
                    seq_len: 128,
                    in_dim: 768,
                    out_dim: 3072,
                },
            );
        }
        let mm_ff1_ms = t.elapsed().as_secs_f64() * 1000.0;

        let t = Instant::now();
        for _ in 0..12 {
            ffi::q8_q8_matmul_f32(
                &mut out_f[..128 * 768],
                &act_q,
                &w_q,
                None,
                ffi::MatMulShape {
                    seq_len: 128,
                    in_dim: 3072,
                    out_dim: 768,
                },
            );
        }
        let mm_ff2_ms = t.elapsed().as_secs_f64() * 1000.0;

        let t = Instant::now();
        for _ in 0..12 {
            ffi::attn_f32(
                &mut out_f[..128 * 768],
                &q_b,
                &k_b,
                &v_b,
                &mut sc_b,
                ffi::AttnShape {
                    seq_len: 128,
                    num_heads: 12,
                    head_dim: 64,
                },
            );
        }
        let attn_ms = t.elapsed().as_secs_f64() * 1000.0;

        let t = Instant::now();
        for _ in 0..12 {
            ffi::gelu_f32(&mut act_f);
        }
        let gelu_ms = t.elapsed().as_secs_f64() * 1000.0;

        let t = Instant::now();
        for _ in 0..25 {
            ffi::layernorm_f32_in_place(&mut q_b, &g_b, &b_b, 128, 768, 1e-5);
        }
        let ln_ms = t.elapsed().as_secs_f64() * 1000.0;

        eprintln!(
            "BREAKDOWN quant={quant_ms:.2}ms qkv_o={mm_qkv_ms:.2}ms ff1={mm_ff1_ms:.2}ms ff2={mm_ff2_ms:.2}ms attn={attn_ms:.2}ms gelu={gelu_ms:.2}ms ln={ln_ms:.2}ms (sum={:.2}ms)",
            quant_ms + mm_qkv_ms + mm_ff1_ms + mm_ff2_ms + attn_ms + gelu_ms + ln_ms
        );
        // Avoid dead-store optimization warnings.
        assert!(w_q[0] == 0 && k_b[0] > 0.0 && v_b[0] > 0.0 && g_b[0] > 0.0 && b_b[0] == 0.0);
    }
}

#[test]
fn kernel_q4_format_embed_and_fallback_matmul_match_f64() {
    let mut rng = Rng::new(0x0004_F032);
    // Q4_0 block quantization round-trip including zero block and -0.0.
    let mut raw = rng.vec_f32(3 * 64, 4.0);
    for v in &mut raw[64..96] {
        *v = if *v < 0.0 { -0.0 } else { 0.0 };
    }
    let q4 = quantize_q4_0(&raw, 3, 64).expect("quantize_q4_0");
    assert_eq!(q4.len(), 3 * 2 * Q4_BLOCK_BYTES);
    assert_eq!(&q4[2 * Q4_BLOCK_BYTES..2 * Q4_BLOCK_BYTES + 4], &[0u8; 4]);
    assert_eq!(
        &q4[2 * Q4_BLOCK_BYTES + 4..3 * Q4_BLOCK_BYTES],
        &[0x88u8; 16]
    );
    for b in 0..6 {
        let off = b * Q4_BLOCK_BYTES;
        let sc = f32::from_le_bytes(q4[off..off + 4].try_into().unwrap());
        for k in 0..16 {
            let byte = q4[off + 4 + k];
            let lo = i32::from(byte & 0x0F) - 8;
            let hi = i32::from(byte >> 4) - 8;
            assert!((-8..=7).contains(&lo) && (-8..=7).contains(&hi));
            let base = b * 32;
            assert!((raw[base + k] - (lo as f32) * sc).abs() <= sc * 0.501 + 1e-6);
            assert!((raw[base + k + 16] - (hi as f32) * sc).abs() <= sc * 0.501 + 1e-6);
        }
    }

    // MAPLENN2 serialization & backward-compatible parse_maplenn1 (v2, v1, and MAPLENN1+q4).
    let cfg = ModelConfig {
        vocab_size: 16,
        max_pos: 16,
        hidden_size: 32,
        num_layers: 1,
        num_heads: 4,
        intermediate_size: 32,
        num_labels: 2,
        padding_idx: 1,
        bos_id: 0,
        eos_id: 2,
        unk_id: 3,
        layer_norm_eps: 1e-5,
    };
    let (tok, weights) = build_synthetic_model_with_quant(&cfg, 77, QUANT_Q4_0_F32);
    let q4_blob = write_maplenn_q4(&cfg, &tok, &weights).expect("write_maplenn_q4");
    assert_eq!(&q4_blob[..8], MAGIC_V2);
    let parsed = parse_maplenn1(&q4_blob).expect("parse MAPLENN2");
    assert_eq!(parsed.quant_type, QUANT_Q4_0_F32);
    assert_eq!(parsed.weights.word_embeddings, weights.word_embeddings);
    let mut v1_hdr = q4_blob.clone();
    v1_hdr[8..12].copy_from_slice(&1u32.to_le_bytes());
    assert_eq!(parse_maplenn1(&v1_hdr).unwrap().quant_type, QUANT_Q4_0_F32);
    v1_hdr[..8].copy_from_slice(MAGIC);
    assert_eq!(parse_maplenn1(&v1_hdr).unwrap().quant_type, QUANT_Q4_0_F32);
    assert!(matches!(
        parse_maplenn1(&q4_blob[..q4_blob.len() - 1]),
        Err(NnError::InvalidFormat(_))
    ));
    let mut bad_q = q4_blob.clone();
    bad_q[12..16].copy_from_slice(&3u32.to_le_bytes());
    assert!(matches!(
        parse_maplenn1(&bad_q),
        Err(NnError::InvalidFormat(_))
    ));
    let (_, w_q8) = build_synthetic_model_with_quant(&cfg, 77, QUANT_Q8_0_F32);
    let q8_blob = write_maplenn1(&cfg, &tok, &w_q8).unwrap();
    assert!(q4_blob.len() < q8_blob.len());

    // embed_lookup_q4 with extreme nibbles (-8, -1, 0, 1, 7) in both lo and hi halves.
    let vocab = 8;
    let hidden = 64;
    let max_pos = 16;
    let pad_idx = 1;
    let mut word_q4 = rng.mat_q4(vocab, hidden, 0.5);
    let row_bytes = (hidden / Q4_BLOCK_ELEMS) * Q4_BLOCK_BYTES;
    let r3 = 3 * row_bytes;
    word_q4[r3..r3 + 4].copy_from_slice(&0.125_f32.to_le_bytes());
    // lo = -8 (0), hi = 7 (15); lo = -1 (7), hi = 0 (8); lo = 1 (9), hi = -8 (0).
    word_q4[r3 + 4] = 0xF0;
    word_q4[r3 + 5] = 0x87;
    word_q4[r3 + 6] = 0x09;
    let pos_f32 = rng.vec_f32(max_pos * hidden, 0.3);
    let type0_f32 = rng.vec_f32(hidden, 0.2);
    let tokens = [0u32, 3, 7, 2, 1, 5, 4];
    let mut out = vec![0.0_f32; tokens.len() * hidden];
    ffi::embed_lookup_q4(
        &mut out, &word_q4, &pos_f32, &type0_f32, &tokens, hidden, pad_idx,
    );
    let mut expected = vec![0.0_f64; tokens.len() * hidden];
    for (t, &tid) in tokens.iter().enumerate() {
        let w = dequant_q4_row_f64(&word_q4, tid as usize, hidden);
        let pid = pad_idx as usize + 1 + t;
        for c in 0..hidden {
            expected[t * hidden + c] =
                w[c] + f64::from(pos_f32[pid * hidden + c]) + f64::from(type0_f32[c]);
        }
    }
    let emb_err = max_abs_diff(&out, &expected);
    assert!(emb_err < 1e-6, "embed_lookup_q4 err: {emb_err}");

    // Baseline q4_matmul_f32 fallback across all tile/tail combinations.
    for (seq_len, in_dim, out_dim, use_bias) in [
        (8, 64, 6, true),
        (9, 64, 7, true),
        (5, 32, 1, false),
        (1, 32, 5, true),
        (3, 96, 4, false),
    ] {
        let act = rng.vec_f32(seq_len * in_dim, 1.5);
        let mut w_q4 = rng.mat_q4(out_dim, in_dim, 0.5);
        w_q4[4] = 0xF0;
        let bias = use_bias.then(|| rng.vec_f32(out_dim, 0.4));
        let mut out_mm = vec![0.0_f32; seq_len * out_dim];
        ffi::q4_matmul_f32(
            &mut out_mm,
            &act,
            &w_q4,
            bias.as_deref(),
            seq_len,
            in_dim,
            out_dim,
        );
        let act64: Vec<f64> = act.iter().map(|&x| f64::from(x)).collect();
        let exp = ref_quant_matmul_f64(
            &act64,
            &w_q4,
            bias.as_deref(),
            seq_len,
            in_dim,
            out_dim,
            QUANT_Q4_0_F32,
        );
        let err = max_abs_diff(&out_mm, &exp);
        assert!(
            err < 1e-4,
            "q4_matmul ({seq_len}x{in_dim}x{out_dim}, bias={use_bias}) err: {err}"
        );
    }
}

#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
#[test]
fn kernel_q4_q8_sdot_and_smmla_exact_and_tails() {
    let mut rng = Rng::new(0x18AA_4400);
    let i8mm = ffi::has_i8mm();
    eprintln!("FEAT_I8MM={i8mm}");

    // Verify q4_q8_matmul_f32 (SDOT) across all o4/o1 x t4/t1 shapes.
    for (seq_len, in_dim, out_dim, use_bias) in [
        (8, 64, 8, true),
        (9, 64, 7, true),
        (5, 32, 1, false),
        (1, 32, 5, true),
        (4, 96, 4, false),
        (11, 128, 11, true),
    ] {
        let act = rng.vec_f32(seq_len * in_dim, 1.5);
        let mut act_q8 = vec![0u8; seq_len * (in_dim / Q8_BLOCK_ELEMS) * Q8_BLOCK_BYTES];
        ffi::quantize_act_q8(&mut act_q8, &act, seq_len, in_dim);
        let mut w_q4 = rng.mat_q4(out_dim, in_dim, 0.5);
        w_q4[4] = 0xF0;
        w_q4[5] = 0x0F;
        let bias = use_bias.then(|| rng.vec_f32(out_dim, 0.4));
        let shape = ffi::MatMulShape {
            seq_len,
            in_dim,
            out_dim,
        };

        let mut out_sdot = vec![0.0_f32; seq_len * out_dim];
        ffi::q4_q8_matmul_f32(&mut out_sdot, &act_q8, &w_q4, bias.as_deref(), shape);
        let mut expected = vec![0.0_f64; seq_len * out_dim];
        for o in 0..out_dim {
            let w_row = dequant_q4_row_f64(&w_q4, o, in_dim);
            let b = bias.as_ref().map_or(0.0, |bs| f64::from(bs[o]));
            for t in 0..seq_len {
                let a_row = dequant_q8_row_f64(&act_q8, t, in_dim);
                let dot: f64 = a_row.iter().zip(&w_row).map(|(a, w)| a * w).sum();
                expected[t * out_dim + o] = dot + b;
            }
        }
        let sdot_err = max_abs_diff(&out_sdot, &expected);
        assert!(
            sdot_err < 1e-4,
            "sdot q4_q8 ({seq_len}x{in_dim}x{out_dim}, bias={use_bias}) err: {sdot_err}"
        );
    }

    if !i8mm {
        return;
    }

    // Verify quantize_act_q8_i8mm layout matches quantize_act_q8 for even & odd rows + zero block.
    for rows in [5usize, 8usize] {
        let mut src = rng.vec_f32(rows * 64, 3.0);
        for v in &mut src[64..96] {
            *v = if *v < 0.0 { -0.0 } else { 0.0 };
        }
        let mut plain = vec![0u8; rows * 2 * Q8_BLOCK_BYTES];
        let mut packed = vec![0u8; rows.div_ceil(2) * 2 * Q8_BLOCK_BYTES * 2];
        ffi::quantize_act_q8(&mut plain, &src, rows, 64);
        ffi::quantize_act_q8_i8mm(&mut packed, &src, rows, 64);
        for p in 0..rows.div_ceil(2) {
            for b in 0..2 {
                let poff = (p * 2 + b) * 72;
                let r0 = (2 * p * 2 + b) * 36;
                assert_eq!(&packed[poff..poff + 4], &plain[r0..r0 + 4]);
                for c in 0..4 {
                    assert_eq!(
                        &packed[poff + 8 + c * 16..poff + 16 + c * 16],
                        &plain[r0 + 4 + c * 8..r0 + 12 + c * 8]
                    );
                }
                if 2 * p + 1 < rows {
                    let r1 = ((2 * p + 1) * 2 + b) * 36;
                    assert_eq!(&packed[poff + 4..poff + 8], &plain[r1..r1 + 4]);
                    for c in 0..4 {
                        assert_eq!(
                            &packed[poff + 16 + c * 16..poff + 24 + c * 16],
                            &plain[r1 + 4 + c * 8..r1 + 12 + c * 8]
                        );
                    }
                } else {
                    assert_eq!(&packed[poff + 4..poff + 8], &0.0_f32.to_le_bytes());
                    for c in 0..4 {
                        assert_eq!(&packed[poff + 16 + c * 16..poff + 24 + c * 16], &[0u8; 8]);
                    }
                }
            }
        }
    }

    // Verify SMMLA Q4_0 and Q8_0 across all o4/o1 x p4/p1/odd shapes vs exact f64 & SDOT.
    for (seq_len, in_dim, out_dim, use_bias) in [
        (16, 64, 8, true),
        (9, 64, 7, true),
        (10, 64, 4, false),
        (5, 32, 1, false),
        (1, 32, 5, true),
        (1, 64, 8, true),
        (11, 128, 11, true),
    ] {
        let act = rng.vec_f32(seq_len * in_dim, 1.5);
        let blocks = in_dim / Q8_BLOCK_ELEMS;
        let mut act_q8 = vec![0u8; seq_len * blocks * Q8_BLOCK_BYTES];
        let mut act_pair = vec![0u8; seq_len.div_ceil(2) * blocks * 72];
        ffi::quantize_act_q8(&mut act_q8, &act, seq_len, in_dim);
        ffi::quantize_act_q8_i8mm(&mut act_pair, &act, seq_len, in_dim);
        let mut w_q4 = rng.mat_q4(out_dim, in_dim, 0.5);
        w_q4[4] = 0xF0;
        let mut w_q8 = rng.mat_q8(out_dim, in_dim, 0.5);
        w_q8[4] = (-128i8) as u8;
        w_q8[5] = 127;
        let bias = use_bias.then(|| rng.vec_f32(out_dim, 0.4));
        let shape = ffi::MatMulShape {
            seq_len,
            in_dim,
            out_dim,
        };

        let mut out_sm4 = vec![0.0_f32; seq_len * out_dim];
        let mut out_sd4 = vec![0.0_f32; seq_len * out_dim];
        let mut out_sm8 = vec![0.0_f32; seq_len * out_dim];
        let mut out_sd8 = vec![0.0_f32; seq_len * out_dim];
        ffi::q4_q8_matmul_smmla_f32(&mut out_sm4, &act_pair, &w_q4, bias.as_deref(), shape);
        ffi::q4_q8_matmul_f32(&mut out_sd4, &act_q8, &w_q4, bias.as_deref(), shape);
        ffi::q8_q8_matmul_smmla_f32(&mut out_sm8, &act_pair, &w_q8, bias.as_deref(), shape);
        ffi::q8_q8_matmul_f32(&mut out_sd8, &act_q8, &w_q8, bias.as_deref(), shape);

        let mut exp4 = vec![0.0_f64; seq_len * out_dim];
        let mut exp8 = vec![0.0_f64; seq_len * out_dim];
        for o in 0..out_dim {
            let w4 = dequant_q4_row_f64(&w_q4, o, in_dim);
            let w8 = dequant_q8_row_f64(&w_q8, o, in_dim);
            let b = bias.as_ref().map_or(0.0, |bs| f64::from(bs[o]));
            for t in 0..seq_len {
                let a = dequant_q8_row_f64(&act_q8, t, in_dim);
                exp4[t * out_dim + o] = a.iter().zip(&w4).map(|(x, y)| x * y).sum::<f64>() + b;
                exp8[t * out_dim + o] = a.iter().zip(&w8).map(|(x, y)| x * y).sum::<f64>() + b;
            }
        }
        let err4 = max_abs_diff(&out_sm4, &exp4);
        let err8 = max_abs_diff(&out_sm8, &exp8);
        assert!(
            err4 < 1e-4,
            "smmla q4 ({seq_len}x{in_dim}x{out_dim}) err={err4}"
        );
        assert!(
            err8 < 1e-4,
            "smmla q8 ({seq_len}x{in_dim}x{out_dim}) err={err8}"
        );
        let sd_sm4 = out_sm4
            .iter()
            .zip(&out_sd4)
            .map(|(a, b)| (a - b).abs())
            .fold(0.0_f32, f32::max);
        let sd_sm8 = out_sm8
            .iter()
            .zip(&out_sd8)
            .map(|(a, b)| (a - b).abs())
            .fold(0.0_f32, f32::max);
        assert!(
            sd_sm4 < 1e-5 && sd_sm8 < 1e-5,
            "smmla vs sdot diff: q4={sd_sm4} q8={sd_sm8}"
        );
    }
}

#[test]
fn full_synthetic_roberta_q4_matches_f64_reference() {
    let cfg = ModelConfig {
        vocab_size: 64,
        max_pos: 32,
        hidden_size: 64,
        num_layers: 2,
        num_heads: 4,
        intermediate_size: 128,
        num_labels: 2,
        padding_idx: 1,
        bos_id: 0,
        eos_id: 2,
        unk_id: 3,
        layer_norm_eps: 1e-5,
    };
    let (tok, weights) = build_synthetic_model_with_quant(&cfg, 0x0004_5EED, QUANT_Q4_0_F32);
    let blob = write_maplenn_q4(&cfg, &tok, &weights).expect("serialize MAPLENN2");
    let model = MapleNnModel::from_bytes(&blob).expect("parse MAPLENN2");
    assert_eq!(model.quant_type(), QUANT_Q4_0_F32);
    let mut scratch = model.new_scratch(16);

    for seq in [
        &[0u32][..],
        &[0, 4, 6, 9, 2][..],
        &[0, 5, 7, 8, 12, 33, 63, 19, 11, 14, 15, 2][..],
    ] {
        let ref_f64 = ref_forward_f64(&cfg, &weights, seq, QUANT_Q4_0_F32);
        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        {
            let ref_q8 = ref_forward_q8_act_f64(&cfg, &weights, seq, QUANT_Q4_0_F32);
            let res_sdot = model
                .classify_tokens_forced_i8mm(seq, &mut scratch, false)
                .expect("sdot classify");
            let err_sdot = max_abs_diff(&res_sdot.logits, &ref_q8);
            let cos_sdot = cosine_similarity(&res_sdot.logits, &ref_f64);
            assert!(err_sdot < 1e-5, "q4 sdot seq={} err={err_sdot}", seq.len());
            assert!(cos_sdot > 0.99, "q4 sdot seq={} cos={cos_sdot}", seq.len());
            if ffi::has_i8mm() {
                let res_smmla = model
                    .classify_tokens_forced_i8mm(seq, &mut scratch, true)
                    .expect("smmla classify");
                let err_smmla = max_abs_diff(&res_smmla.logits, &ref_q8);
                let cos_smmla = cosine_similarity(&res_smmla.logits, &ref_f64);
                eprintln!(
                    "ERR q4_roberta seq={} smmla_vs_q8ref={err_smmla:.3e} sdot_vs_q8ref={err_sdot:.3e} cos_vs_f64={cos_smmla:.6}",
                    seq.len()
                );
                assert!(
                    err_smmla < 1e-5,
                    "q4 smmla seq={} err={err_smmla}",
                    seq.len()
                );
                assert!(
                    cos_smmla > 0.99,
                    "q4 smmla seq={} cos={cos_smmla}",
                    seq.len()
                );
            }
        }
        #[cfg(not(all(target_arch = "aarch64", target_os = "macos")))]
        {
            let res = model
                .classify_tokens(seq, &mut scratch)
                .expect("q4 classify");
            let err = max_abs_diff(&res.logits, &ref_f64);
            let cos = cosine_similarity(&res.logits, &ref_f64);
            eprintln!(
                "ERR q4_roberta seq={} err={err:.3e} cos={cos:.6}",
                seq.len()
            );
            assert!(err < 1e-3 && cos > 0.9999);
        }
    }
}

#[test]
fn bench_q4_smmla_12l_and_4l_student() {
    let tokens: Vec<u32> = (0..128)
        .map(|i| match i {
            0 => 0,
            127 => 2,
            _ => 4 + (i % 60) as u32,
        })
        .collect();

    let run_bench = |label: &str, cfg: &ModelConfig, quant_type: u32, use_i8mm: bool| -> Vec<f32> {
        let (tok, weights) =
            build_synthetic_model_with_quant(cfg, 0x1234_5678_9ABC_DEF0, quant_type);
        let blob = if quant_type == QUANT_Q4_0_F32 {
            write_maplenn_q4(cfg, &tok, &weights).expect("write q4")
        } else {
            write_maplenn1(cfg, &tok, &weights).expect("write q8")
        };
        let model = MapleNnModel::from_bytes(&blob).expect("parse model");
        let mut scratch = model.new_scratch(128);
        let warm = model
            .classify_tokens_forced_i8mm(&tokens, &mut scratch, use_i8mm)
            .expect("warmup");
        let mut samples = [0.0_f64; 5];
        for slot in &mut samples {
            let t0 = Instant::now();
            let out = model
                .classify_tokens_forced_i8mm(&tokens, &mut scratch, use_i8mm)
                .expect("bench");
            *slot = t0.elapsed().as_secs_f64() * 1000.0;
            assert_eq!(out, warm);
        }
        samples.sort_by(f64::total_cmp);
        let threads = 8usize;
        let expected = &warm;
        let t_multi = Instant::now();
        std::thread::scope(|s| {
            for _ in 0..threads {
                let m = &model;
                let toks = &tokens;
                s.spawn(move || {
                    let mut sc = m.new_scratch(128);
                    let out = m
                        .classify_tokens_forced_i8mm(toks, &mut sc, use_i8mm)
                        .expect("thread");
                    assert_eq!(&out, expected);
                });
            }
        });
        let wall_ms = t_multi.elapsed().as_secs_f64() * 1000.0;
        let size_mb = blob.len() as f64 / (1024.0 * 1024.0);
        eprintln!(
            "BENCH {label:22} size={size_mb:5.2}MB 1t_med={:6.2}ms 1t_best={:6.2}ms 8t_wall={:6.2}ms 8t_eff={:5.2}ms/snip logits={:?}",
            samples[2],
            samples[0],
            wall_ms,
            wall_ms / threads as f64,
            warm.logits
        );
        warm.logits
    };

    let cfg12 = ModelConfig {
        vocab_size: 64,
        max_pos: 132,
        hidden_size: 768,
        num_layers: 12,
        num_heads: 12,
        intermediate_size: 3072,
        num_labels: 2,
        padding_idx: 1,
        bos_id: 0,
        eos_id: 2,
        unk_id: 3,
        layer_norm_eps: 1e-5,
    };
    let mut cfg4 = cfg12;
    cfg4.num_layers = 4;

    // Projected UniXcoder full-vocab (50265) file sizes.
    let proj_mb = |layers: usize, qtype: u32| -> f64 {
        let b = if qtype == QUANT_Q4_0_F32 {
            Q4_BLOCK_BYTES
        } else {
            Q8_BLOCK_BYTES
        };
        let emb = 50265 * (768 / 32) * b + 1026 * 768 * 4;
        let per_layer = (4 * 768 + 3072) * (768 / 32) * b + 768 * (3072 / 32) * b;
        let head = 768 * (768 / 32) * b;
        (emb + layers * per_layer + head) as f64 / (1024.0 * 1024.0)
    };
    eprintln!(
        "PROJECTED_SIZE(vocab=50265) 12L_Q8={:.1}MB 12L_Q4={:.1}MB 4L_Q4={:.1}MB",
        proj_mb(12, QUANT_Q8_0_F32),
        proj_mb(12, QUANT_Q4_0_F32),
        proj_mb(4, QUANT_Q4_0_F32)
    );

    #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
    {
        let q8_sdot = run_bench("12L Q8_0 SDOT", &cfg12, QUANT_Q8_0_F32, false);
        let q4_sdot = run_bench("12L Q4_0 SDOT", &cfg12, QUANT_Q4_0_F32, false);
        if ffi::has_i8mm() {
            let q8_smmla = run_bench("12L Q8_0 SMMLA", &cfg12, QUANT_Q8_0_F32, true);
            let q4_smmla = run_bench("12L Q4_0 SMMLA", &cfg12, QUANT_Q4_0_F32, true);
            let q4_4l_sdot = run_bench("4L  Q4_0 SDOT", &cfg4, QUANT_Q4_0_F32, false);
            let q4_4l_smmla = run_bench("4L  Q4_0 SMMLA", &cfg4, QUANT_Q4_0_F32, true);
            for (name, a, b) in [
                ("12L Q8", &q8_sdot, &q8_smmla),
                ("12L Q4", &q4_sdot, &q4_smmla),
                ("4L Q4", &q4_4l_sdot, &q4_4l_smmla),
            ] {
                let d = a
                    .iter()
                    .zip(b)
                    .map(|(x, y)| (x - y).abs())
                    .fold(0.0_f32, f32::max);
                assert!(
                    d < 1e-4,
                    "{name} SMMLA vs SDOT logit mismatch: {d} ({a:?} vs {b:?})"
                );
            }

            // Per-kernel breakdown for 12L Q4_0 SMMLA.
            let act_f = vec![0.25_f32; 128 * 3072];
            let mut act_p = vec![0u8; 64 * (3072 / 32) * 72];
            let w_q4 = vec![0x88u8; 768 * (3072 / 32) * 20];
            let mut out_f = vec![0.0_f32; 128 * 3072];
            let t = Instant::now();
            for _ in 0..48 {
                ffi::quantize_act_q8_i8mm(
                    &mut act_p[..64 * 24 * 72],
                    &act_f[..128 * 768],
                    128,
                    768,
                );
            }
            for _ in 0..12 {
                ffi::quantize_act_q8_i8mm(&mut act_p, &act_f, 128, 3072);
            }
            let qi_ms = t.elapsed().as_secs_f64() * 1000.0;

            let t = Instant::now();
            for _ in 0..48 {
                ffi::q4_q8_matmul_smmla_f32(
                    &mut out_f[..128 * 768],
                    &act_p[..64 * 24 * 72],
                    &w_q4[..768 * 24 * 20],
                    None,
                    ffi::MatMulShape {
                        seq_len: 128,
                        in_dim: 768,
                        out_dim: 768,
                    },
                );
            }
            let qkv_ms = t.elapsed().as_secs_f64() * 1000.0;

            let t = Instant::now();
            for _ in 0..12 {
                ffi::q4_q8_matmul_smmla_f32(
                    &mut out_f[..128 * 3072],
                    &act_p[..64 * 24 * 72],
                    &w_q4[..3072 * 24 * 20],
                    None,
                    ffi::MatMulShape {
                        seq_len: 128,
                        in_dim: 768,
                        out_dim: 3072,
                    },
                );
            }
            let ff1_ms = t.elapsed().as_secs_f64() * 1000.0;

            let t = Instant::now();
            for _ in 0..12 {
                ffi::q4_q8_matmul_smmla_f32(
                    &mut out_f[..128 * 768],
                    &act_p,
                    &w_q4,
                    None,
                    ffi::MatMulShape {
                        seq_len: 128,
                        in_dim: 3072,
                        out_dim: 768,
                    },
                );
            }
            let ff2_ms = t.elapsed().as_secs_f64() * 1000.0;
            eprintln!(
                "BREAKDOWN_SMMLA_12L_Q4 quant_i8mm={qi_ms:.2}ms qkv_o={qkv_ms:.2}ms ff1={ff1_ms:.2}ms ff2={ff2_ms:.2}ms (mm_sum={:.2}ms)",
                qkv_ms + ff1_ms + ff2_ms
            );
            assert!(out_f[0].is_finite());
        }
    }
    #[cfg(not(all(target_arch = "aarch64", target_os = "macos")))]
    {
        run_bench("12L Q8_0 SSE2/v8", &cfg12, QUANT_Q8_0_F32, false);
        run_bench("12L Q4_0 SSE2/v8", &cfg12, QUANT_Q4_0_F32, false);
        run_bench("4L  Q4_0 SSE2/v8", &cfg4, QUANT_Q4_0_F32, false);
    }
}

#[test]
fn multiclass_12_softmax_argmax_and_discover_prompt() {
    let cfg = ModelConfig {
        vocab_size: 16,
        max_pos: 32,
        hidden_size: 32,
        num_layers: 1,
        num_heads: 4,
        intermediate_size: 64,
        num_labels: 12,
        padding_idx: 1,
        bos_id: 0,
        eos_id: 2,
        unk_id: 3,
        layer_norm_eps: 1e-5,
    };
    let (tok, mut weights) = build_synthetic_model_with_quant(&cfg, 0xD15C_0012, QUANT_Q4_0_F32);
    weights.cls_out_w.fill(0.0);
    weights.cls_out_b = vec![-2.0; 12];
    weights.cls_out_b[0] = 0.0;
    weights.cls_out_b[5] = 4.0;
    weights.cls_out_b[8] = 1.0;

    let blob = write_maplenn_q4(&cfg, &tok, &weights).expect("write 12-class MAPLENN2 Q4_0");
    assert_eq!(&blob[..8], MAGIC_V2);
    let model = MapleNnModel::from_bytes(&blob).expect("parse 12-class MAPLENN2 Q4_0");
    let mut scratch = model.new_scratch(16);
    let res = model
        .classify_tokens(&[0, 4, 5, 2], &mut scratch)
        .expect("classify 12-class");

    assert_eq!(res.logits.len(), 12);
    assert_eq!(res.label, 5);
    let probs = res.class_probs();
    assert_eq!(probs.len(), 12);
    let prob_sum: f32 = probs.iter().sum();
    assert!((prob_sum - 1.0).abs() < 1e-5, "prob_sum={prob_sum}");
    let expected_prob_vuln = 1.0 - probs[0];
    assert!(
        (res.prob_vuln - expected_prob_vuln).abs() < 1e-6,
        "prob_vuln={} vs 1-p0={expected_prob_vuln}",
        res.prob_vuln
    );
    let max_idx = probs
        .iter()
        .enumerate()
        .max_by(|a, b| a.1.total_cmp(b.1))
        .expect("non-empty probs")
        .0;
    assert_eq!(max_idx, 5);
    assert!(probs[5] > 0.9);

    let (sum_p, sum_label) = crate::engine::summarize_logits(&res.logits);
    assert_eq!(sum_label, 5);
    assert!((sum_p - expected_prob_vuln).abs() < 1e-6);

    // Binary 2-class behavior remains unchanged (prob_vuln == probs[1]).
    let (bin_p, bin_label) = crate::engine::summarize_logits(&[1.0, 2.0]);
    let expected_bin = 1.0 / (1.0 + (-1.0_f32).exp());
    assert_eq!(bin_label, 1);
    assert!((bin_p - expected_bin).abs() < 1e-6);

    // Discovery prompt shares the exact AST counter helper with format_ast_sast_input.
    let code = "int f(char *s) {\n    if (s == NULL) return 0;\n    char b[8];\n    strcpy(b, s);\n    return 1;\n}\n";
    let claim_prompt = format_ast_sast_input("C", "maple/buffer-overflow", code);
    let discover_prompt = format_discover_ast_input("C", code);
    assert!(discover_prompt.starts_with("[DISCOVER] [LANG:c] [AST "));
    let claim_tail = claim_prompt.split_once(' ').expect("claim prefix").1;
    let discover_tail = discover_prompt.split_once(' ').expect("discover prefix").1;
    assert_eq!(discover_tail, claim_tail);
}

#[test]
fn kernel_add_layernorm_f32_matches_separate_and_f64() {
    let mut rng = Rng::new(0xADD1_A7E0);
    for (rows, dim, shift) in [
        (1, 32, 0.0_f32),
        (7, 64, 0.0),
        (16, 73, 0.0),
        (33, 768, 0.0),
        (4, 64, 1.0e4), // Stress 2-pass numerical stability against catastrophic cancellation.
    ] {
        let mut x_fused = rng.vec_f32(rows * dim, 1.5);
        for v in &mut x_fused {
            *v += shift;
        }
        let residual = rng.vec_f32(rows * dim, 0.8);
        let gamma = rng.vec_f32(dim, 1.2);
        let beta = rng.vec_f32(dim, 0.5);
        let eps = 1e-5_f32;

        let mut x_sep = x_fused.clone();
        ffi::add_residual_f32(&mut x_sep, &residual);
        ffi::layernorm_f32_in_place(&mut x_sep, &gamma, &beta, rows, dim, eps);

        let sum_f64: Vec<f64> = x_fused
            .iter()
            .zip(&residual)
            .map(|(&a, &b)| f64::from(a) + f64::from(b))
            .collect();
        let expected = ref_layernorm_f64(&sum_f64, &gamma, &beta, rows, dim, f64::from(eps));

        ffi::add_layernorm_f32_in_place(&mut x_fused, &residual, &gamma, &beta, rows, dim, eps);

        let diff_sep = x_fused
            .iter()
            .zip(&x_sep)
            .map(|(a, b)| (a - b).abs())
            .fold(0.0_f32, f32::max);
        let diff_f64 = max_abs_diff(&x_fused, &expected);
        let tol: f64 = if shift > 0.0 { 5e-3 } else { 1e-5 };
        assert!(
            f64::from(diff_sep) < tol,
            "add_ln vs sep ({rows}x{dim}, shift={shift}) diff={diff_sep}"
        );
        assert!(
            diff_f64 < tol,
            "add_ln vs f64 ({rows}x{dim}, shift={shift}) diff={diff_f64}"
        );
    }
}

#[test]
fn kernel_attn_cls_f32_matches_attn_f32_row0() {
    let mut rng = Rng::new(0xA77C_1500);
    for (seq_len, num_heads, head_dim) in [
        (1, 4, 64),
        (7, 3, 16),
        (16, 4, 37),
        (33, 6, 64),
        (128, 12, 64),
    ] {
        let hidden = num_heads * head_dim;
        let q = rng.vec_f32(seq_len * hidden, 0.7);
        let k = rng.vec_f32(seq_len * hidden, 0.7);
        let v = rng.vec_f32(seq_len * hidden, 0.7);
        let mut scores = vec![0.0_f32; seq_len];
        let mut out_full = vec![0.0_f32; seq_len * hidden];
        let mut out_cls = vec![0.0_f32; hidden];
        let shape = ffi::AttnShape {
            seq_len,
            num_heads,
            head_dim,
        };
        ffi::attn_f32(&mut out_full, &q, &k, &v, &mut scores, shape);
        ffi::attn_cls_f32(&mut out_cls, &q[..hidden], &k, &v, &mut scores, shape);
        let diff = out_cls
            .iter()
            .zip(&out_full[..hidden])
            .map(|(a, b)| (a - b).abs())
            .fold(0.0_f32, f32::max);
        assert!(
            diff < 1e-6,
            "attn_cls ({seq_len}x{num_heads}x{head_dim}) diff={diff}"
        );
    }
}

#[test]
fn cls_pruning_matches_full_last_layer() {
    for quant_type in [QUANT_Q8_0_F32, QUANT_Q4_0_F32] {
        for num_layers in [1usize, 4usize] {
            let cfg = ModelConfig {
                vocab_size: 64,
                max_pos: 80,
                hidden_size: 64,
                num_layers,
                num_heads: 4,
                intermediate_size: 128,
                num_labels: 2,
                padding_idx: 1,
                bos_id: 0,
                eos_id: 2,
                unk_id: 3,
                layer_norm_eps: 1e-5,
            };
            let (tok, weights) = build_synthetic_model_with_quant(&cfg, 0xC15_9001, quant_type);
            let blob = if quant_type == QUANT_Q4_0_F32 {
                write_maplenn_q4(&cfg, &tok, &weights).expect("write q4")
            } else {
                write_maplenn1(&cfg, &tok, &weights).expect("write q8")
            };
            let model = MapleNnModel::from_bytes(&blob).expect("parse");
            let mut sc = model.new_scratch(64);
            for seq_len in [1usize, 7, 15, 16, 17, 33, 64] {
                let toks: Vec<u32> = (0..seq_len).map(|i| (i * 5 + 1) as u32 % 64).collect();
                for use_sme in if ffi::has_sme() {
                    &[false, true][..]
                } else {
                    &[false][..]
                } {
                    let full = model
                        .classify_tokens_forced_sme(&toks, &mut sc, *use_sme, false)
                        .expect("full");
                    let pruned = model
                        .classify_tokens_forced_sme(&toks, &mut sc, *use_sme, true)
                        .expect("pruned");
                    let diff = full
                        .logits
                        .iter()
                        .zip(&pruned.logits)
                        .map(|(a, b)| (a - b).abs())
                        .fold(0.0_f32, f32::max);
                    assert!(
                        diff < 1e-5,
                        "cls_prune q={quant_type} L={num_layers} seq={seq_len} sme={use_sme} diff={diff} ({:?} vs {:?})",
                        full.logits,
                        pruned.logits
                    );
                }
            }
        }
    }
}

#[cfg(all(target_arch = "aarch64", maple_nn_has_sme))]
#[test]
fn kernel_sme_q4_q8_exact_and_tails() {
    if !ffi::has_sme() {
        eprintln!("FEAT_SME=false; skipping SME execution checks");
        return;
    }
    let mut rng = Rng::new(0x5AE0_9090);
    eprintln!("FEAT_SME=true");

    // Exhaustive non-multiple-of-16 seq_len, out_dim, and odd/multi-tile in_dim checks.
    for &seq_len in &[1usize, 7, 15, 16, 17, 33, 128, 256] {
        for &(in_dim, out_dim, use_bias) in &[
            (32usize, 1usize, false),
            (32, 15, true),
            (64, 16, false),
            (96, 17, true),
            (64, 31, true),
            (128, 32, false),
            (96, 33, true),
            (64, 64, true),
        ] {
            if seq_len >= 128 && out_dim < 33 {
                continue;
            }
            let act = rng.vec_f32(seq_len * in_dim, 1.5);
            let blocks = in_dim / Q8_BLOCK_ELEMS;
            let mut act_q8 = vec![0u8; seq_len * blocks * Q8_BLOCK_BYTES];
            let mut act_pair = vec![0u8; seq_len.div_ceil(2) * blocks * 72];
            let mut act_sme = vec![0u8; seq_len.div_ceil(16) * blocks * 576];
            ffi::quantize_act_q8(&mut act_q8, &act, seq_len, in_dim);
            ffi::quantize_act_q8_i8mm(&mut act_pair, &act, seq_len, in_dim);
            ffi::quantize_act_q8_sme(&mut act_sme, &act, seq_len, in_dim);

            let mut w_q4 = rng.mat_q4(out_dim, in_dim, 0.5);
            w_q4[4] = 0xF0;
            w_q4[5] = 0x0F;
            let mut w_q8 = rng.mat_q8(out_dim, in_dim, 0.5);
            w_q8[4] = (-128i8) as u8;
            w_q8[5] = 127;
            let bias = use_bias.then(|| rng.vec_f32(out_dim, 0.4));
            let shape = ffi::MatMulShape {
                seq_len,
                in_dim,
                out_dim,
            };

            let mut out_sme4 = vec![0.0_f32; seq_len * out_dim];
            let mut out_sm4 = vec![0.0_f32; seq_len * out_dim];
            let mut out_sd4 = vec![0.0_f32; seq_len * out_dim];
            let mut out_sme8 = vec![0.0_f32; seq_len * out_dim];
            let mut out_sm8 = vec![0.0_f32; seq_len * out_dim];
            let mut out_sd8 = vec![0.0_f32; seq_len * out_dim];
            ffi::q4_q8_matmul_sme_f32(&mut out_sme4, &act_sme, &w_q4, bias.as_deref(), shape);
            ffi::q4_q8_matmul_smmla_f32(&mut out_sm4, &act_pair, &w_q4, bias.as_deref(), shape);
            ffi::q4_q8_matmul_f32(&mut out_sd4, &act_q8, &w_q4, bias.as_deref(), shape);
            ffi::q8_q8_matmul_sme_f32(&mut out_sme8, &act_sme, &w_q8, bias.as_deref(), shape);
            ffi::q8_q8_matmul_smmla_f32(&mut out_sm8, &act_pair, &w_q8, bias.as_deref(), shape);
            ffi::q8_q8_matmul_f32(&mut out_sd8, &act_q8, &w_q8, bias.as_deref(), shape);

            let mut exp4 = vec![0.0_f64; seq_len * out_dim];
            let mut exp8 = vec![0.0_f64; seq_len * out_dim];
            for o in 0..out_dim {
                let w4 = dequant_q4_row_f64(&w_q4, o, in_dim);
                let w8 = dequant_q8_row_f64(&w_q8, o, in_dim);
                let b = bias.as_ref().map_or(0.0, |bs| f64::from(bs[o]));
                for t in 0..seq_len {
                    let a = dequant_q8_row_f64(&act_q8, t, in_dim);
                    exp4[t * out_dim + o] = a.iter().zip(&w4).map(|(x, y)| x * y).sum::<f64>() + b;
                    exp8[t * out_dim + o] = a.iter().zip(&w8).map(|(x, y)| x * y).sum::<f64>() + b;
                }
            }
            let e4 = max_abs_diff(&out_sme4, &exp4);
            let e8 = max_abs_diff(&out_sme8, &exp8);
            let d_sm4 = out_sme4
                .iter()
                .zip(&out_sm4)
                .map(|(a, b)| (a - b).abs())
                .fold(0.0_f32, f32::max);
            let d_sd4 = out_sme4
                .iter()
                .zip(&out_sd4)
                .map(|(a, b)| (a - b).abs())
                .fold(0.0_f32, f32::max);
            let d_sm8 = out_sme8
                .iter()
                .zip(&out_sm8)
                .map(|(a, b)| (a - b).abs())
                .fold(0.0_f32, f32::max);
            let d_sd8 = out_sme8
                .iter()
                .zip(&out_sd8)
                .map(|(a, b)| (a - b).abs())
                .fold(0.0_f32, f32::max);
            assert!(
                e4 < 1e-4
                    && e8 < 1e-4
                    && d_sm4 < 1e-4
                    && d_sd4 < 1e-4
                    && d_sm8 < 1e-4
                    && d_sd8 < 1e-4,
                "sme ({seq_len}x{in_dim}x{out_dim} bias={use_bias}): e4={e4} e8={e8} d_sm4={d_sm4} d_sd4={d_sd4} d_sm8={d_sm8} d_sd8={d_sd8}"
            );
        }
    }
    // Also check K_TILE > 24 blocks (in_dim = 832 = 26 blocks, non-multiple of 24 and 2).
    for &(in_dim, out_dim) in &[(800usize, 33usize), (832, 48)] {
        let seq_len = 35usize;
        let act = rng.vec_f32(seq_len * in_dim, 0.7);
        let blocks = in_dim / Q8_BLOCK_ELEMS;
        let mut act_q8 = vec![0u8; seq_len * blocks * Q8_BLOCK_BYTES];
        let mut act_sme = vec![0u8; seq_len.div_ceil(16) * blocks * 576];
        ffi::quantize_act_q8(&mut act_q8, &act, seq_len, in_dim);
        ffi::quantize_act_q8_sme(&mut act_sme, &act, seq_len, in_dim);
        let w_q4 = rng.mat_q4(out_dim, in_dim, 0.3);
        let w_q8 = rng.mat_q8(out_dim, in_dim, 0.3);
        let bias = rng.vec_f32(out_dim, 0.2);
        let shape = ffi::MatMulShape {
            seq_len,
            in_dim,
            out_dim,
        };
        let mut o_sme4 = vec![0.0_f32; seq_len * out_dim];
        let mut o_sd4 = vec![0.0_f32; seq_len * out_dim];
        let mut o_sme8 = vec![0.0_f32; seq_len * out_dim];
        let mut o_sd8 = vec![0.0_f32; seq_len * out_dim];
        ffi::q4_q8_matmul_sme_f32(&mut o_sme4, &act_sme, &w_q4, Some(&bias), shape);
        ffi::q4_q8_matmul_f32(&mut o_sd4, &act_q8, &w_q4, Some(&bias), shape);
        ffi::q8_q8_matmul_sme_f32(&mut o_sme8, &act_sme, &w_q8, Some(&bias), shape);
        ffi::q8_q8_matmul_f32(&mut o_sd8, &act_q8, &w_q8, Some(&bias), shape);
        let d4 = o_sme4
            .iter()
            .zip(&o_sd4)
            .map(|(a, b)| (a - b).abs())
            .fold(0.0_f32, f32::max);
        let d8 = o_sme8
            .iter()
            .zip(&o_sd8)
            .map(|(a, b)| (a - b).abs())
            .fold(0.0_f32, f32::max);
        assert!(
            d4 < 1e-4 && d8 < 1e-4,
            "ktile>24 ({in_dim}x{out_dim}): d4={d4} d8={d8}"
        );
    }
}

#[cfg(target_arch = "x86_64")]
#[test]
fn kernel_avx2_q4_q8_exact_and_tails() {
    if !ffi::has_avx2_fma() {
        eprintln!("AVX2+FMA=false; skipping AVX2 execution checks");
        return;
    }
    let mut rng = Rng::new(0xA702_F4A0);
    // Test exact ties-away-from-zero quantization + zero block.
    let mut src = rng.vec_f32(5 * 64, 3.0);
    src[0] = 127.0;
    src[1] = 0.5;
    src[2] = -0.5;
    src[3] = 1.5;
    src[4] = -1.5;
    src[64..96].fill(0.0);
    let mut q_avx = vec![0u8; 5 * 2 * Q8_BLOCK_BYTES];
    ffi::quantize_act_q8_avx2(&mut q_avx, &src, 5, 64);
    for r in 0..5 {
        let row_f64: Vec<f64> = src[r * 64..(r + 1) * 64]
            .iter()
            .map(|&v| f64::from(v))
            .collect();
        let (_, expected) = ref_quantize_q8_row_f64(&row_f64);
        assert_eq!(
            &q_avx[r * 72..(r + 1) * 72],
            &expected[..],
            "avx2 quant row {r}"
        );
    }
    for (seq_len, in_dim, out_dim, use_bias) in [
        (1usize, 32usize, 1usize, false),
        (1, 32, 5, true),
        (2, 64, 7, true),
        (5, 96, 9, false),
        (17, 128, 33, true),
    ] {
        let act = rng.vec_f32(seq_len * in_dim, 1.5);
        let mut act_q8 = vec![0u8; seq_len * (in_dim / Q8_BLOCK_ELEMS) * Q8_BLOCK_BYTES];
        ffi::quantize_act_q8_avx2(&mut act_q8, &act, seq_len, in_dim);
        let mut w_q4 = rng.mat_q4(out_dim, in_dim, 0.5);
        w_q4[4] = 0xF0;
        let mut w_q8 = rng.mat_q8(out_dim, in_dim, 0.5);
        w_q8[4] = (-128i8) as u8;
        w_q8[5] = 127;
        let bias = use_bias.then(|| rng.vec_f32(out_dim, 0.4));
        let shape = ffi::MatMulShape {
            seq_len,
            in_dim,
            out_dim,
        };
        let mut out4 = vec![0.0_f32; seq_len * out_dim];
        let mut out8 = vec![0.0_f32; seq_len * out_dim];
        ffi::q4_q8_matmul_avx2_f32(&mut out4, &act_q8, &w_q4, bias.as_deref(), shape);
        ffi::q8_q8_matmul_avx2_f32(&mut out8, &act_q8, &w_q8, bias.as_deref(), shape);
        let mut exp4 = vec![0.0_f64; seq_len * out_dim];
        let mut exp8 = vec![0.0_f64; seq_len * out_dim];
        for o in 0..out_dim {
            let w4 = dequant_q4_row_f64(&w_q4, o, in_dim);
            let w8 = dequant_q8_row_f64(&w_q8, o, in_dim);
            let b = bias.as_ref().map_or(0.0, |bs| f64::from(bs[o]));
            for t in 0..seq_len {
                let a = dequant_q8_row_f64(&act_q8, t, in_dim);
                exp4[t * out_dim + o] = a.iter().zip(&w4).map(|(x, y)| x * y).sum::<f64>() + b;
                exp8[t * out_dim + o] = a.iter().zip(&w8).map(|(x, y)| x * y).sum::<f64>() + b;
            }
        }
        let e4 = max_abs_diff(&out4, &exp4);
        let e8 = max_abs_diff(&out8, &exp8);
        assert!(
            e4 < 1e-4 && e8 < 1e-4,
            "avx2 ({seq_len}x{in_dim}x{out_dim}): e4={e4} e8={e8}"
        );
    }
}

#[cfg(all(target_arch = "aarch64", maple_nn_has_sme))]
#[test]
fn kernel_fmopa_q4_q8_exact_and_tails() {
    if !ffi::has_sme_fmopa() {
        eprintln!("SME_F32F32=false; skipping FMOPA execution checks");
        return;
    }
    let mut rng = Rng::new(0xFA09_A040);
    eprintln!("SME_F32F32=true");

    for &seq_len in &[1usize, 7, 15, 16, 17, 33, 128, 256] {
        for &(in_dim, out_dim, use_bias) in &[
            (32usize, 1usize, false),
            (32, 15, true),
            (64, 16, false),
            (96, 17, true),
            (64, 31, true),
            (128, 32, false),
            (96, 33, true),
            (64, 64, true),
            (288, 35, true),
            (800, 33, true),
        ] {
            if seq_len >= 128 && (out_dim < 33 || in_dim >= 288) {
                continue;
            }
            let act = rng.vec_f32(seq_len * in_dim, 1.2);
            let mut act_sme = vec![0.0_f32; seq_len.next_multiple_of(16) * in_dim];
            ffi::pack_act_f32_sme(&mut act_sme, &act, seq_len, in_dim);

            let mut w_q4 = rng.mat_q4(out_dim, in_dim, 0.4);
            w_q4[4] = 0xF0;
            w_q4[5] = 0x0F;
            let mut w_q8 = rng.mat_q8(out_dim, in_dim, 0.4);
            w_q8[4] = (-128i8) as u8;
            w_q8[5] = 127;
            let bias = use_bias.then(|| rng.vec_f32(out_dim, 0.4));
            let shape = ffi::MatMulShape {
                seq_len,
                in_dim,
                out_dim,
            };
            let mut out4 = vec![0.0_f32; seq_len * out_dim];
            let mut out8 = vec![0.0_f32; seq_len * out_dim];
            ffi::q4_matmul_fmopa_f32(&mut out4, &act_sme, &w_q4, bias.as_deref(), shape);
            ffi::q8_matmul_fmopa_f32(&mut out8, &act_sme, &w_q8, bias.as_deref(), shape);

            let mut exp4 = vec![0.0_f64; seq_len * out_dim];
            let mut exp8 = vec![0.0_f64; seq_len * out_dim];
            for o in 0..out_dim {
                let w4 = dequant_q4_row_f64(&w_q4, o, in_dim);
                let w8 = dequant_q8_row_f64(&w_q8, o, in_dim);
                let b = bias.as_ref().map_or(0.0, |bs| f64::from(bs[o]));
                for t in 0..seq_len {
                    let a_row = &act[t * in_dim..(t + 1) * in_dim];
                    exp4[t * out_dim + o] = a_row
                        .iter()
                        .zip(&w4)
                        .map(|(&x, &y)| f64::from(x) * y)
                        .sum::<f64>()
                        + b;
                    exp8[t * out_dim + o] = a_row
                        .iter()
                        .zip(&w8)
                        .map(|(&x, &y)| f64::from(x) * y)
                        .sum::<f64>()
                        + b;
                }
            }
            let e4 = max_abs_diff(&out4, &exp4);
            let e8 = max_abs_diff(&out8, &exp8);
            assert!(
                e4 < 1e-4 && e8 < 1e-4,
                "fmopa ({seq_len}x{in_dim}x{out_dim} bias={use_bias}): e4={e4} e8={e8}"
            );
        }
    }

    // Multi-head attention FMOPA kernel vs NEON attn_f32 and exact f64 reference.
    for &seq_len in &[1usize, 7, 15, 16, 17, 33, 63, 64, 65, 128, 256] {
        for &num_heads in &[1usize, 4, 12] {
            if seq_len >= 128 && num_heads != 12 {
                continue;
            }
            let hidden = num_heads * 64;
            let q = rng.vec_f32(seq_len * hidden, 1.0);
            let k = rng.vec_f32(seq_len * hidden, 1.0);
            let v = rng.vec_f32(seq_len * hidden, 1.0);
            let mut work = vec![0.0_f32; seq_len.next_multiple_of(16) * 96];
            let mut sc = vec![0.0_f32; seq_len];
            let mut out_fm = vec![0.0_f32; seq_len * hidden];
            let mut out_ref = vec![0.0_f32; seq_len * hidden];
            let shape = ffi::AttnShape {
                seq_len,
                num_heads,
                head_dim: 64,
            };
            ffi::attn_fmopa_f32(&mut out_fm, &q, &k, &v, &mut work, &mut sc, shape);
            ffi::attn_f32(&mut out_ref, &q, &k, &v, &mut sc, shape);
            let d = out_fm
                .iter()
                .zip(&out_ref)
                .map(|(a, b)| (a - b).abs())
                .fold(0.0_f32, f32::max);
            assert!(
                d < 1e-5,
                "attn_fmopa seq={seq_len} heads={num_heads}: diff={d}"
            );
        }
    }

    // End-to-end synthetic RoBERTa FMOPA vs exact f64 reference.
    for &(quant_type, name) in &[(QUANT_Q4_0_F32, "Q4_0"), (QUANT_Q8_0_F32, "Q8_0")] {
        let cfg = ModelConfig {
            vocab_size: 64,
            max_pos: 80,
            hidden_size: 64,
            num_layers: 2,
            num_heads: 4,
            intermediate_size: 128,
            num_labels: 2,
            padding_idx: 1,
            bos_id: 0,
            eos_id: 2,
            unk_id: 3,
            layer_norm_eps: 1e-5,
        };
        let (tok_blob, weights) = build_synthetic_model_with_quant(&cfg, 0xF0FA_0000, quant_type);
        let bytes = if quant_type == QUANT_Q4_0_F32 {
            write_maplenn_q4(&cfg, &tok_blob, &weights).expect("write q4")
        } else {
            write_maplenn1(&cfg, &tok_blob, &weights).expect("write q8")
        };
        let model = MapleNnModel::from_bytes(&bytes).expect("parse synthetic");
        let tokens: Vec<u32> = (0..17).map(|i| (i * 5 + 1) as u32 % 64).collect();
        let mut sc = model.new_scratch(17);
        let r_fmopa = model
            .classify_tokens_forced_fmopa(&tokens, &mut sc, true, true)
            .expect("fmopa forward");
        let r_full = model
            .classify_tokens_forced_fmopa(&tokens, &mut sc, true, false)
            .expect("fmopa full");
        let d_cls = r_fmopa
            .logits
            .iter()
            .zip(&r_full.logits)
            .map(|(a, b)| (a - b).abs())
            .fold(0.0_f32, f32::max);
        let exp = ref_forward_f64(&cfg, &weights, &tokens, quant_type);
        let d_ref = max_abs_diff(&r_fmopa.logits, &exp);
        // Full FMOPA uses exact f32 activations while pruned seq_len == 1 routes to SDOT (q8 act).
        assert!(
            d_cls < 0.02 && d_ref < 0.02,
            "{name} fmopa: d_cls={d_cls} d_ref={d_ref} ({:?} vs {:?})",
            r_fmopa.logits,
            r_full.logits
        );
        let r_tp = model
            .classify_tokens_for_throughput(&tokens, &mut sc)
            .expect("throughput");
        let r_smmla = model
            .classify_tokens_forced_sme(&tokens, &mut sc, false, true)
            .expect("smmla");
        assert_eq!(r_tp, r_smmla, "{name} throughput dispatch mismatch");
    }
}

#[cfg(all(target_arch = "aarch64", maple_nn_has_sme2))]
fn f32_round_f16(x: f32) -> f32 {
    // IEEE 754 round-to-nearest-even f32 -> f16 -> f32 (matches AArch64 fcvt).
    let bits = x.to_bits();
    let sign = (bits >> 31) & 1;
    let exp = ((bits >> 23) & 0xff) as i32 - 127;
    let mant = bits & 0x7f_ffff;
    if exp == 128 {
        return x;
    }
    if exp > 15 {
        return if sign != 0 {
            -f32::INFINITY
        } else {
            f32::INFINITY
        };
    }
    let f16_bits: u16 = if exp >= -14 {
        let round_bit = (mant >> 12) & 1;
        let sticky = (mant & 0xfff) != 0;
        let mut frac = mant >> 13;
        if round_bit != 0 && (sticky || (frac & 1) != 0) {
            frac += 1;
        }
        let mut e = (exp + 15) as u16;
        if frac == 1024 {
            frac = 0;
            e += 1;
            if e >= 31 {
                return if sign != 0 {
                    -f32::INFINITY
                } else {
                    f32::INFINITY
                };
            }
        }
        ((sign as u16) << 15) | (e << 10) | (frac as u16)
    } else if exp >= -25 {
        let shift = (-14 - exp) as u32;
        let full = mant | 0x80_0000;
        let keep_shift = 13 + shift;
        let round_bit = (full >> (keep_shift - 1)) & 1;
        let sticky = (full & ((1 << (keep_shift - 1)) - 1)) != 0;
        let mut frac = full >> keep_shift;
        if round_bit != 0 && (sticky || (frac & 1) != 0) {
            frac += 1;
        }
        ((sign as u16) << 15) | (frac as u16)
    } else {
        (sign as u16) << 15
    };
    let h_sign = ((f16_bits >> 15) & 1) as u32;
    let h_exp = ((f16_bits >> 10) & 0x1f) as u32;
    let h_mant = (f16_bits & 0x3ff) as u32;
    let out_bits = if h_exp == 0 {
        if h_mant == 0 {
            h_sign << 31
        } else {
            let mut m = h_mant;
            let mut e = 127 - 14;
            while (m & 0x400) == 0 {
                m <<= 1;
                e -= 1;
            }
            (h_sign << 31) | ((e as u32) << 23) | ((m & 0x3ff) << 13)
        }
    } else {
        (h_sign << 31) | ((h_exp + (127 - 15)) << 23) | (h_mant << 13)
    };
    f32::from_bits(out_bits)
}

#[cfg(all(target_arch = "aarch64", maple_nn_has_sme2))]
#[test]
fn kernel_fmopa_f16_sme2_exact_and_tails() {
    if !ffi::has_sme2_fmopa_f16() {
        eprintln!("SME2_F16F32=false; skipping SME2 FMOPA F16 execution checks");
        return;
    }
    let mut rng = Rng::new(0x5AE2_F160);
    eprintln!("SME2_F16F32=true");

    for &seq_len in &[1usize, 7, 15, 16, 17, 33, 128, 256] {
        for &(in_dim, out_dim, use_bias) in &[
            (32usize, 1usize, false),
            (32, 15, true),
            (64, 16, false),
            (96, 17, true),
            (64, 31, true),
            (128, 32, false),
            (96, 33, true),
            (64, 64, true),
            (800, 33, true),
            (800, 35, false),
        ] {
            if seq_len >= 128 && (out_dim < 33 || in_dim >= 800) {
                continue;
            }
            let act = rng.vec_f32(seq_len * in_dim, 1.2);
            let mut act_f16 = vec![0u16; seq_len.next_multiple_of(16) * in_dim];
            ffi::pack_act_f16_sme2(&mut act_f16, &act, seq_len, in_dim);

            let mut w_q4 = rng.mat_q4(out_dim, in_dim, 0.4);
            w_q4[4] = 0xF0;
            w_q4[5] = 0x0F;
            let mut w_q8 = rng.mat_q8(out_dim, in_dim, 0.4);
            w_q8[4] = (-128i8) as u8;
            w_q8[5] = 127;
            let bias = use_bias.then(|| rng.vec_f32(out_dim, 0.4));
            let shape = ffi::MatMulShape {
                seq_len,
                in_dim,
                out_dim,
            };
            let mut out4 = vec![0.0_f32; seq_len * out_dim];
            let mut out8 = vec![0.0_f32; seq_len * out_dim];
            ffi::q4_matmul_fmopa_f16_sme2(&mut out4, &act_f16, &w_q4, bias.as_deref(), shape);
            ffi::q8_matmul_fmopa_f16_sme2(&mut out8, &act_f16, &w_q8, bias.as_deref(), shape);

            // Compare against exact f64 accumulation of FP16-rounded inputs (verifies zero kernel bugs).
            let mut exp4_q = vec![0.0_f64; seq_len * out_dim];
            let mut exp8_q = vec![0.0_f64; seq_len * out_dim];
            let act_r: Vec<f64> = act.iter().map(|&v| f64::from(f32_round_f16(v))).collect();
            let blocks = in_dim / Q8_BLOCK_ELEMS;
            for o in 0..out_dim {
                let mut w4_r = vec![0.0_f64; in_dim];
                let mut w8_r = vec![0.0_f64; in_dim];
                for blk in 0..blocks {
                    let b4 = &w_q4[(o * blocks + blk) * Q4_BLOCK_BYTES..];
                    let sc4 = f32_round_f16(f32::from_le_bytes([b4[0], b4[1], b4[2], b4[3]]));
                    for i in 0..16 {
                        let lo = f32_round_f16(((b4[4 + i] & 0x0f) as i32 - 8) as f32);
                        let hi = f32_round_f16(((b4[4 + i] >> 4) as i32 - 8) as f32);
                        w4_r[blk * 32 + i] = f64::from(f32_round_f16(lo * sc4));
                        w4_r[blk * 32 + 16 + i] = f64::from(f32_round_f16(hi * sc4));
                    }
                    let b8 = &w_q8[(o * blocks + blk) * Q8_BLOCK_BYTES..];
                    let sc8 = f32_round_f16(f32::from_le_bytes([b8[0], b8[1], b8[2], b8[3]]));
                    for i in 0..32 {
                        let q = f32_round_f16((b8[4 + i] as i8) as f32);
                        w8_r[blk * 32 + i] = f64::from(f32_round_f16(q * sc8));
                    }
                }
                let b = bias.as_ref().map_or(0.0, |bs| f64::from(bs[o]));
                for t in 0..seq_len {
                    let a_row = &act_r[t * in_dim..(t + 1) * in_dim];
                    exp4_q[t * out_dim + o] =
                        a_row.iter().zip(&w4_r).map(|(&x, &y)| x * y).sum::<f64>() + b;
                    exp8_q[t * out_dim + o] =
                        a_row.iter().zip(&w8_r).map(|(&x, &y)| x * y).sum::<f64>() + b;
                }
            }
            let e4 = max_abs_diff(&out4, &exp4_q);
            let e8 = max_abs_diff(&out8, &exp8_q);
            assert!(
                e4 < 1e-4 && e8 < 1e-4,
                "fmopa_f16 exact ({seq_len}x{in_dim}x{out_dim} bias={use_bias}): e4={e4} e8={e8}"
            );
        }
    }

    // Multi-head attention SME2 F16F32 FMOPA vs FP32 NEON attn_f32.
    for &seq_len in &[1usize, 7, 15, 16, 17, 33, 63, 64, 65, 128, 256] {
        for &num_heads in &[1usize, 4, 12] {
            if seq_len >= 128 && num_heads != 12 {
                continue;
            }
            let hidden = num_heads * 64;
            let q = rng.vec_f32(seq_len * hidden, 1.0);
            let k = rng.vec_f32(seq_len * hidden, 1.0);
            let v = rng.vec_f32(seq_len * hidden, 1.0);
            let mut work = vec![0.0_f32; seq_len.next_multiple_of(16) * 96];
            let mut sc = vec![0.0_f32; seq_len];
            let mut out_f16 = vec![0.0_f32; seq_len * hidden];
            let mut out_ref = vec![0.0_f32; seq_len * hidden];
            let shape = ffi::AttnShape {
                seq_len,
                num_heads,
                head_dim: 64,
            };
            ffi::attn_fmopa_f16_sme2(&mut out_f16, &q, &k, &v, &mut work, &mut sc, shape);
            ffi::attn_f32(&mut out_ref, &q, &k, &v, &mut sc, shape);
            let d = out_f16
                .iter()
                .zip(&out_ref)
                .map(|(a, b)| (a - b).abs())
                .fold(0.0_f32, f32::max);
            assert!(
                d < 5e-3,
                "attn_fmopa_f16 seq={seq_len} heads={num_heads}: diff={d}"
            );
        }
    }

    // GELU SME2 32-wide Newton-Raphson vs reference gelu_f32 (tails & extremes).
    for &len in &[0usize, 1, 7, 15, 16, 17, 31, 32, 33, 63, 64, 129] {
        let mut a = rng.vec_f32(len, 12.0);
        if len >= 6 {
            a[0] = -100.0;
            a[1] = -20.0;
            a[2] = -0.0;
            a[3] = 0.0;
            a[4] = 20.0;
            a[5] = 100.0;
        }
        let mut b = a.clone();
        ffi::gelu_f32_sme2(&mut a);
        ffi::gelu_f32(&mut b);
        let d = a
            .iter()
            .zip(&b)
            .map(|(x, y)| (x - y).abs())
            .fold(0.0_f32, f32::max);
        assert!(d < 2e-6, "gelu_f32_sme2 len={len}: diff={d}");
    }

    // End-to-end synthetic RoBERTa SME2 F16F32 vs FMOPA_F32 & f64.
    for &(quant_type, name) in &[(QUANT_Q4_0_F32, "Q4_0"), (QUANT_Q8_0_F32, "Q8_0")] {
        let cfg = ModelConfig {
            vocab_size: 64,
            max_pos: 80,
            hidden_size: 64,
            num_layers: 2,
            num_heads: 4,
            intermediate_size: 128,
            num_labels: 2,
            padding_idx: 1,
            bos_id: 0,
            eos_id: 2,
            unk_id: 3,
            layer_norm_eps: 1e-5,
        };
        let (tok_blob, weights) = build_synthetic_model_with_quant(&cfg, 0xF16A_0000, quant_type);
        let bytes = if quant_type == QUANT_Q4_0_F32 {
            write_maplenn_q4(&cfg, &tok_blob, &weights).expect("write q4")
        } else {
            write_maplenn1(&cfg, &tok_blob, &weights).expect("write q8")
        };
        let model = MapleNnModel::from_bytes(&bytes).expect("parse synthetic");
        let tokens: Vec<u32> = (0..17).map(|i| (i * 5 + 1) as u32 % 64).collect();
        let mut sc = model.new_scratch(17);
        let r_f16 = model
            .classify_tokens_forced_fmopa_f16(&tokens, &mut sc, true, true)
            .expect("fmopa_f16 cls");
        let r_full = model
            .classify_tokens_forced_fmopa_f16(&tokens, &mut sc, true, false)
            .expect("fmopa_f16 full");
        let r_f32 = model
            .classify_tokens_forced_fmopa(&tokens, &mut sc, true, true)
            .expect("fmopa_f32 cls");
        let d_cls = r_f16
            .logits
            .iter()
            .zip(&r_full.logits)
            .map(|(a, b)| (a - b).abs())
            .fold(0.0_f32, f32::max);
        let d_f32 = r_f16
            .logits
            .iter()
            .zip(&r_f32.logits)
            .map(|(a, b)| (a - b).abs())
            .fold(0.0_f32, f32::max);
        let exp = ref_forward_f64(&cfg, &weights, &tokens, quant_type);
        let d_ref = max_abs_diff(&r_f16.logits, &exp);
        assert!(
            d_cls < 0.02 && d_f32 < 0.01 && d_ref < 0.02,
            "{name} fmopa_f16: d_cls={d_cls} d_f32={d_f32} d_ref={d_ref}"
        );
    }
}

#[test]
#[ignore = "set MAPLENN_BENCH_MODEL to benchmark a real .maplenn model file"]
fn bench_real_model_env() {
    let path = std::env::var("MAPLENN_BENCH_MODEL").expect("MAPLENN_BENCH_MODEL env var");
    let model = MapleNnModel::from_file(&path).expect("load model");
    for &seq_len in &[128usize, 256usize] {
        let tokens: Vec<u32> = (0..seq_len)
            .map(|i| match i {
                0 => model.config().bos_id,
                x if x + 1 == seq_len => model.config().eos_id,
                _ => 4 + ((i * 7) % 1000) as u32,
            })
            .collect();
        let mut fmopa_f32_ref = None;
        for &(label, mode) in &[
            ("SMMLA_CLS    ", 0u8),
            ("SME_SMOPA_CLS", 1u8),
            ("SME_FMOPA_CLS", 2u8),
            ("SME2_F16_CLS ", 3u8),
        ] {
            if mode == 1 && !ffi::has_sme() {
                continue;
            }
            if mode == 2 && !ffi::has_sme_fmopa() {
                continue;
            }
            if mode == 3 && !ffi::has_sme2_fmopa_f16() {
                continue;
            }
            let run_one = |sc: &mut crate::NnScratch| match mode {
                0 => model.classify_tokens_forced_sme(&tokens, sc, false, true),
                1 => model.classify_tokens_forced_sme(&tokens, sc, true, true),
                2 => model.classify_tokens_forced_fmopa(&tokens, sc, true, true),
                _ => model.classify_tokens_forced_fmopa_f16(&tokens, sc, true, true),
            };
            let mut sc = model.new_scratch(seq_len);
            let warm = run_one(&mut sc).expect("warmup");
            if mode == 2 {
                fmopa_f32_ref = Some(warm.clone());
            } else if mode == 3
                && let Some(ref ref_r) = fmopa_f32_ref
            {
                let d_logit = warm
                    .logits
                    .iter()
                    .zip(&ref_r.logits)
                    .map(|(a, b)| (a - b).abs())
                    .fold(0.0_f32, f32::max);
                let d_prob = (warm.prob_vuln - ref_r.prob_vuln).abs();
                eprintln!(
                    "PARITY seq={seq_len} SME2_F16 vs FMOPA_F32: max_logit_diff={d_logit:.6e} prob_vuln_diff={d_prob:.6e}"
                );
            }
            let mut samples = [0.0_f64; 9];
            for slot in &mut samples {
                let t0 = Instant::now();
                let r = run_one(&mut sc).expect("run");
                *slot = t0.elapsed().as_secs_f64() * 1000.0;
                assert_eq!(r, warm);
            }
            samples.sort_by(f64::total_cmp);
            let mut mt = Vec::new();
            for &threads in &[2usize, 4, 8, 12] {
                let iters = if threads <= 4 { 10usize } else { 8usize };
                let t_m = Instant::now();
                std::thread::scope(|s| {
                    for _ in 0..threads {
                        let m = &model;
                        let toks = &tokens;
                        let exp = &warm;
                        s.spawn(move || {
                            let mut lsc = m.new_scratch(seq_len);
                            for _ in 0..iters {
                                let r = match mode {
                                    0 => m.classify_tokens_forced_sme(toks, &mut lsc, false, true),
                                    1 => m.classify_tokens_forced_sme(toks, &mut lsc, true, true),
                                    2 => m.classify_tokens_forced_fmopa(toks, &mut lsc, true, true),
                                    _ => m.classify_tokens_forced_fmopa_f16(
                                        toks, &mut lsc, true, true,
                                    ),
                                }
                                .expect("thread");
                                assert_eq!(&r, exp);
                            }
                        });
                    }
                });
                let wall = t_m.elapsed().as_secs_f64() * 1000.0;
                mt.push(format!(
                    "{threads}t={:6.3}ms",
                    wall / (threads * iters) as f64
                ));
            }
            eprintln!(
                "REAL seq={seq_len} {label} 1t_med={:6.3}ms 1t_best={:6.3}ms {} logits={:?}",
                samples[4],
                samples[0],
                mt.join(" "),
                warm.logits
            );
        }
    }

    // Compare SDOT vs SMMLA latency for seq_len == 1 (pruned last-layer + classifier head).
    #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
    if ffi::has_i8mm() {
        let mut rng = Rng::new(0x1111_2222);
        for &(in_dim, out_dim, label) in &[
            (768usize, 768usize, "768x768 "),
            (768, 3072, "768x3072"),
            (3072, 768, "3072x768"),
        ] {
            let act = rng.vec_f32(in_dim, 1.0);
            let w_q4 = rng.mat_q4(out_dim, in_dim, 0.3);
            let bias = rng.vec_f32(out_dim, 0.1);
            let shape = ffi::MatMulShape {
                seq_len: 1,
                in_dim,
                out_dim,
            };
            let blocks = in_dim / Q8_BLOCK_ELEMS;
            let mut a_sd = vec![0u8; blocks * Q8_BLOCK_BYTES];
            let mut a_sm = vec![0u8; blocks * Q8_BLOCK_BYTES * 2];
            let mut out = vec![0.0_f32; out_dim];
            let iters = 200usize;
            let t_f32 = Instant::now();
            for _ in 0..iters {
                ffi::q4_matmul_f32(&mut out, &act, &w_q4, Some(&bias), 1, in_dim, out_dim);
            }
            let f32_us = t_f32.elapsed().as_secs_f64() * 1e6 / iters as f64;
            let t0 = Instant::now();
            for _ in 0..iters {
                ffi::quantize_act_q8(&mut a_sd, &act, 1, in_dim);
                ffi::q4_q8_matmul_f32(&mut out, &a_sd, &w_q4, Some(&bias), shape);
            }
            let sd_us = t0.elapsed().as_secs_f64() * 1e6 / iters as f64;
            let t1 = Instant::now();
            for _ in 0..iters {
                ffi::quantize_act_q8_i8mm(&mut a_sm, &act, 1, in_dim);
                ffi::q4_q8_matmul_smmla_f32(&mut out, &a_sm, &w_q4, Some(&bias), shape);
            }
            let sm_us = t1.elapsed().as_secs_f64() * 1e6 / iters as f64;
            eprintln!("SEQ1 Q4 {label}: F32={f32_us:6.1}us SDOT={sd_us:6.1}us SMMLA={sm_us:6.1}us");
        }
    }

    // Per-kernel SME2 F16F32 breakdown (3 full layers equivalent + attn + gelu + add_ln).
    #[cfg(all(target_arch = "aarch64", maple_nn_has_sme2))]
    if ffi::has_sme2_fmopa_f16() {
        let mut rng = Rng::new(0x5AE2_B8EA);
        for &seq in &[128usize, 256usize] {
            let h = 768usize;
            let inter = 3072usize;
            let act_h = rng.vec_f32(seq * h, 1.0);
            let act_i = rng.vec_f32(seq * inter, 1.0);
            let mut pk_h = vec![0u16; seq.next_multiple_of(16) * h];
            let mut pk_i = vec![0u16; seq.next_multiple_of(16) * inter];
            let w_hh = rng.mat_q4(h, h, 0.3);
            let w_hi = rng.mat_q4(inter, h, 0.3);
            let w_ih = rng.mat_q4(h, inter, 0.3);
            let b_h = rng.vec_f32(h, 0.1);
            let b_i = rng.vec_f32(inter, 0.1);
            let mut out_h = vec![0.0_f32; seq * h];
            let mut out_i = vec![0.0_f32; seq * inter];
            let mut res_h = rng.vec_f32(seq * h, 1.0);
            let mut work = vec![0.0_f32; seq.next_multiple_of(16) * 96];
            let mut sc = vec![0.0_f32; seq];
            let q = rng.vec_f32(seq * h, 1.0);
            let k = rng.vec_f32(seq * h, 1.0);
            let v = rng.vec_f32(seq * h, 1.0);
            let g = rng.vec_f32(h, 1.0);
            let bt = rng.vec_f32(h, 0.1);
            let iters = 30usize;
            let s_hh = ffi::MatMulShape {
                seq_len: seq,
                in_dim: h,
                out_dim: h,
            };
            let s_hi = ffi::MatMulShape {
                seq_len: seq,
                in_dim: h,
                out_dim: inter,
            };
            let s_ih = ffi::MatMulShape {
                seq_len: seq,
                in_dim: inter,
                out_dim: h,
            };
            let a_sh = ffi::AttnShape {
                seq_len: seq,
                num_heads: 12,
                head_dim: 64,
            };
            let t = Instant::now();
            for _ in 0..iters {
                ffi::pack_act_f16_sme2(&mut pk_h, &act_h, seq, h);
            }
            let tp_h = t.elapsed().as_secs_f64() * 1e3 / iters as f64;
            let t = Instant::now();
            for _ in 0..iters {
                ffi::pack_act_f16_sme2(&mut pk_i, &act_i, seq, inter);
            }
            let tp_i = t.elapsed().as_secs_f64() * 1e3 / iters as f64;
            let t = Instant::now();
            for _ in 0..iters {
                ffi::q4_matmul_fmopa_f16_sme2(&mut out_h, &pk_h, &w_hh, Some(&b_h), s_hh);
            }
            let t_hh = t.elapsed().as_secs_f64() * 1e3 / iters as f64;
            let t = Instant::now();
            for _ in 0..iters {
                ffi::q4_matmul_fmopa_f16_sme2(&mut out_i, &pk_h, &w_hi, Some(&b_i), s_hi);
            }
            let t_hi = t.elapsed().as_secs_f64() * 1e3 / iters as f64;
            let t = Instant::now();
            for _ in 0..iters {
                ffi::q4_matmul_fmopa_f16_sme2(&mut out_h, &pk_i, &w_ih, Some(&b_h), s_ih);
            }
            let t_ih = t.elapsed().as_secs_f64() * 1e3 / iters as f64;
            let t = Instant::now();
            for _ in 0..iters {
                ffi::attn_fmopa_f16_sme2(&mut out_h, &q, &k, &v, &mut work, &mut sc, a_sh);
            }
            let t_attn = t.elapsed().as_secs_f64() * 1e3 / iters as f64;
            let t = Instant::now();
            for _ in 0..iters {
                ffi::attn_fmopa_f32(&mut out_h, &q, &k, &v, &mut work, &mut sc, a_sh);
            }
            let t_attn32 = t.elapsed().as_secs_f64() * 1e3 / iters as f64;
            let t = Instant::now();
            for _ in 0..iters {
                ffi::gelu_f32(&mut out_i);
            }
            let t_gelu = t.elapsed().as_secs_f64() * 1e3 / iters as f64;
            let t = Instant::now();
            for _ in 0..iters {
                ffi::gelu_f32_sme2(&mut out_i);
            }
            let t_gelu16 = t.elapsed().as_secs_f64() * 1e3 / iters as f64;
            let t = Instant::now();
            for _ in 0..iters {
                ffi::add_layernorm_f32_in_place(&mut res_h, &out_h, &g, &bt, seq, h, 1e-5);
            }
            let t_ln = t.elapsed().as_secs_f64() * 1e3 / iters as f64;
            let sum3 = 9.0 * tp_h
                + 3.0 * tp_i
                + 12.0 * t_hh
                + 3.0 * t_hi
                + 3.0 * t_ih
                + 3.0 * t_attn
                + 3.0 * t_gelu16
                + 6.0 * t_ln;
            eprintln!(
                "SME2_BRK seq={seq} packH={tp_h:.4} packI={tp_i:.4} hh={t_hh:.4} hi={t_hi:.4} ih={t_ih:.4} attn16={t_attn:.4} attn32={t_attn32:.4} gelu={t_gelu:.4} gelu16={t_gelu16:.4} addln={t_ln:.4} | 3L_sum={sum3:.3}ms"
            );
        }
    }
}
