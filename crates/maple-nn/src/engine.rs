#![forbid(unsafe_code)]

use std::{fs, path::Path};

use crate::{
    ffi,
    format::{ModelConfig, ModelWeights, NnError, parse_maplenn1},
    tokenizer::BpeTokenizer,
};

#[derive(Debug, Clone, PartialEq)]
pub struct ClassificationResult {
    pub logits: Vec<f32>,
    pub prob_vuln: f32,
    pub label: usize,
}

impl ClassificationResult {
    /// Returns exact softmax probabilities across all output classes.
    ///
    /// For single-logit binary heads (`logits.len() == 1`), returns `[1.0 - p, p]`.
    pub fn class_probs(&self) -> Vec<f32> {
        if self.logits.is_empty() {
            return Vec::new();
        }
        if self.logits.len() == 1 {
            let p = 1.0 / (1.0 + (-self.logits[0]).exp());
            return vec![1.0 - p, p];
        }
        let max_l = self
            .logits
            .iter()
            .copied()
            .fold(f32::NEG_INFINITY, f32::max);
        let mut exps = Vec::with_capacity(self.logits.len());
        let mut sum = 0.0_f32;
        for &l in &self.logits {
            let e = (l - max_l).exp();
            exps.push(e);
            sum += e;
        }
        for p in &mut exps {
            *p /= sum;
        }
        exps
    }
}

#[derive(Debug, Clone)]
pub struct NnScratch {
    max_seq_len: usize,
    hidden: usize,
    intermediate: usize,
    num_labels: usize,
    x: Vec<f32>,
    q: Vec<f32>,
    k: Vec<f32>,
    v: Vec<f32>,
    attn_out: Vec<f32>,
    proj: Vec<f32>,
    ffn: Vec<f32>,
    scores: Vec<f32>,
    act_q8: Vec<u8>,
    act_fmopa: Vec<f32>,
    act_fmopa_f16: Vec<u16>,
    cls: Vec<f32>,
    logits: Vec<f32>,
}

impl NnScratch {
    pub fn new(config: &ModelConfig, max_seq_len: usize) -> Self {
        let cap = max_seq_len.min(config.max_seq_len());
        let h = config.hidden_size;
        let inter = config.intermediate_size;
        let act_q8_bytes = ffi::act_q8_buffer_bytes(cap, h.max(inter));
        let act_fmopa_len = ffi::act_fmopa_buffer_len(cap, h.max(inter));
        let act_fmopa_f16_len = ffi::act_fmopa_f16_buffer_len(cap, h.max(inter));
        Self {
            max_seq_len: cap,
            hidden: h,
            intermediate: inter,
            num_labels: config.num_labels,
            x: vec![0.0; cap * h],
            q: vec![0.0; cap * h],
            k: vec![0.0; cap * h],
            v: vec![0.0; cap * h],
            attn_out: vec![0.0; cap * h],
            proj: vec![0.0; cap * h],
            ffn: vec![0.0; cap * inter],
            scores: vec![0.0; cap],
            act_q8: vec![0u8; act_q8_bytes],
            act_fmopa: vec![0.0; act_fmopa_len],
            act_fmopa_f16: vec![0u16; act_fmopa_f16_len],
            cls: vec![0.0; h],
            logits: vec![0.0; config.num_labels],
        }
    }

    pub fn max_seq_len(&self) -> usize {
        self.max_seq_len
    }
}

#[derive(Debug, Clone)]
pub struct MapleNnModel {
    quant_type: u32,
    config: ModelConfig,
    tokenizer: BpeTokenizer,
    weights: ModelWeights,
}

impl MapleNnModel {
    pub fn from_file(path: impl AsRef<Path>) -> Result<Self, NnError> {
        let bytes = fs::read(path.as_ref()).map_err(|e| NnError::Io(e.to_string()))?;
        Self::from_bytes(&bytes)
    }

    pub fn from_bytes(bytes: &[u8]) -> Result<Self, NnError> {
        let parsed = parse_maplenn1(bytes)?;
        let tokenizer = BpeTokenizer::from_blob(&parsed.tokenizer, &parsed.config);
        Ok(Self {
            quant_type: parsed.quant_type,
            config: parsed.config,
            tokenizer,
            weights: parsed.weights,
        })
    }

    pub fn quant_type(&self) -> u32 {
        self.quant_type
    }

    pub fn config(&self) -> &ModelConfig {
        &self.config
    }

    pub fn tokenizer(&self) -> &BpeTokenizer {
        &self.tokenizer
    }

    pub fn new_scratch(&self, max_seq_len: usize) -> NnScratch {
        NnScratch::new(&self.config, max_seq_len)
    }

    pub fn classify_text(
        &self,
        text: &str,
        scratch: &mut NnScratch,
    ) -> Result<ClassificationResult, NnError> {
        let tokens = self.tokenizer.encode(text, scratch.max_seq_len);
        self.classify_tokens(&tokens, scratch)
    }

    pub fn classify_tokens(
        &self,
        token_ids: &[u32],
        scratch: &mut NnScratch,
    ) -> Result<ClassificationResult, NnError> {
        self.classify_tokens_with_dispatch(
            token_ids,
            scratch,
            ffi::QuantDispatch::new(self.quant_type),
            true,
        )
    }

    /// Runs classification using the high-concurrency CPU matmul backend (`SMMLA` / `AVX2`),
    /// avoiding shared-SME-cluster contention when many worker threads execute concurrently.
    pub fn classify_text_for_throughput(
        &self,
        text: &str,
        scratch: &mut NnScratch,
    ) -> Result<ClassificationResult, NnError> {
        let tokens = self.tokenizer.encode(text, scratch.max_seq_len);
        self.classify_tokens_for_throughput(&tokens, scratch)
    }

    /// Token-slice variant of [`Self::classify_text_for_throughput`].
    pub fn classify_tokens_for_throughput(
        &self,
        token_ids: &[u32],
        scratch: &mut NnScratch,
    ) -> Result<ClassificationResult, NnError> {
        self.classify_tokens_with_dispatch(
            token_ids,
            scratch,
            ffi::QuantDispatch::for_throughput(self.quant_type),
            true,
        )
    }

    #[cfg(test)]
    pub(crate) fn classify_tokens_forced_i8mm(
        &self,
        token_ids: &[u32],
        scratch: &mut NnScratch,
        use_i8mm: bool,
    ) -> Result<ClassificationResult, NnError> {
        self.classify_tokens_with_dispatch(
            token_ids,
            scratch,
            ffi::QuantDispatch::with_i8mm(self.quant_type, use_i8mm),
            true,
        )
    }

    #[cfg(test)]
    pub(crate) fn classify_tokens_forced_sme(
        &self,
        token_ids: &[u32],
        scratch: &mut NnScratch,
        use_sme: bool,
        prune_last_layer: bool,
    ) -> Result<ClassificationResult, NnError> {
        self.classify_tokens_with_dispatch(
            token_ids,
            scratch,
            ffi::QuantDispatch::with_sme(self.quant_type, use_sme),
            prune_last_layer,
        )
    }

    #[cfg(test)]
    pub(crate) fn classify_tokens_forced_fmopa(
        &self,
        token_ids: &[u32],
        scratch: &mut NnScratch,
        use_fmopa: bool,
        prune_last_layer: bool,
    ) -> Result<ClassificationResult, NnError> {
        self.classify_tokens_with_dispatch(
            token_ids,
            scratch,
            ffi::QuantDispatch::with_fmopa(self.quant_type, use_fmopa),
            prune_last_layer,
        )
    }

    #[cfg(test)]
    pub(crate) fn classify_tokens_forced_fmopa_f16(
        &self,
        token_ids: &[u32],
        scratch: &mut NnScratch,
        use_fmopa_f16: bool,
        prune_last_layer: bool,
    ) -> Result<ClassificationResult, NnError> {
        self.classify_tokens_with_dispatch(
            token_ids,
            scratch,
            ffi::QuantDispatch::with_fmopa_f16(self.quant_type, use_fmopa_f16),
            prune_last_layer,
        )
    }

    fn classify_tokens_with_dispatch(
        &self,
        token_ids: &[u32],
        scratch: &mut NnScratch,
        dispatch: ffi::QuantDispatch,
        prune_last_layer: bool,
    ) -> Result<ClassificationResult, NnError> {
        let seq_len = token_ids.len();
        if seq_len == 0 {
            return Err(NnError::InvalidInput("token_ids must not be empty".into()));
        }
        let cfg = &self.config;
        let h = cfg.hidden_size;
        let inter = cfg.intermediate_size;
        if scratch.hidden != h
            || scratch.intermediate != inter
            || scratch.num_labels != cfg.num_labels
        {
            return Err(NnError::InvalidInput(
                "scratch dimensions do not match model config".into(),
            ));
        }
        if seq_len > scratch.max_seq_len || seq_len > cfg.max_seq_len() {
            return Err(NnError::InvalidInput(format!(
                "seq_len ({seq_len}) exceeds capacity ({})",
                scratch.max_seq_len.min(cfg.max_seq_len())
            )));
        }
        for &tid in token_ids {
            if (tid as usize) >= cfg.vocab_size {
                return Err(NnError::InvalidInput(format!(
                    "token id {tid} >= vocab_size ({})",
                    cfg.vocab_size
                )));
            }
        }

        let seq_h = seq_len * h;
        let seq_inter = seq_len * inter;
        let w = &self.weights;

        let x = &mut scratch.x[..seq_h];
        let q = &mut scratch.q[..seq_h];
        let k = &mut scratch.k[..seq_h];
        let v = &mut scratch.v[..seq_h];
        let attn_out = &mut scratch.attn_out[..seq_h];
        let proj = &mut scratch.proj[..seq_h];
        let ffn = &mut scratch.ffn[..seq_inter];
        let scores = &mut scratch.scores[..seq_len];
        let act_q8 = &mut scratch.act_q8;
        let act_fmopa = &mut scratch.act_fmopa;
        let act_fmopa_f16 = &mut scratch.act_fmopa_f16;
        let use_fmopa_f16 = dispatch.use_fmopa_f16 && seq_len > 1;
        let use_fmopa = !use_fmopa_f16 && dispatch.use_fmopa && seq_len > 1;

        // Embedding lookup + LayerNorm (100% assembly).
        ffi::embed_lookup(
            x,
            &w.word_embeddings,
            &w.position_embeddings,
            &w.token_type_embeddings,
            token_ids,
            ffi::EmbedConfig {
                hidden: h,
                pad_idx: cfg.padding_idx,
                quant_type: dispatch.quant_type,
            },
        );
        ffi::layernorm_f32_in_place(x, &w.emb_ln_w, &w.emb_ln_b, seq_len, h, cfg.layer_norm_eps);

        let head_dim = cfg.head_dim();
        let hh = ffi::MatMulShape {
            seq_len,
            in_dim: h,
            out_dim: h,
        };
        let hi = ffi::MatMulShape {
            seq_len,
            in_dim: h,
            out_dim: inter,
        };
        let ih = ffi::MatMulShape {
            seq_len,
            in_dim: inter,
            out_dim: h,
        };
        let hh1 = ffi::MatMulShape {
            seq_len: 1,
            in_dim: h,
            out_dim: h,
        };
        let hi1 = ffi::MatMulShape {
            seq_len: 1,
            in_dim: h,
            out_dim: inter,
        };
        let ih1 = ffi::MatMulShape {
            seq_len: 1,
            in_dim: inter,
            out_dim: h,
        };
        let attn_shape = ffi::AttnShape {
            seq_len,
            num_heads: cfg.num_heads,
            head_dim,
        };
        let last_idx = w.layers.len().saturating_sub(1);
        for (layer_idx, layer) in w.layers.iter().enumerate() {
            if prune_last_layer && layer_idx == last_idx {
                // Final layer: classifier head only reads token 0 ([CLS]).
                // Compute full K/V for attention context, then prune Q, attention,
                // Wo, AddLN, FF1, GELU, FF2, and AddLN to row 0 only.
                if use_fmopa_f16 {
                    ffi::prepare_act_fmopa_f16(act_fmopa_f16, x, seq_len, h);
                    ffi::quant_matmul_fmopa_f16(
                        k,
                        act_fmopa_f16,
                        &layer.wk,
                        Some(&layer.bk),
                        hh,
                        dispatch.quant_type,
                    );
                    ffi::quant_matmul_fmopa_f16(
                        v,
                        act_fmopa_f16,
                        &layer.wv,
                        Some(&layer.bv),
                        hh,
                        dispatch.quant_type,
                    );
                } else if use_fmopa {
                    ffi::prepare_act_fmopa(act_fmopa, x, seq_len, h);
                    ffi::quant_matmul_fmopa_f32(
                        k,
                        act_fmopa,
                        &layer.wk,
                        Some(&layer.bk),
                        hh,
                        dispatch.quant_type,
                    );
                    ffi::quant_matmul_fmopa_f32(
                        v,
                        act_fmopa,
                        &layer.wv,
                        Some(&layer.bv),
                        hh,
                        dispatch.quant_type,
                    );
                } else {
                    ffi::prepare_act(act_q8, x, seq_len, h, dispatch);
                    ffi::quant_matmul_prepared_f32(
                        k,
                        x,
                        act_q8,
                        &layer.wk,
                        Some(&layer.bk),
                        hh,
                        dispatch,
                    );
                    ffi::quant_matmul_prepared_f32(
                        v,
                        x,
                        act_q8,
                        &layer.wv,
                        Some(&layer.bv),
                        hh,
                        dispatch,
                    );
                }
                ffi::quant_linear_f32(
                    &mut q[..h],
                    &x[..h],
                    act_q8,
                    &layer.wq,
                    Some(&layer.bq),
                    hh1,
                    dispatch,
                );
                ffi::attn_cls_f32(&mut attn_out[..h], &q[..h], k, v, scores, attn_shape);
                ffi::quant_linear_f32(
                    &mut proj[..h],
                    &attn_out[..h],
                    act_q8,
                    &layer.wo,
                    Some(&layer.bo),
                    hh1,
                    dispatch,
                );
                ffi::add_layernorm_f32_in_place(
                    &mut x[..h],
                    &proj[..h],
                    &layer.attn_ln_w,
                    &layer.attn_ln_b,
                    1,
                    h,
                    cfg.layer_norm_eps,
                );
                ffi::quant_linear_f32(
                    &mut ffn[..inter],
                    &x[..h],
                    act_q8,
                    &layer.ff1_w,
                    Some(&layer.ff1_b),
                    hi1,
                    dispatch,
                );
                ffi::gelu_f32(&mut ffn[..inter]);
                ffi::quant_linear_f32(
                    &mut proj[..h],
                    &ffn[..inter],
                    act_q8,
                    &layer.ff2_w,
                    Some(&layer.ff2_b),
                    ih1,
                    dispatch,
                );
                ffi::add_layernorm_f32_in_place(
                    &mut x[..h],
                    &proj[..h],
                    &layer.ff_ln_w,
                    &layer.ff_ln_b,
                    1,
                    h,
                    cfg.layer_norm_eps,
                );
                break;
            }

            // Self-attention Q, K, V projections (pack shared input x once).
            if use_fmopa_f16 {
                ffi::prepare_act_fmopa_f16(act_fmopa_f16, x, seq_len, h);
                ffi::quant_matmul_fmopa_f16(
                    q,
                    act_fmopa_f16,
                    &layer.wq,
                    Some(&layer.bq),
                    hh,
                    dispatch.quant_type,
                );
                ffi::quant_matmul_fmopa_f16(
                    k,
                    act_fmopa_f16,
                    &layer.wk,
                    Some(&layer.bk),
                    hh,
                    dispatch.quant_type,
                );
                ffi::quant_matmul_fmopa_f16(
                    v,
                    act_fmopa_f16,
                    &layer.wv,
                    Some(&layer.bv),
                    hh,
                    dispatch.quant_type,
                );
            } else if use_fmopa {
                ffi::prepare_act_fmopa(act_fmopa, x, seq_len, h);
                ffi::quant_matmul_fmopa_f32(
                    q,
                    act_fmopa,
                    &layer.wq,
                    Some(&layer.bq),
                    hh,
                    dispatch.quant_type,
                );
                ffi::quant_matmul_fmopa_f32(
                    k,
                    act_fmopa,
                    &layer.wk,
                    Some(&layer.bk),
                    hh,
                    dispatch.quant_type,
                );
                ffi::quant_matmul_fmopa_f32(
                    v,
                    act_fmopa,
                    &layer.wv,
                    Some(&layer.bv),
                    hh,
                    dispatch.quant_type,
                );
            } else {
                ffi::prepare_act(act_q8, x, seq_len, h, dispatch);
                ffi::quant_matmul_prepared_f32(
                    q,
                    x,
                    act_q8,
                    &layer.wq,
                    Some(&layer.bq),
                    hh,
                    dispatch,
                );
                ffi::quant_matmul_prepared_f32(
                    k,
                    x,
                    act_q8,
                    &layer.wk,
                    Some(&layer.bk),
                    hh,
                    dispatch,
                );
                ffi::quant_matmul_prepared_f32(
                    v,
                    x,
                    act_q8,
                    &layer.wv,
                    Some(&layer.bv),
                    hh,
                    dispatch,
                );
            }

            // Multi-head scaled dot-product attention.
            if use_fmopa_f16 {
                ffi::attn_fmopa_f16_sme2(attn_out, q, k, v, act_fmopa, scores, attn_shape);
            } else if use_fmopa {
                ffi::attn_fmopa_f32(attn_out, q, k, v, act_fmopa, scores, attn_shape);
            } else {
                ffi::attn_f32(attn_out, q, k, v, scores, attn_shape);
            }

            // Attention output projection + fused residual + LayerNorm.
            if use_fmopa_f16 {
                ffi::prepare_act_fmopa_f16(act_fmopa_f16, attn_out, seq_len, h);
                ffi::quant_matmul_fmopa_f16(
                    proj,
                    act_fmopa_f16,
                    &layer.wo,
                    Some(&layer.bo),
                    hh,
                    dispatch.quant_type,
                );
            } else if use_fmopa {
                ffi::prepare_act_fmopa(act_fmopa, attn_out, seq_len, h);
                ffi::quant_matmul_fmopa_f32(
                    proj,
                    act_fmopa,
                    &layer.wo,
                    Some(&layer.bo),
                    hh,
                    dispatch.quant_type,
                );
            } else {
                ffi::quant_linear_f32(
                    proj,
                    attn_out,
                    act_q8,
                    &layer.wo,
                    Some(&layer.bo),
                    hh,
                    dispatch,
                );
            }
            ffi::add_layernorm_f32_in_place(
                x,
                proj,
                &layer.attn_ln_w,
                &layer.attn_ln_b,
                seq_len,
                h,
                cfg.layer_norm_eps,
            );

            // Feed-forward network (GELU) + fused residual + LayerNorm.
            if use_fmopa_f16 {
                ffi::prepare_act_fmopa_f16(act_fmopa_f16, x, seq_len, h);
                ffi::quant_matmul_fmopa_f16(
                    ffn,
                    act_fmopa_f16,
                    &layer.ff1_w,
                    Some(&layer.ff1_b),
                    hi,
                    dispatch.quant_type,
                );
            } else if use_fmopa {
                ffi::prepare_act_fmopa(act_fmopa, x, seq_len, h);
                ffi::quant_matmul_fmopa_f32(
                    ffn,
                    act_fmopa,
                    &layer.ff1_w,
                    Some(&layer.ff1_b),
                    hi,
                    dispatch.quant_type,
                );
            } else {
                ffi::quant_linear_f32(
                    ffn,
                    x,
                    act_q8,
                    &layer.ff1_w,
                    Some(&layer.ff1_b),
                    hi,
                    dispatch,
                );
            }
            if use_fmopa_f16 {
                ffi::gelu_f32_sme2(ffn);
            } else {
                ffi::gelu_f32(ffn);
            }
            if use_fmopa_f16 {
                ffi::prepare_act_fmopa_f16(act_fmopa_f16, ffn, seq_len, inter);
                ffi::quant_matmul_fmopa_f16(
                    proj,
                    act_fmopa_f16,
                    &layer.ff2_w,
                    Some(&layer.ff2_b),
                    ih,
                    dispatch.quant_type,
                );
            } else if use_fmopa {
                ffi::prepare_act_fmopa(act_fmopa, ffn, seq_len, inter);
                ffi::quant_matmul_fmopa_f32(
                    proj,
                    act_fmopa,
                    &layer.ff2_w,
                    Some(&layer.ff2_b),
                    ih,
                    dispatch.quant_type,
                );
            } else {
                ffi::quant_linear_f32(
                    proj,
                    ffn,
                    act_q8,
                    &layer.ff2_w,
                    Some(&layer.ff2_b),
                    ih,
                    dispatch,
                );
            }
            ffi::add_layernorm_f32_in_place(
                x,
                proj,
                &layer.ff_ln_w,
                &layer.ff_ln_b,
                seq_len,
                h,
                cfg.layer_norm_eps,
            );
        }

        // RoBERTa classification head on [CLS] token (row 0).
        ffi::quant_linear_f32(
            &mut scratch.cls,
            &x[..h],
            act_q8,
            &w.cls_dense_w,
            Some(&w.cls_dense_b),
            ffi::MatMulShape {
                seq_len: 1,
                in_dim: h,
                out_dim: h,
            },
            dispatch,
        );
        ffi::tanh_f32(&mut scratch.cls);
        ffi::matvec_f32(
            &mut scratch.logits,
            &scratch.cls,
            &w.cls_out_w,
            Some(&w.cls_out_b),
            h,
            cfg.num_labels,
        );

        let logits = scratch.logits.clone();
        let (prob_vuln, label) = summarize_logits(&logits);
        Ok(ClassificationResult {
            logits,
            prob_vuln,
            label,
        })
    }
}

pub(crate) fn summarize_logits(logits: &[f32]) -> (f32, usize) {
    if logits.is_empty() {
        return (0.0, 0);
    }
    if logits.len() == 1 {
        let l = logits[0];
        let p = 1.0 / (1.0 + (-l).exp());
        let label = usize::from(p >= 0.5);
        return (p, label);
    }
    let mut max_l = f32::NEG_INFINITY;
    let mut best_idx = 0;
    for (idx, &l) in logits.iter().enumerate() {
        if l > max_l {
            max_l = l;
            best_idx = idx;
        }
    }
    let mut sum = 0.0_f32;
    let mut p0_num = 0.0_f32;
    let mut p1_num = 0.0_f32;
    for (idx, &l) in logits.iter().enumerate() {
        let e = (l - max_l).exp();
        sum += e;
        if idx == 0 {
            p0_num = e;
        } else if idx == 1 {
            p1_num = e;
        }
    }
    let prob_vuln = if logits.len() > 2 {
        (1.0 - (p0_num / sum)).clamp(0.0, 1.0)
    } else {
        p1_num / sum
    };
    (prob_vuln, best_idx)
}
