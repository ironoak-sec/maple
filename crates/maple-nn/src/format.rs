#![forbid(unsafe_code)]

use std::fmt;

pub const MAGIC: &[u8; 8] = b"MAPLENN1";
pub const MAGIC_V2: &[u8; 8] = b"MAPLENN2";
pub const FORMAT_VERSION: u32 = 1;
pub const FORMAT_VERSION_V2: u32 = 2;
pub const QUANT_Q8_0_F32: u32 = 1;
pub const QUANT_Q4_0_F32: u32 = 2;
pub const HEADER_BYTES: usize = 64;
pub const Q8_BLOCK_ELEMS: usize = 32;
pub const Q8_BLOCK_BYTES: usize = 36;
pub const Q4_BLOCK_ELEMS: usize = 32;
pub const Q4_BLOCK_BYTES: usize = 20;
const ALIGN_BYTES: usize = 16;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum NnError {
    Io(String),
    InvalidFormat(String),
    InvalidInput(String),
}

impl fmt::Display for NnError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Io(msg) => write!(f, "I/O error: {msg}"),
            Self::InvalidFormat(msg) => write!(f, "invalid MAPLENN1 format: {msg}"),
            Self::InvalidInput(msg) => write!(f, "invalid inference input: {msg}"),
        }
    }
}

impl std::error::Error for NnError {}

#[derive(Debug, Clone, Copy, PartialEq)]
pub struct ModelConfig {
    pub vocab_size: usize,
    pub max_pos: usize,
    pub hidden_size: usize,
    pub num_layers: usize,
    pub num_heads: usize,
    pub intermediate_size: usize,
    pub num_labels: usize,
    pub padding_idx: u32,
    pub bos_id: u32,
    pub eos_id: u32,
    pub unk_id: u32,
    pub layer_norm_eps: f32,
}

impl ModelConfig {
    pub fn head_dim(&self) -> usize {
        self.hidden_size / self.num_heads
    }

    pub fn max_seq_len(&self) -> usize {
        self.max_pos.saturating_sub(self.padding_idx as usize + 1)
    }

    pub fn validate(&self) -> Result<(), NnError> {
        if self.vocab_size == 0 {
            return Err(err_fmt("vocab_size must be > 0"));
        }
        if self.hidden_size == 0 || !self.hidden_size.is_multiple_of(Q8_BLOCK_ELEMS) {
            return Err(err_fmt("hidden_size must be a positive multiple of 32"));
        }
        if self.num_heads == 0 || !self.hidden_size.is_multiple_of(self.num_heads) {
            return Err(err_fmt("num_heads must be > 0 and divide hidden_size"));
        }
        if self.intermediate_size == 0 || !self.intermediate_size.is_multiple_of(Q8_BLOCK_ELEMS) {
            return Err(err_fmt(
                "intermediate_size must be a positive multiple of 32",
            ));
        }
        if self.num_labels == 0 {
            return Err(err_fmt("num_labels must be > 0"));
        }
        let pad_plus_one = (self.padding_idx as usize)
            .checked_add(1)
            .ok_or_else(|| err_fmt("padding_idx overflow"))?;
        if pad_plus_one >= self.max_pos {
            return Err(err_fmt("max_pos must exceed padding_idx + 1"));
        }
        for (name, id) in [
            ("padding_idx", self.padding_idx),
            ("bos_id", self.bos_id),
            ("eos_id", self.eos_id),
            ("unk_id", self.unk_id),
        ] {
            if (id as usize) >= self.vocab_size {
                return Err(err_fmt(format!("{name} ({id}) >= vocab_size")));
            }
        }
        if !self.layer_norm_eps.is_finite() || self.layer_norm_eps <= 0.0 {
            return Err(err_fmt("layer_norm_eps must be finite and > 0"));
        }
        Ok(())
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TokenizerBlob {
    pub vocab: Vec<String>,
    pub merges: Vec<(String, String)>,
}

#[derive(Debug, Clone)]
pub struct LayerWeights {
    pub wq: Vec<u8>,
    pub bq: Vec<f32>,
    pub wk: Vec<u8>,
    pub bk: Vec<f32>,
    pub wv: Vec<u8>,
    pub bv: Vec<f32>,
    pub wo: Vec<u8>,
    pub bo: Vec<f32>,
    pub attn_ln_w: Vec<f32>,
    pub attn_ln_b: Vec<f32>,
    pub ff1_w: Vec<u8>,
    pub ff1_b: Vec<f32>,
    pub ff2_w: Vec<u8>,
    pub ff2_b: Vec<f32>,
    pub ff_ln_w: Vec<f32>,
    pub ff_ln_b: Vec<f32>,
}

#[derive(Debug, Clone)]
pub struct ModelWeights {
    pub word_embeddings: Vec<u8>,
    pub position_embeddings: Vec<f32>,
    pub token_type_embeddings: Vec<f32>,
    pub emb_ln_w: Vec<f32>,
    pub emb_ln_b: Vec<f32>,
    pub layers: Vec<LayerWeights>,
    pub cls_dense_w: Vec<u8>,
    pub cls_dense_b: Vec<f32>,
    pub cls_out_w: Vec<f32>,
    pub cls_out_b: Vec<f32>,
}

#[derive(Debug, Clone)]
pub struct ParsedModel {
    pub quant_type: u32,
    pub config: ModelConfig,
    pub tokenizer: TokenizerBlob,
    pub weights: ModelWeights,
}

pub fn q8_matrix_bytes(rows: usize, cols: usize) -> Result<usize, NnError> {
    if !cols.is_multiple_of(Q8_BLOCK_ELEMS) {
        return Err(err_fmt(format!("Q8 cols ({cols}) not multiple of 32")));
    }
    let blocks_per_row = cols / Q8_BLOCK_ELEMS;
    rows.checked_mul(blocks_per_row)
        .and_then(|n| n.checked_mul(Q8_BLOCK_BYTES))
        .ok_or_else(|| err_fmt("Q8 tensor size overflow"))
}

pub fn q4_matrix_bytes(rows: usize, cols: usize) -> Result<usize, NnError> {
    if !cols.is_multiple_of(Q4_BLOCK_ELEMS) {
        return Err(err_fmt(format!("Q4 cols ({cols}) not multiple of 32")));
    }
    let blocks_per_row = cols / Q4_BLOCK_ELEMS;
    rows.checked_mul(blocks_per_row)
        .and_then(|n| n.checked_mul(Q4_BLOCK_BYTES))
        .ok_or_else(|| err_fmt("Q4 tensor size overflow"))
}

pub fn quant_matrix_bytes(quant_type: u32, rows: usize, cols: usize) -> Result<usize, NnError> {
    match quant_type {
        QUANT_Q8_0_F32 => q8_matrix_bytes(rows, cols),
        QUANT_Q4_0_F32 => q4_matrix_bytes(rows, cols),
        _ => Err(err_fmt(format!("unsupported quant_type {quant_type}"))),
    }
}

fn align_up_16(offset: usize) -> Result<usize, NnError> {
    offset
        .checked_add(ALIGN_BYTES - 1)
        .map(|v| v & !(ALIGN_BYTES - 1))
        .ok_or_else(|| err_fmt("alignment offset overflow"))
}

fn err_fmt(msg: impl Into<String>) -> NnError {
    NnError::InvalidFormat(msg.into())
}

fn add_aligned_tensor(offset: usize, byte_len: usize) -> Result<usize, NnError> {
    align_up_16(offset)?
        .checked_add(byte_len)
        .ok_or_else(|| err_fmt("tensor end offset overflow"))
}

fn compute_weights_end_offset(
    start: usize,
    cfg: &ModelConfig,
    quant_type: u32,
) -> Result<usize, NnError> {
    let h = cfg.hidden_size;
    let inter = cfg.intermediate_size;
    let f32_len = |elems: usize| -> Result<usize, NnError> {
        elems
            .checked_mul(4)
            .ok_or_else(|| err_fmt("F32 tensor size overflow"))
    };
    let mut off = start;
    off = add_aligned_tensor(off, quant_matrix_bytes(quant_type, cfg.vocab_size, h)?)?;
    off = add_aligned_tensor(
        off,
        f32_len(
            cfg.max_pos
                .checked_mul(h)
                .ok_or_else(|| err_fmt("position_embeddings size overflow"))?,
        )?,
    )?;
    off = add_aligned_tensor(off, f32_len(h)?)?;
    off = add_aligned_tensor(off, f32_len(h)?)?;
    off = add_aligned_tensor(off, f32_len(h)?)?;

    let mut layer_stride = 0usize;
    for _ in 0..4 {
        layer_stride = align_up_16(add_aligned_tensor(
            layer_stride,
            quant_matrix_bytes(quant_type, h, h)?,
        )?)?;
        layer_stride = align_up_16(add_aligned_tensor(layer_stride, f32_len(h)?)?)?;
    }
    layer_stride = align_up_16(add_aligned_tensor(layer_stride, f32_len(h)?)?)?;
    layer_stride = align_up_16(add_aligned_tensor(layer_stride, f32_len(h)?)?)?;
    layer_stride = align_up_16(add_aligned_tensor(
        layer_stride,
        quant_matrix_bytes(quant_type, inter, h)?,
    )?)?;
    layer_stride = align_up_16(add_aligned_tensor(layer_stride, f32_len(inter)?)?)?;
    layer_stride = align_up_16(add_aligned_tensor(
        layer_stride,
        quant_matrix_bytes(quant_type, h, inter)?,
    )?)?;
    layer_stride = align_up_16(add_aligned_tensor(layer_stride, f32_len(h)?)?)?;
    layer_stride = align_up_16(add_aligned_tensor(layer_stride, f32_len(h)?)?)?;
    layer_stride = align_up_16(add_aligned_tensor(layer_stride, f32_len(h)?)?)?;

    let all_layers_bytes = cfg
        .num_layers
        .checked_mul(layer_stride)
        .ok_or_else(|| err_fmt("layers total byte size overflow"))?;
    off = align_up_16(off)?
        .checked_add(all_layers_bytes)
        .ok_or_else(|| err_fmt("layers end offset overflow"))?;

    off = add_aligned_tensor(off, quant_matrix_bytes(quant_type, h, h)?)?;
    off = add_aligned_tensor(off, f32_len(h)?)?;
    off = add_aligned_tensor(
        off,
        f32_len(
            cfg.num_labels
                .checked_mul(h)
                .ok_or_else(|| err_fmt("cls_out_w size overflow"))?,
        )?,
    )?;
    off = add_aligned_tensor(off, f32_len(cfg.num_labels)?)?;
    Ok(off)
}

struct Reader<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> Reader<'a> {
    fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, pos: 0 }
    }

    fn take(&mut self, len: usize) -> Result<&'a [u8], NnError> {
        let end = self
            .pos
            .checked_add(len)
            .ok_or_else(|| err_fmt("offset overflow"))?;
        if end > self.bytes.len() {
            return Err(err_fmt(format!(
                "unexpected EOF at offset {} (need {len} bytes, have {})",
                self.pos,
                self.bytes.len().saturating_sub(self.pos)
            )));
        }
        let slice = &self.bytes[self.pos..end];
        self.pos = end;
        Ok(slice)
    }

    fn read_u16(&mut self) -> Result<u16, NnError> {
        let b = self.take(2)?;
        Ok(u16::from_le_bytes([b[0], b[1]]))
    }

    fn read_u32(&mut self) -> Result<u32, NnError> {
        let b = self.take(4)?;
        Ok(u32::from_le_bytes([b[0], b[1], b[2], b[3]]))
    }

    fn read_f32(&mut self) -> Result<f32, NnError> {
        let b = self.take(4)?;
        Ok(f32::from_le_bytes([b[0], b[1], b[2], b[3]]))
    }

    fn align_16(&mut self) -> Result<(), NnError> {
        let aligned = align_up_16(self.pos)?;
        if aligned > self.bytes.len() {
            return Err(err_fmt(format!(
                "unexpected EOF while aligning to 16 bytes at offset {}",
                self.pos
            )));
        }
        self.pos = aligned;
        Ok(())
    }

    fn read_quant(
        &mut self,
        quant_type: u32,
        rows: usize,
        cols: usize,
    ) -> Result<Vec<u8>, NnError> {
        self.align_16()?;
        let len = quant_matrix_bytes(quant_type, rows, cols)?;
        Ok(self.take(len)?.to_vec())
    }

    fn read_f32_vec(&mut self, elems: usize) -> Result<Vec<f32>, NnError> {
        self.align_16()?;
        let byte_len = elems
            .checked_mul(4)
            .ok_or_else(|| err_fmt("F32 tensor size overflow"))?;
        let raw = self.take(byte_len)?;
        let mut out = Vec::with_capacity(elems);
        for chunk in raw.chunks_exact(4) {
            out.push(f32::from_le_bytes([chunk[0], chunk[1], chunk[2], chunk[3]]));
        }
        Ok(out)
    }

    fn read_utf8_string(&mut self, len: usize) -> Result<String, NnError> {
        let raw = self.take(len)?;
        std::str::from_utf8(raw)
            .map(str::to_owned)
            .map_err(|_| err_fmt("invalid UTF-8 in tokenizer blob"))
    }
}

pub fn parse_maplenn1(bytes: &[u8]) -> Result<ParsedModel, NnError> {
    if bytes.len() < HEADER_BYTES {
        return Err(err_fmt("file shorter than 64-byte header"));
    }
    let mut r = Reader::new(bytes);
    let magic = r.take(8)?;
    let is_v2 = if magic == MAGIC {
        false
    } else if magic == MAGIC_V2 {
        true
    } else {
        return Err(err_fmt("bad magic (expected MAPLENN1 or MAPLENN2)"));
    };
    let version = r.read_u32()?;
    let version_ok = if is_v2 {
        version == FORMAT_VERSION || version == FORMAT_VERSION_V2
    } else {
        version == FORMAT_VERSION
    };
    if !version_ok {
        return Err(err_fmt(format!("unsupported version {version}")));
    }
    let quant_type = r.read_u32()?;
    if quant_type != QUANT_Q8_0_F32 && quant_type != QUANT_Q4_0_F32 {
        return Err(err_fmt(format!("unsupported quant_type {quant_type}")));
    }

    let config = ModelConfig {
        vocab_size: r.read_u32()? as usize,
        max_pos: r.read_u32()? as usize,
        hidden_size: r.read_u32()? as usize,
        num_layers: r.read_u32()? as usize,
        num_heads: r.read_u32()? as usize,
        intermediate_size: r.read_u32()? as usize,
        num_labels: r.read_u32()? as usize,
        padding_idx: r.read_u32()?,
        bos_id: r.read_u32()?,
        eos_id: r.read_u32()?,
        unk_id: r.read_u32()?,
        layer_norm_eps: r.read_f32()?,
    };
    config.validate()?;

    let blob_len = r.read_u32()? as usize;
    let blob_bytes = r.take(blob_len)?;
    let tokenizer = parse_tokenizer_blob(blob_bytes)?;

    let h = config.hidden_size;
    let inter = config.intermediate_size;
    let total_needed = compute_weights_end_offset(r.pos, &config, quant_type)?;
    if total_needed > bytes.len() {
        return Err(err_fmt(format!(
            "file truncated: need at least {total_needed} bytes, have {}",
            bytes.len()
        )));
    }

    let word_embeddings = r.read_quant(quant_type, config.vocab_size, h)?;
    let position_embeddings = r.read_f32_vec(
        config
            .max_pos
            .checked_mul(h)
            .ok_or_else(|| err_fmt("position_embeddings size overflow"))?,
    )?;
    let token_type_embeddings = r.read_f32_vec(h)?;
    let emb_ln_w = r.read_f32_vec(h)?;
    let emb_ln_b = r.read_f32_vec(h)?;

    let mut layers = Vec::with_capacity(config.num_layers);
    for _ in 0..config.num_layers {
        let wq = r.read_quant(quant_type, h, h)?;
        let bq = r.read_f32_vec(h)?;
        let wk = r.read_quant(quant_type, h, h)?;
        let bk = r.read_f32_vec(h)?;
        let wv = r.read_quant(quant_type, h, h)?;
        let bv = r.read_f32_vec(h)?;
        let wo = r.read_quant(quant_type, h, h)?;
        let bo = r.read_f32_vec(h)?;
        let attn_ln_w = r.read_f32_vec(h)?;
        let attn_ln_b = r.read_f32_vec(h)?;
        let ff1_w = r.read_quant(quant_type, inter, h)?;
        let ff1_b = r.read_f32_vec(inter)?;
        let ff2_w = r.read_quant(quant_type, h, inter)?;
        let ff2_b = r.read_f32_vec(h)?;
        let ff_ln_w = r.read_f32_vec(h)?;
        let ff_ln_b = r.read_f32_vec(h)?;
        layers.push(LayerWeights {
            wq,
            bq,
            wk,
            bk,
            wv,
            bv,
            wo,
            bo,
            attn_ln_w,
            attn_ln_b,
            ff1_w,
            ff1_b,
            ff2_w,
            ff2_b,
            ff_ln_w,
            ff_ln_b,
        });
    }

    let cls_dense_w = r.read_quant(quant_type, h, h)?;
    let cls_dense_b = r.read_f32_vec(h)?;
    let cls_out_w = r.read_f32_vec(
        config
            .num_labels
            .checked_mul(h)
            .ok_or_else(|| err_fmt("cls_out_w size overflow"))?,
    )?;
    let cls_out_b = r.read_f32_vec(config.num_labels)?;

    let weights = ModelWeights {
        word_embeddings,
        position_embeddings,
        token_type_embeddings,
        emb_ln_w,
        emb_ln_b,
        layers,
        cls_dense_w,
        cls_dense_b,
        cls_out_w,
        cls_out_b,
    };

    Ok(ParsedModel {
        quant_type,
        config,
        tokenizer,
        weights,
    })
}

fn parse_tokenizer_blob(blob: &[u8]) -> Result<TokenizerBlob, NnError> {
    let mut r = Reader::new(blob);
    let num_vocab = r.read_u32()? as usize;
    let mut vocab = Vec::with_capacity(num_vocab.min(blob.len()));
    for _ in 0..num_vocab {
        let len = r.read_u16()? as usize;
        vocab.push(r.read_utf8_string(len)?);
    }
    let num_merges = r.read_u32()? as usize;
    let mut merges = Vec::with_capacity(num_merges.min(blob.len()));
    for _ in 0..num_merges {
        let a_len = r.read_u16()? as usize;
        let a = r.read_utf8_string(a_len)?;
        let b_len = r.read_u16()? as usize;
        let b = r.read_utf8_string(b_len)?;
        merges.push((a, b));
    }
    if r.pos != blob.len() {
        return Err(err_fmt(format!(
            "tokenizer blob trailing bytes: consumed {} of {}",
            r.pos,
            blob.len()
        )));
    }
    Ok(TokenizerBlob { vocab, merges })
}

fn push_pad_16(out: &mut Vec<u8>) {
    let rem = out.len() % ALIGN_BYTES;
    if rem != 0 {
        out.resize(out.len() + (ALIGN_BYTES - rem), 0);
    }
}

fn write_quant(
    out: &mut Vec<u8>,
    quant_type: u32,
    data: &[u8],
    rows: usize,
    cols: usize,
) -> Result<(), NnError> {
    let expected = quant_matrix_bytes(quant_type, rows, cols)?;
    if data.len() != expected {
        return Err(err_fmt(format!(
            "quant tensor (type={quant_type}) byte length {} != expected {expected}",
            data.len()
        )));
    }
    push_pad_16(out);
    out.extend_from_slice(data);
    Ok(())
}

fn write_f32_slice(out: &mut Vec<u8>, data: &[f32], expected: usize) -> Result<(), NnError> {
    if data.len() != expected {
        return Err(err_fmt(format!(
            "F32 tensor len {} != expected {expected}",
            data.len()
        )));
    }
    push_pad_16(out);
    out.reserve(data.len() * 4);
    for &v in data {
        out.extend_from_slice(&v.to_le_bytes());
    }
    Ok(())
}

fn encode_tokenizer_blob(tok: &TokenizerBlob) -> Result<Vec<u8>, NnError> {
    let mut blob = Vec::new();
    let num_vocab =
        u32::try_from(tok.vocab.len()).map_err(|_| err_fmt("vocab size exceeds u32"))?;
    blob.extend_from_slice(&num_vocab.to_le_bytes());
    for entry in &tok.vocab {
        let len =
            u16::try_from(entry.len()).map_err(|_| err_fmt("vocab token length exceeds u16"))?;
        blob.extend_from_slice(&len.to_le_bytes());
        blob.extend_from_slice(entry.as_bytes());
    }
    let num_merges =
        u32::try_from(tok.merges.len()).map_err(|_| err_fmt("merges count exceeds u32"))?;
    blob.extend_from_slice(&num_merges.to_le_bytes());
    for (a, b) in &tok.merges {
        let a_len =
            u16::try_from(a.len()).map_err(|_| err_fmt("merge token length exceeds u16"))?;
        let b_len =
            u16::try_from(b.len()).map_err(|_| err_fmt("merge token length exceeds u16"))?;
        blob.extend_from_slice(&a_len.to_le_bytes());
        blob.extend_from_slice(a.as_bytes());
        blob.extend_from_slice(&b_len.to_le_bytes());
        blob.extend_from_slice(b.as_bytes());
    }
    Ok(blob)
}

fn write_maplenn_with_format(
    magic: &[u8; 8],
    version: u32,
    quant_type: u32,
    config: &ModelConfig,
    tokenizer: &TokenizerBlob,
    weights: &ModelWeights,
) -> Result<Vec<u8>, NnError> {
    config.validate()?;
    if weights.layers.len() != config.num_layers {
        return Err(err_fmt("layers.len() does not match config.num_layers"));
    }

    let mut out = Vec::new();
    out.extend_from_slice(magic);
    out.extend_from_slice(&version.to_le_bytes());
    out.extend_from_slice(&quant_type.to_le_bytes());
    for val in [
        config.vocab_size,
        config.max_pos,
        config.hidden_size,
        config.num_layers,
        config.num_heads,
        config.intermediate_size,
        config.num_labels,
    ] {
        let v = u32::try_from(val).map_err(|_| err_fmt("header dimension exceeds u32"))?;
        out.extend_from_slice(&v.to_le_bytes());
    }
    out.extend_from_slice(&config.padding_idx.to_le_bytes());
    out.extend_from_slice(&config.bos_id.to_le_bytes());
    out.extend_from_slice(&config.eos_id.to_le_bytes());
    out.extend_from_slice(&config.unk_id.to_le_bytes());
    out.extend_from_slice(&config.layer_norm_eps.to_le_bytes());
    debug_assert_eq!(out.len(), HEADER_BYTES);

    let blob = encode_tokenizer_blob(tokenizer)?;
    let blob_len =
        u32::try_from(blob.len()).map_err(|_| err_fmt("tokenizer blob length exceeds u32"))?;
    out.extend_from_slice(&blob_len.to_le_bytes());
    out.extend_from_slice(&blob);
    push_pad_16(&mut out);

    let h = config.hidden_size;
    let inter = config.intermediate_size;
    write_quant(
        &mut out,
        quant_type,
        &weights.word_embeddings,
        config.vocab_size,
        h,
    )?;
    write_f32_slice(&mut out, &weights.position_embeddings, config.max_pos * h)?;
    write_f32_slice(&mut out, &weights.token_type_embeddings, h)?;
    write_f32_slice(&mut out, &weights.emb_ln_w, h)?;
    write_f32_slice(&mut out, &weights.emb_ln_b, h)?;

    for layer in &weights.layers {
        write_quant(&mut out, quant_type, &layer.wq, h, h)?;
        write_f32_slice(&mut out, &layer.bq, h)?;
        write_quant(&mut out, quant_type, &layer.wk, h, h)?;
        write_f32_slice(&mut out, &layer.bk, h)?;
        write_quant(&mut out, quant_type, &layer.wv, h, h)?;
        write_f32_slice(&mut out, &layer.bv, h)?;
        write_quant(&mut out, quant_type, &layer.wo, h, h)?;
        write_f32_slice(&mut out, &layer.bo, h)?;
        write_f32_slice(&mut out, &layer.attn_ln_w, h)?;
        write_f32_slice(&mut out, &layer.attn_ln_b, h)?;
        write_quant(&mut out, quant_type, &layer.ff1_w, inter, h)?;
        write_f32_slice(&mut out, &layer.ff1_b, inter)?;
        write_quant(&mut out, quant_type, &layer.ff2_w, h, inter)?;
        write_f32_slice(&mut out, &layer.ff2_b, h)?;
        write_f32_slice(&mut out, &layer.ff_ln_w, h)?;
        write_f32_slice(&mut out, &layer.ff_ln_b, h)?;
    }

    write_quant(&mut out, quant_type, &weights.cls_dense_w, h, h)?;
    write_f32_slice(&mut out, &weights.cls_dense_b, h)?;
    write_f32_slice(&mut out, &weights.cls_out_w, config.num_labels * h)?;
    write_f32_slice(&mut out, &weights.cls_out_b, config.num_labels)?;

    Ok(out)
}

pub fn write_maplenn1(
    config: &ModelConfig,
    tokenizer: &TokenizerBlob,
    weights: &ModelWeights,
) -> Result<Vec<u8>, NnError> {
    write_maplenn_with_format(
        MAGIC,
        FORMAT_VERSION,
        QUANT_Q8_0_F32,
        config,
        tokenizer,
        weights,
    )
}

#[cfg(test)]
pub fn write_maplenn_q4(
    config: &ModelConfig,
    tokenizer: &TokenizerBlob,
    weights: &ModelWeights,
) -> Result<Vec<u8>, NnError> {
    write_maplenn_with_format(
        MAGIC_V2,
        FORMAT_VERSION_V2,
        QUANT_Q4_0_F32,
        config,
        tokenizer,
        weights,
    )
}

pub fn quantize_q8_0(src: &[f32], rows: usize, cols: usize) -> Result<Vec<u8>, NnError> {
    if !cols.is_multiple_of(Q8_BLOCK_ELEMS) {
        return Err(err_fmt("Q8 cols must be a multiple of 32"));
    }
    if src.len() != rows * cols {
        return Err(err_fmt("quantize_q8_0 slice length mismatch"));
    }
    let blocks_per_row = cols / Q8_BLOCK_ELEMS;
    let mut out = Vec::with_capacity(rows * blocks_per_row * Q8_BLOCK_BYTES);
    for block in src.chunks_exact(Q8_BLOCK_ELEMS) {
        let mut max_abs = 0.0_f32;
        for &v in block {
            max_abs = max_abs.max(v.abs());
        }
        let scale = if max_abs == 0.0 { 0.0 } else { max_abs / 127.0 };
        let inv_scale = if scale == 0.0 { 0.0 } else { 1.0 / scale };
        out.extend_from_slice(&scale.to_le_bytes());
        for &v in block {
            let q = (v * inv_scale).round().clamp(-127.0, 127.0) as i8;
            out.push(q as u8);
        }
    }
    Ok(out)
}

#[cfg(test)]
pub fn quantize_q4_0(src: &[f32], rows: usize, cols: usize) -> Result<Vec<u8>, NnError> {
    if !cols.is_multiple_of(Q4_BLOCK_ELEMS) {
        return Err(err_fmt("Q4 cols must be a multiple of 32"));
    }
    if src.len() != rows * cols {
        return Err(err_fmt("quantize_q4_0 slice length mismatch"));
    }
    let blocks_per_row = cols / Q4_BLOCK_ELEMS;
    let mut out = Vec::with_capacity(rows * blocks_per_row * Q4_BLOCK_BYTES);
    for block in src.chunks_exact(Q4_BLOCK_ELEMS) {
        let mut max_abs = 0.0_f32;
        for &v in block {
            max_abs = max_abs.max(v.abs());
        }
        let scale = if max_abs == 0.0 { 0.0 } else { max_abs / 7.0 };
        let inv_scale = if scale == 0.0 { 0.0 } else { 1.0 / scale };
        out.extend_from_slice(&scale.to_le_bytes());
        for k in 0..16 {
            let q_lo = (block[k] * inv_scale).round().clamp(-8.0, 7.0) as i8;
            let q_hi = (block[k + 16] * inv_scale).round().clamp(-8.0, 7.0) as i8;
            let lo = (q_lo + 8) as u8;
            let hi = (q_hi + 8) as u8;
            out.push(lo | (hi << 4));
        }
    }
    Ok(out)
}
