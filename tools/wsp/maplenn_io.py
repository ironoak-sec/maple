"""Pure Python + NumPy bidirectional MAPLENN1/MAPLENN2 reader, quantizer, writer,
BPE tokenizer, and exact Q8-activation RoBERTa forward engine.

Matches `crates/maple-nn/src/{format,tokenizer,engine,lib}.rs`
byte-for-byte with zero PyTorch or third-party dependencies beyond NumPy.
"""

from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path
import struct
from typing import Dict, List, Optional, Tuple

import numpy as np

MAGIC_V1 = b"MAPLENN1"
MAGIC_V2 = b"MAPLENN2"
FORMAT_VERSION_V1 = 1
FORMAT_VERSION_V2 = 2
QUANT_Q8_0_F32 = 1
QUANT_Q4_0_F32 = 2
HEADER_BYTES = 64
Q8_BLOCK_ELEMS = 32
Q8_BLOCK_BYTES = 36
Q4_BLOCK_ELEMS = 32
Q4_BLOCK_BYTES = 20
ALIGN_BYTES = 16


@dataclass(frozen=True)
class ModelConfig:
    vocab_size: int
    max_pos: int
    hidden_size: int
    num_layers: int
    num_heads: int
    intermediate_size: int
    num_labels: int
    padding_idx: int
    bos_id: int
    eos_id: int
    unk_id: int
    layer_norm_eps: float

    @property
    def head_dim(self) -> int:
        return self.hidden_size // self.num_heads

    @property
    def max_seq_len(self) -> int:
        return max(0, self.max_pos - (self.padding_idx + 1))

    def validate(self) -> None:
        if self.vocab_size <= 0:
            raise ValueError("vocab_size must be > 0")
        if self.hidden_size <= 0 or self.hidden_size % 32 != 0:
            raise ValueError("hidden_size must be a positive multiple of 32")
        if self.num_heads <= 0 or self.hidden_size % self.num_heads != 0:
            raise ValueError("num_heads must be > 0 and divide hidden_size")
        if self.intermediate_size <= 0 or self.intermediate_size % 32 != 0:
            raise ValueError("intermediate_size must be a positive multiple of 32")
        if self.num_labels <= 0:
            raise ValueError("num_labels must be > 0")
        if self.padding_idx + 1 >= self.max_pos:
            raise ValueError("max_pos must exceed padding_idx + 1")


@dataclass
class LayerF32:
    wq: np.ndarray
    bq: np.ndarray
    wk: np.ndarray
    bk: np.ndarray
    wv: np.ndarray
    bv: np.ndarray
    wo: np.ndarray
    bo: np.ndarray
    attn_ln_w: np.ndarray
    attn_ln_b: np.ndarray
    ff1_w: np.ndarray
    ff1_b: np.ndarray
    ff2_w: np.ndarray
    ff2_b: np.ndarray
    ff_ln_w: np.ndarray
    ff_ln_b: np.ndarray


@dataclass
class LayerRaw:
    wq: bytes
    bq: np.ndarray
    wk: bytes
    bk: np.ndarray
    wv: bytes
    bv: np.ndarray
    wo: bytes
    bo: np.ndarray
    attn_ln_w: np.ndarray
    attn_ln_b: np.ndarray
    ff1_w: bytes
    ff1_b: np.ndarray
    ff2_w: bytes
    ff2_b: np.ndarray
    ff_ln_w: np.ndarray
    ff_ln_b: np.ndarray


@dataclass
class MapleNnModel:
    """In-memory MAPLENN1/MAPLENN2 model storing both raw quantized blobs and F32 weights."""

    magic: bytes
    version: int
    quant_type: int
    config: ModelConfig
    vocab: List[str]
    merges: List[Tuple[str, str]]
    raw_tokenizer_blob: bytes
    # Quantized matrices as raw bytes (for lossless copy/inspection), or None if constructed in F32.
    word_embeddings_raw: Optional[bytes] = None
    word_embeddings: Optional[np.ndarray] = None
    position_embeddings: Optional[np.ndarray] = None
    token_type_embeddings: Optional[np.ndarray] = None
    emb_ln_w: Optional[np.ndarray] = None
    emb_ln_b: Optional[np.ndarray] = None
    layers_raw: Optional[List[LayerRaw]] = None
    layers_f32: Optional[List[LayerF32]] = None
    cls_dense_w_raw: Optional[bytes] = None
    cls_dense_w: Optional[np.ndarray] = None
    cls_dense_b: Optional[np.ndarray] = None
    cls_out_w: Optional[np.ndarray] = None
    cls_out_b: Optional[np.ndarray] = None


def rust_round_f32(x: np.ndarray) -> np.ndarray:
    """Round half away from zero, matching Rust's f32::round()."""
    x32 = np.asarray(x, dtype=np.float32)
    return np.copysign(np.floor(np.abs(x32) + np.float32(0.5)), x32)


def align_up_16(offset: int) -> int:
    return (offset + ALIGN_BYTES - 1) & ~(ALIGN_BYTES - 1)


def _pad_16(buf: bytearray) -> None:
    rem = len(buf) % ALIGN_BYTES
    if rem != 0:
        buf.extend(b"\x00" * (ALIGN_BYTES - rem))


def quant_matrix_bytes(quant_type: int, rows: int, cols: int) -> int:
    if cols % 32 != 0:
        raise ValueError(f"cols ({cols}) must be a multiple of 32")
    blocks = rows * (cols // 32)
    if quant_type == QUANT_Q8_0_F32:
        return blocks * Q8_BLOCK_BYTES
    if quant_type == QUANT_Q4_0_F32:
        return blocks * Q4_BLOCK_BYTES
    raise ValueError(f"unsupported quant_type: {quant_type}")


def dequantize_q8_0(raw: bytes | memoryview, rows: int, cols: int) -> np.ndarray:
    expected = quant_matrix_bytes(QUANT_Q8_0_F32, rows, cols)
    if len(raw) != expected:
        raise ValueError(f"Q8 buffer length {len(raw)} != expected {expected}")
    blocks = rows * (cols // Q8_BLOCK_ELEMS)
    arr = np.frombuffer(raw, dtype=np.uint8).reshape(blocks, Q8_BLOCK_BYTES)
    scales = np.frombuffer(arr[:, :4].copy(), dtype="<f4").reshape(blocks, 1)
    qs = arr[:, 4:].view(np.int8).astype(np.float32)
    return (qs * scales).reshape(rows, cols)


def quantize_q8_0(mat: np.ndarray) -> bytes:
    arr = np.asarray(mat, dtype=np.float32)
    if arr.ndim != 2 or arr.shape[1] % Q8_BLOCK_ELEMS != 0:
        raise ValueError(f"Q8 matrix shape {arr.shape} must be 2D with cols % 32 == 0")
    rows, cols = arr.shape
    blocks = rows * (cols // Q8_BLOCK_ELEMS)
    x = np.ascontiguousarray(arr).reshape(blocks, Q8_BLOCK_ELEMS)
    max_abs = np.max(np.abs(x), axis=1, keepdims=True)
    scales = np.where(max_abs == 0.0, np.float32(0.0), max_abs / np.float32(127.0)).astype("<f4")
    inv_scales = np.zeros_like(scales, dtype=np.float32)
    np.divide(np.float32(1.0), scales, out=inv_scales, where=scales != 0.0)
    qs = np.clip(rust_round_f32(x * inv_scales), -127.0, 127.0).astype(np.int8)
    out = np.empty((blocks, Q8_BLOCK_BYTES), dtype=np.uint8)
    out[:, :4] = scales.view(np.uint8).reshape(blocks, 4)
    out[:, 4:] = qs.view(np.uint8)
    return out.tobytes()


def dequantize_q4_0(raw: bytes | memoryview, rows: int, cols: int) -> np.ndarray:
    expected = quant_matrix_bytes(QUANT_Q4_0_F32, rows, cols)
    if len(raw) != expected:
        raise ValueError(f"Q4 buffer length {len(raw)} != expected {expected}")
    blocks = rows * (cols // Q4_BLOCK_ELEMS)
    arr = np.frombuffer(raw, dtype=np.uint8).reshape(blocks, Q4_BLOCK_BYTES)
    scales = np.frombuffer(arr[:, :4].copy(), dtype="<f4").reshape(blocks, 1)
    packed = arr[:, 4:]
    lo = (packed & 0x0F).astype(np.int16) - 8
    hi = (packed >> 4).astype(np.int16) - 8
    qs = np.concatenate([lo, hi], axis=1).astype(np.float32)
    return (qs * scales).reshape(rows, cols)


def quantize_q4_0(mat: np.ndarray) -> bytes:
    """Exact Q4_0_F32 packer matching crates/maple-nn/src/format.rs::quantize_q4_0."""
    arr = np.asarray(mat, dtype=np.float32)
    if arr.ndim != 2 or arr.shape[1] % Q4_BLOCK_ELEMS != 0:
        raise ValueError(f"Q4 matrix shape {arr.shape} must be 2D with cols % 32 == 0")
    rows, cols = arr.shape
    blocks = rows * (cols // Q4_BLOCK_ELEMS)
    x = np.ascontiguousarray(arr).reshape(blocks, Q4_BLOCK_ELEMS)
    max_abs = np.max(np.abs(x), axis=1, keepdims=True)
    scales = np.where(max_abs == 0.0, np.float32(0.0), max_abs / np.float32(7.0)).astype("<f4")
    inv_scales = np.zeros_like(scales, dtype=np.float32)
    np.divide(np.float32(1.0), scales, out=inv_scales, where=scales != 0.0)
    q = np.clip(rust_round_f32(x * inv_scales), -8.0, 7.0).astype(np.int16) + 8
    lo = q[:, :16].astype(np.uint8)
    hi = q[:, 16:].astype(np.uint8)
    out = np.empty((blocks, Q4_BLOCK_BYTES), dtype=np.uint8)
    out[:, :4] = scales.view(np.uint8).reshape(blocks, 4)
    out[:, 4:] = lo | (hi << 4)
    return out.tobytes()


def dequantize_matrix(raw: bytes | memoryview, rows: int, cols: int, quant_type: int) -> np.ndarray:
    if quant_type == QUANT_Q8_0_F32:
        return dequantize_q8_0(raw, rows, cols)
    if quant_type == QUANT_Q4_0_F32:
        return dequantize_q4_0(raw, rows, cols)
    raise ValueError(f"unsupported quant_type: {quant_type}")


def quantize_matrix(mat: np.ndarray, quant_type: int) -> bytes:
    if quant_type == QUANT_Q8_0_F32:
        return quantize_q8_0(mat)
    if quant_type == QUANT_Q4_0_F32:
        return quantize_q4_0(mat)
    raise ValueError(f"unsupported quant_type: {quant_type}")


def parse_tokenizer_blob(blob: bytes) -> Tuple[List[str], List[Tuple[str, str]]]:
    pos = 0
    (num_vocab,) = struct.unpack_from("<I", blob, pos)
    pos += 4
    vocab: List[str] = []
    for _ in range(num_vocab):
        (slen,) = struct.unpack_from("<H", blob, pos)
        pos += 2
        vocab.append(blob[pos : pos + slen].decode("utf-8"))
        pos += slen
    (num_merges,) = struct.unpack_from("<I", blob, pos)
    pos += 4
    merges: List[Tuple[str, str]] = []
    for _ in range(num_merges):
        (alen,) = struct.unpack_from("<H", blob, pos)
        pos += 2
        a = blob[pos : pos + alen].decode("utf-8")
        pos += alen
        (blen,) = struct.unpack_from("<H", blob, pos)
        pos += 2
        b = blob[pos : pos + blen].decode("utf-8")
        pos += blen
        merges.append((a, b))
    if pos != len(blob):
        raise ValueError(f"tokenizer blob trailing bytes: {pos} != {len(blob)}")
    return vocab, merges


def encode_tokenizer_blob(vocab: List[str], merges: List[Tuple[str, str]]) -> bytes:
    buf = bytearray()
    buf.extend(struct.pack("<I", len(vocab)))
    for tok in vocab:
        raw = tok.encode("utf-8")
        buf.extend(struct.pack("<H", len(raw)))
        buf.extend(raw)
    buf.extend(struct.pack("<I", len(merges)))
    for a, b in merges:
        ab = a.encode("utf-8")
        bb = b.encode("utf-8")
        buf.extend(struct.pack("<H", len(ab)))
        buf.extend(ab)
        buf.extend(struct.pack("<H", len(bb)))
        buf.extend(bb)
    return bytes(buf)


def read_maplenn(path: str | Path, dequantize: bool = True, parse_tok: bool = True) -> MapleNnModel:
    """Reads a MAPLENN1 (Q8_0) or MAPLENN2 (Q4_0) file into memory."""
    data = Path(path).read_bytes()
    if len(data) < HEADER_BYTES:
        raise ValueError("file shorter than 64-byte header")
    magic = data[:8]
    if magic not in (MAGIC_V1, MAGIC_V2):
        raise ValueError(f"bad magic: {magic!r}")
    version, quant_type = struct.unpack_from("<II", data, 8)
    if quant_type not in (QUANT_Q8_0_F32, QUANT_Q4_0_F32):
        raise ValueError(f"unsupported quant_type: {quant_type}")
    (
        vocab_size,
        max_pos,
        hidden_size,
        num_layers,
        num_heads,
        intermediate_size,
        num_labels,
        padding_idx,
        bos_id,
        eos_id,
        unk_id,
        layer_norm_eps,
    ) = struct.unpack_from("<11If", data, 16)
    cfg = ModelConfig(
        vocab_size=vocab_size,
        max_pos=max_pos,
        hidden_size=hidden_size,
        num_layers=num_layers,
        num_heads=num_heads,
        intermediate_size=intermediate_size,
        num_labels=num_labels,
        padding_idx=padding_idx,
        bos_id=bos_id,
        eos_id=eos_id,
        unk_id=unk_id,
        layer_norm_eps=float(layer_norm_eps),
    )
    cfg.validate()

    pos = HEADER_BYTES
    (blob_len,) = struct.unpack_from("<I", data, pos)
    pos += 4
    tok_blob = data[pos : pos + blob_len]
    pos += blob_len
    vocab, merges = parse_tokenizer_blob(tok_blob) if parse_tok else ([], [])

    def read_quant(rows: int, cols: int) -> bytes:
        nonlocal pos
        pos = align_up_16(pos)
        n = quant_matrix_bytes(quant_type, rows, cols)
        out = data[pos : pos + n]
        if len(out) != n:
            raise ValueError(f"unexpected EOF reading quant ({rows}x{cols})")
        pos += n
        return out

    def read_f32(elems: int, shape: Tuple[int, ...]) -> np.ndarray:
        nonlocal pos
        pos = align_up_16(pos)
        n = elems * 4
        raw = data[pos : pos + n]
        if len(raw) != n:
            raise ValueError(f"unexpected EOF reading f32 ({elems})")
        pos += n
        return np.frombuffer(raw, dtype="<f4").copy().reshape(shape)

    h = cfg.hidden_size
    inter = cfg.intermediate_size
    word_raw = read_quant(cfg.vocab_size, h)
    pos_emb = read_f32(cfg.max_pos * h, (cfg.max_pos, h))
    tok_type_emb = read_f32(h, (h,))
    emb_ln_w = read_f32(h, (h,))
    emb_ln_b = read_f32(h, (h,))

    layers_raw: List[LayerRaw] = []
    layers_f32: Optional[List[LayerF32]] = [] if dequantize else None
    for _ in range(cfg.num_layers):
        wq_r = read_quant(h, h)
        bq = read_f32(h, (h,))
        wk_r = read_quant(h, h)
        bk = read_f32(h, (h,))
        wv_r = read_quant(h, h)
        bv = read_f32(h, (h,))
        wo_r = read_quant(h, h)
        bo = read_f32(h, (h,))
        attn_ln_w = read_f32(h, (h,))
        attn_ln_b = read_f32(h, (h,))
        ff1_r = read_quant(inter, h)
        ff1_b = read_f32(inter, (inter,))
        ff2_r = read_quant(h, inter)
        ff2_b = read_f32(h, (h,))
        ff_ln_w = read_f32(h, (h,))
        ff_ln_b = read_f32(h, (h,))
        layers_raw.append(
            LayerRaw(
                wq=wq_r, bq=bq, wk=wk_r, bk=bk, wv=wv_r, bv=bv, wo=wo_r, bo=bo,
                attn_ln_w=attn_ln_w, attn_ln_b=attn_ln_b,
                ff1_w=ff1_r, ff1_b=ff1_b, ff2_w=ff2_r, ff2_b=ff2_b,
                ff_ln_w=ff_ln_w, ff_ln_b=ff_ln_b,
            )
        )
        if layers_f32 is not None:
            layers_f32.append(
                LayerF32(
                    wq=dequantize_matrix(wq_r, h, h, quant_type), bq=bq,
                    wk=dequantize_matrix(wk_r, h, h, quant_type), bk=bk,
                    wv=dequantize_matrix(wv_r, h, h, quant_type), bv=bv,
                    wo=dequantize_matrix(wo_r, h, h, quant_type), bo=bo,
                    attn_ln_w=attn_ln_w, attn_ln_b=attn_ln_b,
                    ff1_w=dequantize_matrix(ff1_r, inter, h, quant_type), ff1_b=ff1_b,
                    ff2_w=dequantize_matrix(ff2_r, h, inter, quant_type), ff2_b=ff2_b,
                    ff_ln_w=ff_ln_w, ff_ln_b=ff_ln_b,
                )
            )

    cls_dense_raw = read_quant(h, h)
    cls_dense_b = read_f32(h, (h,))
    cls_out_w = read_f32(cfg.num_labels * h, (cfg.num_labels, h))
    cls_out_b = read_f32(cfg.num_labels, (cfg.num_labels,))

    return MapleNnModel(
        magic=magic,
        version=version,
        quant_type=quant_type,
        config=cfg,
        vocab=vocab,
        merges=merges,
        raw_tokenizer_blob=tok_blob,
        word_embeddings_raw=word_raw,
        word_embeddings=dequantize_matrix(word_raw, cfg.vocab_size, h, quant_type) if dequantize else None,
        position_embeddings=pos_emb,
        token_type_embeddings=tok_type_emb,
        emb_ln_w=emb_ln_w,
        emb_ln_b=emb_ln_b,
        layers_raw=layers_raw,
        layers_f32=layers_f32,
        cls_dense_w_raw=cls_dense_raw,
        cls_dense_w=dequantize_matrix(cls_dense_raw, h, h, quant_type) if dequantize else None,
        cls_dense_b=cls_dense_b,
        cls_out_w=cls_out_w,
        cls_out_b=cls_out_b,
    )


def write_maplenn(
    path: str | Path,
    model: MapleNnModel,
    quant_type: Optional[int] = None,
    use_raw: bool = False,
) -> int:
    """Serializes a MapleNnModel to MAPLENN1 (Q8_0) or MAPLENN2 (Q4_0). Returns byte count."""
    cfg = model.config
    cfg.validate()
    qt = model.quant_type if quant_type is None else quant_type
    if qt == QUANT_Q8_0_F32:
        magic, version = MAGIC_V1, FORMAT_VERSION_V1
    elif qt == QUANT_Q4_0_F32:
        magic, version = MAGIC_V2, FORMAT_VERSION_V2
    else:
        raise ValueError(f"unsupported quant_type: {qt}")

    out = bytearray()
    out.extend(magic)
    out.extend(struct.pack("<II", version, qt))
    out.extend(
        struct.pack(
            "<11If",
            cfg.vocab_size,
            cfg.max_pos,
            cfg.hidden_size,
            cfg.num_layers,
            cfg.num_heads,
            cfg.intermediate_size,
            cfg.num_labels,
            cfg.padding_idx,
            cfg.bos_id,
            cfg.eos_id,
            cfg.unk_id,
            float(cfg.layer_norm_eps),
        )
    )
    assert len(out) == HEADER_BYTES

    blob = model.raw_tokenizer_blob or encode_tokenizer_blob(model.vocab, model.merges)
    out.extend(struct.pack("<I", len(blob)))
    out.extend(blob)
    _pad_16(out)

    def write_f32(arr: np.ndarray, expected: int) -> None:
        a = np.ascontiguousarray(arr, dtype="<f4").reshape(-1)
        if a.size != expected:
            raise ValueError(f"f32 tensor size {a.size} != expected {expected}")
        _pad_16(out)
        out.extend(a.tobytes())

    def write_quant_mat(arr: Optional[np.ndarray], raw: Optional[bytes], rows: int, cols: int) -> None:
        _pad_16(out)
        if use_raw and raw is not None and qt == model.quant_type:
            expected = quant_matrix_bytes(qt, rows, cols)
            if len(raw) != expected:
                raise ValueError(f"raw quant size {len(raw)} != expected {expected}")
            out.extend(raw)
        else:
            if arr is None:
                raise ValueError(f"missing F32 matrix for shape ({rows}, {cols})")
            if arr.shape != (rows, cols):
                raise ValueError(f"matrix shape {arr.shape} != expected ({rows}, {cols})")
            out.extend(quantize_matrix(arr, qt))

    h = cfg.hidden_size
    inter = cfg.intermediate_size
    write_quant_mat(model.word_embeddings, model.word_embeddings_raw, cfg.vocab_size, h)
    write_f32(model.position_embeddings, cfg.max_pos * h)
    write_f32(model.token_type_embeddings, h)
    write_f32(model.emb_ln_w, h)
    write_f32(model.emb_ln_b, h)

    if use_raw and model.layers_raw is not None and qt == model.quant_type:
        for lr in model.layers_raw:
            write_quant_mat(None, lr.wq, h, h)
            write_f32(lr.bq, h)
            write_quant_mat(None, lr.wk, h, h)
            write_f32(lr.bk, h)
            write_quant_mat(None, lr.wv, h, h)
            write_f32(lr.bv, h)
            write_quant_mat(None, lr.wo, h, h)
            write_f32(lr.bo, h)
            write_f32(lr.attn_ln_w, h)
            write_f32(lr.attn_ln_b, h)
            write_quant_mat(None, lr.ff1_w, inter, h)
            write_f32(lr.ff1_b, inter)
            write_quant_mat(None, lr.ff2_w, h, inter)
            write_f32(lr.ff2_b, h)
            write_f32(lr.ff_ln_w, h)
            write_f32(lr.ff_ln_b, h)
    else:
        assert model.layers_f32 is not None and len(model.layers_f32) == cfg.num_layers
        for lf in model.layers_f32:
            write_quant_mat(lf.wq, None, h, h)
            write_f32(lf.bq, h)
            write_quant_mat(lf.wk, None, h, h)
            write_f32(lf.bk, h)
            write_quant_mat(lf.wv, None, h, h)
            write_f32(lf.bv, h)
            write_quant_mat(lf.wo, None, h, h)
            write_f32(lf.bo, h)
            write_f32(lf.attn_ln_w, h)
            write_f32(lf.attn_ln_b, h)
            write_quant_mat(lf.ff1_w, None, inter, h)
            write_f32(lf.ff1_b, inter)
            write_quant_mat(lf.ff2_w, None, h, inter)
            write_f32(lf.ff2_b, h)
            write_f32(lf.ff_ln_w, h)
            write_f32(lf.ff_ln_b, h)

    write_quant_mat(model.cls_dense_w, model.cls_dense_w_raw, h, h)
    write_f32(model.cls_dense_b, h)
    write_f32(model.cls_out_w, cfg.num_labels * h)
    write_f32(model.cls_out_b, cfg.num_labels)

    p = Path(path)
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_bytes(out)
    return len(out)


def read_tokenizer_only(path: str | Path) -> Tuple[ModelConfig, List[str], List[Tuple[str, str]], bytes]:
    """Reads only the header and tokenizer blob from a MAPLENN file (fast)."""
    with open(path, "rb") as f:
        hdr = f.read(HEADER_BYTES)
        magic = hdr[:8]
        if magic not in (MAGIC_V1, MAGIC_V2):
            raise ValueError(f"bad magic: {magic!r}")
        _, _ = struct.unpack_from("<II", hdr, 8)
        vals = struct.unpack_from("<11If", hdr, 16)
        cfg = ModelConfig(*vals[:-1], float(vals[-1]))
        (blob_len,) = struct.unpack("<I", f.read(4))
        tok_blob = f.read(blob_len)
    vocab, merges = parse_tokenizer_blob(tok_blob)
    return cfg, vocab, merges, tok_blob


# ---------------------------------------------------------------------------
# Pure-Python GPT-2 / RoBERTa / UniXcoder BPE tokenizer (matches tokenizer.rs)
# ---------------------------------------------------------------------------

def build_gpt2_byte_to_unicode() -> List[str]:
    table = [""] * 256
    extra = 256
    for b in range(256):
        is_direct = (ord("!") <= b <= ord("~")) or (0xA1 <= b <= 0xAC) or (0xAE <= b <= 0xFF)
        if is_direct:
            table[b] = chr(b)
        else:
            table[b] = chr(extra)
            extra += 1
    return table


def _is_punct_or_sym(ch: str) -> bool:
    return not ch.isspace() and not ch.isalpha() and not ch.isnumeric()


def _split_gpt2_pretokens(text: str) -> List[str]:
    out: List[str] = []
    n = len(text)
    i = 0
    contractions = ("'re", "'ve", "'ll", "'s", "'t", "'m", "'d")
    while i < n:
        if text[i] == "'":
            matched = None
            for c in contractions:
                if text.startswith(c, i):
                    matched = c
                    break
            if matched is not None:
                out.append(matched)
                i += len(matched)
                continue
        ch = text[i]
        if ch == " " and i + 1 < n and not text[i + 1].isspace():
            ch2 = text[i + 1]
            j = i + 2
            if ch2.isalpha():
                while j < n and text[j].isalpha():
                    j += 1
            elif ch2.isnumeric():
                while j < n and text[j].isnumeric():
                    j += 1
            else:
                while j < n and _is_punct_or_sym(text[j]):
                    j += 1
            out.append(text[i:j])
            i = j
            continue
        if ch.isalpha():
            j = i + 1
            while j < n and text[j].isalpha():
                j += 1
            out.append(text[i:j])
            i = j
        elif ch.isnumeric():
            j = i + 1
            while j < n and text[j].isnumeric():
                j += 1
            out.append(text[i:j])
            i = j
        elif ch.isspace():
            j = i + 1
            while j < n and text[j].isspace():
                j += 1
            if j < n and j - i > 1:
                out.append(text[i : j - 1])
                i = j - 1
            else:
                out.append(text[i:j])
                i = j
        else:
            j = i + 1
            while j < n and _is_punct_or_sym(text[j]):
                j += 1
            out.append(text[i:j])
            i = j
    return out


class BpeTokenizer:
    def __init__(self, vocab: List[str], merges: List[Tuple[str, str]], config: ModelConfig):
        self.vocab_list = vocab
        self.vocab: Dict[str, int] = {}
        for idx, tok in enumerate(vocab):
            self.vocab.setdefault(tok, idx)
        self.merges: Dict[Tuple[str, str], int] = {}
        for rank, pair in enumerate(merges):
            self.merges.setdefault(pair, rank)
        self.byte_to_char = build_gpt2_byte_to_unicode()
        self.bos_id = config.bos_id
        self.eos_id = config.eos_id
        self.unk_id = config.unk_id
        self._bpe_cache: Dict[str, List[str]] = {}

    def _bpe(self, token: str) -> List[str]:
        cached = self._bpe_cache.get(token)
        if cached is not None:
            return cached
        word = list(token)
        if len(word) <= 1 or not self.merges:
            return word
        while len(word) > 1:
            best_rank = None
            best_pair = None
            for k in range(len(word) - 1):
                pair = (word[k], word[k + 1])
                rank = self.merges.get(pair)
                if rank is not None and (best_rank is None or rank < best_rank):
                    best_rank = rank
                    best_pair = pair
            if best_pair is None:
                break
            first, second = best_pair
            nxt: List[str] = []
            i = 0
            while i < len(word):
                if i + 1 < len(word) and word[i] == first and word[i + 1] == second:
                    nxt.append(first + second)
                    i += 2
                else:
                    nxt.append(word[i])
                    i += 1
            word = nxt
        self._bpe_cache[token] = word
        return word

    def encode(self, text: str, max_seq_len: int = 256) -> List[int]:
        if max_seq_len <= 0:
            return []
        if max_seq_len == 1:
            return [self.bos_id]
        inner_cap = max_seq_len - 2
        ids = [self.bos_id]
        if text and inner_cap > 0:
            for pretok in _split_gpt2_pretokens(text):
                enc = "".join(self.byte_to_char[b] for b in pretok.encode("utf-8"))
                for piece in self._bpe(enc):
                    if len(ids) > inner_cap:
                        break
                    ids.append(self.vocab.get(piece, self.unk_id))
                if len(ids) > inner_cap:
                    break
        ids.append(self.eos_id)
        return ids

    def decode_ids(self, ids: List[int]) -> List[str]:
        return [self.vocab_list[i] if 0 <= i < len(self.vocab_list) else "<OOB>" for i in ids]


# ---------------------------------------------------------------------------
# Prompt formatting (matches crates/maple-nn/src/lib.rs byte-for-byte)
# ---------------------------------------------------------------------------

def rule_id_to_claim(rule_id: str) -> str:
    r = rule_id.lower()
    if "sqli" in r or "sql" in r:
        return "sqli"
    if "xss" in r or "html" in r:
        return "xss"
    if "path-traversal" in r or "path_traversal" in r or "zip-slip" in r:
        return "path_traversal"
    if any(k in r for k in ("cmdi", "command", "argument-injection", "code-injection", "eval")):
        return "cmdi_code_exec"
    if any(k in r for k in ("buffer-overflow", "oob-", "stack-", "heap-", "nul-term")):
        return "memory_bounds"
    if "null-deref" in r or "null_deref" in r:
        return "null_deref"
    if any(k in r for k in ("use-after-free", "double-free", "invalid-free", "memory-leak", "resource-leak")):
        return "memory_lifecycle"
    if "unchecked-return" in r or "unchecked_return" in r:
        return "unchecked_return"
    if any(k in r for k in ("int-overflow", "div-by-zero", "uninitialized", "wrong-return-check", "format-string", "type-confusion", "assertion")):
        return "numeric_state"
    if any(k in r for k in ("deser", "xxe", "ssrf", "redirect", "ldap", "xpath", "ssti", "prototype", "header-injection", "log-injection")):
        return "deser_xxe_ssrf"
    if any(k in r for k in ("race", "lock", "toctou", "recursion", "exhaustion", "redos", "uncontrolled-alloc")):
        return "resource_conc"
    return "crypto_auth"


def format_ast_sast_input(language: str, rule_id: str, code: str) -> str:
    src = code.strip()
    lines = 1 if not src else src.count("\n") + 1
    branches = loops = calls = guards = interp = mem = 0
    branch_kw = {"if", "else", "switch", "case", "match", "try", "catch", "except"}
    loop_kw = {"for", "while", "loop", "do"}
    guard_kw = {"sizeof", "length"}
    mem_kw = {"malloc", "calloc", "realloc", "free", "new", "delete", "strcpy", "strncpy", "memcpy", "sprintf", "snprintf", "gets", "fgets", "scanf"}
    n = len(src)
    i = 0
    while i < n:
        c = src[i]
        if ("a" <= c <= "z") or ("A" <= c <= "Z") or c == "_":
            st = i
            i += 1
            while i < n and (("a" <= src[i] <= "z") or ("A" <= src[i] <= "Z") or ("0" <= src[i] <= "9") or src[i] == "_"):
                i += 1
            word = src[st:i]
            if word in branch_kw:
                branches += 1
            elif word in loop_kw:
                loops += 1
            elif word in guard_kw:
                guards += 1
            elif word in mem_kw:
                mem += 1
            j = i
            while j < n and src[j] in " \t\n\r":
                j += 1
            if j < n and src[j] == "(":
                calls += 1
                if word in ("len", "isinstance"):
                    guards += 1
            if word == "f" and i < n and src[i] in ("\"", "'"):
                interp += 1
            continue
        if c == "$" and i + 1 < n and src[i + 1] == "{":
            interp += 1
            i += 2
            continue
        if c == "%" and i + 1 < n and src[i + 1] in ("s", "d", "x"):
            interp += 1
            i += 2
            continue
        if c in ("=", "!") and i + 1 < n and src[i + 1] == "=":
            j = i + 2
            while j < n and src[j] in " \t\n\r":
                j += 1
            tail = src[j:]
            if tail.startswith(("NULL", "null", "None", "nullptr")) or (c == "=" and tail.startswith(("0", "-1"))):
                guards += 1
            i += 2
            continue
        i += 1
    claim = rule_id_to_claim(rule_id)
    lang = language.lower()
    return f"[CLAIM:{claim}] [LANG:{lang}] [AST lines={lines} branches={branches} loops={loops} calls={calls} guards={guards} interp={interp} mem={mem}]\n{src}"


# ---------------------------------------------------------------------------
# Pure-NumPy RoBERTa forward pass (matches assembly Q8-act engine!)
# ---------------------------------------------------------------------------

def _layernorm(x: np.ndarray, gamma: np.ndarray, beta: np.ndarray, eps: float) -> np.ndarray:
    mean = np.mean(x, axis=-1, keepdims=True)
    var = np.mean((x - mean) ** 2, axis=-1, keepdims=True)
    return (x - mean) / np.sqrt(var + eps) * gamma + beta


def _gelu(x: np.ndarray) -> np.ndarray:
    c = np.sqrt(2.0 / np.pi)
    return 0.5 * x * (1.0 + np.tanh(c * (x + 0.044715 * (x ** 3))))


def _quantize_act_q8_dq(act: np.ndarray) -> np.ndarray:
    """Block-32 Q8_0 activation round-trip matching assembly quantize_act_q8."""
    a = np.asarray(act, dtype=np.float32)
    orig_shape = a.shape
    blocks = a.reshape(-1, 32)
    max_abs = np.max(np.abs(blocks), axis=1, keepdims=True)
    scales = np.where(max_abs == 0.0, np.float32(0.0), max_abs / np.float32(127.0)).astype(np.float32)
    inv_scales = np.zeros_like(scales, dtype=np.float32)
    np.divide(np.float32(1.0), scales, out=inv_scales, where=scales != 0.0)
    qs = np.clip(rust_round_f32(blocks * inv_scales), -127.0, 127.0)
    return (qs * scales).reshape(orig_shape).astype(np.float64)


def _softmax(x: np.ndarray, axis: int = -1) -> np.ndarray:
    m = np.max(x, axis=axis, keepdims=True)
    e = np.exp(x - m)
    return e / np.sum(e, axis=axis, keepdims=True)


def forward_tokens(
    model: MapleNnModel,
    token_ids: List[int],
    quantize_activations: bool = True,
    return_trace: bool = False,
) -> Tuple[np.ndarray, np.ndarray, Optional[dict]]:
    """Runs RoBERTa forward pass in f64 (matching crates/maple-nn/src/engine.rs).

    Returns (logits, probs, trace_or_none).
    """
    cfg = model.config
    h = cfg.hidden_size
    n_heads = cfg.num_heads
    head_dim = cfg.head_dim
    eps = float(cfg.layer_norm_eps)
    seq_len = len(token_ids)
    assert model.layers_f32 is not None and model.word_embeddings is not None

    def linear(act: np.ndarray, w: np.ndarray, b: np.ndarray) -> np.ndarray:
        a = _quantize_act_q8_dq(act) if quantize_activations else act
        with np.errstate(over="ignore", divide="ignore", invalid="ignore"):
            return a @ w.astype(np.float64).T + b.astype(np.float64)

    pos_ids = [cfg.padding_idx + 1 + t for t in range(seq_len)]
    x = (
        model.word_embeddings[token_ids].astype(np.float64)
        + model.position_embeddings[pos_ids].astype(np.float64)
        + model.token_type_embeddings[np.newaxis, :].astype(np.float64)
    )
    x = _layernorm(x, model.emb_ln_w.astype(np.float64), model.emb_ln_b.astype(np.float64), eps)
    trace: Optional[dict] = {"emb": x.copy(), "layers": []} if return_trace else None

    inv_sqrt_d = 1.0 / np.sqrt(float(head_dim))
    for lf in model.layers_f32:
        q = linear(x, lf.wq, lf.bq).reshape(seq_len, n_heads, head_dim)
        k = linear(x, lf.wk, lf.bk).reshape(seq_len, n_heads, head_dim)
        v = linear(x, lf.wv, lf.bv).reshape(seq_len, n_heads, head_dim)
        # (n_heads, seq_len, seq_len)
        scores = np.einsum("ihd,jhd->hij", q, k) * inv_sqrt_d
        attn_w = _softmax(scores, axis=-1)
        attn_out = np.einsum("hij,jhd->ihd", attn_w, v).reshape(seq_len, h)
        proj = linear(attn_out, lf.wo, lf.bo)
        x = _layernorm(x + proj, lf.attn_ln_w.astype(np.float64), lf.attn_ln_b.astype(np.float64), eps)
        x_after_attn = x.copy() if return_trace else None

        ffn_pre = linear(x, lf.ff1_w, lf.ff1_b)
        ffn_act = _gelu(ffn_pre)
        ffn_out = linear(ffn_act, lf.ff2_w, lf.ff2_b)
        x = _layernorm(x + ffn_out, lf.ff_ln_w.astype(np.float64), lf.ff_ln_b.astype(np.float64), eps)
        if trace is not None:
            trace["layers"].append(
                {
                    "attn_w_cls": attn_w[:, 0, :].copy(),
                    "attn_out_cls": attn_out[0].copy(),
                    "x_after_attn_cls": x_after_attn[0],
                    "ffn_pre_cls": ffn_pre[0].copy(),
                    "ffn_act_cls": ffn_act[0].copy(),
                    "x_out_cls": x[0].copy(),
                }
            )

    cls = np.tanh(linear(x[0:1], model.cls_dense_w, model.cls_dense_b))[0]
    logits = cls @ model.cls_out_w.astype(np.float64).T + model.cls_out_b.astype(np.float64)
    probs = _softmax(logits, axis=-1)
    if trace is not None:
        trace["cls_tanh"] = cls.copy()
        trace["logits"] = logits.copy()
        trace["probs"] = probs.copy()
    return logits, probs, trace
