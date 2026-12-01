//! Zero-dependency assembly INT8 unseen-API micro-classifier (`MNET0002`).
//!
//! Embeds the pre-trained 17,400-byte `api_role_v2.mnet` sparse-feature 2-layer INT8
//! MLP (`512 -> 32 ReLU -> 24`), hashes callsite lexical/structural features bit-for-bit
//! identically to `tools/train_mnet.py`, and executes inference via Maple's hand-written
//! AArch64 NEON / x86_64 SSE2 `maple_runtime::infer_int8` assembly kernel.

use std::sync::OnceLock;

use maple_abi::{
    ALL_INJECTION_HAZ, HAZ_CMDI, HAZ_CODEI, HAZ_DESER, HAZ_HEADER, HAZ_LDAPI, HAZ_PATH,
    HAZ_REDIRECT, HAZ_SQLI, HAZ_SSRF, HAZ_XPATHI, HAZ_XSS, HAZ_XXE, MAPLE_MNET_HIDDEN_DIM,
    MAPLE_MNET_INPUT_DIM, MAPLE_MNET_MAGIC, MAPLE_MNET_NUM_CLASSES, MNET_CLS_GUARD_PRED,
    MNET_CLS_NONE, MNET_CLS_PROPAGATOR, MNET_CLS_SAFE_DESER_XML, MNET_CLS_SAN_HTML,
    MNET_CLS_SAN_PATH, MNET_CLS_SAN_SHELL, MNET_CLS_SAN_SQL, MNET_CLS_SAN_STRICT, MNET_CLS_SAN_URL,
    MNET_CLS_SINK_CMDI, MNET_CLS_SINK_CODEI, MNET_CLS_SINK_DESER, MNET_CLS_SINK_HEADER_LOG,
    MNET_CLS_SINK_LDAPI, MNET_CLS_SINK_PATH, MNET_CLS_SINK_REDIRECT, MNET_CLS_SINK_SQLI,
    MNET_CLS_SINK_SSRF, MNET_CLS_SINK_XPATHI, MNET_CLS_SINK_XSS, MNET_CLS_SINK_XXE,
    MNET_CLS_SOURCE_ENV_FILE, MNET_CLS_SOURCE_HTTP, MapleCharSet128,
};

const EMBEDDED_MNET_BYTES: &[u8] = include_bytes!("../models/api_role_v2.mnet");

const EXPECTED_MNET_LEN: usize = 24
    + (MAPLE_MNET_INPUT_DIM as usize) * (MAPLE_MNET_HIDDEN_DIM as usize)
    + (MAPLE_MNET_HIDDEN_DIM as usize) * 4
    + (MAPLE_MNET_NUM_CLASSES as usize) * (MAPLE_MNET_HIDDEN_DIM as usize)
    + (MAPLE_MNET_NUM_CLASSES as usize) * 4;

const _: () = assert!(EXPECTED_MNET_LEN == 17_400);

/// High-precision logit floor required for protective (`SAN_*`, `GUARD_PRED`, `SAFE_DESER_XML`)
/// and `PROPAGATOR` classifications.
pub const MNET_MIN_LOGIT: i32 = 1800;
/// High-precision margin (`top1 - top2`) required for protective and `PROPAGATOR` classifications.
pub const MNET_MIN_MARGIN: i32 = 1000;
/// Strict logit floor required for speculative `SOURCE_*` and `SINK_*` classifications.
pub const MNET_SINK_SOURCE_MIN_LOGIT: i32 = 2400;
/// Strict margin (`top1 - top2`) required for speculative `SOURCE_*` and `SINK_*` classifications.
pub const MNET_SINK_SOURCE_MIN_MARGIN: i32 = 1400;
/// Stricter logit floor for `MNET_CLS_SINK_HEADER_LOG` to avoid noisy logging FPs.
pub const MNET_HEADER_LOG_MIN_LOGIT: i32 = 3000;
/// Stricter margin for `MNET_CLS_SINK_HEADER_LOG`.
pub const MNET_HEADER_LOG_MIN_MARGIN: i32 = 1800;

/// Parsed read-only `MNET0002` INT8 weights ready for `maple_runtime::infer_int8`.
#[derive(Clone, Debug)]
pub struct LoadedMnet {
    pub w1: Vec<i8>,
    pub b1: [i32; MAPLE_MNET_HIDDEN_DIM as usize],
    pub w2: Vec<i8>,
    pub b2: [i32; MAPLE_MNET_NUM_CLASSES as usize],
    pub input_dim: u32,
    pub shift1: u32,
}

/// Lexical and structural features describing an unseen external callsite.
#[derive(Clone, Copy, Debug, Default)]
pub struct CallFeatureInput<'a> {
    pub callee_name: &'a str,
    pub receiver_raw: &'a str,
    pub receiver_type: &'a str,
    pub arg_count: usize,
    pub lang: &'a str,
    pub has_sql_tpl: bool,
    pub has_html_tpl: bool,
    pub has_bash_tpl: bool,
    pub has_url_arg: bool,
    pub is_in_condition: bool,
    pub has_out_ref: bool,
}

/// High-confidence API security role inferred by the embedded assembly INT8 model.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InferredApiRole {
    SourceHttp,
    SourceEnvFile,
    Sink {
        rule_id: u32,
        hazard_mask: u64,
        secondary_lang: Option<&'static str>,
    },
    Propagator,
    Sanitize {
        clear_hazards: u64,
        charset: MapleCharSet128,
    },
    GuardPredicate,
    SafeDeserXml,
}

static LOADED_MODEL: OnceLock<Option<LoadedMnet>> = OnceLock::new();

/// Parses an exact 17,400-byte `MNET0002` binary image using 100% safe Rust.
pub fn parse_mnet_bytes(blob: &[u8]) -> Option<LoadedMnet> {
    if blob.len() != EXPECTED_MNET_LEN || blob.get(..8) != Some(&MAPLE_MNET_MAGIC[..]) {
        return None;
    }

    let read_u32 = |off: usize| -> Option<u32> {
        let arr: [u8; 4] = blob.get(off..off + 4)?.try_into().ok()?;
        Some(u32::from_le_bytes(arr))
    };
    let read_i32 = |off: usize| -> Option<i32> {
        let arr: [u8; 4] = blob.get(off..off + 4)?.try_into().ok()?;
        Some(i32::from_le_bytes(arr))
    };

    let input_dim = read_u32(8)?;
    let hidden_dim = read_u32(12)?;
    let num_classes = read_u32(16)?;
    let shift1 = read_u32(20)?;

    if input_dim != MAPLE_MNET_INPUT_DIM
        || hidden_dim != MAPLE_MNET_HIDDEN_DIM
        || num_classes != MAPLE_MNET_NUM_CLASSES
        || shift1 > 31
    {
        return None;
    }

    let w1_len = (input_dim as usize) * (hidden_dim as usize);
    let w1_start = 24;
    let b1_start = w1_start + w1_len;
    let w2_len = (num_classes as usize) * (hidden_dim as usize);
    let w2_start = b1_start + (hidden_dim as usize) * 4;
    let b2_start = w2_start + w2_len;

    let w1: Vec<i8> = blob
        .get(w1_start..b1_start)?
        .iter()
        .map(|&b| b as i8)
        .collect();

    let mut b1 = [0i32; MAPLE_MNET_HIDDEN_DIM as usize];
    for (i, slot) in b1.iter_mut().enumerate() {
        *slot = read_i32(b1_start + i * 4)?;
    }

    let w2: Vec<i8> = blob
        .get(w2_start..b2_start)?
        .iter()
        .map(|&b| b as i8)
        .collect();

    let mut b2 = [0i32; MAPLE_MNET_NUM_CLASSES as usize];
    for (i, slot) in b2.iter_mut().enumerate() {
        *slot = read_i32(b2_start + i * 4)?;
    }

    Some(LoadedMnet {
        w1,
        b1,
        w2,
        b2,
        input_dim,
        shift1,
    })
}

/// Returns the lazily parsed singleton embedded `api_role_v2.mnet` model.
pub fn loaded_model() -> Option<&'static LoadedMnet> {
    LOADED_MODEL
        .get_or_init(|| parse_mnet_bytes(EMBEDDED_MNET_BYTES))
        .as_ref()
}

/// Deterministic 32-bit FNV-1a hash (bit-exact with `tools/train_mnet.py`).
#[inline]
pub fn fnv1a_32(data: &[u8]) -> u32 {
    let mut h: u32 = 0x811C_9DC5;
    for &b in data {
        h = (h ^ u32::from(b)).wrapping_mul(0x0100_0193);
    }
    h
}

/// Hashes `"{tag}:{val}"` into `0..MAPLE_MNET_INPUT_DIM` (bit-exact with `tools/train_mnet.py`).
#[inline]
pub fn feat_bucket(tag: &str, val: &str) -> u16 {
    let mut h: u32 = 0x811C_9DC5;
    for &b in tag.as_bytes() {
        h = (h ^ u32::from(b)).wrapping_mul(0x0100_0193);
    }
    h = (h ^ u32::from(b':')).wrapping_mul(0x0100_0193);
    for &b in val.as_bytes() {
        h = (h ^ u32::from(b)).wrapping_mul(0x0100_0193);
    }
    (h % MAPLE_MNET_INPUT_DIM) as u16
}

/// Splits an identifier/expression on non-alphanumeric separators AND camelCase / acronym
/// transitions, lowercases all tokens, and keeps tokens of length `>= 2`.
///
/// Bit-exact mirror of `split_ident` in `tools/train_mnet.py`:
/// - `"getUserById"` -> `["get", "user", "by", "id"]`
/// - `"HTTPServer"` -> `["http", "server"]`
pub fn split_ident(s: &str) -> Vec<String> {
    let chars: Vec<char> = s.chars().collect();
    let n = chars.len();
    let mut tokens = Vec::new();
    let mut start: Option<usize> = None;

    let flush = |start: &mut Option<usize>, end: usize, tokens: &mut Vec<String>| {
        if let Some(st) = *start {
            if end - st >= 2 {
                let mut tok = String::with_capacity(end - st);
                for &c in &chars[st..end] {
                    tok.push(c.to_ascii_lowercase());
                }
                tokens.push(tok);
            }
            *start = None;
        }
    };

    for i in 0..n {
        let ch = chars[i];
        let is_sep = !ch.is_ascii_alphanumeric();
        if is_sep {
            flush(&mut start, i, &mut tokens);
            continue;
        }
        if start.is_none() {
            start = Some(i);
            continue;
        }
        let prev = chars[i - 1];
        if ch.is_ascii_uppercase()
            && (prev.is_ascii_lowercase()
                || prev.is_ascii_digit()
                || (prev.is_ascii_uppercase() && i + 1 < n && chars[i + 1].is_lowercase()))
        {
            flush(&mut start, i, &mut tokens);
            start = Some(i);
        }
    }
    flush(&mut start, n, &mut tokens);
    tokens
}

/// Extracts sorted, deduplicated sparse feature bucket indices (`0..512`) for a callsite,
/// matching `tools/train_mnet.py`'s `extract_features` bit-for-bit.
pub fn extract_callsite_features(ctx: &CallFeatureInput<'_>) -> Vec<u16> {
    let mut seen = [false; MAPLE_MNET_INPUT_DIM as usize];
    let mut mark = |b: u16| {
        if (b as usize) < seen.len() {
            seen[b as usize] = true;
        }
    };

    for tok in split_ident(ctx.callee_name) {
        mark(feat_bucket("ct", &tok));
    }

    let callee_lower = ctx.callee_name.to_lowercase();
    if !callee_lower.is_empty() {
        mark(feat_bucket("cm", &callee_lower));
        let alnum: Vec<u8> = callee_lower
            .bytes()
            .filter(|b| b.is_ascii_alphanumeric())
            .collect();
        if alnum.len() >= 3 {
            for win in alnum.windows(3) {
                if let Ok(tri) = std::str::from_utf8(win) {
                    mark(feat_bucket("c3", tri));
                }
            }
        }
    }

    for tok in split_ident(ctx.receiver_raw) {
        mark(feat_bucket("rt", &tok));
    }
    for tok in split_ident(ctx.receiver_type) {
        mark(feat_bucket("rt", &tok));
    }

    const AC_STRS: [&str; 5] = ["0", "1", "2", "3", "4"];
    mark(feat_bucket("ac", AC_STRS[ctx.arg_count.min(4)]));

    if !ctx.lang.is_empty() {
        mark(feat_bucket("lg", ctx.lang));
    }
    if ctx.has_sql_tpl {
        mark(feat_bucket("st", "sql"));
    }
    if ctx.has_html_tpl {
        mark(feat_bucket("st", "html"));
    }
    if ctx.has_bash_tpl {
        mark(feat_bucket("st", "bash"));
    }
    if ctx.has_url_arg {
        mark(feat_bucket("st", "url"));
    }
    if ctx.is_in_condition {
        mark(feat_bucket("st", "cond"));
    }
    if ctx.has_out_ref {
        mark(feat_bucket("st", "outref"));
    }

    let mut out = Vec::with_capacity(32);
    for (idx, &present) in seen.iter().enumerate() {
        if present {
            out.push(idx as u16);
        }
    }
    out
}

/// Runs the embedded INT8 model via Maple's assembly `maple_runtime::infer_int8` kernel
/// and returns the raw 24 class logits.
pub fn infer_raw_logits(
    ctx: &CallFeatureInput<'_>,
) -> Option<[i32; MAPLE_MNET_NUM_CLASSES as usize]> {
    let model = loaded_model()?;
    let features = extract_callsite_features(ctx);
    maple_runtime::infer_int8(
        &model.w1,
        &model.b1,
        &model.w2,
        &model.b2,
        model.input_dim,
        model.shift1,
        &features,
    )
    .ok()
}

/// Classifies an unseen external API callsite using Maple's hand-written NEON / SSE2
/// `maple_runtime::infer_int8` assembly kernel with strict high-precision confidence margins.
///
/// Thresholds:
/// - `MNET_CLS_NONE` -> always `None`.
/// - `MNET_CLS_SINK_HEADER_LOG` -> requires `top1_logit >= 3000 && margin >= 1800`.
/// - All other `SOURCE_*` / `SINK_*` -> requires `top1_logit >= 2400 && margin >= 1400`.
/// - `SAN_*`, `GUARD_PRED`, `SAFE_DESER_XML`, `PROPAGATOR` -> requires `top1_logit >= 1800 && margin >= 1000`.
pub fn infer_unseen_api(ctx: &CallFeatureInput<'_>) -> Option<InferredApiRole> {
    if ctx.callee_name.trim().is_empty() {
        return None;
    }
    let logits = infer_raw_logits(ctx)?;

    let mut top1_cls = MNET_CLS_NONE;
    let mut top1_logit = i32::MIN;
    let mut top2_logit = i32::MIN;
    for (cls, &val) in logits.iter().enumerate() {
        if val > top1_logit {
            top2_logit = top1_logit;
            top1_logit = val;
            top1_cls = cls;
        } else if val > top2_logit {
            top2_logit = val;
        }
    }

    if top1_cls == MNET_CLS_NONE {
        return None;
    }

    let (min_logit, min_margin) = match top1_cls {
        MNET_CLS_SINK_HEADER_LOG => (MNET_HEADER_LOG_MIN_LOGIT, MNET_HEADER_LOG_MIN_MARGIN),
        MNET_CLS_SOURCE_HTTP
        | MNET_CLS_SOURCE_ENV_FILE
        | MNET_CLS_SINK_SQLI
        | MNET_CLS_SINK_CMDI
        | MNET_CLS_SINK_XSS
        | MNET_CLS_SINK_PATH
        | MNET_CLS_SINK_SSRF
        | MNET_CLS_SINK_DESER
        | MNET_CLS_SINK_XXE
        | MNET_CLS_SINK_LDAPI
        | MNET_CLS_SINK_XPATHI
        | MNET_CLS_SINK_CODEI
        | MNET_CLS_SINK_REDIRECT => (MNET_SINK_SOURCE_MIN_LOGIT, MNET_SINK_SOURCE_MIN_MARGIN),
        MNET_CLS_PROPAGATOR
        | MNET_CLS_SAN_HTML
        | MNET_CLS_SAN_SQL
        | MNET_CLS_SAN_SHELL
        | MNET_CLS_SAN_PATH
        | MNET_CLS_SAN_URL
        | MNET_CLS_SAN_STRICT
        | MNET_CLS_GUARD_PRED
        | MNET_CLS_SAFE_DESER_XML => (MNET_MIN_LOGIT, MNET_MIN_MARGIN),
        _ => return None,
    };

    let margin = top1_logit.saturating_sub(top2_logit);
    if top1_logit < min_logit || margin < min_margin {
        return None;
    }

    match top1_cls {
        MNET_CLS_SOURCE_HTTP => Some(InferredApiRole::SourceHttp),
        MNET_CLS_SOURCE_ENV_FILE => Some(InferredApiRole::SourceEnvFile),
        MNET_CLS_SINK_SQLI => Some(InferredApiRole::Sink {
            rule_id: 1,
            hazard_mask: HAZ_SQLI,
            secondary_lang: Some("sql"),
        }),
        MNET_CLS_SINK_CMDI => Some(InferredApiRole::Sink {
            rule_id: 2,
            hazard_mask: HAZ_CMDI,
            secondary_lang: Some("bash"),
        }),
        MNET_CLS_SINK_XSS => Some(InferredApiRole::Sink {
            rule_id: 3,
            hazard_mask: HAZ_XSS,
            secondary_lang: Some("html"),
        }),
        MNET_CLS_SINK_PATH => Some(InferredApiRole::Sink {
            rule_id: 4,
            hazard_mask: HAZ_PATH,
            secondary_lang: None,
        }),
        MNET_CLS_SINK_SSRF => Some(InferredApiRole::Sink {
            rule_id: 5,
            hazard_mask: HAZ_SSRF,
            secondary_lang: None,
        }),
        MNET_CLS_SINK_DESER => Some(InferredApiRole::Sink {
            rule_id: 6,
            hazard_mask: HAZ_DESER,
            secondary_lang: None,
        }),
        MNET_CLS_SINK_XXE => Some(InferredApiRole::Sink {
            rule_id: 7,
            hazard_mask: HAZ_XXE,
            secondary_lang: None,
        }),
        MNET_CLS_SINK_LDAPI => Some(InferredApiRole::Sink {
            rule_id: 8,
            hazard_mask: HAZ_LDAPI,
            secondary_lang: None,
        }),
        MNET_CLS_SINK_XPATHI => Some(InferredApiRole::Sink {
            rule_id: 9,
            hazard_mask: HAZ_XPATHI,
            secondary_lang: None,
        }),
        MNET_CLS_SINK_CODEI => Some(InferredApiRole::Sink {
            rule_id: 10,
            hazard_mask: HAZ_CODEI,
            secondary_lang: None,
        }),
        MNET_CLS_SINK_REDIRECT => Some(InferredApiRole::Sink {
            rule_id: 11,
            hazard_mask: HAZ_REDIRECT,
            secondary_lang: None,
        }),
        MNET_CLS_SINK_HEADER_LOG => Some(InferredApiRole::Sink {
            rule_id: 12,
            hazard_mask: HAZ_HEADER,
            secondary_lang: None,
        }),
        MNET_CLS_PROPAGATOR => Some(InferredApiRole::Propagator),
        MNET_CLS_SAN_HTML => Some(InferredApiRole::Sanitize {
            clear_hazards: HAZ_XSS,
            charset: MapleCharSet128::after_html_escape(),
        }),
        MNET_CLS_SAN_SQL => Some(InferredApiRole::Sanitize {
            clear_hazards: HAZ_SQLI,
            charset: MapleCharSet128::ALL.difference(MapleCharSet128::from_bytes(b"'\\")),
        }),
        MNET_CLS_SAN_SHELL => Some(InferredApiRole::Sanitize {
            clear_hazards: HAZ_CMDI,
            charset: MapleCharSet128::alnum().union(MapleCharSet128::from_bytes(b"_.-/")),
        }),
        MNET_CLS_SAN_PATH => Some(InferredApiRole::Sanitize {
            clear_hazards: HAZ_PATH,
            charset: MapleCharSet128::alnum().union(MapleCharSet128::from_bytes(b"_-")),
        }),
        MNET_CLS_SAN_URL => Some(InferredApiRole::Sanitize {
            clear_hazards: HAZ_SSRF | HAZ_REDIRECT | HAZ_XSS,
            charset: MapleCharSet128::urlencoded_alphabet(),
        }),
        MNET_CLS_SAN_STRICT => Some(InferredApiRole::Sanitize {
            clear_hazards: ALL_INJECTION_HAZ,
            charset: MapleCharSet128::alnum().union(MapleCharSet128::from_bytes(b"_-")),
        }),
        MNET_CLS_GUARD_PRED => Some(InferredApiRole::GuardPredicate),
        MNET_CLS_SAFE_DESER_XML => Some(InferredApiRole::SafeDeserXml),
        _ => None,
    }
}
