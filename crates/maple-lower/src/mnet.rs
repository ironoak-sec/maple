//! Zero-dependency assembly INT8 unseen-API, Graph+Structural, and Distributional
//! Config/Secret micro-classifiers (`MNET0002` & `MNET0003`).
//!
//! Embeds the pre-trained sparse-feature 2-layer INT8 MLP weights, extracts feature
//! buckets bit-for-bit identically to the offline trainer, and executes inference
//! via Maple's hand-written AArch64 NEON / x86_64 SSE2 `maple_runtime::infer_int8`
//! assembly kernel.

use std::collections::HashMap;
use std::sync::OnceLock;

use maple_abi::{
    ALL_INJECTION_HAZ, HAZ_CMDI, HAZ_CODEI, HAZ_DESER, HAZ_HEADER, HAZ_LDAPI, HAZ_PATH,
    HAZ_REDIRECT, HAZ_SQLI, HAZ_SSRF, HAZ_XPATHI, HAZ_XSS, HAZ_XXE, MAPLE_MNET_CFG_INPUT_DIM,
    MAPLE_MNET_CFG_NUM_CLASSES, MAPLE_MNET_HIDDEN_DIM, MAPLE_MNET_INPUT_DIM, MAPLE_MNET_MAGIC,
    MAPLE_MNET_NUM_CLASSES, MAPLE_MNET_V3_INPUT_DIM, MAPLE_MNET_V3_MAGIC,
    MAPLE_MNET_V3_NUM_CLASSES, MNET_CFG_BENIGN_SCHEMA, MNET_CFG_HARDCODED_SECRET,
    MNET_CFG_PLACEHOLDER_REF, MNET_CLS_ASSERTION_GUARD, MNET_CLS_FRAMEWORK_SINK_WRAPPER,
    MNET_CLS_GUARD_PRED, MNET_CLS_NONE, MNET_CLS_NONNULL_CONTRACT, MNET_CLS_NULLABLE_CONTRACT,
    MNET_CLS_PROPAGATOR, MNET_CLS_SAFE_DESER_XML, MNET_CLS_SAN_HTML, MNET_CLS_SAN_PATH,
    MNET_CLS_SAN_SHELL, MNET_CLS_SAN_SQL, MNET_CLS_SAN_STRICT, MNET_CLS_SAN_URL,
    MNET_CLS_SINK_CMDI, MNET_CLS_SINK_CODEI, MNET_CLS_SINK_DESER, MNET_CLS_SINK_HEADER_LOG,
    MNET_CLS_SINK_LDAPI, MNET_CLS_SINK_PATH, MNET_CLS_SINK_REDIRECT, MNET_CLS_SINK_SQLI,
    MNET_CLS_SINK_SSRF, MNET_CLS_SINK_XPATHI, MNET_CLS_SINK_XSS, MNET_CLS_SINK_XXE,
    MNET_CLS_SOURCE_ENV_FILE, MNET_CLS_SOURCE_HTTP, MapleCharSet128,
};

const EMBEDDED_MNET_BYTES: &[u8] = include_bytes!("../models/api_role_v2.mnet");
const EMBEDDED_MNET_V3_BYTES: &[u8] = include_bytes!("../models/api_role_v3.mnet");
const EMBEDDED_CFG_MNET_BYTES: &[u8] = include_bytes!("../models/config_secret_v3.mnet");

/// Maximum output classes supported by `maple_infer_int8` assembly kernel.
pub const MNET_MAX_CLASSES: u32 = 64;

/// Number of hashed lexical buckets in the Config/Secret distributional model (`0..128`).
const MNET_CFG_HASH_BUCKETS: u32 = 128;

/// High-precision logit floor required for protective (`SAN_*`, `GUARD_PRED`, `SAFE_DESER_XML`),
/// `PROPAGATOR`, and MNET0003 repo-invariant graph classifications.
pub const MNET_MIN_LOGIT: i32 = 1800;
/// High-precision margin (`top1 - top2`) required for protective, `PROPAGATOR`, and repo-invariant
/// graph classifications.
pub const MNET_MIN_MARGIN: i32 = 1000;
/// Strict logit floor required for speculative `SOURCE_*` and `SINK_*` classifications.
pub const MNET_SINK_SOURCE_MIN_LOGIT: i32 = 2400;
/// Strict margin (`top1 - top2`) required for speculative `SOURCE_*` and `SINK_*` classifications.
pub const MNET_SINK_SOURCE_MIN_MARGIN: i32 = 1400;
/// Stricter logit floor for `MNET_CLS_SINK_HEADER_LOG` to avoid noisy logging FPs.
pub const MNET_HEADER_LOG_MIN_LOGIT: i32 = 3000;
/// Stricter margin for `MNET_CLS_SINK_HEADER_LOG`.
pub const MNET_HEADER_LOG_MIN_MARGIN: i32 = 1800;
/// Minimum top-1 vs top-2 margin required for 3-class distributional config/secret classification.
pub const MNET_CFG_MIN_MARGIN: i32 = 400;

/// Parsed read-only `MNET0002` or `MNET0003` INT8 weights ready for `maple_runtime::infer_int8`.
#[derive(Clone, Debug)]
pub struct LoadedMnet {
    pub w1: Vec<i8>,
    pub b1: [i32; MAPLE_MNET_HIDDEN_DIM as usize],
    pub w2: Vec<i8>,
    pub b2: Vec<i32>,
    pub input_dim: u32,
    pub hidden_dim: u32,
    pub num_classes: u32,
    pub shift1: u32,
}

/// Lexical and structural features describing an external or workspace callsite (`0..512`).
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

/// Whole-repository graph, CFG, belief-ratio, and Pass 1 lattice semantics (`512..768`).
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct GraphContextFeatures {
    pub in_degree: u32,
    pub out_degree: u32,
    pub ret_used_sites: u32,
    pub null_checked_sites: u32,
    pub in_condition_ratio: f32,
    pub const_arg_ratio: f32,
    pub tainted_arg_ratio: f32,
    pub has_body: bool,
    pub is_macro_def: bool,
    pub body_has_noreturn_on_param_guard: bool,
    pub body_has_direct_sink: bool,
    pub body_has_external_source: bool,
    pub body_has_loop: bool,
    pub body_has_branch: bool,
    pub body_inst_count: u32,
    pub is_recursive: bool,
    pub has_http_caller: bool,
    pub has_internal_caller: bool,
    pub is_method_on_class: bool,
    pub returns_bool_or_void: bool,
    pub call_has_null_cmp_arg: bool,
    // Pass 1 Assembly Lattice & Charset Semantics
    pub clears_single_quote: bool,
    pub clears_double_quote: bool,
    pub clears_angle_brackets: bool,
    pub clears_shell_meta: bool,
    pub clears_path_sep: bool,
    pub clears_crlf: bool,
    pub clears_non_alnum: bool,
    pub param_to_ret_taint_preserved: bool,
    pub param_to_ret_sanitized: bool,
    pub param_typestate_out_set: bool,
    pub body_has_regex_or_replace: bool,
    pub body_has_alloc_ret: bool,
}

/// Whole-repository distributional statistics for a configuration key-value pair (`128..256`).
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct ConfigSecretFeatures {
    pub repo_key_freq: u32,
    pub repo_all_upper_ratio: f64,
    pub repo_mean_entropy: f64,
    pub repo_std_entropy: f64,
    pub entropy_zscore: f64,
    pub repo_unique_ratio: f64,
}

/// High-confidence API security role inferred by the embedded assembly INT8 model (`0..24`).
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

/// High-confidence Graph + Structural API/repo-invariant role inferred by MNET0003 (`0..28`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InferredGraphRole {
    Api(InferredApiRole),
    AssertionGuard,
    FrameworkSinkWrapper,
    NullableContract,
    NonnullContract,
}

/// Distributional configuration / hardcoded secret role inferred by MNET0003 (`0..3`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InferredConfigRole {
    BenignSchema,
    HardcodedSecret,
    PlaceholderRef,
}

static LOADED_MODEL: OnceLock<Option<LoadedMnet>> = OnceLock::new();
static LOADED_V3_MODEL: OnceLock<Option<LoadedMnet>> = OnceLock::new();
static LOADED_CFG_MODEL: OnceLock<Option<LoadedMnet>> = OnceLock::new();

/// Parses either an `MNET0002` or `MNET0003` binary image with any valid
/// `input_dim >= 1`, `hidden_dim == 32`, `num_classes in 1..=64`, and `shift1 in 0..=31`.
pub fn parse_mnet_dynamic_bytes(blob: &[u8]) -> Option<LoadedMnet> {
    let magic = blob.get(..8)?;
    if magic != MAPLE_MNET_MAGIC && magic != MAPLE_MNET_V3_MAGIC {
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

    if input_dim == 0
        || hidden_dim != MAPLE_MNET_HIDDEN_DIM
        || num_classes == 0
        || num_classes > MNET_MAX_CLASSES
        || shift1 > 31
    {
        return None;
    }

    let hidden_usize = hidden_dim as usize;
    let w1_len = (input_dim as usize).checked_mul(hidden_usize)?;
    let b1_bytes = hidden_usize.checked_mul(4)?;
    let w2_len = (num_classes as usize).checked_mul(hidden_usize)?;
    let b2_bytes = (num_classes as usize).checked_mul(4)?;

    let w1_start = 24usize;
    let b1_start = w1_start.checked_add(w1_len)?;
    let w2_start = b1_start.checked_add(b1_bytes)?;
    let b2_start = w2_start.checked_add(w2_len)?;
    let expected_len = b2_start.checked_add(b2_bytes)?;

    if blob.len() != expected_len {
        return None;
    }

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

    let mut b2 = Vec::with_capacity(num_classes as usize);
    for i in 0..(num_classes as usize) {
        b2.push(read_i32(b2_start + i * 4)?);
    }

    Some(LoadedMnet {
        w1,
        b1,
        w2,
        b2,
        input_dim,
        hidden_dim,
        num_classes,
        shift1,
    })
}

/// Parses an `MNET0002` or `MNET0003` binary image using 100% safe Rust.
pub fn parse_mnet_bytes(blob: &[u8]) -> Option<LoadedMnet> {
    parse_mnet_dynamic_bytes(blob)
}

/// Serializes quantized INT8 MLP weights into the canonical `MNET0003` 24-byte header format.
pub fn serialize_mnet_v3_bytes(
    input_dim: u32,
    num_classes: u32,
    shift1: u32,
    w1: &[i8],
    b1: &[i32; MAPLE_MNET_HIDDEN_DIM as usize],
    w2: &[i8],
    b2: &[i32],
) -> Option<Vec<u8>> {
    let hidden = MAPLE_MNET_HIDDEN_DIM as usize;
    if input_dim == 0
        || num_classes == 0
        || num_classes > MNET_MAX_CLASSES
        || shift1 > 31
        || w1.len() != (input_dim as usize).checked_mul(hidden)?
        || w2.len() != (num_classes as usize).checked_mul(hidden)?
        || b2.len() != num_classes as usize
    {
        return None;
    }

    let total_len = 24 + w1.len() + hidden * 4 + w2.len() + b2.len() * 4;
    let mut out = Vec::with_capacity(total_len);
    out.extend_from_slice(&MAPLE_MNET_V3_MAGIC);
    out.extend_from_slice(&input_dim.to_le_bytes());
    out.extend_from_slice(&MAPLE_MNET_HIDDEN_DIM.to_le_bytes());
    out.extend_from_slice(&num_classes.to_le_bytes());
    out.extend_from_slice(&shift1.to_le_bytes());
    out.extend(w1.iter().map(|&v| v as u8));
    for &v in b1 {
        out.extend_from_slice(&v.to_le_bytes());
    }
    out.extend(w2.iter().map(|&v| v as u8));
    for &v in b2 {
        out.extend_from_slice(&v.to_le_bytes());
    }
    Some(out)
}

/// Returns the lazily parsed singleton embedded `MNET0003` Graph + Structural API role model (`768 -> 32 -> 28`).
pub fn loaded_v3_model() -> Option<&'static LoadedMnet> {
    LOADED_V3_MODEL
        .get_or_init(|| parse_mnet_dynamic_bytes(EMBEDDED_MNET_V3_BYTES))
        .as_ref()
}

/// Returns the lazily parsed singleton embedded `MNET0003` Distributional Config/Secret model (`256 -> 32 -> 3`).
pub fn loaded_config_secret_model() -> Option<&'static LoadedMnet> {
    LOADED_CFG_MODEL
        .get_or_init(|| parse_mnet_dynamic_bytes(EMBEDDED_CFG_MNET_BYTES))
        .as_ref()
}

/// Returns the lazily parsed singleton embedded `MNET0002` isolated API role model (`512 -> 32 -> 24`).
pub fn loaded_model() -> Option<&'static LoadedMnet> {
    LOADED_MODEL
        .get_or_init(|| parse_mnet_dynamic_bytes(EMBEDDED_MNET_BYTES))
        .as_ref()
}

/// Deterministic 32-bit FNV-1a hash (bit-exact with offline Python trainer).
#[inline]
pub fn fnv1a_32(data: &[u8]) -> u32 {
    let mut h: u32 = 0x811C_9DC5;
    for &b in data {
        h = (h ^ u32::from(b)).wrapping_mul(0x0100_0193);
    }
    h
}

/// Hashes `"{tag}:{val}"` modulo `modulo` using 32-bit FNV-1a.
#[inline]
pub fn feat_bucket_mod(tag: &str, val: &str, modulo: u32) -> u16 {
    let mut h: u32 = 0x811C_9DC5;
    for &b in tag.as_bytes() {
        h = (h ^ u32::from(b)).wrapping_mul(0x0100_0193);
    }
    h = (h ^ u32::from(b':')).wrapping_mul(0x0100_0193);
    for &b in val.as_bytes() {
        h = (h ^ u32::from(b)).wrapping_mul(0x0100_0193);
    }
    (h % modulo) as u16
}

/// Hashes `"{tag}:{val}"` into `0..MAPLE_MNET_INPUT_DIM` (`0..512`).
#[inline]
pub fn feat_bucket(tag: &str, val: &str) -> u16 {
    feat_bucket_mod(tag, val, MAPLE_MNET_INPUT_DIM)
}

/// Splits an identifier/expression on non-alphanumeric separators AND camelCase / acronym
/// transitions, lowercases all tokens, and keeps tokens of length `>= 2`.
///
/// Examples:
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

fn mark_callsite_lexical_buckets(ctx: &CallFeatureInput<'_>, seen: &mut [bool]) {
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
}

/// Extracts sorted, deduplicated sparse feature bucket indices (`0..512`) for a callsite.
pub fn extract_callsite_features(ctx: &CallFeatureInput<'_>) -> Vec<u16> {
    let mut seen = [false; MAPLE_MNET_INPUT_DIM as usize];
    mark_callsite_lexical_buckets(ctx, &mut seen);

    let mut out = Vec::with_capacity(32);
    for (idx, &present) in seen.iter().enumerate() {
        if present {
            out.push(idx as u16);
        }
    }
    out
}

/// Extracts sorted, deduplicated sparse feature bucket indices (`0..768`) combining
/// callsite lexical features (`0..512`) and dedicated zero-collision Pass 1.5 Graph +
/// Structural + Lattice features (`512..768`) per the canonical `MNET0003` specification.
pub fn extract_callsite_and_graph_features(
    call: &CallFeatureInput<'_>,
    graph: Option<&GraphContextFeatures>,
) -> Vec<u16> {
    let mut seen = [false; MAPLE_MNET_V3_INPUT_DIM as usize];
    mark_callsite_lexical_buckets(call, &mut seen[..MAPLE_MNET_INPUT_DIM as usize]);

    if let Some(g) = graph {
        let mut set = |idx: usize, cond: bool| {
            if cond && idx < seen.len() {
                seen[idx] = true;
            }
        };

        let null_check_ratio = if g.ret_used_sites > 0 {
            f64::from(g.null_checked_sites) / f64::from(g.ret_used_sites)
        } else {
            0.0
        };

        // 512: has_repo_graph_context
        set(512, true);

        // In-degree thermometer (513..520)
        set(513, g.in_degree == 0);
        set(514, g.in_degree >= 1);
        set(515, g.in_degree >= 2);
        set(516, g.in_degree >= 4);
        set(517, g.in_degree >= 8);
        set(518, g.in_degree >= 16);
        set(519, g.in_degree >= 32);

        // Out-degree thermometer (520..524)
        set(520, g.out_degree == 0);
        set(521, g.out_degree >= 1);
        set(522, g.out_degree >= 3);
        set(523, g.out_degree >= 8);

        // Caller null-check belief ratio (524..533)
        set(524, g.ret_used_sites >= 3);
        set(525, g.ret_used_sites >= 6);
        set(526, g.ret_used_sites >= 12);
        set(527, g.ret_used_sites >= 3 && null_check_ratio == 0.0);
        set(528, g.ret_used_sites >= 3 && null_check_ratio < 0.15);
        set(529, g.ret_used_sites >= 3 && null_check_ratio >= 0.25);
        set(530, g.ret_used_sites >= 3 && null_check_ratio >= 0.50);
        set(531, g.ret_used_sites >= 3 && null_check_ratio >= 0.70);
        set(532, g.ret_used_sites >= 3 && null_check_ratio >= 0.85);

        // Call-site context ratios (533..544)
        set(533, g.in_condition_ratio >= 0.25);
        set(534, g.in_condition_ratio >= 0.50);
        set(535, g.in_condition_ratio >= 0.75);
        set(536, g.const_arg_ratio >= 0.25);
        set(537, g.const_arg_ratio >= 0.50);
        set(538, g.const_arg_ratio >= 0.75);
        set(539, g.const_arg_ratio >= 0.90);
        set(540, g.in_degree >= 2 && g.tainted_arg_ratio == 0.0);
        set(541, g.tainted_arg_ratio >= 0.25);
        set(542, g.tainted_arg_ratio >= 0.50);
        set(543, g.tainted_arg_ratio >= 0.75);

        // Body CFG & Macro Structural Semantics (544..560)
        set(544, g.has_body);
        set(545, g.is_macro_def);
        set(546, g.body_has_noreturn_on_param_guard);
        set(547, g.body_has_direct_sink);
        set(548, g.body_has_external_source);
        set(549, g.body_has_loop);
        set(550, g.body_has_branch);
        set(551, g.has_body && g.body_inst_count <= 8);
        set(552, g.has_body && (9..=40).contains(&g.body_inst_count));
        set(553, g.has_body && g.body_inst_count > 40);
        set(554, g.is_recursive);
        set(555, g.has_http_caller);
        set(556, g.has_internal_caller);
        set(557, g.is_method_on_class);
        set(558, g.returns_bool_or_void);
        set(559, g.call_has_null_cmp_arg);

        // Pass 1 Assembly Lattice & Charset Semantics (560..572)
        set(560, g.clears_single_quote);
        set(561, g.clears_double_quote);
        set(562, g.clears_angle_brackets);
        set(563, g.clears_shell_meta);
        set(564, g.clears_path_sep);
        set(565, g.clears_crlf);
        set(566, g.clears_non_alnum);
        set(567, g.param_to_ret_taint_preserved);
        set(568, g.param_to_ret_sanitized);
        set(569, g.param_typestate_out_set);
        set(570, g.body_has_regex_or_replace);
        set(571, g.body_has_alloc_ret);

        // High-Signal Pairwise Interaction Buckets (572..592)
        set(
            572,
            g.body_has_noreturn_on_param_guard && (g.in_degree >= 1 || g.is_macro_def),
        );
        set(
            573,
            g.body_has_noreturn_on_param_guard && g.call_has_null_cmp_arg,
        );
        set(
            574,
            g.body_has_direct_sink
                && g.has_internal_caller
                && !g.has_http_caller
                && !g.body_has_external_source,
        );
        set(
            575,
            g.body_has_direct_sink
                && g.in_degree >= 2
                && !g.has_http_caller
                && !g.body_has_external_source,
        );
        set(
            576,
            g.body_has_direct_sink
                && g.is_method_on_class
                && !g.body_has_external_source
                && g.tainted_arg_ratio == 0.0,
        );
        set(577, g.ret_used_sites >= 4 && null_check_ratio >= 0.70);
        set(578, g.ret_used_sites >= 4 && null_check_ratio < 0.15);
        set(579, g.ret_used_sites >= 8 && null_check_ratio == 0.0);
        set(
            580,
            g.clears_angle_brackets && !g.body_has_direct_sink && g.param_to_ret_sanitized,
        );
        set(
            581,
            g.clears_single_quote && !g.body_has_direct_sink && g.param_to_ret_sanitized,
        );
        set(
            582,
            g.clears_shell_meta && !g.body_has_direct_sink && g.param_to_ret_sanitized,
        );
        set(
            583,
            g.clears_path_sep && !g.body_has_direct_sink && g.param_to_ret_sanitized,
        );
        set(584, g.clears_non_alnum && !g.body_has_direct_sink);
        set(
            585,
            g.in_condition_ratio >= 0.50 && g.returns_bool_or_void && !g.body_has_direct_sink,
        );
        set(
            586,
            g.is_macro_def && g.call_has_null_cmp_arg && g.in_degree >= 2,
        );
        set(587, g.body_has_external_source && !g.has_internal_caller);
        set(588, g.body_has_direct_sink && g.body_has_external_source);
        set(589, g.body_has_direct_sink && g.has_http_caller);
        set(
            590,
            g.in_degree == 0
                && g.body_has_direct_sink
                && !g.body_has_external_source
                && g.is_method_on_class,
        );
        set(
            591,
            g.const_arg_ratio >= 0.75 && g.body_has_direct_sink && !g.body_has_external_source,
        );
    }

    let mut out = Vec::with_capacity(48);
    for (idx, &present) in seen.iter().enumerate() {
        if present {
            out.push(idx as u16);
        }
    }
    out
}

/// Computes exact Shannon entropy in bits per character for `s`.
pub fn shannon_entropy(s: &str) -> f64 {
    let mut ascii_counts = [0u32; 128];
    let mut non_ascii: HashMap<char, u32> = HashMap::new();
    let mut total = 0usize;

    for ch in s.chars() {
        total += 1;
        let code = ch as u32;
        if code < 128 {
            ascii_counts[code as usize] += 1;
        } else {
            *non_ascii.entry(ch).or_insert(0) += 1;
        }
    }
    if total == 0 {
        return 0.0;
    }

    let total_f = total as f64;
    let mut entropy = 0.0f64;
    for &c in &ascii_counts {
        if c > 0 {
            let p = f64::from(c) / total_f;
            entropy -= p * p.log2();
        }
    }
    for &c in non_ascii.values() {
        if c > 0 {
            let p = f64::from(c) / total_f;
            entropy -= p * p.log2();
        }
    }
    entropy
}

fn has_prefix_delim_high_entropy(value: &str) -> bool {
    let bytes = value.as_bytes();
    let len = bytes.len();
    if len < 19 || value.chars().any(char::is_whitespace) {
        return false;
    }
    let max_pos = len.saturating_sub(17).min(12);
    for pos in 2..=max_pos {
        if !matches!(bytes[pos], b'_' | b'-' | b':') {
            continue;
        }
        let prefix = &bytes[..pos];
        if !prefix[0].is_ascii_alphabetic()
            || !prefix
                .iter()
                .all(|b| b.is_ascii_alphanumeric() || *b == b'_')
        {
            continue;
        }
        let suffix = &value[pos + 1..];
        if suffix.len() < 16 {
            continue;
        }
        let s_bytes = suffix.as_bytes();
        let s_all_upper = s_bytes.iter().all(|b| b.is_ascii_uppercase() || *b == b'_');
        let s_all_lower = s_bytes
            .iter()
            .all(|b| b.is_ascii_lowercase() || *b == b'_' || *b == b'-');
        if !s_all_upper && !s_all_lower && shannon_entropy(suffix) >= 3.3 {
            return true;
        }
    }
    false
}

fn has_template_or_env_marker(value: &str) -> bool {
    let trimmed = value.trim();
    if trimmed.contains("${") || trimmed.contains("{{") || trimmed.contains("%s") {
        return true;
    }
    let bytes = trimmed.as_bytes();
    if bytes.len() >= 2 && bytes[0] == b'$' && bytes[1].is_ascii_alphabetic() {
        return true;
    }
    if bytes.len() >= 3 && bytes[0] == b'<' && bytes[bytes.len() - 1] == b'>' {
        return true;
    }
    let lower = trimmed.to_ascii_lowercase();
    lower.starts_with("env:")
        || lower.starts_with("vault:")
        || lower.starts_with("arn:")
        || lower.starts_with("ssm:")
}

/// Extracts sorted, deduplicated sparse feature bucket indices (`0..256`) for the
/// `MNET0003` Distributional Config/Secret Anomaly Model (`256 -> 32 -> 3`).
pub fn extract_config_secret_features(
    key_tokens: &[&str],
    section_tokens: &[&str],
    value: &str,
    stats: &ConfigSecretFeatures,
) -> Vec<u16> {
    let mut seen = [false; MAPLE_MNET_CFG_INPUT_DIM as usize];
    let mut set = |idx: usize, cond: bool| {
        if cond && idx < seen.len() {
            seen[idx] = true;
        }
    };

    // Buckets 0..128: hashed key & section tokens
    for &tok in key_tokens {
        let lower = tok.trim().to_ascii_lowercase();
        if !lower.is_empty() {
            let b = feat_bucket_mod("kt", &lower, MNET_CFG_HASH_BUCKETS) as usize;
            set(b, true);
        }
    }
    for &tok in section_tokens {
        let lower = tok.trim().to_ascii_lowercase();
        if !lower.is_empty() {
            let b = feat_bucket_mod("ks", &lower, MNET_CFG_HASH_BUCKETS) as usize;
            set(b, true);
        }
    }

    let entropy = shannon_entropy(value);
    let bytes = value.as_bytes();
    let len = value.len();

    // Value Shannon entropy (bits/char, 128..136)
    set(128, entropy < 1.8);
    set(129, entropy >= 2.0);
    set(130, entropy >= 2.5);
    set(131, entropy >= 3.0);
    set(132, entropy >= 3.5);
    set(133, entropy >= 4.0);
    set(134, entropy >= 4.5);
    set(135, entropy >= 5.0);

    // Repo key-name frequency (136..142)
    set(136, stats.repo_key_freq == 1);
    set(137, stats.repo_key_freq >= 2);
    set(138, stats.repo_key_freq >= 5);
    set(139, stats.repo_key_freq >= 15);
    set(140, stats.repo_key_freq >= 50);
    set(141, stats.repo_key_freq >= 100);

    // Repo distribution & z-score (142..152)
    set(
        142,
        stats.repo_key_freq >= 5 && stats.repo_all_upper_ratio >= 0.50,
    );
    set(
        143,
        stats.repo_key_freq >= 5 && stats.repo_all_upper_ratio >= 0.80,
    );
    set(
        144,
        stats.repo_key_freq >= 5 && stats.repo_all_upper_ratio >= 0.95,
    );
    set(
        145,
        stats.repo_key_freq >= 5 && stats.repo_mean_entropy < 3.4,
    );
    set(146, stats.repo_key_freq >= 5 && stats.entropy_zscore >= 1.5);
    set(147, stats.repo_key_freq >= 5 && stats.entropy_zscore >= 2.5);
    set(148, stats.repo_key_freq >= 5 && stats.entropy_zscore >= 3.5);
    set(149, stats.repo_key_freq >= 5 && stats.entropy_zscore <= 0.5);
    set(
        150,
        stats.repo_key_freq >= 1 && stats.repo_unique_ratio <= 0.30,
    );
    set(
        151,
        stats.repo_key_freq >= 1 && stats.repo_unique_ratio >= 0.85,
    );

    // Value lexical/character-class structure (152..168)
    let has_upper = bytes.iter().any(|b| b.is_ascii_uppercase());
    let has_lower = bytes.iter().any(|b| b.is_ascii_lowercase());
    let has_digit = bytes.iter().any(|b| b.is_ascii_digit());
    let has_symbol = bytes
        .iter()
        .any(|b| !b.is_ascii_alphanumeric() && !b.is_ascii_whitespace());
    let is_all_upper_alpha_or_underscore = !value.is_empty()
        && has_upper
        && bytes.iter().all(|b| b.is_ascii_uppercase() || *b == b'_');
    let is_all_lower_alpha_or_underscore = !value.is_empty()
        && has_lower
        && bytes
            .iter()
            .all(|b| b.is_ascii_lowercase() || *b == b'_' || *b == b'-');
    let has_mixed_case_and_digit = has_upper && has_lower && has_digit;
    let is_hex_string_ge16 = len >= 16 && bytes.iter().all(|b| b.is_ascii_hexdigit());
    let char_classes =
        u8::from(has_upper) + u8::from(has_lower) + u8::from(has_digit) + u8::from(has_symbol);
    let is_base64_or_token_shape = len >= 20
        && bytes
            .iter()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_' | b'+' | b'/' | b'='))
        && (char_classes >= 3 || entropy >= 3.8);
    let has_prefix_delim = has_prefix_delim_high_entropy(value);
    let has_tpl_or_env = has_template_or_env_marker(value);
    let has_whitespace = value.chars().any(char::is_whitespace);
    let is_single_dictionary_shape =
        !value.is_empty() && len <= 16 && bytes.iter().all(|b| b.is_ascii_alphabetic());
    let is_compound_secret_key = key_tokens.len() >= 2;
    let is_bare_single_word_key = key_tokens.len() == 1;
    let is_pem_header = value.contains("-----BEGIN") && value.contains("PRIVATE KEY");

    set(152, is_all_upper_alpha_or_underscore);
    set(153, is_all_lower_alpha_or_underscore);
    set(154, has_upper);
    set(155, has_lower);
    set(156, has_digit);
    set(157, has_symbol);
    set(158, has_mixed_case_and_digit);
    set(159, is_hex_string_ge16);
    set(160, is_base64_or_token_shape);
    set(161, has_prefix_delim);
    set(162, has_tpl_or_env);
    set(163, has_whitespace);
    set(164, is_single_dictionary_shape);
    set(165, is_compound_secret_key);
    set(166, is_bare_single_word_key);
    set(167, is_pem_header);

    // Value length thermometer (168..175)
    set(168, len < 8);
    set(169, len >= 8);
    set(170, len >= 12);
    set(171, len >= 16);
    set(172, len >= 24);
    set(173, len >= 32);
    set(174, len >= 48);

    // Pairwise interaction buckets (175..184)
    set(
        175,
        is_all_upper_alpha_or_underscore
            && stats.repo_key_freq >= 5
            && stats.repo_all_upper_ratio >= 0.80,
    );
    set(
        176,
        is_all_upper_alpha_or_underscore && is_bare_single_word_key && !has_digit,
    );
    set(177, has_mixed_case_and_digit && len >= 16 && entropy >= 3.5);
    set(
        178,
        is_compound_secret_key && len >= 12 && !has_tpl_or_env && !is_all_upper_alpha_or_underscore,
    );
    set(
        179,
        stats.entropy_zscore >= 2.5 && entropy >= 3.5 && len >= 16,
    );
    set(
        180,
        is_single_dictionary_shape && is_bare_single_word_key && entropy < 3.5,
    );
    set(181, has_prefix_delim && !has_tpl_or_env);
    set(182, is_pem_header);
    set(183, is_hex_string_ge16 && entropy >= 3.0);

    let mut out = Vec::with_capacity(32);
    for (idx, &present) in seen.iter().enumerate() {
        if present {
            out.push(idx as u16);
        }
    }
    out
}

/// Evaluates any loaded `MNET0002` or `MNET0003` model (`input_dim >= 1`, `hidden_dim == 32`,
/// `num_classes in 1..=64`) using Maple's hand-written AArch64 NEON / x86_64 SSE2
/// `maple_runtime::infer_int8` assembly kernel.
///
/// Output classes are tiled in exact 24-class slices (zero-padding any partial tail slice)
/// so the output vector is bit-for-bit identical to direct multi-class assembly execution.
pub fn infer_dynamic_logits(model: &LoadedMnet, features: &[u16]) -> Option<Vec<i32>> {
    let hidden = MAPLE_MNET_HIDDEN_DIM as usize;
    let num_classes = model.num_classes as usize;
    if model.input_dim == 0
        || model.hidden_dim != MAPLE_MNET_HIDDEN_DIM
        || num_classes == 0
        || model.num_classes > MNET_MAX_CLASSES
        || model.shift1 > 31
        || model.w1.len() != (model.input_dim as usize).checked_mul(hidden)?
        || model.w2.len() != num_classes.checked_mul(hidden)?
        || model.b2.len() != num_classes
    {
        return None;
    }

    let chunk = MAPLE_MNET_NUM_CLASSES as usize;
    let mut out = Vec::with_capacity(num_classes);
    let mut offset = 0usize;

    while offset < num_classes {
        let take = (num_classes - offset).min(chunk);
        let tile = if take == chunk {
            let w2_slice = &model.w2[offset * hidden..(offset + chunk) * hidden];
            let mut b2_tile = [0i32; MAPLE_MNET_NUM_CLASSES as usize];
            b2_tile.copy_from_slice(&model.b2[offset..offset + chunk]);
            maple_runtime::infer_int8(
                &model.w1,
                &model.b1,
                w2_slice,
                &b2_tile,
                model.input_dim,
                model.shift1,
                features,
            )
            .ok()?
        } else {
            let mut w2_tile = [0i8; (MAPLE_MNET_NUM_CLASSES * MAPLE_MNET_HIDDEN_DIM) as usize];
            let mut b2_tile = [0i32; MAPLE_MNET_NUM_CLASSES as usize];
            w2_tile[..take * hidden]
                .copy_from_slice(&model.w2[offset * hidden..(offset + take) * hidden]);
            b2_tile[..take].copy_from_slice(&model.b2[offset..offset + take]);
            maple_runtime::infer_int8(
                &model.w1,
                &model.b1,
                &w2_tile,
                &b2_tile,
                model.input_dim,
                model.shift1,
                features,
            )
            .ok()?
        };
        out.extend_from_slice(&tile[..take]);
        offset += take;
    }

    Some(out)
}

/// Runs the embedded INT8 model via Maple's assembly `maple_runtime::infer_int8` kernel
/// and returns the raw 24 API-role class logits.
pub fn infer_raw_logits(
    ctx: &CallFeatureInput<'_>,
) -> Option<[i32; MAPLE_MNET_NUM_CLASSES as usize]> {
    let model = loaded_model()?;
    let features = extract_callsite_features(ctx);
    let logits = infer_dynamic_logits(model, &features)?;
    if logits.len() < MAPLE_MNET_NUM_CLASSES as usize {
        return None;
    }
    let mut out = [0i32; MAPLE_MNET_NUM_CLASSES as usize];
    out.copy_from_slice(&logits[..MAPLE_MNET_NUM_CLASSES as usize]);
    Some(out)
}

fn map_api_role_class(cls: usize) -> Option<InferredApiRole> {
    match cls {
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

fn top_two_classes(logits: &[i32]) -> (usize, i32, i32) {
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
    (top1_cls, top1_logit, top2_logit)
}

fn thresholds_for_role_class(cls: usize) -> Option<(i32, i32)> {
    match cls {
        MNET_CLS_SINK_HEADER_LOG => Some((MNET_HEADER_LOG_MIN_LOGIT, MNET_HEADER_LOG_MIN_MARGIN)),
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
        | MNET_CLS_SINK_REDIRECT => Some((MNET_SINK_SOURCE_MIN_LOGIT, MNET_SINK_SOURCE_MIN_MARGIN)),
        MNET_CLS_PROPAGATOR
        | MNET_CLS_SAN_HTML
        | MNET_CLS_SAN_SQL
        | MNET_CLS_SAN_SHELL
        | MNET_CLS_SAN_PATH
        | MNET_CLS_SAN_URL
        | MNET_CLS_SAN_STRICT
        | MNET_CLS_GUARD_PRED
        | MNET_CLS_SAFE_DESER_XML
        | MNET_CLS_ASSERTION_GUARD
        | MNET_CLS_FRAMEWORK_SINK_WRAPPER
        | MNET_CLS_NULLABLE_CONTRACT
        | MNET_CLS_NONNULL_CONTRACT => Some((MNET_MIN_LOGIT, MNET_MIN_MARGIN)),
        _ => None,
    }
}

fn has_network_receiver_stem(receiver_raw: &str, receiver_type: &str) -> bool {
    const STEMS: &[&str] = &[
        "http",
        "url",
        "net",
        "fetch",
        "axios",
        "client",
        "request",
        "req",
        "api",
        "rest",
        "sock",
        "conn",
        "session",
        "agent",
        "got",
        "ky",
        "web",
        "curl",
        "transport",
        "proxy",
        "endpoint",
        "service",
    ];
    let r_raw = receiver_raw.to_ascii_lowercase();
    let r_type = receiver_type.to_ascii_lowercase();
    STEMS
        .iter()
        .any(|s| r_raw.contains(s) || r_type.contains(s))
}

fn is_terminal_std_stream_receiver(receiver_raw: &str) -> bool {
    let recv_lower = receiver_raw.trim().to_ascii_lowercase();
    let recv_norm = recv_lower.trim_end_matches("()");
    matches!(
        recv_norm,
        "stdout"
            | "stderr"
            | "sys.stdout"
            | "sys.stderr"
            | "process.stdout"
            | "process.stderr"
            | "os.stdout"
            | "os.stderr"
            | "io.stdout"
            | "io.stderr"
    ) || recv_norm.ends_with(".stdout")
        || recv_norm.ends_with(".stderr")
        || recv_norm.ends_with("::stdout")
        || recv_norm.ends_with("::stderr")
}

fn is_mnet_sink_class(cls: usize) -> bool {
    matches!(
        cls,
        MNET_CLS_SINK_SQLI
            | MNET_CLS_SINK_CMDI
            | MNET_CLS_SINK_XSS
            | MNET_CLS_SINK_PATH
            | MNET_CLS_SINK_SSRF
            | MNET_CLS_SINK_DESER
            | MNET_CLS_SINK_XXE
            | MNET_CLS_SINK_LDAPI
            | MNET_CLS_SINK_XPATHI
            | MNET_CLS_SINK_CODEI
            | MNET_CLS_SINK_REDIRECT
            | MNET_CLS_SINK_HEADER_LOG
    )
}

fn effective_receiver_raw<'a>(ctx: &'a CallFeatureInput<'a>) -> &'a str {
    let raw = ctx.receiver_raw.trim();
    if !raw.is_empty() {
        return raw;
    }
    let callee = ctx.callee_name.trim();
    if let Some(pos) = callee.rfind(['.', ':', '>']) {
        let prefix = callee[..pos].trim_end_matches([':', '-']).trim();
        if !prefix.is_empty() {
            return prefix;
        }
    }
    ""
}

fn strip_type_wrappers(ty: &str) -> &str {
    let base = ty
        .split(['<', '['])
        .next()
        .unwrap_or(ty)
        .trim()
        .trim_matches(|c: char| matches!(c, '*' | '&' | '?'));
    base.rsplit(['.', ':', '/']).next().unwrap_or(base).trim()
}

fn is_known_container_type(receiver_type: &str) -> bool {
    let leaf = strip_type_wrappers(receiver_type).to_ascii_lowercase();
    if leaf.is_empty() {
        return false;
    }
    if matches!(
        leaf.as_str(),
        "map"
            | "weakmap"
            | "set"
            | "weakset"
            | "dict"
            | "hashmap"
            | "btreemap"
            | "treemap"
            | "hashtable"
            | "dictionary"
            | "cache"
            | "lrucache"
            | "list"
            | "arraylist"
            | "linkedlist"
            | "array"
            | "vec"
            | "vector"
            | "table"
            | "headers"
            | "params"
            | "urlsearchparams"
            | "ordereddict"
            | "defaultdict"
            | "unordered_map"
            | "unordered_set"
            | "concurrenthashmap"
            | "linkedhashmap"
            | "hashset"
            | "treeset"
            | "btreeset"
    ) {
        return true;
    }
    split_ident(strip_type_wrappers(receiver_type))
        .last()
        .is_some_and(|tok| {
            matches!(
                tok.as_str(),
                "map"
                    | "set"
                    | "dict"
                    | "dictionary"
                    | "cache"
                    | "list"
                    | "array"
                    | "vec"
                    | "table"
                    | "headers"
                    | "params"
            )
        })
}

fn has_container_receiver_stem(receiver_raw: &str) -> bool {
    let tail = receiver_raw
        .trim()
        .rsplit(['.', ':', '>'])
        .next()
        .unwrap_or(receiver_raw)
        .trim()
        .trim_end_matches("()");
    if tail.is_empty() {
        return false;
    }
    split_ident(tail).last().is_some_and(|tok| {
        matches!(
            tok.as_str(),
            "map"
                | "maps"
                | "dict"
                | "dicts"
                | "cache"
                | "caches"
                | "set"
                | "sets"
                | "list"
                | "lists"
                | "table"
                | "tables"
                | "store"
                | "stores"
                | "config"
                | "configs"
                | "headers"
                | "params"
                | "registry"
                | "index"
                | "tree"
                | "queue"
                | "stack"
        )
    })
}

fn is_regex_pattern_type(receiver_type: &str) -> bool {
    let raw_lower = receiver_type
        .split(['<', '['])
        .next()
        .unwrap_or(receiver_type)
        .trim()
        .trim_matches(|c: char| matches!(c, '*' | '&' | '?'))
        .to_ascii_lowercase();
    if raw_lower.is_empty() {
        return false;
    }
    if matches!(
        raw_lower.as_str(),
        "re.pattern" | "pattern" | "regex" | "regexp"
    ) {
        return true;
    }
    let leaf = raw_lower
        .rsplit(['.', ':', '/'])
        .next()
        .unwrap_or(&raw_lower);
    matches!(leaf, "pattern" | "regex" | "regexp")
}

fn has_ldap_receiver_stem(receiver_raw: &str, receiver_type: &str) -> bool {
    const STEMS: &[&str] = &[
        "ldap",
        "dircontext",
        "dir_context",
        "directory",
        "active_directory",
        "activedirectory",
        "ad_conn",
        "adconn",
    ];
    let r_raw = receiver_raw.to_ascii_lowercase();
    let r_type = receiver_type.to_ascii_lowercase();
    STEMS
        .iter()
        .any(|s| r_raw.contains(s) || r_type.contains(s))
}

fn is_suppressed_mnet_sink(ctx: &CallFeatureInput<'_>, cls: usize) -> bool {
    let leaf = ctx
        .callee_name
        .rsplit(['.', ':', '>'])
        .next()
        .unwrap_or(ctx.callee_name)
        .to_ascii_lowercase();
    let recv = effective_receiver_raw(ctx);

    // Complete C Free-Function Law: C has no external OO methods or namespaces; struct
    // function-pointer callbacks (`bevf->process_in`, `mt->unlink`, `ops->open`,
    // `mod->system`, etc.) are never POSIX/libc/external injection sinks.
    // Strictly scoped to C (`ctx.lang == "c"`), preserving C++ (`"cpp"`).
    if ctx.lang == "c" && !recv.is_empty() && is_mnet_sink_class(cls) {
        return true;
    }

    // Container Accessor SSRF Law:
    // - Non-HTTP-verb accessors (`.set`, `.has`, `.add`, `.push`, `.pop`, `.find`, `.lookup`)
    //   never issue outbound HTTP requests even when storing/looking up a URL value.
    // - HTTP-verb accessors (`.get`, `.put`, `.delete`) suppress SSRF when there is no URL arg
    //   and no network receiver stem, OR when the receiver is a known container type or pure
    //   container noun (e.g. `Map.get(href)`, `cache.get(url)`), while preserving unseen HTTP
    //   clients such as `c.Get("https://" + host)`.
    if cls == MNET_CLS_SINK_SSRF {
        let has_network_type = has_network_receiver_stem("", ctx.receiver_type);
        let is_container = is_known_container_type(ctx.receiver_type)
            || (!has_network_type && has_container_receiver_stem(recv));
        let is_network = has_network_receiver_stem(recv, ctx.receiver_type);

        if matches!(
            leaf.as_str(),
            "set" | "has" | "add" | "push" | "pop" | "find" | "lookup"
        ) && (is_container || !is_network)
        {
            return true;
        }

        if matches!(leaf.as_str(), "get" | "put" | "delete")
            && (is_container || (!ctx.has_url_arg && !is_network))
        {
            return true;
        }
    }

    // Terminal stdout/stderr stream & Go `fmt.Print*` Non-XSS Invariant:
    // Writing to stdout/stderr is never HTML browser XSS.
    // Explicitly preserves Go `fmt.Fprintf`/`fmt.Fprint`/`fmt.Fprintln` (which write to an
    // arbitrary `io.Writer` such as `http.ResponseWriter`), and for C `fprintf` suppresses
    // ONLY `MNET_CLS_SINK_XSS` (never CWE-134 format string or other sink classes).
    if cls == MNET_CLS_SINK_XSS {
        let recv_norm = recv.to_ascii_lowercase();
        let recv_norm = recv_norm.trim_end_matches("()");

        if is_terminal_std_stream_receiver(recv)
            && matches!(
                leaf.as_str(),
                "write" | "writeln" | "write_all" | "print" | "println" | "printf" | "format"
            )
        {
            return true;
        }

        // Go `fmt.Print`, `fmt.Printf`, `fmt.Println` write strictly to `os.Stdout`.
        if recv_norm == "fmt" && matches!(leaf.as_str(), "print" | "printf" | "println") {
            return true;
        }

        // Bare stdout builtins (`print`, `println`, `puts`) when receiver is empty (excluding PHP
        // where bare `print` writes to the HTTP response) or `fmt`/`io`/`console`/`stdout`/`stderr`.
        if matches!(leaf.as_str(), "print" | "println" | "puts")
            && ((recv_norm.is_empty() && !matches!(ctx.lang, "php" | "php_only"))
                || matches!(recv_norm, "fmt" | "io" | "console" | "stdout" | "stderr")
                || is_terminal_std_stream_receiver(recv))
        {
            return true;
        }

        // C `printf` / `fprintf` write to terminal/FILE* streams, never browser HTML DOM XSS.
        if ctx.lang == "c" && matches!(leaf.as_str(), "printf" | "fprintf") {
            return true;
        }
    }

    // Domain-compatible receiver guard for speculative LDAPI:
    // Regex/Pattern receivers (`re.Pattern`, `Pattern`, `Regex`, `Regexp`) and 0/1-arg
    // boolean-condition `.search`/`.match` calls without an LDAP receiver stem are pattern
    // matching, not LDAP queries (multi-arg `conn.search(base_dn, filter)` is preserved).
    if cls == MNET_CLS_SINK_LDAPI
        && (is_regex_pattern_type(ctx.receiver_type)
            || (ctx.is_in_condition
                && ctx.arg_count <= 1
                && matches!(leaf.as_str(), "search" | "match")
                && !has_ldap_receiver_stem(recv, ctx.receiver_type)))
    {
        return true;
    }

    // Pure in-memory buffer/slice mutations never perform filesystem path I/O.
    if cls == MNET_CLS_SINK_PATH
        && matches!(
            leaf.as_str(),
            "extend_from_slice" | "copy_from_slice" | "push_str" | "append_bytes"
        )
    {
        return true;
    }

    // Pure in-memory string/buffer builder methods (`StringBuilder.append`, `StringBuffer.append`,
    // Kotlin `buildString { append(...) }`, `appendLine`, `appendCodePoint`, `push_str`, etc.)
    // construct strings in memory and NEVER execute SQL queries (any SQLi fires when the built
    // string actually reaches a database execution sink).
    if cls == MNET_CLS_SINK_SQLI {
        let rtype_lower = ctx.receiver_type.to_ascii_lowercase();
        let is_str_builder_type = rtype_lower.contains("stringbuilder")
            || rtype_lower.contains("stringbuffer")
            || rtype_lower.contains("stringwriter")
            || rtype_lower.contains("chararraywriter")
            || rtype_lower.contains("strings.builder")
            || rtype_lower.contains("bytes.buffer");
        if is_str_builder_type
            || matches!(
                leaf.as_str(),
                "append"
                    | "appendline"
                    | "appendcodepoint"
                    | "push_str"
                    | "extend_from_slice"
                    | "copy_from_slice"
                    | "append_bytes"
            )
        {
            return true;
        }
    }

    false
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
    let (top1_cls, top1_logit, top2_logit) = top_two_classes(&logits);
    if top1_cls == MNET_CLS_NONE {
        return None;
    }
    let (min_logit, min_margin) = thresholds_for_role_class(top1_cls)?;
    let margin = top1_logit.saturating_sub(top2_logit);
    if top1_logit < min_logit || margin < min_margin {
        return None;
    }
    if is_suppressed_mnet_sink(ctx, top1_cls) {
        return None;
    }
    map_api_role_class(top1_cls)
}

/// Runs `MNET0003` Graph + Structural inference (`768 -> 32 -> 28`) using the supplied
/// model via Maple's assembly `maple_runtime::infer_int8` kernel.
pub fn infer_graph_role_with_model(
    model: &LoadedMnet,
    call: &CallFeatureInput<'_>,
    graph: Option<&GraphContextFeatures>,
) -> Option<InferredGraphRole> {
    if call.callee_name.trim().is_empty() && graph.is_none() {
        return None;
    }
    let mut features = extract_callsite_and_graph_features(call, graph);
    if model.input_dim < MAPLE_MNET_V3_INPUT_DIM {
        features.retain(|&f| u32::from(f) < model.input_dim);
    }
    let logits = infer_dynamic_logits(model, &features)?;
    let (top1_cls, top1_logit, top2_logit) = top_two_classes(&logits);
    if top1_cls == MNET_CLS_NONE {
        return None;
    }
    let (min_logit, min_margin) = thresholds_for_role_class(top1_cls)?;
    let margin = top1_logit.saturating_sub(top2_logit);
    if top1_logit < min_logit || margin < min_margin {
        return None;
    }

    match top1_cls {
        MNET_CLS_ASSERTION_GUARD if model.num_classes >= MAPLE_MNET_V3_NUM_CLASSES => {
            Some(InferredGraphRole::AssertionGuard)
        }
        MNET_CLS_FRAMEWORK_SINK_WRAPPER if model.num_classes >= MAPLE_MNET_V3_NUM_CLASSES => {
            Some(InferredGraphRole::FrameworkSinkWrapper)
        }
        MNET_CLS_NULLABLE_CONTRACT if model.num_classes >= MAPLE_MNET_V3_NUM_CLASSES => {
            Some(InferredGraphRole::NullableContract)
        }
        MNET_CLS_NONNULL_CONTRACT if model.num_classes >= MAPLE_MNET_V3_NUM_CLASSES => {
            Some(InferredGraphRole::NonnullContract)
        }
        cls => {
            if is_suppressed_mnet_sink(call, cls) {
                None
            } else {
                map_api_role_class(cls).map(InferredGraphRole::Api)
            }
        }
    }
}

/// Evaluates the 3-class distributional Config/Secret model via `maple_runtime::infer_int8`,
/// returning raw logits `[BENIGN_SCHEMA, HARDCODED_SECRET, PLACEHOLDER_REF]`.
pub fn infer_config_secret_logits(
    model: &LoadedMnet,
    feats: &[u16],
) -> Option<[i32; MAPLE_MNET_CFG_NUM_CLASSES as usize]> {
    if model.num_classes < MAPLE_MNET_CFG_NUM_CLASSES {
        return None;
    }
    let logits = infer_dynamic_logits(model, feats)?;
    let mut out = [0i32; MAPLE_MNET_CFG_NUM_CLASSES as usize];
    out.copy_from_slice(&logits[..MAPLE_MNET_CFG_NUM_CLASSES as usize]);
    Some(out)
}

/// Classifies a configuration key-value pair using the `MNET0003` Distributional
/// Config/Secret Anomaly Model (`256 -> 32 -> 3`) via `maple_runtime::infer_int8`.
pub fn infer_config_secret_with_model(
    model: &LoadedMnet,
    feats: &[u16],
) -> Option<InferredConfigRole> {
    let logits = infer_config_secret_logits(model, feats)?;
    let (top1_cls, top1_logit, top2_logit) = top_two_classes(&logits);
    let margin = top1_logit.saturating_sub(top2_logit);
    if margin < MNET_CFG_MIN_MARGIN {
        return None;
    }
    match top1_cls {
        MNET_CFG_BENIGN_SCHEMA => Some(InferredConfigRole::BenignSchema),
        MNET_CFG_HARDCODED_SECRET => Some(InferredConfigRole::HardcodedSecret),
        MNET_CFG_PLACEHOLDER_REF => Some(InferredConfigRole::PlaceholderRef),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn c_free_function_law_suppresses_all_struct_fnptr_sinks_but_preserves_cpp() {
        let c_cb = CallFeatureInput {
            callee_name: "process_in",
            receiver_raw: "bevf",
            arg_count: 2,
            lang: "c",
            ..Default::default()
        };
        let all_sink_classes = [
            MNET_CLS_SINK_SQLI,
            MNET_CLS_SINK_CMDI,
            MNET_CLS_SINK_XSS,
            MNET_CLS_SINK_PATH,
            MNET_CLS_SINK_SSRF,
            MNET_CLS_SINK_DESER,
            MNET_CLS_SINK_XXE,
            MNET_CLS_SINK_LDAPI,
            MNET_CLS_SINK_XPATHI,
            MNET_CLS_SINK_CODEI,
            MNET_CLS_SINK_REDIRECT,
            MNET_CLS_SINK_HEADER_LOG,
        ];
        for cls in all_sink_classes {
            assert!(
                is_suppressed_mnet_sink(&c_cb, cls),
                "C struct callback bevf->process_in must suppress speculative sink class {cls}"
            );
        }
        // Protective / non-sink roles are NOT suppressed on C structs.
        assert!(!is_suppressed_mnet_sink(&c_cb, MNET_CLS_SAN_HTML));
        assert!(!is_suppressed_mnet_sink(&c_cb, MNET_CLS_SOURCE_HTTP));

        // C free functions (empty receiver) MUST NOT be suppressed!
        let c_free = CallFeatureInput {
            callee_name: "exec_raw_sql",
            receiver_raw: "",
            arg_count: 1,
            lang: "c",
            has_sql_tpl: true,
            ..Default::default()
        };
        assert!(!is_suppressed_mnet_sink(&c_free, MNET_CLS_SINK_SQLI));
        assert!(!is_suppressed_mnet_sink(&c_free, MNET_CLS_SINK_CMDI));

        // C++ OO methods MUST strictly be preserved (NOT suppressed by the C Free-Function Law)!
        let cpp_method = CallFeatureInput {
            callee_name: "exec_raw_sql",
            receiver_raw: "db_conn",
            receiver_type: "SqlConnection",
            arg_count: 1,
            lang: "cpp",
            has_sql_tpl: true,
            ..Default::default()
        };
        for cls in all_sink_classes {
            assert!(
                !is_suppressed_mnet_sink(&cpp_method, cls),
                "C++ OO method must NOT be suppressed by C Free-Function Law (cls={cls})"
            );
        }
    }

    #[test]
    fn container_accessor_ssrf_law_kills_containers_and_preserves_unseen_http_clients() {
        // 1. Non-HTTP-verb accessors (.set, .has, .add, .push, .pop, .find, .lookup) are
        //    suppressed EVEN when `has_url_arg == true`!
        for method in ["set", "has", "add", "push", "pop", "find", "lookup"] {
            let ctx = CallFeatureInput {
                callee_name: method,
                receiver_raw: "visited",
                arg_count: 1,
                lang: "javascript",
                has_url_arg: true,
                ..Default::default()
            };
            assert!(
                is_suppressed_mnet_sink(&ctx, MNET_CLS_SINK_SSRF),
                "non-HTTP-verb container accessor visited.{method}(url) must suppress SSRF"
            );
        }

        // 2. HTTP-verb accessors (.get, .put, .delete) on known container types OR pure
        //    container nouns MUST suppress SSRF even when `has_url_arg == true` (`Map.get(href)`).
        for (recv, rtype, method) in [
            ("Map", "", "get"),
            ("routes", "Map", "get"),
            ("seen", "WeakMap", "get"),
            ("entries", "HashMap<String, String>", "put"),
            ("url_cache", "", "get"),
            ("urlMap", "", "delete"),
            ("req_headers", "Headers", "get"),
            ("queryParams", "URLSearchParams", "get"),
            ("config_store", "", "get"),
        ] {
            let ctx = CallFeatureInput {
                callee_name: method,
                receiver_raw: recv,
                receiver_type: rtype,
                arg_count: 1,
                lang: "typescript",
                has_url_arg: true,
                ..Default::default()
            };
            assert!(
                is_suppressed_mnet_sink(&ctx, MNET_CLS_SINK_SSRF),
                "container accessor {recv}:{rtype}.{method}(href) must suppress SSRF"
            );
        }

        // 3. ADVERSARIAL RECALL CHECK: unseen HTTP client `c.Get("https://" + host)` and
        //    explicit network types whose variable name ends in a container noun
        //    (`http_cache: HttpClient`) MUST NOT be suppressed!
        for (recv, rtype, method, lang) in [
            ("c", "", "Get", "go"),
            ("c", "", "get", "python"),
            ("c", "", "put", "python"),
            ("c", "", "delete", "javascript"),
            ("httpClient", "HttpClient", "get", "java"),
            ("http_cache", "HttpClient", "get", "go"),
            ("url_store", "RestClient", "get", "python"),
            ("mapClient", "CustomClient", "get", "go"),
        ] {
            let ctx = CallFeatureInput {
                callee_name: method,
                receiver_raw: recv,
                receiver_type: rtype,
                arg_count: 1,
                lang,
                has_url_arg: true,
                ..Default::default()
            };
            assert!(
                !is_suppressed_mnet_sink(&ctx, MNET_CLS_SINK_SSRF),
                "unseen HTTP client {recv}.{method}(url) MUST NOT be suppressed for SSRF"
            );
        }
    }

    #[test]
    fn go_stdout_print_non_xss_invariant_preserves_fprintf() {
        // Go `fmt.Print`, `fmt.Printf`, `fmt.Println` write strictly to stdout -> suppress XSS
        for callee in ["Print", "Printf", "Println"] {
            let ctx = CallFeatureInput {
                callee_name: callee,
                receiver_raw: "fmt",
                arg_count: 1,
                lang: "go",
                has_html_tpl: true,
                ..Default::default()
            };
            assert!(
                is_suppressed_mnet_sink(&ctx, MNET_CLS_SINK_XSS),
                "Go fmt.{callee} must suppress speculative XSS"
            );
        }

        // Bare stdout builtins with empty / console / io / stdout / stderr receiver -> suppress XSS
        for (recv, callee, lang) in [
            ("", "print", "python"),
            ("", "println", "kotlin"),
            ("", "puts", "ruby"),
            ("console", "print", "javascript"),
            ("io", "println", "go"),
            ("os.Stdout", "Write", "go"),
            ("sys.stderr", "write", "python"),
        ] {
            let ctx = CallFeatureInput {
                callee_name: callee,
                receiver_raw: recv,
                arg_count: 1,
                lang,
                has_html_tpl: true,
                ..Default::default()
            };
            assert!(
                is_suppressed_mnet_sink(&ctx, MNET_CLS_SINK_XSS),
                "stdout builtin {recv}.{callee} ({lang}) must suppress speculative XSS"
            );
        }

        // ADVERSARIAL CHALLENGER REQUIREMENT:
        // Go `fmt.Fprintf(w, ...)` writes to an arbitrary `io.Writer` (e.g. `http.ResponseWriter`)!
        // MUST NOT suppress `MNET_CLS_SINK_XSS`!
        for callee in ["Fprintf", "Fprint", "Fprintln"] {
            let ctx = CallFeatureInput {
                callee_name: callee,
                receiver_raw: "fmt",
                arg_count: 2,
                lang: "go",
                has_html_tpl: true,
                ..Default::default()
            };
            assert!(
                !is_suppressed_mnet_sink(&ctx, MNET_CLS_SINK_XSS),
                "Go fmt.{callee}(w, ...) writes to io.Writer and MUST NOT suppress XSS"
            );
        }

        // PHP bare `print` writes to the HTTP response body -> MUST NOT suppress XSS
        let php_print = CallFeatureInput {
            callee_name: "print",
            receiver_raw: "",
            arg_count: 1,
            lang: "php",
            has_html_tpl: true,
            ..Default::default()
        };
        assert!(!is_suppressed_mnet_sink(&php_print, MNET_CLS_SINK_XSS));

        // C `fprintf`: suppress ONLY `MNET_CLS_SINK_XSS`, NEVER format-string/code/other classes!
        let c_fprintf = CallFeatureInput {
            callee_name: "fprintf",
            receiver_raw: "",
            arg_count: 2,
            lang: "c",
            ..Default::default()
        };
        assert!(is_suppressed_mnet_sink(&c_fprintf, MNET_CLS_SINK_XSS));
        assert!(!is_suppressed_mnet_sink(&c_fprintf, MNET_CLS_SINK_CODEI));
        assert!(!is_suppressed_mnet_sink(&c_fprintf, MNET_CLS_SINK_CMDI));
    }

    #[test]
    fn domain_compatible_receiver_guards_for_ldapi_and_path() {
        // 1. Regex/Pattern receiver types suppress speculative LDAPI
        for (recv, rtype, callee, lang) in [
            ("pat", "re.Pattern", "search", "python"),
            ("re_obj", "Pattern", "match", "java"),
            ("rx", "regex::Regex", "search", "rust"),
            ("re", "regexp.Regexp", "match", "go"),
        ] {
            let ctx = CallFeatureInput {
                callee_name: callee,
                receiver_raw: recv,
                receiver_type: rtype,
                arg_count: 1,
                lang,
                ..Default::default()
            };
            assert!(
                is_suppressed_mnet_sink(&ctx, MNET_CLS_SINK_LDAPI),
                "regex receiver {recv}:{rtype}.{callee} must suppress speculative LDAPI"
            );
        }

        // 2. Boolean-condition `.search`/`.match` without LDAP stem suppresses speculative LDAPI
        let cond_search = CallFeatureInput {
            callee_name: "search",
            receiver_raw: "matcher",
            arg_count: 1,
            lang: "python",
            is_in_condition: true,
            ..Default::default()
        };
        assert!(is_suppressed_mnet_sink(&cond_search, MNET_CLS_SINK_LDAPI));

        // ADVERSARIAL RECALL CHECK: actual LDAP search (with LDAP stem OR outside condition
        // on non-regex receiver) MUST NOT be suppressed!
        let ldap_cond = CallFeatureInput {
            callee_name: "search",
            receiver_raw: "ldap_conn",
            receiver_type: "LDAPConnection",
            arg_count: 2,
            lang: "python",
            is_in_condition: true,
            ..Default::default()
        };
        assert!(!is_suppressed_mnet_sink(&ldap_cond, MNET_CLS_SINK_LDAPI));

        let ldap_non_cond = CallFeatureInput {
            callee_name: "search",
            receiver_raw: "conn",
            arg_count: 2,
            lang: "python",
            is_in_condition: false,
            ..Default::default()
        };
        assert!(!is_suppressed_mnet_sink(
            &ldap_non_cond,
            MNET_CLS_SINK_LDAPI
        ));

        // PoC 6b: Python `ldap3` `if conn.search(base_dn, f"(uid={user})"):` (>= 2 args in
        // condition without an "ldap" stem in `conn`) MUST NOT be suppressed!
        let ldap3_cond_multi_arg = CallFeatureInput {
            callee_name: "search",
            receiver_raw: "conn",
            arg_count: 2,
            lang: "python",
            is_in_condition: true,
            ..Default::default()
        };
        assert!(!is_suppressed_mnet_sink(
            &ldap3_cond_multi_arg,
            MNET_CLS_SINK_LDAPI
        ));

        // 3. Pure memory-buffer slice methods suppress speculative PATH (never real FS methods)
        for method in [
            "extend_from_slice",
            "copy_from_slice",
            "push_str",
            "append_bytes",
        ] {
            let ctx = CallFeatureInput {
                callee_name: method,
                receiver_raw: "buf",
                arg_count: 1,
                lang: "rust",
                ..Default::default()
            };
            assert!(
                is_suppressed_mnet_sink(&ctx, MNET_CLS_SINK_PATH),
                "memory buffer method {method} must suppress speculative PATH"
            );
        }
        let real_fs = CallFeatureInput {
            callee_name: "read_local_file",
            receiver_raw: "corp_fs",
            receiver_type: "CorpFileSystem",
            arg_count: 1,
            lang: "python",
            ..Default::default()
        };
        assert!(!is_suppressed_mnet_sink(&real_fs, MNET_CLS_SINK_PATH));
    }

    #[test]
    fn infer_unseen_api_e2e_respects_domain_invariants() {
        // C struct callback: never inferred as an external sink
        assert_eq!(
            infer_unseen_api(&CallFeatureInput {
                callee_name: "process_in",
                receiver_raw: "bevf",
                arg_count: 2,
                lang: "c",
                ..Default::default()
            }),
            None
        );
        // C struct `ops->open` / `mod->exec_raw_sql`: suppressed across all sink classes
        assert_eq!(
            infer_unseen_api(&CallFeatureInput {
                callee_name: "exec_raw_sql",
                receiver_raw: "ops",
                arg_count: 1,
                lang: "c",
                has_sql_tpl: true,
                ..Default::default()
            }),
            None
        );
        // Container `Map.get(href)` with URL arg: never inferred as SSRF
        assert_eq!(
            infer_unseen_api(&CallFeatureInput {
                callee_name: "get",
                receiver_raw: "Map",
                receiver_type: "Map",
                arg_count: 1,
                lang: "javascript",
                has_url_arg: true,
                ..Default::default()
            }),
            None
        );
        // Go `fmt.Println(html)`: never inferred as XSS
        assert_eq!(
            infer_unseen_api(&CallFeatureInput {
                callee_name: "Println",
                receiver_raw: "fmt",
                arg_count: 1,
                lang: "go",
                has_html_tpl: true,
                ..Default::default()
            }),
            None
        );
        // `re.Pattern.search(x)`: never inferred as LDAPI
        assert_eq!(
            infer_unseen_api(&CallFeatureInput {
                callee_name: "search",
                receiver_raw: "pat",
                receiver_type: "re.Pattern",
                arg_count: 1,
                lang: "python",
                ..Default::default()
            }),
            None
        );
        // Memory buffer slice `extend_from_slice`: never inferred as PATH
        assert_eq!(
            infer_unseen_api(&CallFeatureInput {
                callee_name: "extend_from_slice",
                receiver_raw: "buf",
                arg_count: 1,
                lang: "rust",
                ..Default::default()
            }),
            None
        );
        // Positive recall preserved: unseen HTTP client `ext_http.fetch_remote_url` still fires SSRF
        assert_eq!(
            infer_unseen_api(&CallFeatureInput {
                callee_name: "fetch_remote_url",
                receiver_raw: "ext_http",
                receiver_type: "OutboundHttpClient",
                arg_count: 1,
                lang: "python",
                has_url_arg: true,
                ..Default::default()
            }),
            Some(InferredApiRole::Sink {
                rule_id: 5,
                hazard_mask: HAZ_SSRF,
                secondary_lang: None,
            })
        );
    }
}
