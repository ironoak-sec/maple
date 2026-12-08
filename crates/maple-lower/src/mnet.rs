//! Maple-MNET: Zero-Allocation L1-Cache INT8 Neural Contract Proposer.
//!
//! Invokes Maple's hand-written AArch64 NEON / x86_64 SSE2 `maple_infer_int8`
//! assembly kernel (`512 -> 32 ReLU -> 24`, 17.0 KiB total weight footprint)
//! on unresolved external framework/library API calls.
//!
//! **Anti-Hallucination Architecture:**
//! MNET **never** emits vulnerability findings directly. It strictly proposes
//! typed IR contracts (`SOURCE` / `SINK` / `SANITIZER`) for unresolved external
//! calls when both absolute logit and top1-vs-top2 margin exceed strict
//! thresholds. Every proposed contract is:
//! 1. Automatically neutralized to `OP_NOP` by `linker.rs` if the call resolves
//!    to an internal workspace function.
//! 2. Gated by Maple's deterministic assembly CFG/taint/charset solver
//!    (`maple_solve_cfg`).
//! 3. Gated by `maple-verify`'s formal witness provers (Differential AST,
//!    Path Containment, URL Origin Invariance).

use maple_abi::{
    ALL_INJECTION_HAZ, BIT_ENV_VAR, BIT_HTTP_PARAM, HAZ_CMDI, HAZ_CODEI, HAZ_DESER, HAZ_HEADER,
    HAZ_LDAPI, HAZ_PATH, HAZ_REDIRECT, HAZ_SQLI, HAZ_SSRF, HAZ_XPATHI, HAZ_XSS, HAZ_XXE,
    MNET_CLS_NONE, MNET_CLS_SAN_HTML, MNET_CLS_SAN_PATH, MNET_CLS_SAN_SHELL, MNET_CLS_SAN_SQL,
    MNET_CLS_SAN_STRICT, MNET_CLS_SAN_URL, MNET_CLS_SINK_CMDI, MNET_CLS_SINK_CODEI,
    MNET_CLS_SINK_DESER, MNET_CLS_SINK_HEADER_LOG, MNET_CLS_SINK_LDAPI, MNET_CLS_SINK_PATH,
    MNET_CLS_SINK_REDIRECT, MNET_CLS_SINK_SQLI, MNET_CLS_SINK_SSRF, MNET_CLS_SINK_XPATHI,
    MNET_CLS_SINK_XSS, MNET_CLS_SINK_XXE, MNET_CLS_SOURCE_ENV_FILE, MNET_CLS_SOURCE_HTTP,
};

use crate::mnet_weights::{MNET_B1, MNET_B2, MNET_INPUT_DIM, MNET_SHIFT1, MNET_W1, MNET_W2};

/// Strict confidence thresholds preventing low-confidence neural hallucinations.
const MIN_LOGIT_GENERAL: i32 = 3600;
const MIN_MARGIN_GENERAL: i32 = 2400;
const MIN_LOGIT_SAN: i32 = 4200;
const MIN_MARGIN_SAN: i32 = 2800;

/// Structural HIR call-site features passed to Maple-MNET.
#[derive(Clone, Copy, Debug, Default)]
pub struct CallContextFeatures<'a> {
    pub language: &'a str,
    pub receiver: &'a str,
    pub method: &'a str,
    pub arg_count: usize,
    pub in_entrypoint: bool,
    pub has_template_arg: bool,
    pub has_nonconst_arg: bool,
    pub has_const_str_arg: bool,
    pub arg_has_sql: bool,
    pub arg_has_html: bool,
    pub arg_has_url: bool,
    pub arg_has_xpath: bool,
    pub arg_has_ldap: bool,
    pub arg_has_path: bool,
    pub arg_has_shell: bool,
    pub is_new: bool,
    pub ret_is_used: bool,
}

/// Typed IR contract proposed by Maple-MNET for an unresolved external API call.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MnetProposal {
    Source {
        source_bits: u64,
    },
    Sink {
        rule_id: u32,
        hazard_mask: u64,
        embedded_lang: Option<&'static str>,
    },
    Sanitizer {
        clear_mask: u64,
    },
}

/// Runs Maple-MNET on an unresolved external call site via the AArch64 NEON / x86_64 SSE2
/// `maple_infer_int8` assembly kernel and returns a typed IR contract if confidence and margin
/// strictly exceed the anti-hallucination gate.
pub fn propose_contract(ctx: &CallContextFeatures<'_>) -> Option<MnetProposal> {
    if ctx.method.is_empty() {
        return None;
    }
    let mut feat_buf = [0u16; 64];
    let feat_len = extract_features(ctx, &mut feat_buf);
    if feat_len == 0 {
        return None;
    }

    let logits = maple_runtime::infer_int8(
        &MNET_W1,
        &MNET_B1,
        &MNET_W2,
        &MNET_B2,
        MNET_INPUT_DIM,
        MNET_SHIFT1,
        &feat_buf[..feat_len],
    )
    .ok()?;

    // Find top-1 and top-2 classes
    let mut best_cls = 0usize;
    let mut best_val = i32::MIN;
    let mut second_val = i32::MIN;
    for (cls, &val) in logits.iter().enumerate() {
        if val > best_val {
            second_val = best_val;
            best_val = val;
            best_cls = cls;
        } else if val > second_val {
            second_val = val;
        }
    }

    if best_cls == MNET_CLS_NONE {
        return None;
    }
    let margin = best_val.saturating_sub(second_val);

    let is_san = matches!(
        best_cls,
        MNET_CLS_SAN_HTML
            | MNET_CLS_SAN_SQL
            | MNET_CLS_SAN_SHELL
            | MNET_CLS_SAN_PATH
            | MNET_CLS_SAN_URL
            | MNET_CLS_SAN_STRICT
    );
    let (min_logit, min_margin) = if is_san {
        (MIN_LOGIT_SAN, MIN_MARGIN_SAN)
    } else {
        (MIN_LOGIT_GENERAL, MIN_MARGIN_GENERAL)
    };
    if best_val < min_logit || margin < min_margin {
        return None;
    }

    match best_cls {
        MNET_CLS_SOURCE_HTTP => {
            if !ctx.ret_is_used {
                return None;
            }
            Some(MnetProposal::Source {
                source_bits: BIT_HTTP_PARAM,
            })
        }
        MNET_CLS_SOURCE_ENV_FILE => {
            if !ctx.ret_is_used {
                return None;
            }
            Some(MnetProposal::Source {
                source_bits: BIT_ENV_VAR,
            })
        }
        MNET_CLS_SINK_SQLI if ctx.has_nonconst_arg => Some(MnetProposal::Sink {
            rule_id: 1,
            hazard_mask: HAZ_SQLI,
            embedded_lang: Some("sql"),
        }),
        MNET_CLS_SINK_CMDI if ctx.has_nonconst_arg => Some(MnetProposal::Sink {
            rule_id: 2,
            hazard_mask: HAZ_CMDI,
            embedded_lang: Some("bash"),
        }),
        MNET_CLS_SINK_XSS if ctx.has_nonconst_arg => Some(MnetProposal::Sink {
            rule_id: 3,
            hazard_mask: HAZ_XSS,
            embedded_lang: Some("html"),
        }),
        MNET_CLS_SINK_PATH if ctx.has_nonconst_arg => Some(MnetProposal::Sink {
            rule_id: 4,
            hazard_mask: HAZ_PATH,
            embedded_lang: None,
        }),
        MNET_CLS_SINK_SSRF if ctx.has_nonconst_arg => Some(MnetProposal::Sink {
            rule_id: 5,
            hazard_mask: HAZ_SSRF,
            embedded_lang: None,
        }),
        MNET_CLS_SINK_DESER if ctx.has_nonconst_arg => Some(MnetProposal::Sink {
            rule_id: 6,
            hazard_mask: HAZ_DESER,
            embedded_lang: None,
        }),
        MNET_CLS_SINK_XXE if ctx.has_nonconst_arg => Some(MnetProposal::Sink {
            rule_id: 7,
            hazard_mask: HAZ_XXE,
            embedded_lang: None,
        }),
        MNET_CLS_SINK_LDAPI if ctx.has_nonconst_arg => Some(MnetProposal::Sink {
            rule_id: 8,
            hazard_mask: HAZ_LDAPI,
            embedded_lang: None,
        }),
        MNET_CLS_SINK_XPATHI if ctx.has_nonconst_arg => Some(MnetProposal::Sink {
            rule_id: 9,
            hazard_mask: HAZ_XPATHI,
            embedded_lang: None,
        }),
        MNET_CLS_SINK_CODEI if ctx.has_nonconst_arg => Some(MnetProposal::Sink {
            rule_id: 10,
            hazard_mask: HAZ_CODEI,
            embedded_lang: None,
        }),
        MNET_CLS_SINK_REDIRECT if ctx.has_nonconst_arg => Some(MnetProposal::Sink {
            rule_id: 11,
            hazard_mask: HAZ_REDIRECT,
            embedded_lang: None,
        }),
        MNET_CLS_SINK_HEADER_LOG if ctx.has_nonconst_arg => Some(MnetProposal::Sink {
            rule_id: 12,
            hazard_mask: HAZ_HEADER,
            embedded_lang: None,
        }),
        MNET_CLS_SAN_HTML if ctx.has_nonconst_arg && ctx.ret_is_used => {
            Some(MnetProposal::Sanitizer {
                clear_mask: HAZ_XSS,
            })
        }
        MNET_CLS_SAN_SQL if ctx.has_nonconst_arg && ctx.ret_is_used => {
            Some(MnetProposal::Sanitizer {
                clear_mask: HAZ_SQLI,
            })
        }
        MNET_CLS_SAN_SHELL if ctx.has_nonconst_arg && ctx.ret_is_used => {
            Some(MnetProposal::Sanitizer {
                clear_mask: HAZ_CMDI,
            })
        }
        MNET_CLS_SAN_PATH if ctx.has_nonconst_arg && ctx.ret_is_used => {
            Some(MnetProposal::Sanitizer {
                clear_mask: HAZ_PATH,
            })
        }
        MNET_CLS_SAN_URL if ctx.has_nonconst_arg && ctx.ret_is_used => {
            Some(MnetProposal::Sanitizer {
                clear_mask: HAZ_SSRF | HAZ_REDIRECT,
            })
        }
        MNET_CLS_SAN_STRICT if ctx.has_nonconst_arg && ctx.ret_is_used => {
            Some(MnetProposal::Sanitizer {
                clear_mask: ALL_INJECTION_HAZ,
            })
        }
        _ => None,
    }
}

/// Bit-exact 64-bit FNV-1a hash matching `tools/train_mnet.py`.
#[inline]
fn fnv1a_64_prefixed(prefix: &[u8], data: &[u8]) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for &b in prefix {
        h ^= b as u64;
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    }
    for &b in data {
        h ^= b as u64;
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    }
    h
}

#[inline]
fn fnv1a_64_bigram(a: &[u8], b: &[u8]) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for &ch in b"mb:" {
        h ^= ch as u64;
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    }
    for &ch in a {
        h ^= ch as u64;
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    }
    h ^= b'_' as u64;
    h = h.wrapping_mul(0x0000_0100_0000_01b3);
    for &ch in b {
        h ^= ch as u64;
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    }
    h
}

#[inline]
fn lang_bucket(lang: &str) -> u16 {
    match lang {
        "python" => 0,
        "javascript" | "typescript" => 1,
        "java" => 2,
        "csharp" => 3,
        "php" | "php_only" => 4,
        "go" => 5,
        "ruby" => 6,
        "rust" => 7,
        "c" | "cpp" => 8,
        "kotlin" => 9,
        "swift" => 10,
        _ => 11,
    }
}

/// Zero-allocation feature extraction into a sorted deduplicated `[u16; 64]` buffer
/// matching `tools/train_mnet.py::extract_features` bit-for-bit.
fn extract_features(ctx: &CallContextFeatures<'_>, out: &mut [u16; 64]) -> usize {
    let mut bits = [0u64; 8]; // 512-bit deduplication bitset
    let set = |bits: &mut [u64; 8], idx: u16| {
        let i = (idx as usize) & 511;
        bits[i >> 6] |= 1u64 << (i & 63);
    };

    // Bank 0: exact structural & HIR context bits (0..64)
    set(&mut bits, lang_bucket(ctx.language));
    set(&mut bits, 12 + (ctx.arg_count.min(3) as u16));
    if !ctx.receiver.is_empty() {
        set(&mut bits, 16);
    }
    if ctx.in_entrypoint {
        set(&mut bits, 17);
    }
    if ctx.has_template_arg {
        set(&mut bits, 18);
    }
    if ctx.has_nonconst_arg {
        set(&mut bits, 19);
    }
    if ctx.has_const_str_arg {
        set(&mut bits, 20);
    }
    if ctx.arg_has_sql {
        set(&mut bits, 21);
    }
    if ctx.arg_has_html {
        set(&mut bits, 22);
    }
    if ctx.arg_has_url {
        set(&mut bits, 23);
    }
    if ctx.arg_has_xpath {
        set(&mut bits, 24);
    }
    if ctx.arg_has_ldap {
        set(&mut bits, 25);
    }
    if ctx.arg_has_path {
        set(&mut bits, 26);
    }
    if ctx.arg_has_shell {
        set(&mut bits, 27);
    }
    if ctx.is_new {
        set(&mut bits, 28);
    }
    if ctx.ret_is_used {
        set(&mut bits, 38);
    }

    // Lowercased stack copies of receiver & method (up to 96 ASCII bytes)
    let mut recv_low = [0u8; 96];
    let mut rlen = 0usize;
    for &b in ctx.receiver.as_bytes() {
        if b.is_ascii() && rlen < recv_low.len() {
            recv_low[rlen] = b.to_ascii_lowercase();
            rlen += 1;
        }
    }
    let recv_str = core::str::from_utf8(&recv_low[..rlen]).unwrap_or("");
    if !recv_str.is_empty() {
        if contains_any(
            recv_str,
            &[
                "req", "ctx", "context", "http_req", "servlet", "exchange", "gin", "echo", "fiber",
                "params", "query", "cookie", "header", "form", "input",
            ],
        ) {
            set(&mut bits, 29);
        }
        if contains_any(
            recv_str,
            &[
                "res", "resp", "writer", "out", "view", "render", "template", "html", "page", "dom",
            ],
        ) {
            set(&mut bits, 30);
        }
        if contains_any(
            recv_str,
            &[
                "db",
                "sql",
                "conn",
                "cursor",
                "pool",
                "stmt",
                "session",
                "repo",
                "dao",
                "knex",
                "prisma",
                "gorm",
                "sequelize",
                "jdbc",
                "pdo",
                "sqlite",
                "mysql",
                "postgres",
                "entity",
            ],
        ) {
            set(&mut bits, 31);
        }
        if contains_any(
            recv_str,
            &[
                "fs", "file", "path", "dir", "storage", "disk", "ioutil", "stream",
            ],
        ) {
            set(&mut bits, 32);
        }
        if contains_any(
            recv_str,
            &[
                "http",
                "net",
                "client",
                "fetch",
                "url",
                "curl",
                "axios",
                "got",
                "reqwest",
                "faraday",
                "rest",
                "webclient",
                "urllib",
                "socket",
            ],
        ) {
            set(&mut bits, 33);
        }
        if contains_any(recv_str, &["ldap", "dirctx", "directory", "ad"]) {
            set(&mut bits, 34);
        }
        if contains_any(
            recv_str,
            &[
                "xml", "xpath", "doc", "dom", "sax", "etree", "lxml", "nokogiri", "rexml", "nav",
            ],
        ) {
            set(&mut bits, 35);
        }
        if contains_any(
            recv_str,
            &[
                "proc", "cmd", "command", "exec", "runtime", "shell", "subproc", "child", "system",
            ],
        ) {
            set(&mut bits, 36);
        }
        if contains_any(
            recv_str,
            &[
                "sanit",
                "escap",
                "encod",
                "clean",
                "purif",
                "bleach",
                "esapi",
                "antixss",
                "shlex",
                "validat",
                "guard",
                "cgi",
                "markupsafe",
            ],
        ) {
            set(&mut bits, 37);
        }
    }

    // High-signal conjunction bits
    if ctx.has_nonconst_arg && ctx.has_template_arg {
        set(&mut bits, 39);
    }
    if ctx.has_const_str_arg && ctx.in_entrypoint {
        set(&mut bits, 40);
    }
    if ctx.arg_has_ldap && ctx.has_nonconst_arg {
        set(&mut bits, 41);
    }
    if ctx.arg_has_xpath && ctx.has_nonconst_arg {
        set(&mut bits, 42);
    }
    if ctx.arg_has_url && ctx.has_nonconst_arg {
        set(&mut bits, 43);
    }
    if ctx.arg_has_sql && ctx.has_nonconst_arg {
        set(&mut bits, 44);
    }
    if ctx.arg_has_html && ctx.has_nonconst_arg {
        set(&mut bits, 45);
    }
    if ctx.arg_has_path && ctx.has_nonconst_arg {
        set(&mut bits, 46);
    }
    if ctx.arg_has_shell && ctx.has_nonconst_arg {
        set(&mut bits, 47);
    }

    // Bank 1 (64..256): exact lowercased method + subwords + adjacent bigrams
    let mut meth_low = [0u8; 96];
    let mut mlen = 0usize;
    for &b in ctx.method.as_bytes() {
        if b.is_ascii() && mlen < meth_low.len() {
            meth_low[mlen] = b.to_ascii_lowercase();
            mlen += 1;
        }
    }
    if mlen > 0 {
        let h = fnv1a_64_prefixed(b"m:", &meth_low[..mlen]);
        set(&mut bits, 64 + (h % 192) as u16);

        let mut tok_buf = [[0u8; 32]; 8];
        let mut tok_lens = [0usize; 8];
        let ntok = split_subwords_stack(ctx.method.as_bytes(), &mut tok_buf, &mut tok_lens);
        for i in 0..ntok {
            let t = &tok_buf[i][..tok_lens[i]];
            let h = fnv1a_64_prefixed(b"mt:", t);
            set(&mut bits, 64 + (h % 192) as u16);
            if i + 1 < ntok {
                let next = &tok_buf[i + 1][..tok_lens[i + 1]];
                let hb = fnv1a_64_bigram(t, next);
                set(&mut bits, 64 + (hb % 192) as u16);
            }
        }
    }

    // Bank 2 (256..384): receiver leaf + subwords
    if rlen > 0 {
        let leaf = recv_str
            .rsplit('.')
            .next()
            .unwrap_or(recv_str)
            .rsplit("::")
            .next()
            .unwrap_or(recv_str);
        let h = fnv1a_64_prefixed(b"r:", leaf.as_bytes());
        set(&mut bits, 256 + (h % 128) as u16);

        let mut tok_buf = [[0u8; 32]; 8];
        let mut tok_lens = [0usize; 8];
        let ntok = split_subwords_stack(ctx.receiver.as_bytes(), &mut tok_buf, &mut tok_lens);
        for i in 0..ntok {
            let t = &tok_buf[i][..tok_lens[i]];
            let h = fnv1a_64_prefixed(b"rt:", t);
            set(&mut bits, 256 + (h % 128) as u16);
        }
    }

    // Bank 3 (384..512): alphanumeric char 4-grams of method name
    let mut ml_alnum = [0u8; 96];
    let mut alen = 0usize;
    for &b in &meth_low[..mlen] {
        if (b.is_ascii_lowercase() || b.is_ascii_digit()) && alen < ml_alnum.len() {
            ml_alnum[alen] = b;
            alen += 1;
        }
    }
    if alen >= 4 {
        let limit = (alen - 3).min(24);
        for i in 0..limit {
            let h = fnv1a_64_prefixed(b"g:", &ml_alnum[i..i + 4]);
            set(&mut bits, 384 + (h % 128) as u16);
        }
    } else if alen > 0 {
        let h = fnv1a_64_prefixed(b"g:", &ml_alnum[..alen]);
        set(&mut bits, 384 + (h % 128) as u16);
    }

    // Emit sorted unique indices into `out[..64]`
    let mut count = 0usize;
    for (word_idx, &w) in bits.iter().enumerate() {
        let mut word = w;
        while word != 0 && count < out.len() {
            let tz = word.trailing_zeros() as usize;
            out[count] = ((word_idx << 6) + tz) as u16;
            count += 1;
            word &= word - 1;
        }
    }
    count
}

fn contains_any(haystack: &str, needles: &[&str]) -> bool {
    needles.iter().any(|n| haystack.contains(n))
}

/// Exact stack-only camelCase / snake_case subword splitter matching `tools/train_mnet.py`.
fn split_subwords_stack(
    bytes: &[u8],
    out_toks: &mut [[u8; 32]; 8],
    out_lens: &mut [usize; 8],
) -> usize {
    let mut ntok = 0usize;
    let mut cur = [0u8; 32];
    let mut clen = 0usize;
    let n = bytes.len();

    let flush = |cur: &mut [u8; 32],
                 clen: &mut usize,
                 out_toks: &mut [[u8; 32]; 8],
                 out_lens: &mut [usize; 8],
                 ntok: &mut usize| {
        if *clen >= 2 && *ntok < 8 {
            out_toks[*ntok][..*clen].copy_from_slice(&cur[..*clen]);
            out_lens[*ntok] = *clen;
            *ntok += 1;
        }
        *clen = 0;
    };

    for (i, &ch) in bytes.iter().enumerate() {
        if !ch.is_ascii_alphanumeric() {
            flush(&mut cur, &mut clen, out_toks, out_lens, &mut ntok);
            continue;
        }
        let is_upper = ch.is_ascii_uppercase();
        let prev_lower = i > 0 && bytes[i - 1].is_ascii_lowercase();
        let next_lower = i + 1 < n && bytes[i + 1].is_ascii_lowercase();
        let prev_upper = i > 0 && bytes[i - 1].is_ascii_uppercase();
        if is_upper && clen > 0 && (prev_lower || (prev_upper && next_lower)) {
            flush(&mut cur, &mut clen, out_toks, out_lens, &mut ntok);
        }
        if clen < 32 {
            cur[clen] = ch.to_ascii_lowercase();
            clen += 1;
        }
    }
    flush(&mut cur, &mut clen, out_toks, out_lens, &mut ntok);
    ntok
}

/// Quick structural content-shape classifier for argument templates/literals.
pub fn scan_arg_shapes(text: &str, ctx: &mut CallContextFeatures<'_>) {
    let up = text.to_ascii_uppercase();
    if up.contains("SELECT ")
        || up.contains("INSERT ")
        || up.contains("UPDATE ")
        || up.contains("DELETE ")
        || up.contains(" WHERE ")
        || up.contains(" FROM ")
    {
        ctx.arg_has_sql = true;
    }
    if text.contains('<') && text.contains('>') {
        ctx.arg_has_html = true;
    }
    if text.contains("http://") || text.contains("https://") || text.contains("://") {
        ctx.arg_has_url = true;
    }
    if text.contains("//") && (text.contains('[') || text.contains('@') || text.contains('=')) {
        ctx.arg_has_xpath = true;
    }
    if (text.contains('(') && text.contains('=') && text.contains(')'))
        || up.contains("CN=")
        || up.contains("UID=")
        || up.contains("DC=")
        || up.contains("OU=")
    {
        ctx.arg_has_ldap = true;
    }
    if (text.contains('/') || text.contains('\\')) && !ctx.arg_has_url {
        ctx.arg_has_path = true;
    }
    if text.contains("sh -c")
        || text.contains("/bin/")
        || text.contains("cmd /c")
        || text.contains("&&")
        || text.contains('|')
    {
        ctx.arg_has_shell = true;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn zero_shot_unseen_framework_apis_and_benign_negatives_on_assembly_kernel() {
        // Unseen framework SQL sink
        let sqli = propose_contract(&CallContextFeatures {
            language: "typescript",
            receiver: "prismaClient",
            method: "executeRawUnsafe",
            arg_count: 1,
            has_nonconst_arg: true,
            has_template_arg: true,
            arg_has_sql: true,
            ..Default::default()
        });
        assert_eq!(
            sqli,
            Some(MnetProposal::Sink {
                rule_id: 1,
                hazard_mask: HAZ_SQLI,
                embedded_lang: Some("sql"),
            })
        );

        // Unseen framework LDAP sink
        let ldapi = propose_contract(&CallContextFeatures {
            language: "java",
            receiver: "ldapTemplate",
            method: "searchEntries",
            arg_count: 2,
            has_nonconst_arg: true,
            has_template_arg: true,
            arg_has_ldap: true,
            ..Default::default()
        });
        assert_eq!(
            ldapi,
            Some(MnetProposal::Sink {
                rule_id: 8,
                hazard_mask: HAZ_LDAPI,
                embedded_lang: None,
            })
        );

        // Unseen framework XPath sink
        let xpathi = propose_contract(&CallContextFeatures {
            language: "csharp",
            receiver: "xmlNav",
            method: "SelectNodes",
            arg_count: 1,
            has_nonconst_arg: true,
            has_template_arg: true,
            arg_has_xpath: true,
            ..Default::default()
        });
        assert_eq!(
            xpathi,
            Some(MnetProposal::Sink {
                rule_id: 9,
                hazard_mask: HAZ_XPATHI,
                embedded_lang: None,
            })
        );

        // Unseen framework SSRF sink vs benign Map.get negative
        let ssrf = propose_contract(&CallContextFeatures {
            language: "ruby",
            receiver: "faradayClient",
            method: "get",
            arg_count: 1,
            has_nonconst_arg: true,
            arg_has_url: true,
            ..Default::default()
        });
        assert_eq!(
            ssrf,
            Some(MnetProposal::Sink {
                rule_id: 5,
                hazard_mask: HAZ_SSRF,
                embedded_lang: None,
            })
        );

        let benign_map = propose_contract(&CallContextFeatures {
            language: "java",
            receiver: "userMap",
            method: "get",
            arg_count: 1,
            has_nonconst_arg: true,
            ret_is_used: true,
            ..Default::default()
        });
        assert_eq!(benign_map, None);

        // Benign logger & safe ORM repo MUST be rejected (anti-hallucination!)
        assert_eq!(
            propose_contract(&CallContextFeatures {
                language: "python",
                receiver: "logger",
                method: "info",
                arg_count: 1,
                has_nonconst_arg: true,
                ret_is_used: false,
                ..Default::default()
            }),
            None
        );
        assert_eq!(
            propose_contract(&CallContextFeatures {
                language: "typescript",
                receiver: "userRepo",
                method: "findById",
                arg_count: 1,
                has_nonconst_arg: true,
                ret_is_used: true,
                ..Default::default()
            }),
            None
        );

        // Unseen framework HTTP source & HTML sanitizer
        let http_src = propose_contract(&CallContextFeatures {
            language: "go",
            receiver: "fiberCtx",
            method: "QueryParam",
            arg_count: 1,
            in_entrypoint: true,
            has_const_str_arg: true,
            ret_is_used: true,
            ..Default::default()
        });
        assert_eq!(
            http_src,
            Some(MnetProposal::Source {
                source_bits: BIT_HTTP_PARAM,
            })
        );

        let san = propose_contract(&CallContextFeatures {
            language: "php",
            receiver: "customSanitizer",
            method: "escapeHtml",
            arg_count: 1,
            has_nonconst_arg: true,
            ret_is_used: true,
            ..Default::default()
        });
        assert_eq!(
            san,
            Some(MnetProposal::Sanitizer {
                clear_mask: HAZ_XSS,
            })
        );
    }
}
