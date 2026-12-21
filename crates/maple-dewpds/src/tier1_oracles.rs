//! Tier-1 Wire-Format & Formal-Specification Oracles (Zero Dictionaries, 100% Alpha-Invariant!).
//!
//! 1. RFC 7468 PEM Private Key + strict Base64 + ASN.1 `0x30` DER / OpenSSH magic (`CWE-798`).
//! 2. Compound NIST/JCA 3-Tuple Cipher Transform (`*/ECB/*`, `{DES,RC2,RC4}/*/*`) (`CWE-327`).
//! 3. RFC 4515 LDAP Compound Filter breakout (`CWE-90`).
//! 4. W3C XPath 1.0 LocationPath with Predicate breakout with strict `DirectRaw` provenance (`CWE-643`).
//! 5. Framed RFC 9110 HTTP CRLF (`CWE-113`) & `Location` Open Redirect (`CWE-601`).
//! 6. POSIX Dockerfile `RUN` (Ironoak `dockerfile` + `bash` secondary parse) & explicit final `USER root`/`0`.

use std::cell::RefCell;

use ironoak::{Language, Limits, NodeRef, Parser};
use ironoak_hir::Span;
use maple_core::axioms::is_rfc9110_location_header;
use maple_core::{AnalysisLayer, RawDoc, ViolationKind};

use crate::csmi::BASH_PARSER;
use crate::domain::{AbstractVal, CharSet, StringTemplate, TemplateSeg};
use crate::epistemic::RawFinding;

/// NIST SP 800-38A / JCA wire-format grammar tokens & POSIX Dockerfile spec tokens.
const JCA_PAD_SUFFIX: &[u8] = b"PADDING";
const JCA_NOPADDING: &[u8] = b"NOPADDING";
const JCA_MODE_ECB: &[u8] = b"ECB";
const JCA_ALG_RSA: &[u8] = b"RSA";
const POSIX_USER_ROOT: &[u8] = b"root";
const POSIX_CMD_CHMOD: &[u8] = b"chmod";

thread_local! {
    static DOCKERFILE_PARSER: RefCell<Parser<'static>> = RefCell::new(Parser::with_limits(
        Language::dockerfile(),
        Limits {
            nodes: 65_536,
            tokens: 32_768,
            stack: 4_096,
        },
    ));
}

/// RFC 7468 PEM Private Key Oracle (`CWE-798`):
/// Verifies PEM header/footer, decodes Base64 payload, checks `len >= 32` AND
/// ASN.1 SEQUENCE `0x30` DER tag (or `openssh-key-v1\0` magic).
pub fn check_pem_private_key_literal(s: &str, span: Span, out: &mut Vec<RawFinding>) {
    if !s.contains("PRIVATE KEY-----") {
        return;
    }
    let Some(begin_pos) = s.find("-----BEGIN ") else {
        return;
    };
    let after_begin = &s[begin_pos + 11..];
    let Some(header_end) = after_begin.find("-----") else {
        return;
    };
    let label = &after_begin[..header_end];
    if !label.as_bytes().ends_with(b"PRIVATE KEY") {
        return;
    }
    let body_start = &after_begin[header_end + 5..];
    let end_marker = format!("-----END {label}-----");
    let Some(end_pos) = body_start.find(&end_marker) else {
        return;
    };
    let b64_body = &body_start[..end_pos];
    let Some(decoded) = decode_base64_strict(b64_body) else {
        return;
    };
    if decoded.len() < 32 {
        return;
    }
    let valid_der = decoded[0] == 0x30;
    let valid_openssh = decoded.starts_with(b"openssh-key-v1\0");
    if valid_der || valid_openssh {
        out.push(RawFinding {
            layer: AnalysisLayer::CsmiTier1,
            violation: ViolationKind::PemPrivateKey,
            rule_tag: "tier1_pem_private_key".to_string(),
            span,
            line_override: None,
            message: format!(
                "Tier-1 RFC 7468 PEM `{label}` verified ({} decoded bytes, DER/OpenSSH header valid)",
                decoded.len()
            ),
        });
    }
}

fn decode_base64_strict(input: &str) -> Option<Vec<u8>> {
    let mut vals: Vec<u8> = Vec::with_capacity(input.len());
    let mut pad = 0usize;
    for b in input.bytes() {
        if b.is_ascii_whitespace() {
            continue;
        }
        if b == b'=' {
            pad += 1;
            continue;
        }
        if pad > 0 {
            return None;
        }
        let v = match b {
            b'A'..=b'Z' => b - b'A',
            b'a'..=b'z' => b - b'a' + 26,
            b'0'..=b'9' => b - b'0' + 52,
            b'+' => 62,
            b'/' => 63,
            _ => return None,
        };
        vals.push(v);
    }
    if vals.len() < 4 || pad > 2 {
        return None;
    }
    let mut out = Vec::with_capacity((vals.len() * 3) / 4);
    let mut i = 0;
    while i + 3 < vals.len() {
        let n = ((vals[i] as u32) << 18)
            | ((vals[i + 1] as u32) << 12)
            | ((vals[i + 2] as u32) << 6)
            | (vals[i + 3] as u32);
        out.push(((n >> 16) & 0xff) as u8);
        out.push(((n >> 8) & 0xff) as u8);
        out.push((n & 0xff) as u8);
        i += 4;
    }
    let rem = vals.len() - i;
    if rem == 2 {
        let n = ((vals[i] as u32) << 18) | ((vals[i + 1] as u32) << 12);
        out.push(((n >> 16) & 0xff) as u8);
    } else if rem == 3 {
        let n =
            ((vals[i] as u32) << 18) | ((vals[i + 1] as u32) << 12) | ((vals[i + 2] as u32) << 6);
        out.push(((n >> 16) & 0xff) as u8);
        out.push(((n >> 8) & 0xff) as u8);
    } else if rem == 1 {
        return None;
    }
    Some(out)
}

/// Compound NIST/JCA 3-Tuple Cipher-Transform Literal Oracle (`CWE-327`):
/// Fires ONLY on a direct call-site string literal matching `ALG/MODE/PADDING` where:
/// - `MODE == ECB` (excluding asymmetric `RSA/ECB/OAEP...` / `RSA/ECB/PKCS1Padding`), OR
/// - `ALG` in `{DES, DESEDE, RC2, RC4, ARCFOUR}`.
pub fn check_jca_cipher_transform_literal(s: &str, span: Span, out: &mut Vec<RawFinding>) {
    let trimmed = s.trim();
    if trimmed.len() < 7 || trimmed.len() > 64 || trimmed.contains(' ') {
        return;
    }
    let mut parts = trimmed.split('/');
    let (Some(alg), Some(mode), Some(pad), None) =
        (parts.next(), parts.next(), parts.next(), parts.next())
    else {
        return;
    };
    if alg.is_empty() || mode.is_empty() || pad.is_empty() {
        return;
    }
    let valid_tok = |t: &str| {
        t.chars()
            .all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '-' | '.'))
    };
    if !valid_tok(alg) || !valid_tok(mode) || !valid_tok(pad) {
        return;
    }
    let pad_up = pad.to_ascii_uppercase();
    if !(pad_up.as_bytes().ends_with(JCA_PAD_SUFFIX) || pad_up.as_bytes() == JCA_NOPADDING) {
        return;
    }
    let alg_up = alg.to_ascii_uppercase();
    let mode_up = mode.to_ascii_uppercase();
    let weak_alg = matches!(
        alg_up.as_bytes(),
        b"DES" | b"DESEDE" | b"RC2" | b"RC4" | b"ARCFOUR"
    );
    let weak_ecb = mode_up.as_bytes() == JCA_MODE_ECB && alg_up.as_bytes() != JCA_ALG_RSA;
    if weak_alg || weak_ecb {
        out.push(RawFinding {
            layer: AnalysisLayer::CsmiTier1,
            violation: ViolationKind::WeakCipherTransform,
            rule_tag: "tier1_weak_cipher_transform".to_string(),
            span,
            line_override: None,
            message: format!(
                "Tier-1 NIST/JCA weak cipher transform literal `{trimmed}` (alg={alg_up}, mode={mode_up})"
            ),
        });
    }
}

/// M4-LDAP: RFC 4515 LDAP Compound Filter breakout (`CWE-90`).
pub fn check_ldap_filter_breakout(tpl: &StringTemplate, span: Span, out: &mut Vec<RawFinding>) {
    let StringTemplate::Template(segs) = tpl else {
        return;
    };
    let mut benign = String::new();
    let mut vuln_hole = false;
    for seg in segs {
        match seg {
            TemplateSeg::Lit(s) => benign.push_str(s),
            TemplateSeg::Hole {
                alphabet, excluded, ..
            } => {
                if seg.is_direct_raw()
                    && alphabet.may.intersects(CharSet::PAREN.union(CharSet::STAR))
                    && !excluded.contains(")")
                    && !excluded.contains("*")
                {
                    vuln_hole = true;
                }
                benign.push_str("foo");
            }
        }
    }
    if !vuln_hole {
        return;
    }
    if is_rfc4515_ldap_filter(benign.trim()) {
        out.push(RawFinding {
            layer: AnalysisLayer::CsmiTier1,
            violation: ViolationKind::LdapInjection,
            rule_tag: "csmi_m4_ldap_filter".to_string(),
            span,
            line_override: None,
            message:
                "CSMI M4 RFC 4515 LDAP filter interpolation with unescaped filter metacharacters"
                    .to_string(),
        });
    }
}

fn is_rfc4515_ldap_filter(s: &str) -> bool {
    if !s.starts_with('(') || !s.ends_with(')') || s.len() < 5 {
        return false;
    }
    let mut depth = 0i32;
    for (i, ch) in s.char_indices() {
        match ch {
            '(' => depth += 1,
            ')' => {
                depth -= 1;
                if depth < 0 || (depth == 0 && i + 1 < s.len()) {
                    return false;
                }
            }
            _ => {}
        }
    }
    if depth != 0 {
        return false;
    }
    let inner = &s[1..s.len() - 1];
    if let Some(rest) = inner
        .strip_prefix('&')
        .or_else(|| inner.strip_prefix('|'))
        .or_else(|| inner.strip_prefix('!'))
    {
        return rest.starts_with('(') && rest.contains('=');
    }
    if let Some(eq_pos) = inner.find('=')
        && eq_pos > 0
    {
        let attr = inner[..eq_pos].trim_end_matches(['~', '>', '<', ':']);
        let mut chars = attr.chars();
        if let Some(first) = chars.next()
            && first.is_ascii_alphabetic()
            && chars.all(|c| c.is_ascii_alphanumeric() || matches!(c, '.' | '-' | ';'))
            && !inner.contains(' ')
        {
            return true;
        }
    }
    false
}

/// M4-XPath: W3C XPath 1.0 LocationPath with Predicate breakout (`CWE-643`).
/// Requires strict `DirectRaw` provenance inside a predicate `[...]` to avoid FPs.
pub fn check_xpath_predicate_breakout(tpl: &StringTemplate, span: Span, out: &mut Vec<RawFinding>) {
    let StringTemplate::Template(segs) = tpl else {
        return;
    };
    let mut benign = String::new();
    let mut hole_in_pred_vuln = false;
    let mut bracket_depth = 0i32;

    for seg in segs {
        match seg {
            TemplateSeg::Lit(s) => {
                for ch in s.chars() {
                    if ch == '[' {
                        bracket_depth += 1;
                    } else if ch == ']' {
                        bracket_depth = (bracket_depth - 1).max(0);
                    }
                }
                benign.push_str(s);
            }
            TemplateSeg::Hole {
                alphabet, excluded, ..
            } => {
                if bracket_depth > 0 && seg.is_direct_raw() {
                    let cs = alphabet.may;
                    let in_single = count_unescaped(&benign, '\'') % 2 == 1;
                    let in_double = count_unescaped(&benign, '"') % 2 == 1;
                    let can_break = if in_single {
                        cs.contains(CharSet::SINGLE_QUOTE) && !excluded.contains("'")
                    } else if in_double {
                        cs.contains(CharSet::DOUBLE_QUOTE) && !excluded.contains("\"")
                    } else {
                        cs.intersects(
                            CharSet::PAREN
                                .union(CharSet::SINGLE_QUOTE)
                                .union(CharSet::SPACE),
                        )
                    };
                    if can_break {
                        hole_in_pred_vuln = true;
                    }
                }
                benign.push_str("foo");
            }
        }
    }

    if !hole_in_pred_vuln {
        return;
    }
    if is_xpath_location_path_with_predicate(benign.trim()) {
        out.push(RawFinding {
            layer: AnalysisLayer::CsmiTier1,
            violation: ViolationKind::XPathInjection,
            rule_tag: "csmi_m4_xpath_predicate".to_string(),
            span,
            line_override: None,
            message:
                "CSMI M4 W3C XPath 1.0 predicate interpolation with unescaped quote/syntax breakout"
                    .to_string(),
        });
    }
}

fn count_unescaped(s: &str, target: char) -> usize {
    let mut n = 0usize;
    let mut esc = false;
    for ch in s.chars() {
        if esc {
            esc = false;
            continue;
        }
        if ch == '\\' {
            esc = true;
        } else if ch == target {
            n += 1;
        }
    }
    n
}

fn is_xpath_location_path_with_predicate(s: &str) -> bool {
    if !s.starts_with('/') {
        return false;
    }
    let Some(lb) = s.find('[') else {
        return false;
    };
    let Some(rb) = s.rfind(']') else {
        return false;
    };
    if lb < 2 || rb <= lb + 2 {
        return false;
    }
    let path_prefix = &s[..lb];
    if path_prefix.contains(' ') || path_prefix.contains('<') || path_prefix.contains('>') {
        return false;
    }
    let valid_prefix = path_prefix
        .split('/')
        .filter(|seg| !seg.is_empty())
        .all(|seg| {
            seg == "*"
                || seg == "."
                || seg == ".."
                || (seg
                    .chars()
                    .next()
                    .is_some_and(|c| c.is_ascii_alphabetic() || c == '_')
                    && seg
                        .chars()
                        .all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '-' | ':' | '.')))
        });
    if !valid_prefix {
        return false;
    }
    let pred = &s[lb + 1..rb];
    pred.contains('@')
        || pred.contains("text()")
        || pred.contains("contains(")
        || pred.contains('=')
}

/// Framed RFC 9110 HTTP Header CRLF Injection (`CWE-113`) & `Location` Open Redirect (`CWE-601`).
pub fn check_http_header_key_value(
    key: &str,
    val: &AbstractVal,
    span: Span,
    out: &mut Vec<RawFinding>,
) {
    if !val.str_val.is_direct_raw() {
        return;
    }
    let cs = val.str_val.charset();
    if is_rfc9110_location_header(key) && cs.intersects(CharSet::SLASH.union(CharSet::ALPHA)) {
        out.push(RawFinding {
            layer: AnalysisLayer::CsmiTier1,
            violation: ViolationKind::OpenRedirect,
            rule_tag: "tier1_rfc9110_location_redirect".to_string(),
            span,
            line_override: None,
            message:
                "Tier-1 RFC 9110: external unvalidated value assigned to HTTP `Location` header"
                    .to_string(),
        });
    }
}

/// Checks raw HTTP header template framing (`"Location: " + x` or `"HTTP/1.1 ...\r\nHeader: " + x`).
pub fn check_http_header_template(tpl: &StringTemplate, span: Span, out: &mut Vec<RawFinding>) {
    let StringTemplate::Template(segs) = tpl else {
        return;
    };
    let mut prefix = String::new();
    let mut saw_raw_newline_hole = false;
    let mut saw_location_hole = false;

    for seg in segs {
        match seg {
            TemplateSeg::Lit(s) => prefix.push_str(s),
            TemplateSeg::Hole {
                alphabet, excluded, ..
            } => {
                if seg.is_direct_raw() {
                    let trimmed = prefix.trim_end();
                    if let Some(colon) = trimmed.rfind(':') {
                        let line_start = trimmed[..colon].rfind('\n').map(|p| p + 1).unwrap_or(0);
                        let hdr_key = trimmed[line_start..colon].trim();
                        if is_rfc9110_location_header(hdr_key)
                            && alphabet
                                .may
                                .intersects(CharSet::SLASH.union(CharSet::ALPHA))
                        {
                            saw_location_hole = true;
                        }
                        if prefix.contains("\r\n")
                            && is_valid_rfc9110_header_token(hdr_key)
                            && alphabet.may.contains(CharSet::NEWLINE)
                            && !excluded.contains("\r")
                            && !excluded.contains("\n")
                        {
                            saw_raw_newline_hole = true;
                        }
                    }
                }
                prefix.push_str("foo");
            }
        }
    }

    if saw_location_hole {
        out.push(RawFinding {
            layer: AnalysisLayer::CsmiTier1,
            violation: ViolationKind::OpenRedirect,
            rule_tag: "tier1_rfc9110_location_redirect".to_string(),
            span,
            line_override: None,
            message:
                "Tier-1 RFC 9110: external unvalidated value interpolated into HTTP `Location:` header"
                    .to_string(),
        });
    }
    if saw_raw_newline_hole {
        out.push(RawFinding {
            layer: AnalysisLayer::CsmiTier1,
            violation: ViolationKind::HttpHeaderInjection,
            rule_tag: "tier1_rfc9110_http_crlf".to_string(),
            span,
            line_override: None,
            message:
                "Tier-1 RFC 9110: HTTP response header framing admits unescaped CR/LF injection"
                    .to_string(),
        });
    }
}

fn is_valid_rfc9110_header_token(s: &str) -> bool {
    !s.is_empty()
        && s.len() <= 64
        && s.bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_'))
}

/// Analyzes a non-HIR raw document (Dockerfile or config file) using Tier-1 wire-format oracles.
pub fn analyze_raw_doc(doc: &RawDoc) -> Vec<RawFinding> {
    let mut findings = Vec::new();
    // 1. Scan raw docs for RFC 7468 PEM private keys with valid DER/OpenSSH body.
    if doc.source.contains("PRIVATE KEY-----") {
        let mut offset = 0usize;
        while let Some(rel) = doc.source[offset..].find("-----BEGIN ") {
            let start = offset + rel;
            let sp = Span::new(start as u32, doc.source.len().min(start + 64) as u32);
            check_pem_private_key_literal(&doc.source[start..], sp, &mut findings);
            offset = start + 11;
        }
    }
    // 2. POSIX Dockerfile oracle powered by Ironoak `Language::dockerfile()` + `Language::bash()`.
    if doc.language.as_bytes() == b"dockerfile" {
        check_dockerfile_source(&doc.source, &mut findings);
    }
    findings
}

fn check_dockerfile_source(source: &str, out: &mut Vec<RawFinding>) {
    let instructions: Vec<(u8, Span, String)> = DOCKERFILE_PARSER.with(|p| {
        let mut parser = p.borrow_mut();
        let Ok(tree) = parser.parse(source) else {
            return Vec::new();
        };
        let mut collected = Vec::new();
        let mut stack = vec![tree.root()];
        while let Some(node) = stack.pop() {
            match node.kind().as_bytes() {
                b"from_instruction" => {
                    let r = node.byte_range();
                    collected.push((0u8, Span::new(r.start as u32, r.end as u32), String::new()));
                }
                b"run_instruction" => {
                    let r = node.byte_range();
                    if let Some(txt) = source.get(r.start..r.end) {
                        collected.push((
                            1u8,
                            Span::new(r.start as u32, r.end as u32),
                            txt.to_string(),
                        ));
                    }
                }
                b"user_instruction" => {
                    let r = node.byte_range();
                    if let Some(txt) = source.get(r.start..r.end) {
                        collected.push((
                            2u8,
                            Span::new(r.start as u32, r.end as u32),
                            txt.to_string(),
                        ));
                    }
                }
                _ => {
                    let children: Vec<_> = node.children().collect();
                    for c in children.into_iter().rev() {
                        stack.push(c);
                    }
                }
            }
        }
        collected.sort_by_key(|(_, sp, _)| sp.start);
        collected
    });

    let mut stage_final_user: Option<(Span, String)> = None;
    for (kind, span, raw) in instructions {
        match kind {
            0 => {
                // New `FROM` build stage resets active `USER`.
                stage_final_user = None;
            }
            1 => {
                // `RUN` instruction: strip `RUN` keyword + BuildKit `--flag=...` + backslash continuations.
                let cmd = strip_dockerfile_run_prefix(&raw);
                check_dockerfile_run_shell(&cmd, span, out);
            }
            2 => {
                let user_spec = strip_first_word(&raw).trim().to_string();
                if !user_spec.is_empty() {
                    stage_final_user = Some((span, user_spec));
                }
            }
            _ => {}
        }
    }

    if let Some((span, user_spec)) = stage_final_user {
        let user_only = user_spec.split(':').next().unwrap_or("").trim();
        let lower = user_only.to_ascii_lowercase();
        if lower.as_bytes() == POSIX_USER_ROOT || lower.as_bytes() == b"0" {
            out.push(RawFinding {
                layer: AnalysisLayer::CsmiTier1,
                violation: ViolationKind::DockerfileRootUser,
                rule_tag: "tier1_dockerfile_final_user_root".to_string(),
                span,
                line_override: None,
                message: format!(
                    "Tier-1 Dockerfile: explicit final `USER {user_spec}` runs container as root"
                ),
            });
        }
    }
}

fn strip_first_word(raw: &str) -> &str {
    let trimmed = raw.trim_start();
    match trimmed.find(|c: char| c.is_ascii_whitespace()) {
        Some(pos) => trimmed[pos..].trim_start(),
        None => "",
    }
}

fn strip_dockerfile_run_prefix(raw: &str) -> String {
    let mut rest = strip_first_word(raw);
    // Strip BuildKit `--mount=...`, `--network=...`, `--security=...` flags
    while rest.starts_with("--") {
        if let Some(ws) = rest.find(|c: char| c.is_ascii_whitespace()) {
            rest = rest[ws..].trim_start();
        } else {
            break;
        }
    }
    // Collapse Dockerfile line continuations (`\\\n`) cleanly for Ironoak Bash parser.
    rest.replace("\\\r\n", " ").replace("\\\n", " ")
}

fn check_dockerfile_run_shell(cmd: &str, span: Span, out: &mut Vec<RawFinding>) {
    if cmd.trim().is_empty() {
        return;
    }
    // Secondary parse via Ironoak's `Language::bash()`!
    let bash_issue = BASH_PARSER.with(|p| {
        let mut parser = p.borrow_mut();
        let Ok(tree) = parser.parse(cmd) else {
            return None;
        };
        inspect_bash_cst_for_unsafe_run(tree.root(), cmd)
    });

    if let Some(reason) = bash_issue {
        out.push(RawFinding {
            layer: AnalysisLayer::CsmiTier1,
            violation: ViolationKind::DockerfileUnsafeRun,
            rule_tag: "tier1_dockerfile_unsafe_run".to_string(),
            span,
            line_override: None,
            message: format!("Tier-1 Dockerfile RUN (Ironoak Bash CST): {reason}"),
        });
    }
}

fn inspect_bash_cst_for_unsafe_run(root: NodeRef<'_, '_>, src: &str) -> Option<&'static str> {
    let mut stack = vec![root];
    while let Some(node) = stack.pop() {
        let k = node.kind().as_bytes();
        if k == b"pipeline" {
            let mut cmds: Vec<Vec<String>> = Vec::new();
            collect_pipeline_command_words(node, src, &mut cmds);
            let mut saw_fetcher = false;
            for words in &cmds {
                if let Some(first) = words.first() {
                    let base = first.rsplit('/').next().unwrap_or(first).as_bytes();
                    if matches!(base, b"curl" | b"wget") {
                        saw_fetcher = true;
                    } else if saw_fetcher
                        && matches!(base, b"sh" | b"bash" | b"dash" | b"ash" | b"zsh")
                    {
                        return Some(
                            "remote fetch piped directly into POSIX shell (`curl/wget | sh`)",
                        );
                    }
                }
            }
        }
        if matches!(k, b"command" | b"simple_command") {
            let r = node.byte_range();
            if let Some(txt) = src.get(r.start..r.end) {
                let words: Vec<&str> = txt.split_whitespace().collect();
                if let Some(&first) = words.first() {
                    let base = first.rsplit('/').next().unwrap_or(first).as_bytes();
                    if base == POSIX_CMD_CHMOD
                        && words.iter().skip(1).any(|w| {
                            let wb = w.as_bytes();
                            wb == b"777" || wb == b"0777" || wb == b"a+rwx"
                        })
                    {
                        return Some("world-writable permission grant (`chmod 777`)");
                    }
                }
                if txt.contains("NOPASSWD:") || txt.contains("NOPASSWD ") {
                    return Some("passwordless sudoers rule (`NOPASSWD`)");
                }
            }
        }
        for c in node.children() {
            stack.push(c);
        }
    }
    None
}

fn collect_pipeline_command_words(node: NodeRef<'_, '_>, src: &str, out: &mut Vec<Vec<String>>) {
    let k = node.kind().as_bytes();
    if matches!(k, b"command" | b"simple_command") {
        let r = node.byte_range();
        if let Some(txt) = src.get(r.start..r.end) {
            let words: Vec<String> = txt.split_whitespace().map(str::to_string).collect();
            if !words.is_empty() {
                out.push(words);
            }
        }
        return;
    }
    for c in node.children() {
        collect_pipeline_command_words(c, src, out);
    }
}
