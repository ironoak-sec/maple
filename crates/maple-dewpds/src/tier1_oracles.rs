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
use maple_core::axioms::{
    decode_w3c_named_entity, has_w3c_css_active_expr, is_iso_sql_bool_kw, is_iso_sql_stmt_kw,
    is_jca_ecb_mode, is_jca_padding_token, is_jca_rsa_alg, is_nist_broken_cipher_alg,
    is_nist_broken_cipher_flag_or_mode, is_posix_chmod_cmd, is_posix_root_user, is_posix_shell_bin,
    is_rfc6265_httponly_or_samesite, is_rfc6265_secure_attr, is_rfc6265_set_cookie_key,
    is_rfc9110_location_header, is_sql_lang, is_w3c_active_uri_prefix, is_w3c_benign_js_uri,
    is_w3c_dangerous_embed_tag, is_w3c_data_svg_prefix, is_w3c_foreign_active_child,
    is_w3c_interactive_ui_tag, is_w3c_object_classid_or_param, is_w3c_script_xmlns,
    is_w3c_srcdoc_attr, is_w3c_style_attr, is_w3c_svg_or_math_tag, is_w3c_url_attr,
    is_w3c_xml_event_attr, is_world_writable_mode,
};
use maple_core::{AnalysisLayer, RawDoc, ViolationKind};

use crate::csmi::BASH_PARSER;
use crate::domain::{AbstractVal, CharSet, StringTemplate, TemplateSeg};
use crate::epistemic::RawFinding;

thread_local! {
    static DOCKERFILE_PARSER: RefCell<Parser<'static>> = RefCell::new(Parser::with_limits(
        Language::dockerfile(),
        Limits {
            nodes: 65_536,
            tokens: 32_768,
            stack: 4_096,
        },
    ));
    static CSHARP_PARSER: RefCell<Parser<'static>> = RefCell::new(Parser::with_limits(
        Language::csharp(),
        Limits {
            nodes: 32_768,
            tokens: 16_384,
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

/// Compound NIST/JCA 3-Tuple Cipher-Transform Literal & NIST SP 800-131A Mode Oracle (`CWE-327`):
/// Fires ONLY on a direct call-site string literal matching:
/// - `ALG/MODE/PADDING` where `MODE == ECB` (excluding asymmetric `RSA/ECB/...`) OR `ALG` in `{DES, DESEDE, RC2, RC4, ARCFOUR}`, OR
/// - Explicit NIST broken cipher mode/flag tokens (`-aes-256-ecb`, `DES-ECB`, `AES-ECB`, `MODE_ECB`, `CAST5`, `RC4`).
pub fn check_jca_cipher_transform_literal(s: &str, span: Span, out: &mut Vec<RawFinding>) {
    let trimmed = s.trim();
    if trimmed.len() < 3 || trimmed.len() > 64 || trimmed.contains(' ') {
        return;
    }
    if is_nist_broken_cipher_flag_or_mode(trimmed) {
        out.push(RawFinding {
            layer: AnalysisLayer::CsmiTier1,
            violation: ViolationKind::WeakCipherTransform,
            rule_tag: "tier1_weak_cipher_transform".to_string(),
            span,
            line_override: None,
            message: format!("Tier-1 NIST SP 800-131A: weak cipher/mode literal `{trimmed}`"),
        });
        return;
    }
    if trimmed.len() < 7 {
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
    if !is_jca_padding_token(&pad_up) {
        return;
    }
    let alg_up = alg.to_ascii_uppercase();
    let mode_up = mode.to_ascii_uppercase();
    let weak_alg = is_nist_broken_cipher_alg(&alg_up);
    let weak_ecb = is_jca_ecb_mode(&mode_up) && !is_jca_rsa_alg(&alg_up);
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
                if seg.is_sql_ldap_xpath_raw()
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
    if vuln_hole && is_rfc4515_ldap_filter(benign.trim()) {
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
        return;
    }
    check_rfc4514_ldap_dn_breakout(tpl, span, out);
}

/// M4-LDAP-DN: Formal RFC 4514 Distinguished Name breakout (`CWE-90`).
/// Recognizes `>= 2` comma-separated `attrType=val` RDNs whose constant segments carry a standard
/// RFC 4514/4519 hierarchical RDN suffix (`,ou=`, `,dc=`, `,o=`, `,cn=`) and an unescaped external
/// hole sits inside an RDN value without M1/CSMI metacharacter exclusion.
pub fn check_rfc4514_ldap_dn_breakout(tpl: &StringTemplate, span: Span, out: &mut Vec<RawFinding>) {
    let StringTemplate::Template(segs) = tpl else {
        return;
    };
    let mut benign = String::new();
    let mut vuln_hole = false;
    let mut has_const_hier_rdn = false;
    // RFC 4514 §2.4 DN metacharacters (`\`, `;`, `<`, `>`, `"`) not admitted by safe identifier regexes.
    let rfc4514_meta = CharSet::SLASH
        .union(CharSet::SEMI)
        .union(CharSet::LT)
        .union(CharSet::GT)
        .union(CharSet::DOUBLE_QUOTE);

    for seg in segs {
        match seg {
            TemplateSeg::Lit(s) => {
                let lo = s.to_ascii_lowercase();
                if has_rfc4514_hier_suffix(&lo) {
                    has_const_hier_rdn = true;
                }
                benign.push_str(s);
            }
            TemplateSeg::Hole {
                alphabet, excluded, ..
            } => {
                let cur_rdn = benign.rsplit(',').next().unwrap_or(&benign);
                let in_rdn_value = cur_rdn.contains('=');
                if in_rdn_value
                    && seg.is_sql_ldap_xpath_raw()
                    && alphabet.may.intersects(rfc4514_meta)
                    && !excluded.contains(",")
                    && !excluded.contains("=")
                    && !excluded.contains("+")
                {
                    vuln_hole = true;
                }
                benign.push_str("foo");
            }
        }
    }
    if vuln_hole && has_const_hier_rdn && is_rfc4514_dn_literal(benign.trim()) {
        out.push(RawFinding {
            layer: AnalysisLayer::CsmiTier1,
            violation: ViolationKind::LdapInjection,
            rule_tag: "tier1_rfc4514_ldap_dn".to_string(),
            span,
            line_override: None,
            message:
                "Tier-1 RFC 4514: LDAP Distinguished Name interpolation with unescaped DN metacharacters"
                    .to_string(),
        });
    }
}

fn has_rfc4514_hier_suffix(lower: &str) -> bool {
    for part in lower.split(',').skip(1) {
        let t = part.trim_start();
        if t.starts_with("ou=")
            || t.starts_with("dc=")
            || t.starts_with("o=")
            || t.starts_with("cn=")
        {
            return true;
        }
    }
    false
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
                if bracket_depth > 0 && seg.is_sql_ldap_xpath_raw() {
                    let cs = alphabet.may;
                    let in_single =
                        count_unescaped(&benign, '\'') % 2 == 1 || benign.ends_with("\\'");
                    let in_double =
                        count_unescaped(&benign, '"') % 2 == 1 || benign.ends_with("\\\"");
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

fn strip_xpath_func_wrapper(s: &str) -> &str {
    let mut cur = s.trim();
    for _ in 0..2 {
        if let Some(lp) = cur.find('(')
            && cur.ends_with(')')
            && (1..=32).contains(&lp)
        {
            let fn_part = cur[..lp].trim();
            let valid_fn = fn_part
                .bytes()
                .next()
                .is_some_and(|b| b.is_ascii_alphabetic())
                && fn_part
                    .bytes()
                    .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_' | b':'));
            if valid_fn {
                let mut depth = 0i32;
                let mut balanced_to_end = true;
                for (i, ch) in cur[lp..].char_indices() {
                    match ch {
                        '(' => depth += 1,
                        ')' => {
                            depth -= 1;
                            if depth == 0 && lp + i + 1 < cur.len() {
                                balanced_to_end = false;
                                break;
                            }
                        }
                        _ => {}
                    }
                }
                if balanced_to_end && depth == 0 {
                    let inner = cur[lp + 1..cur.len() - 1].trim();
                    if inner.starts_with('/') {
                        cur = inner;
                        continue;
                    }
                }
            }
        }
        break;
    }
    cur
}

fn is_xpath_location_path_with_predicate(s: &str) -> bool {
    let s = strip_xpath_func_wrapper(s);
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
    if is_rfc9110_location_header(key) && cs.contains(CharSet::SLASH) {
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
                if seg.is_direct_raw() || seg.is_sql_ldap_xpath_raw() {
                    let trimmed = prefix.trim_end();
                    if let Some(colon) = trimmed.rfind(':') {
                        let line_start = trimmed[..colon].rfind('\n').map(|p| p + 1).unwrap_or(0);
                        let hdr_key = trimmed[line_start..colon].trim().trim_matches(['\'', '"']);
                        if is_rfc9110_location_header(hdr_key)
                            && alphabet.may.contains(CharSet::SLASH)
                        {
                            saw_location_hole = true;
                        }
                        if seg.is_direct_raw()
                            && prefix.contains("\r\n")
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

/// R6 Root-Anchored Path-Prefix Oracle (`CWE-22`/`CWE-23`):
/// Certifies a template beginning with an explicit root-anchored directory-terminated literal
/// (`"/tmp/"`, `"/var/www/"`, `"C:\\temp\\"`, strictly excluding URLs `://` and protocol-relative `//`)
/// immediately concatenated with an unvalidated `FreshExt`/`DirectRaw` hole whose alphabet admits
/// path traversal characters (`/` or `.`).
pub fn check_root_anchored_path_traversal(
    tpl: &StringTemplate,
    span: Span,
    out: &mut Vec<RawFinding>,
) {
    let StringTemplate::Template(segs) = tpl else {
        return;
    };
    let Some(TemplateSeg::Lit(prefix)) = segs.first() else {
        return;
    };
    let pb = prefix.as_bytes();
    let is_posix_root_dir = pb.len() >= 4
        && pb[0] == b'/'
        && pb[1] != b'/'
        && pb[pb.len() - 1] == b'/'
        && !prefix.contains("://")
        && pb
            .iter()
            .all(|&b| b.is_ascii_alphanumeric() || matches!(b, b'/' | b'_' | b'-' | b'.'));
    let is_win_root_dir = pb.len() >= 4
        && pb[0].is_ascii_alphabetic()
        && pb[1] == b':'
        && pb[2] == b'\\'
        && pb[pb.len() - 1] == b'\\'
        && pb
            .iter()
            .all(|&b| b.is_ascii_alphanumeric() || matches!(b, b'\\' | b':' | b'_' | b'-' | b'.'));
    if !is_posix_root_dir && !is_win_root_dir {
        return;
    }
    let has_traversal_hole = segs.iter().skip(1).any(|seg| {
        if let TemplateSeg::Hole {
            alphabet, excluded, ..
        } = seg
            && seg.is_sql_ldap_xpath_raw()
            && alphabet.may.contains(CharSet::SLASH)
            && !excluded.contains("..")
            && !excluded.contains("/")
        {
            true
        } else {
            false
        }
    });
    if has_traversal_hole {
        out.push(RawFinding {
            layer: AnalysisLayer::CsmiTier1,
            violation: ViolationKind::PathTraversal,
            rule_tag: "tier1_root_anchored_path_traversal".to_string(),
            span,
            line_override: None,
            message:
                "Tier-1 R6: root-anchored directory prefix concatenated with unvalidated path input"
                    .to_string(),
        });
    }
}

/// R4 `L7` RFC 3986 Query-Literal Response Splitting Oracle (`CWE-113`):
/// Strictly gated on `is_local_fresh_ext == true` (NEVER method parameters!) with zero intervening
/// opaque string transforms, when interpolated immediately after an RFC 3986 `?key=` literal
/// (e.g. `"/author.jsp?lang=" + local_unencoded`).
pub fn check_rfc3986_query_splitting(
    tpl: &StringTemplate,
    is_local_fresh_ext: bool,
    span: Span,
    out: &mut Vec<RawFinding>,
) {
    if !is_local_fresh_ext {
        return;
    }
    let StringTemplate::Template(segs) = tpl else {
        return;
    };
    let mut prefix = String::new();
    for seg in segs {
        match seg {
            TemplateSeg::Lit(s) => prefix.push_str(s),
            TemplateSeg::Hole {
                alphabet, excluded, ..
            } => {
                if seg.is_sql_ldap_xpath_raw()
                    && alphabet.may.contains(CharSet::NEWLINE)
                    && !excluded.contains("\r")
                    && !excluded.contains("\n")
                    && has_rfc3986_query_key_eq_suffix(&prefix)
                {
                    out.push(RawFinding {
                        layer: AnalysisLayer::CsmiTier1,
                        violation: ViolationKind::HttpHeaderInjection,
                        rule_tag: "tier1_rfc3986_query_splitting".to_string(),
                        span,
                        line_override: None,
                        message:
                            "Tier-1 L7: unencoded local external value interpolated into RFC 3986 `?key=` query literal"
                                .to_string(),
                    });
                    return;
                }
                prefix.push_str("foo");
            }
        }
    }
}

fn has_rfc3986_query_key_eq_suffix(prefix: &str) -> bool {
    let Some(before_eq) = prefix.strip_suffix('=') else {
        return false;
    };
    let Some(qpos) = before_eq.rfind(['?', '&']) else {
        return false;
    };
    let key = &before_eq[qpos + 1..];
    if key.is_empty()
        || key.len() > 40
        || !key
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'-'))
    {
        return false;
    }
    let before_q = &before_eq[..qpos];
    before_q.contains('/') || before_q.contains('?')
}

/// Pure RFC 4514 Distinguished Name structural recognizer (e.g. `"o=My Company, c=US"`,
/// `"dc=example, dc=com"`, `"ou=Users, dc=corp, dc=local"` — ZERO hardcoded API names!).
fn is_rfc4514_dn_literal(s: &str) -> bool {
    let trimmed = s.trim();
    if trimmed.len() < 7 || trimmed.len() > 256 || !trimmed.contains(',') || !trimmed.contains('=')
    {
        return false;
    }
    if trimmed.contains(['<', '>', ';', '(', ')', '{', '}', '\n', '\r']) {
        return false;
    }
    let mut rdn_count = 0usize;
    for part in trimmed.split(',') {
        let p = part.trim();
        let Some((attr, val)) = p.split_once('=') else {
            return false;
        };
        let a = attr.trim();
        let v = val.trim();
        // RFC 4514 Table 1 short attribute descriptors are 1-3 ASCII letters (`c`, `l`, `o`, `st`, `ou`, `cn`, `dc`, `sn`, `uid`).
        if a.is_empty()
            || a.len() > 3
            || !a.bytes().all(|b| b.is_ascii_alphabetic())
            || v.is_empty()
        {
            return false;
        }
        rdn_count += 1;
    }
    rdn_count >= 2
}

/// Pure RFC 4514 + RFC 4515 LDAP Sibling-Argument Oracle (`CWE-90`):
/// When a call passes a constant RFC 4514 Distinguished Name (base DN) alongside a sibling
/// filter template (`"name='" + x + "'"` or `"uid=" + x`) with an unfiltered external hole,
/// certify LDAP injection!
pub fn check_rfc4514_ldap_sibling_args(
    arg_vals: &[AbstractVal],
    span: Span,
    out: &mut Vec<RawFinding>,
) {
    if arg_vals.len() < 2 {
        return;
    }
    let Some(dn_idx) = arg_vals
        .iter()
        .position(|av| av.str_val.as_const().is_some_and(is_rfc4514_dn_literal))
    else {
        return;
    };
    for (idx, av) in arg_vals.iter().enumerate() {
        if idx == dn_idx {
            continue;
        }
        let StringTemplate::Template(segs) = &av.str_val else {
            continue;
        };
        let mut prefix = String::new();
        for seg in segs {
            match seg {
                TemplateSeg::Lit(s) => prefix.push_str(s),
                TemplateSeg::Hole { alphabet, .. } => {
                    let has_eq = prefix.contains('=');
                    if has_eq
                        && seg.is_sql_ldap_xpath_raw()
                        && alphabet.may.intersects(
                            CharSet::SINGLE_QUOTE
                                .union(CharSet::PAREN)
                                .union(CharSet::STAR),
                        )
                    {
                        out.push(RawFinding {
                            layer: AnalysisLayer::CsmiTier1,
                            violation: ViolationKind::LdapInjection,
                            rule_tag: "tier1_rfc4514_ldap_sibling_filter".to_string(),
                            span,
                            line_override: None,
                            message: "Tier-1 RFC 4514/4515: unescaped external input interpolated into LDAP filter paired with base DN".to_string(),
                        });
                        return;
                    }
                    prefix.push('x');
                }
            }
        }
    }
}

/// RFC 6265 `Set-Cookie` Header Literal Oracle (`CWE-614`):
/// Fires when a `Set-Cookie` header string explicitly sets `HttpOnly` or `SameSite=` while omitting `Secure`.
pub fn check_rfc6265_set_cookie_literal(s: &str, span: Span, out: &mut Vec<RawFinding>) {
    let trimmed = s.trim();
    if !trimmed.contains(';') {
        return;
    }
    let body = if let Some((k, v)) = trimmed.split_once(':') {
        if !is_rfc6265_set_cookie_key(k) {
            return;
        }
        v
    } else {
        return;
    };
    check_rfc6265_cookie_value(body, span, out);
}

/// Checks RFC 6265 keyword arguments or trailing options map literal for `HttpOnly`/`SameSite` without `Secure` (`CWE-614`).
pub fn check_rfc6265_cookie_kwargs(
    args: &[ironoak_hir::HirArg],
    arg_vals: &[AbstractVal],
    span: Span,
    out: &mut Vec<RawFinding>,
) {
    // 1. Named keyword arguments (Python `resp.set_cookie('sid', val, httponly=True, samesite='Strict')`, etc.).
    let mut has_httponly_or_samesite = false;
    let mut has_secure_true = false;
    let mut has_secure_false = false;
    for (a, av) in args.iter().zip(arg_vals.iter()) {
        if let Some(ref k) = a.name {
            let k_eq = format!("{k}=");
            if is_rfc6265_httponly_or_samesite(k) || is_rfc6265_httponly_or_samesite(&k_eq) {
                if av.num.as_exact() != Some(0) {
                    has_httponly_or_samesite = true;
                }
            } else if is_rfc6265_secure_attr(k) {
                if av.num.as_exact() == Some(0) {
                    has_secure_false = true;
                } else {
                    has_secure_true = true;
                }
            }
        }
    }
    if has_httponly_or_samesite && !has_secure_true {
        out.push(RawFinding {
            layer: AnalysisLayer::CsmiTier1,
            violation: ViolationKind::InsecureCookie,
            rule_tag: "tier1_rfc6265_cookie_kwarg_no_secure".to_string(),
            span,
            line_override: None,
            message:
                "Tier-1 RFC 6265: cookie configuration sets `HttpOnly`/`SameSite` without `Secure=true`"
                    .to_string(),
        });
        return;
    }
    if has_secure_false && args.len() >= 2 {
        out.push(RawFinding {
            layer: AnalysisLayer::CsmiTier1,
            violation: ViolationKind::InsecureCookie,
            rule_tag: "tier1_rfc6265_cookie_secure_false".to_string(),
            span,
            line_override: None,
            message: "Tier-1 RFC 6265: cookie explicitly configured with `secure=false`"
                .to_string(),
        });
        return;
    }

    // 2. Options map/object literal (JS/TS `res.cookie('sid', val, { httpOnly: true, sameSite: 'strict' })`, Ruby hash).
    for av in arg_vals {
        if av.map_entries.is_empty() {
            continue;
        }
        let mut map_ho_ss = false;
        let mut map_sec_true = false;
        let mut map_sec_false = false;
        for (k, v) in &av.map_entries {
            let k_eq = format!("{k}=");
            if is_rfc6265_httponly_or_samesite(k) || is_rfc6265_httponly_or_samesite(&k_eq) {
                if v.num.as_exact() != Some(0) {
                    map_ho_ss = true;
                }
            } else if is_rfc6265_secure_attr(k) {
                if v.num.as_exact() == Some(0) {
                    map_sec_false = true;
                } else {
                    map_sec_true = true;
                }
            }
        }
        if (map_ho_ss && !map_sec_true) || map_sec_false {
            out.push(RawFinding {
                layer: AnalysisLayer::CsmiTier1,
                violation: ViolationKind::InsecureCookie,
                rule_tag: "tier1_rfc6265_cookie_opts_no_secure".to_string(),
                span,
                line_override: None,
                message:
                    "Tier-1 RFC 6265: cookie options map sets `httpOnly`/`sameSite` without `secure: true`"
                        .to_string(),
            });
            return;
        }
    }
}

/// Checks the value portion of a `Set-Cookie` header (`name=val; HttpOnly; ...`) for missing `Secure`.
pub fn check_rfc6265_cookie_value(val: &str, span: Span, out: &mut Vec<RawFinding>) {
    if !val.contains(';') || !val.contains('=') {
        return;
    }
    let mut has_secure = false;
    let mut has_httponly_or_samesite = false;
    for part in val.split(';').skip(1) {
        if is_rfc6265_secure_attr(part) {
            has_secure = true;
        }
        if is_rfc6265_httponly_or_samesite(part) {
            has_httponly_or_samesite = true;
        }
    }
    if has_httponly_or_samesite && !has_secure {
        out.push(RawFinding {
            layer: AnalysisLayer::CsmiTier1,
            violation: ViolationKind::InsecureCookie,
            rule_tag: "tier1_rfc6265_cookie_no_secure".to_string(),
            span,
            line_override: None,
            message:
                "Tier-1 RFC 6265: `Set-Cookie` header sets `HttpOnly`/`SameSite` without `Secure`"
                    .to_string(),
        });
    }
}

/// Analyzes a non-HIR raw document (Dockerfile, HTML5/SVG, SQL `%xx`, or config file) using Tier-1 wire-format oracles.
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
    // 3. Standalone `.html` W3C HTML5/SVG/MathML/CSS/RFC-3986 active-content oracle.
    if doc.language.as_bytes() == b"html" {
        check_standalone_html_doc(&doc.source, &mut findings);
    }
    // 4. Standalone `.sql` RFC 3986 `%xx` + ISO SQL breakout oracle.
    if is_sql_lang(doc.language) {
        check_standalone_sql_doc(&doc.source, &mut findings);
    }
    findings
}

/// R5 Pure W3C HTML5/SVG/MathML/CSS/RFC-3986 Active-Content Oracle on standalone `.html` files.
/// NEVER flags normal `<script>` tags in `.html`!
fn check_standalone_html_doc(source: &str, out: &mut Vec<RawFinding>) {
    if !source.contains('<') {
        return;
    }
    // Fast prefilter: scan tags structurally (verified against W3C spec rules).
    let bytes = source.as_bytes();
    let n = bytes.len();
    let mut i = 0usize;
    let mut svg_math_depth = 0usize;

    while i < n {
        if bytes[i] != b'<' {
            i += 1;
            continue;
        }
        // Inspect HTML comments `<!-- ... -->` for rawtext/RCDATA comment breakout mXSS (`</noscript><img onerror=...>`).
        if source[i..].starts_with("<!--") {
            if let Some(end) = source[i + 4..].find("-->") {
                let comment_body = &source[i + 4..i + 4 + end];
                let cl = comment_body.to_ascii_lowercase();
                if cl.contains("</") && (has_inline_on_handler(&cl) || cl.contains("<script")) {
                    let sp = Span::new(i as u32, (i + 4 + end + 3).min(u32::MAX as usize) as u32);
                    out.push(RawFinding {
                        layer: AnalysisLayer::CsmiTier1,
                        violation: ViolationKind::CrossSiteScripting,
                        rule_tag: "tier1_w3c_comment_breakout".to_string(),
                        span: sp,
                        line_override: None,
                        message:
                            "Tier-1 W3C HTML5: comment breakout payload with closing tag and active script/handler"
                                .to_string(),
                    });
                    return;
                }
                i = i + 4 + end + 3;
                continue;
            }
            break;
        }
        // Inspect processing instructions `<?...>` and DTD declarations `<!...>` (excluding CDATA `<![`)
        // for active stylesheet/script URIs or entity-encoded tag injection (`<!ENTITY ... "&#x3C;...">`).
        if i + 1 < n && matches!(bytes[i + 1], b'!' | b'?') {
            if let Some(end) = source[i + 2..].find('>') {
                let decl = &source[i..i + 2 + end + 1];
                let dl = decl.to_ascii_lowercase();
                let is_active_pi = bytes[i + 1] == b'?'
                    && (dl.contains("href=")
                        || dl.contains("javascript:")
                        || dl.contains("expression("));
                let is_active_entity = bytes[i + 1] == b'!'
                    && i + 2 < n
                    && bytes[i + 2] != b'['
                    && (dl.contains("&#") || decl[2..].contains('<'));
                if is_active_pi || is_active_entity {
                    let sp = Span::new(i as u32, (i + 2 + end + 1).min(u32::MAX as usize) as u32);
                    out.push(RawFinding {
                        layer: AnalysisLayer::CsmiTier1,
                        violation: ViolationKind::CrossSiteScripting,
                        rule_tag: "tier1_w3c_xml_pi_or_entity".to_string(),
                        span: sp,
                        line_override: None,
                        message:
                            "Tier-1 W3C XML/HTML5: active processing instruction or DTD entity markup injection"
                                .to_string(),
                    });
                    return;
                }
                i = i + 2 + end + 1;
                continue;
            }
            break;
        }
        let tag_start = i;
        let is_close = i + 1 < n && bytes[i + 1] == b'/';
        let name_start = if is_close { i + 2 } else { i + 1 };
        let mut j = name_start;
        while j < n && (bytes[j].is_ascii_alphanumeric() || matches!(bytes[j], b'-' | b':')) {
            j += 1;
        }
        if j == name_start {
            i += 1;
            continue;
        }
        let tag_lower = source[name_start..j].to_ascii_lowercase();
        let tag_local = tag_lower.rsplit(':').next().unwrap_or(&tag_lower);

        // Find end of tag respecting quoted attribute values.
        let mut k = j;
        let mut in_s = false;
        let mut in_d = false;
        while k < n {
            let c = bytes[k];
            if c == b'\'' && !in_d {
                in_s = !in_s;
            } else if c == b'"' && !in_s {
                in_d = !in_d;
            } else if c == b'>' && !in_s && !in_d {
                break;
            }
            k += 1;
        }
        let tag_end = if k < n { k + 1 } else { n };
        let self_closing = k > j && bytes[k - 1] == b'/';
        let sp = Span::new(tag_start as u32, tag_end.min(u32::MAX as usize) as u32);

        if is_close {
            if is_w3c_svg_or_math_tag(tag_local) {
                svg_math_depth = svg_math_depth.saturating_sub(1);
            }
            i = tag_end;
            continue;
        }

        // Rule 2a: Foreign-content `<svg>` / `<math>` nesting active elements (`<script>`, `<foreignObject>`, `<animate>`, `<set>`).
        if svg_math_depth > 0 && is_w3c_foreign_active_child(tag_local) {
            out.push(RawFinding {
                layer: AnalysisLayer::CsmiTier1,
                violation: ViolationKind::CrossSiteScripting,
                rule_tag: "tier1_w3c_svg_foreign_active".to_string(),
                span: sp,
                line_override: None,
                message: format!(
                    "Tier-1 W3C SVG/MathML: active foreign-content element `<{tag_lower}>` inside `<svg>`/`<math>`"
                ),
            });
            return;
        }
        // Rule 2a-bis: W3C HTML5 §13.2.6.5 foreign-content `<svg>`/`<math>` `<style>` mXSS
        // (tags nested inside foreign `<style>` trigger HTML-vs-XML parser differential).
        if svg_math_depth > 0 && is_w3c_style_attr(tag_local) && !self_closing {
            let rest_lo = source[tag_end..].to_ascii_lowercase();
            let style_body = match rest_lo.find("</style") {
                Some(pos) => &source[tag_end..tag_end + pos],
                None => &source[tag_end..],
            };
            if style_body.contains('<') {
                out.push(RawFinding {
                    layer: AnalysisLayer::CsmiTier1,
                    violation: ViolationKind::CrossSiteScripting,
                    rule_tag: "tier1_w3c_svg_math_style_mxss".to_string(),
                    span: sp,
                    line_override: None,
                    message:
                        "Tier-1 W3C HTML5 §13.2.6.5: markup inside foreign `<svg>`/`<math>` `<style>` element (mXSS)"
                            .to_string(),
                });
                return;
            }
        }

        // Rule 2b: Legacy active plugin elements `<embed>` / `<applet>`.
        if is_w3c_dangerous_embed_tag(tag_local) {
            out.push(RawFinding {
                layer: AnalysisLayer::CsmiTier1,
                violation: ViolationKind::CrossSiteScripting,
                rule_tag: "tier1_w3c_active_embed".to_string(),
                span: sp,
                line_override: None,
                message: format!("Tier-1 W3C HTML5: active plugin element `<{tag_lower}>`"),
            });
            return;
        }

        // Parse attributes inside `source[j..k]`.
        let attr_slice = &source[j..k.min(n)];
        let attrs = parse_html_tag_attrs(attr_slice);
        for (attr_raw, val_opt, is_unquoted) in attrs {
            let attr_lower = attr_raw.to_ascii_lowercase();
            // Rule 2c: `<iframe srcdoc=...>`, `<script xmlns=...>`, `<object classid=...>`, XML-Events.
            if is_w3c_srcdoc_attr(&attr_lower)
                || is_w3c_xml_event_attr(&attr_lower)
                || is_w3c_script_xmlns(tag_local, &attr_lower)
                || (is_w3c_object_classid_or_param(tag_local, &attr_lower)
                    && val_opt.as_deref().is_some_and(check_w3c_active_url_value))
            {
                out.push(RawFinding {
                    layer: AnalysisLayer::CsmiTier1,
                    violation: ViolationKind::CrossSiteScripting,
                    rule_tag: "tier1_w3c_active_attr".to_string(),
                    span: sp,
                    line_override: None,
                    message: format!(
                        "Tier-1 W3C HTML5/SVG: active execution attribute `{attr_lower}` on `<{tag_lower}>`"
                    ),
                });
                return;
            }
            // Rule 1: Active URL attributes (`href`, `xlink:href`, `src`, `action`, `formaction`, `data`, `poster`, `background`).
            if is_w3c_url_attr(&attr_lower)
                && let Some(ref val) = val_opt
                && check_w3c_active_url_value(val)
            {
                out.push(RawFinding {
                    layer: AnalysisLayer::CsmiTier1,
                    violation: ViolationKind::CrossSiteScripting,
                    rule_tag: "tier1_w3c_active_uri".to_string(),
                    span: sp,
                    line_override: None,
                    message: format!(
                        "Tier-1 W3C RFC 3986: active script/data URI in `{attr_lower}` on `<{tag_lower}>`"
                    ),
                });
                return;
            }
            // Rule 3: W3C CSS active expressions in `style=`.
            if is_w3c_style_attr(&attr_lower)
                && let Some(ref val) = val_opt
                && check_w3c_css_style_value(val)
            {
                out.push(RawFinding {
                    layer: AnalysisLayer::CsmiTier1,
                    violation: ViolationKind::CrossSiteScripting,
                    rule_tag: "tier1_w3c_css_active".to_string(),
                    span: sp,
                    line_override: None,
                    message: "Tier-1 W3C CSS: active script expression in `style` attribute"
                        .to_string(),
                });
                return;
            }
            // Rule 4: W3C `on*` event handlers on non-interactive tags, empty/boolean `on*` attrs,
            // unquoted `on*=` attributes (`<form onsubmit=alert(1)>`), or active `javascript:` URI values.
            if is_w3c_on_event_attr(&attr_lower) {
                let is_empty_or_bool = val_opt
                    .as_deref()
                    .map(|v| v.trim().is_empty())
                    .unwrap_or(true);
                let has_active_uri = val_opt.as_deref().is_some_and(check_w3c_active_url_value);
                if !is_w3c_interactive_ui_tag(tag_local)
                    || is_empty_or_bool
                    || is_unquoted
                    || has_active_uri
                {
                    out.push(RawFinding {
                        layer: AnalysisLayer::CsmiTier1,
                        violation: ViolationKind::CrossSiteScripting,
                        rule_tag: "tier1_w3c_event_handler".to_string(),
                        span: sp,
                        line_override: None,
                        message: format!(
                            "Tier-1 W3C HTML5: active event handler `{attr_lower}` on `<{tag_lower}>`"
                        ),
                    });
                    return;
                }
            }
        }

        if is_w3c_svg_or_math_tag(tag_local) && !self_closing {
            svg_math_depth += 1;
        }
        i = tag_end;
    }
}

fn is_w3c_on_event_attr(attr_lower: &str) -> bool {
    let b = attr_lower.as_bytes();
    b.len() >= 4 && b[0] == b'o' && b[1] == b'n' && b[2..].iter().all(|c| c.is_ascii_alphabetic())
}

fn parse_html_tag_attrs(s: &str) -> Vec<(String, Option<String>, bool)> {
    let mut out = Vec::new();
    let b = s.as_bytes();
    let n = b.len();
    let mut i = 0usize;
    while i < n {
        while i < n && (b[i].is_ascii_whitespace() || b[i] == b'/') {
            i += 1;
        }
        if i >= n {
            break;
        }
        let name_start = i;
        while i < n && !b[i].is_ascii_whitespace() && b[i] != b'=' && b[i] != b'/' && b[i] != b'>' {
            i += 1;
        }
        if i == name_start {
            i += 1;
            continue;
        }
        let name = s[name_start..i].to_string();
        while i < n && b[i].is_ascii_whitespace() {
            i += 1;
        }
        if i < n && b[i] == b'=' {
            i += 1;
            while i < n && b[i].is_ascii_whitespace() {
                i += 1;
            }
            if i < n && (b[i] == b'"' || b[i] == b'\'') {
                let q = b[i];
                i += 1;
                let vs = i;
                while i < n && b[i] != q {
                    i += 1;
                }
                out.push((name, Some(s[vs..i].to_string()), false));
                if i < n {
                    i += 1;
                }
            } else {
                let vs = i;
                while i < n && !b[i].is_ascii_whitespace() && b[i] != b'>' {
                    i += 1;
                }
                out.push((name, Some(s[vs..i].to_string()), true));
            }
        } else {
            out.push((name, None, false));
        }
    }
    out
}

fn check_w3c_active_url_value(raw: &str) -> bool {
    let html_decoded = decode_html_entities(raw);
    let url_decoded = decode_percent_encoding(&html_decoded, false);
    let norm: String = url_decoded
        .chars()
        .filter(|&c| (c as u32) > 0x20 && !c.is_whitespace() && !c.is_control())
        .map(|c| c.to_ascii_lowercase())
        .collect();
    if is_w3c_active_uri_prefix(&norm) && !is_w3c_benign_js_uri(&norm) {
        return true;
    }
    if is_w3c_data_svg_prefix(&norm)
        && let Some((meta, body)) = url_decoded.split_once(',')
    {
        let payload = if meta.to_ascii_lowercase().contains(";base64") {
            decode_base64_strict(body)
                .and_then(|v| String::from_utf8(v).ok())
                .unwrap_or_else(|| body.to_string())
        } else {
            decode_percent_encoding(body, false)
        };
        let lo = payload.to_ascii_lowercase();
        if lo.contains("<script")
            || lo.contains("javascript:")
            || lo.contains("<foreignobject")
            || has_inline_on_handler(&lo)
        {
            return true;
        }
    }
    false
}

fn has_inline_on_handler(lower: &str) -> bool {
    let b = lower.as_bytes();
    let mut i = 0;
    while i + 4 < b.len() {
        if (i == 0 || b[i - 1].is_ascii_whitespace() || b[i - 1] == b'/')
            && b[i] == b'o'
            && b[i + 1] == b'n'
            && b[i + 2].is_ascii_alphabetic()
        {
            let mut j = i + 3;
            while j < b.len() && b[j].is_ascii_alphabetic() {
                j += 1;
            }
            while j < b.len() && b[j].is_ascii_whitespace() {
                j += 1;
            }
            if j < b.len() && b[j] == b'=' {
                return true;
            }
        }
        i += 1;
    }
    false
}

fn check_w3c_css_style_value(raw: &str) -> bool {
    let decoded = decode_html_entities(raw);
    let mut clean = String::with_capacity(decoded.len());
    let b = decoded.as_bytes();
    let mut i = 0;
    while i < b.len() {
        if i + 1 < b.len() && b[i] == b'/' && b[i + 1] == b'*' {
            i += 2;
            while i + 1 < b.len() && !(b[i] == b'*' && b[i + 1] == b'/') {
                i += 1;
            }
            i = (i + 2).min(b.len());
            continue;
        }
        if b[i] == b'\\' && i + 1 < b.len() {
            let mut j = i + 1;
            let mut hex = 0u32;
            let mut digits = 0;
            while j < b.len() && digits < 6 && b[j].is_ascii_hexdigit() {
                hex = (hex << 4) | hex_val(b[j]) as u32;
                j += 1;
                digits += 1;
            }
            if digits > 0 {
                if let Some(ch) = char::from_u32(hex) {
                    clean.push(ch.to_ascii_lowercase());
                }
                if j < b.len() && b[j].is_ascii_whitespace() {
                    j += 1;
                }
                i = j;
                continue;
            }
            i += 1;
        }
        if b[i] > 0x20 {
            clean.push((b[i] as char).to_ascii_lowercase());
        }
        i += 1;
    }
    has_w3c_css_active_expr(&clean)
}

fn decode_html_entities(s: &str) -> String {
    if !s.contains('&') {
        return s.to_string();
    }
    let mut out = String::with_capacity(s.len());
    let b = s.as_bytes();
    let n = b.len();
    let mut i = 0;
    while i < n {
        if b[i] == b'&' && i + 2 < n && b[i + 1] == b'#' {
            let mut j = i + 2;
            let is_hex = j < n && matches!(b[j], b'x' | b'X');
            if is_hex {
                j += 1;
            }
            let num_start = j;
            while j < n
                && if is_hex {
                    b[j].is_ascii_hexdigit()
                } else {
                    b[j].is_ascii_digit()
                }
            {
                j += 1;
            }
            if j > num_start
                && let Ok(code) =
                    u32::from_str_radix(&s[num_start..j], if is_hex { 16 } else { 10 })
                && let Some(ch) = char::from_u32(code)
            {
                out.push(ch);
                if j < n && b[j] == b';' {
                    j += 1;
                }
                i = j;
                continue;
            }
        } else if b[i] == b'&'
            && let Some(semi) = s[i + 1..].find(';')
            && semi <= 10
        {
            let ent = &s[i + 1..i + 1 + semi];
            if let Some(ch) = decode_w3c_named_entity(&ent.to_ascii_lowercase()) {
                out.push(ch);
                i = i + 1 + semi + 1;
                continue;
            }
        }
        out.push(b[i] as char);
        i += 1;
    }
    out
}

fn decode_percent_encoding(s: &str, plus_as_space: bool) -> String {
    if !s.contains('%') && !(plus_as_space && s.contains('+')) {
        return s.to_string();
    }
    let b = s.as_bytes();
    let mut out = Vec::with_capacity(b.len());
    let mut i = 0;
    while i < b.len() {
        if b[i] == b'%'
            && i + 2 < b.len()
            && b[i + 1].is_ascii_hexdigit()
            && b[i + 2].is_ascii_hexdigit()
        {
            out.push((hex_val(b[i + 1]) << 4) | hex_val(b[i + 2]));
            i += 3;
        } else if plus_as_space && b[i] == b'+' {
            out.push(b' ');
            i += 1;
        } else {
            out.push(b[i]);
            i += 1;
        }
    }
    String::from_utf8_lossy(&out).into_owned()
}

fn hex_val(c: u8) -> u8 {
    match c {
        b'0'..=b'9' => c - b'0',
        b'a'..=b'f' => c - b'a' + 10,
        b'A'..=b'F' => c - b'A' + 10,
        _ => 0,
    }
}

/// R5 Pure RFC 3986 `%xx` + ISO SQL Structural Breakout Oracle on standalone `.sql` files.
fn check_standalone_sql_doc(source: &str, out: &mut Vec<RawFinding>) {
    if !source.contains('%') {
        return;
    }
    let b = source.as_bytes();
    let n = b.len();
    let mut i = 0usize;
    while i < n {
        if b[i] != b'\'' {
            i += 1;
            continue;
        }
        let lit_start = i;
        i += 1;
        let content_start = i;
        while i < n {
            if b[i] == b'\'' {
                if i + 1 < n && b[i + 1] == b'\'' {
                    i += 2;
                    continue;
                }
                break;
            }
            i += 1;
        }
        let content_end = i;
        if i < n {
            i += 1;
        }
        let raw_lit = &source[content_start..content_end];
        if !has_pct_hex(raw_lit) {
            continue;
        }
        let decoded = decode_percent_encoding(raw_lit, true);
        if decoded_sql_payload_breaks_out(&decoded) {
            let sp = Span::new(lit_start as u32, i.min(u32::MAX as usize) as u32);
            out.push(RawFinding {
                layer: AnalysisLayer::CsmiTier1,
                violation: ViolationKind::SqlInjection,
                rule_tag: "tier1_rfc3986_sql_breakout".to_string(),
                span: sp,
                line_override: None,
                message:
                    "Tier-1 RFC 3986 + ISO SQL: percent-encoded SQL literal contains structural SQL breakout"
                        .to_string(),
            });
            return;
        }
    }
}

fn has_pct_hex(s: &str) -> bool {
    let b = s.as_bytes();
    let mut i = 0;
    while i + 2 < b.len() {
        if b[i] == b'%' && b[i + 1].is_ascii_hexdigit() && b[i + 2].is_ascii_hexdigit() {
            return true;
        }
        i += 1;
    }
    false
}

fn decoded_sql_payload_breaks_out(s: &str) -> bool {
    let up = s.to_ascii_uppercase();
    // Reject benign URL path+query strings (`/search?q=foo&order=asc`) lacking SQL quotes/comments/stmt keywords.
    if s.starts_with('/')
        && s.contains('?')
        && s.contains('&')
        && !s.contains('\'')
        && !up.contains("--")
        && !up.contains("/*")
        && !up
            .split(|c: char| !c.is_ascii_alphanumeric())
            .any(is_iso_sql_stmt_kw)
    {
        return false;
    }
    // 1. SQL comments (`--`, `/*`, `*/`).
    if up.contains("--") || up.contains("/*") || up.contains("*/") {
        return true;
    }
    // 2. Subquery `(SELECT ...)` or `UNION ... SELECT`.
    let tokens: Vec<&str> = up
        .split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
        .filter(|t| !t.is_empty())
        .collect();
    if up.contains('(') && tokens.iter().any(|t| is_iso_sql_stmt_kw(t)) {
        return true;
    }
    if tokens.len() >= 2 && tokens.iter().any(|t| is_iso_sql_stmt_kw(t)) && up.contains(' ') {
        return true;
    }
    // 3. Stacked query `;` followed by SQL statement keyword.
    if let Some((_, after_semi)) = up.split_once(';')
        && let Some(first_kw) = after_semi
            .split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
            .find(|t| !t.is_empty())
        && is_iso_sql_stmt_kw(first_kw)
    {
        return true;
    }
    // 4. Quote breakout (`'`/`"`) followed by SQL comment, `;`, `)`, or SQL boolean/stmt keyword.
    if let Some((_, after_q)) = up.split_once(['\'', '"']) {
        let trimmed = after_q.trim_start();
        if trimmed.starts_with('#')
            || trimmed.starts_with(';')
            || trimmed.starts_with(')')
            || trimmed.contains('=')
            || trimmed
                .split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
                .any(|t| is_iso_sql_bool_kw(t) || is_iso_sql_stmt_kw(t))
        {
            return true;
        }
    }
    // 5. Unquoted SQL boolean/tautology clause requiring whitespace-delimited SQL keywords (`1 AND 1=1`).
    if up.contains(' ')
        && up.split_whitespace().any(is_iso_sql_bool_kw)
        && (up.contains('=') || up.contains('<') || up.contains('>') || up.contains('('))
    {
        return true;
    }
    false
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
        if is_posix_root_user(user_only) {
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
            let mut saw_remote_url = false;
            for words in &cmds {
                if words.iter().any(|w| w.contains("://")) {
                    saw_remote_url = true;
                } else if saw_remote_url && let Some(first) = words.first() {
                    let base = first.rsplit('/').next().unwrap_or(first);
                    if is_posix_shell_bin(base) {
                        return Some(
                            "remote URL command output piped directly into POSIX shell (`... https://... | sh`)",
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
                    let base = first.rsplit('/').next().unwrap_or(first);
                    if is_posix_chmod_cmd(base)
                        && words.iter().skip(1).any(|w| is_world_writable_mode(w))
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

fn count_cst_nodes(root: NodeRef<'_, '_>) -> usize {
    let mut n = 0usize;
    let mut stack = vec![root];
    while let Some(cur) = stack.pop() {
        n += 1;
        for c in cur.children() {
            stack.push(c);
        }
    }
    n
}

/// Self-Hosted Ironoak C# Grammar Breakout Oracle (`CWE-94` / `ViolationKind::CodeInjection`).
///
/// Certifies dynamic C# source templates containing unvalidated external holes (admitting `;`
/// and `)` or `"`) by parsing BOTH a benign substitution (`0`) and a statement-injection probe
/// (`0); x(); return (0` / `0; x(); return 0` / `x"; x(); var s = "x`) through Ironoak's own
/// assembly `Language::csharp()` parser and verifying that the probe parses cleanly with
/// strictly more AST nodes (an injected statement/call).
pub fn check_csharp_code_injection(
    language: &str,
    tpl: &StringTemplate,
    span: Span,
    out: &mut Vec<RawFinding>,
) {
    if language != "csharp" {
        return;
    }
    let StringTemplate::Template(segs) = tpl else {
        return;
    };

    let mut const_has_lbrace = false;
    let mut const_has_rbrace = false;
    let mut const_has_semi = false;
    let mut benign = String::new();
    let mut vuln_holes: Vec<(usize, CharSet, &std::collections::BTreeSet<String>)> = Vec::new();

    for (idx, seg) in segs.iter().enumerate() {
        match seg {
            TemplateSeg::Lit(s) => {
                if s.contains('{') {
                    const_has_lbrace = true;
                }
                if s.contains('}') {
                    const_has_rbrace = true;
                }
                if s.contains(';') {
                    const_has_semi = true;
                }
                benign.push_str(s);
            }
            TemplateSeg::Hole {
                alphabet, excluded, ..
            } => {
                if seg.is_sql_ldap_xpath_raw()
                    && alphabet.may.contains(CharSet::SEMI)
                    && !excluded.contains(";")
                {
                    vuln_holes.push((idx, alphabet.may, excluded));
                }
                benign.push('0');
            }
        }
    }

    if vuln_holes.is_empty() || !const_has_lbrace || !const_has_rbrace || !const_has_semi {
        return;
    }
    let trimmed = benign.trim_start();
    if trimmed.is_empty() || trimmed.starts_with('{') || trimmed.starts_with('<') {
        return;
    }

    let Some(benign_nodes) = CSHARP_PARSER.with(|p| {
        let mut parser = p.borrow_mut();
        let tree = parser.parse(&benign).ok()?;
        let root = tree.root();
        if root.has_error() {
            return None;
        }
        Some(count_cst_nodes(root))
    }) else {
        return;
    };

    for (hole_idx, cs, excluded) in vuln_holes {
        let mut probes: Vec<&str> = Vec::new();
        if cs.contains(CharSet::PAREN) && !excluded.contains(")") {
            probes.push("0); f(); return (0");
        }
        probes.push("0; f(); return 0");
        if cs.contains(CharSet::DOUBLE_QUOTE) && !excluded.contains("\"") {
            probes.push("0\"; f(); var _p = \"0");
        }

        for probe in probes {
            let mut injected = String::new();
            for (idx, seg) in segs.iter().enumerate() {
                match seg {
                    TemplateSeg::Lit(s) => injected.push_str(s),
                    TemplateSeg::Hole { .. } => {
                        if idx == hole_idx {
                            injected.push_str(probe);
                        } else {
                            injected.push('0');
                        }
                    }
                }
            }
            let breaks_ast = CSHARP_PARSER.with(|p| {
                let mut parser = p.borrow_mut();
                let Ok(tree) = parser.parse(&injected) else {
                    return false;
                };
                let root = tree.root();
                !root.has_error() && count_cst_nodes(root) >= benign_nodes + 4
            });
            if breaks_ast {
                out.push(RawFinding {
                    layer: AnalysisLayer::CsmiTier1,
                    violation: ViolationKind::CodeInjection,
                    rule_tag: "tier1_csharp_code_injection".to_string(),
                    span,
                    line_override: None,
                    message: format!(
                        "Tier-1 Ironoak C# Grammar Oracle: dynamic C# code template admits unescaped statement injection (benign nodes={benign_nodes})"
                    ),
                });
                return;
            }
        }
    }
}
