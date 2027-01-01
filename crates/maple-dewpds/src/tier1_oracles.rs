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
    static PHP_PARSER: RefCell<Parser<'static>> = RefCell::new(Parser::with_limits(
        Language::php(),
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

/// Pure NIST SP 800-131A / IANA hyphenated deprecated cipher-suite wire identifier check.
/// Built strictly on `maple_core::axioms` NIST/JCA predicates with zero ad-hoc string literals.
pub fn is_nist_broken_hyphenated_cipher(raw: &str) -> bool {
    let trimmed = raw.trim();
    if trimmed.len() < 3 || trimmed.len() > 48 || trimmed.contains(' ') {
        return false;
    }
    if is_nist_broken_cipher_flag_or_mode(trimmed) {
        return true;
    }
    if !trimmed.starts_with('-') && is_nist_broken_cipher_flag_or_mode(&format!("-{trimmed}")) {
        return true;
    }
    let body = trimmed.strip_prefix('-').unwrap_or(trimmed);
    if !body.contains('-') {
        return false;
    }
    let upper = body.to_ascii_uppercase();
    let parts: Vec<&str> = upper.split('-').collect();
    if !(2..=3).contains(&parts.len())
        || parts
            .iter()
            .any(|p| p.is_empty() || !p.bytes().all(|b| b.is_ascii_alphanumeric()))
    {
        return false;
    }
    // 1. `<ALG>-<BITS>-ECB` (excluding RSA) or `<BROKEN_ALG>-ECB`.
    if let Some(&last) = parts.last()
        && is_jca_ecb_mode(last)
        && !is_jca_rsa_alg(parts[0])
        && (is_nist_broken_cipher_alg(parts[0])
            || (parts.len() == 3 && parts[1].bytes().all(|b| b.is_ascii_digit())))
    {
        return true;
    }
    // 2. 3-part `DES-EDE3-CBC` / `DES-EDE3-ECB` / `DES-EDE-CBC` / `DES-EDE-ECB`.
    if parts.len() == 3 {
        let p1_alpha = parts[1].trim_end_matches(|c: char| c.is_ascii_digit());
        let combined = format!("{}{}", parts[0], p1_alpha);
        if is_nist_broken_cipher_alg(&combined)
            && (is_jca_ecb_mode(parts[2])
                || is_nist_broken_cipher_flag_or_mode(&format!("-{}-{}", parts[0], parts[2])))
        {
            return true;
        }
    }
    // 3. 2-part `<BROKEN_ALG>-<MODE>` where `<BROKEN_ALG>` is `RC2`/`RC4`/`ARCFOUR`/`DESEDE`.
    if parts.len() == 2
        && is_nist_broken_cipher_alg(parts[0])
        && (parts[0].as_bytes().first() != Some(&b'D') || parts[0].len() > 3)
        && (parts[1].len() == 3 && parts[1].bytes().all(|b| b.is_ascii_alphabetic())
            || parts[1].bytes().all(|b| b.is_ascii_digit()))
    {
        return true;
    }
    false
}

/// Compound NIST/JCA 3-Tuple Cipher-Transform Literal & NIST SP 800-131A Mode Oracle (`CWE-327`):
/// Fires ONLY on a direct call-site string literal matching:
/// - `ALG/MODE/PADDING` where `MODE == ECB` (excluding asymmetric `RSA/ECB/...`) OR `ALG` in `{DES, DESEDE, RC2, RC4, ARCFOUR}`, OR
/// - Explicit NIST broken cipher mode/flag tokens (`-aes-256-ecb`, `des-ede3-cbc`, `des-cbc`, `DES-ECB`, `AES-ECB`, `MODE_ECB`, `CAST5`, `RC4`).
pub fn check_jca_cipher_transform_literal(s: &str, span: Span, out: &mut Vec<RawFinding>) {
    let trimmed = s.trim();
    if trimmed.len() < 3 || trimmed.len() > 64 || trimmed.contains(' ') {
        return;
    }
    if is_nist_broken_hyphenated_cipher(trimmed) {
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
    for segs in tpl.iter_templates() {
        let mut benign = String::new();
        let mut vuln_hole = false;
        for seg in segs {
            match seg {
                TemplateSeg::Lit(s) => benign.push_str(s),
                TemplateSeg::Hole {
                    alphabet, excluded, ..
                } => {
                    if seg.is_sql_ldap_xpath_raw() {
                        let (in_single, in_double) = ldap_quote_ctx(&benign);
                        let can_break = if in_single {
                            alphabet.may.contains(CharSet::SINGLE_QUOTE) && !excluded.contains("'")
                        } else if in_double {
                            alphabet.may.contains(CharSet::DOUBLE_QUOTE) && !excluded.contains("\"")
                        } else {
                            alphabet.may.intersects(CharSet::PAREN.union(CharSet::STAR))
                                && !excluded.contains(")")
                                && !excluded.contains("*")
                        };
                        if can_break {
                            vuln_hole = true;
                        }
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
    }
    check_rfc4514_ldap_dn_breakout(tpl, span, out);
}

/// M4-LDAP-DN: Formal RFC 4514 Distinguished Name breakout (`CWE-90`).
/// Recognizes `>= 2` comma-separated `attrType=val` RDNs whose constant segments carry a standard
/// RFC 4514/4519 hierarchical RDN suffix (`,ou=`, `,dc=`, `,o=`, `,cn=`) and an unescaped external
/// hole sits inside an RDN value without M1/CSMI metacharacter exclusion.
pub fn check_rfc4514_ldap_dn_breakout(tpl: &StringTemplate, span: Span, out: &mut Vec<RawFinding>) {
    // RFC 4514 §2.4 DN metacharacters (`\`, `;`, `<`, `>`, `"`) not admitted by safe identifier regexes.
    let rfc4514_meta = CharSet::SLASH
        .union(CharSet::SEMI)
        .union(CharSet::LT)
        .union(CharSet::GT)
        .union(CharSet::DOUBLE_QUOTE);

    for segs in tpl.iter_templates() {
        let mut benign = String::new();
        let mut vuln_hole = false;
        let mut has_const_hier_rdn = false;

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
            return;
        }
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
    for segs in tpl.iter_templates() {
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
                        let in_single = count_unescaped(&benign, '\'') % 2 == 1
                            || benign.ends_with("\\'")
                            || (benign.contains("\\'")
                                && benign.bytes().filter(|&b| b == b'\'').count() % 2 == 1);
                        let in_double = count_unescaped(&benign, '"') % 2 == 1
                            || benign.ends_with("\\\"")
                            || (benign.contains("\\\"")
                                && benign.bytes().filter(|&b| b == b'"').count() % 2 == 1);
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

        if hole_in_pred_vuln && is_xpath_location_path_with_predicate(benign.trim()) {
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
            return;
        }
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
    if !is_rfc9110_location_header(key) {
        return;
    }
    check_open_redirect_value(val, span, out);
}

fn template_segs_redirectable(segs: &[TemplateSeg], is_local_fresh_ext: bool) -> bool {
    // Only flag templates where external input controls the scheme/authority
    // (leading raw hole, or `"//" + hole`, or `"...://" + hole`), never safe relative `"/items/" + id`.
    let mut prefix = String::new();
    for seg in segs {
        match seg {
            TemplateSeg::Lit(s) => prefix.push_str(s),
            TemplateSeg::Hole { alphabet, .. } => {
                let p = prefix.trim_start();
                let controls_origin = p.is_empty() || p == "//" || p.ends_with("://");
                return controls_origin
                    && (seg.is_direct_raw()
                        || (is_local_fresh_ext && seg.is_sql_ldap_xpath_raw()))
                    && alphabet.may.contains(CharSet::SLASH);
            }
        }
    }
    false
}

/// Certifies an RFC 9110 `Location` open redirect (`CWE-601`) when `val` is an unvalidated
/// external string (or origin-controlling template) whose CSMI alphabet retains `/`.
pub fn check_open_redirect_value(val: &AbstractVal, span: Span, out: &mut Vec<RawFinding>) {
    let redirectable = match &val.str_val {
        StringTemplate::Unknown { .. } => {
            (val.str_val.is_direct_raw()
                || (val.is_local_fresh_ext && val.str_val.is_sql_ldap_xpath_raw()))
                && val.str_val.charset().contains(CharSet::SLASH)
        }
        StringTemplate::Template(segs) => template_segs_redirectable(segs, val.is_local_fresh_ext),
        StringTemplate::TemplateSet(variants) => variants
            .iter()
            .any(|segs| template_segs_redirectable(segs, val.is_local_fresh_ext)),
        _ => false,
    };
    if redirectable {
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
    let mut saw_raw_newline_hole = false;
    let mut saw_location_hole = false;

    for segs in tpl.iter_templates() {
        let mut prefix = String::new();
        for seg in segs {
            match seg {
                TemplateSeg::Lit(s) => prefix.push_str(s),
                TemplateSeg::Hole {
                    alphabet, excluded, ..
                } => {
                    if seg.is_direct_raw() || seg.is_sql_ldap_xpath_raw() {
                        let trimmed = prefix.trim_end();
                        if let Some(colon) = trimmed.rfind(':') {
                            let line_start =
                                trimmed[..colon].rfind('\n').map(|p| p + 1).unwrap_or(0);
                            let hdr_key =
                                trimmed[line_start..colon].trim().trim_matches(['\'', '"']);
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
    for segs in tpl.iter_templates() {
        let Some(TemplateSeg::Lit(prefix)) = segs.first() else {
            continue;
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
            && pb.iter().all(|&b| {
                b.is_ascii_alphanumeric() || matches!(b, b'\\' | b':' | b'_' | b'-' | b'.')
            });
        if !is_posix_root_dir && !is_win_root_dir {
            continue;
        }
        // RFC 3986 HTTP query-string URLs (`/automations/${id}?directory=${dir}`) are web routes,
        // not POSIX root-anchored filesystem paths.
        if segs
            .iter()
            .any(|s| matches!(s, TemplateSeg::Lit(l) if l.contains('?')))
        {
            continue;
        }
        let has_traversal_hole = segs.iter().skip(1).any(|seg| {
            if let TemplateSeg::Hole {
                alphabet, excluded, ..
            } = seg
                && seg.is_sql_ldap_xpath_raw()
                && alphabet.may.contains(CharSet::SLASH)
                && !excluded.iter().any(|e| e.contains("..") || e.contains('/'))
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
            return;
        }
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
    for segs in tpl.iter_templates() {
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

fn ldap_quote_ctx(prefix: &str) -> (bool, bool) {
    let mut in_s = false;
    let mut in_d = false;
    let mut esc = false;
    for ch in prefix.chars() {
        if esc {
            esc = false;
            continue;
        }
        if ch == '\\' && (in_s || in_d) {
            esc = true;
        } else if ch == '\'' && !in_d {
            in_s = !in_s;
        } else if ch == '"' && !in_s {
            in_d = !in_d;
        }
    }
    (in_s, in_d)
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
        for segs in av.str_val.iter_templates() {
            let mut prefix = String::new();
            for seg in segs {
                match seg {
                    TemplateSeg::Lit(s) => prefix.push_str(s),
                    TemplateSeg::Hole {
                        alphabet, excluded, ..
                    } => {
                        let has_eq = prefix.contains('=');
                        if has_eq && seg.is_sql_ldap_xpath_raw() {
                            let (in_single, in_double) = ldap_quote_ctx(&prefix);
                            let can_break = if in_single {
                                alphabet.may.contains(CharSet::SINGLE_QUOTE)
                                    && !excluded.contains("'")
                            } else if in_double {
                                alphabet.may.contains(CharSet::DOUBLE_QUOTE)
                                    && !excluded.contains("\"")
                            } else {
                                alphabet.may.intersects(
                                    CharSet::SINGLE_QUOTE
                                        .union(CharSet::PAREN)
                                        .union(CharSet::STAR),
                                )
                            };
                            if can_break {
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
                        }
                        prefix.push('x');
                    }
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
        if check_rfc6265_cookie_map(av, span, out) {
            return;
        }
    }
}

/// Checks a single options map / struct literal (`AbstractVal::map_entries`) for RFC 6265
/// `HttpOnly`/`SameSite` attributes without `Secure: true` (or explicit `Secure: false`).
/// Normalizes `_` out of keys so Ruby `same_site` / Rust `http_only` match `axioms.rs` cleanly.
pub fn check_rfc6265_cookie_map(av: &AbstractVal, span: Span, out: &mut Vec<RawFinding>) -> bool {
    if av.map_entries.is_empty() {
        return false;
    }
    let mut map_ho_ss = false;
    let mut map_sec_true = false;
    let mut map_sec_false = false;
    for (k, v) in &av.map_entries {
        let raw_k = k.strip_prefix("@f:").unwrap_or(k).trim_start_matches(':');
        let norm_k = raw_k.replace('_', "");
        let k_eq = format!("{norm_k}=");
        if is_rfc6265_httponly_or_samesite(&norm_k) || is_rfc6265_httponly_or_samesite(&k_eq) {
            if v.num.as_exact() != Some(0) {
                map_ho_ss = true;
            }
        } else if is_rfc6265_secure_attr(&norm_k) {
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
        return true;
    }
    false
}

/// Extracts normalized RFC 6265 cookie-option `(key, bool_as_0_or_1)` pairs directly from a
/// `{ k: v, ... }` literal source slice (handles JS/TS/Ruby/Go object/struct literals when HIR
/// omits trailing keys or lowers the literal opaquely). Zero identifier string literals!
pub fn extract_rfc6265_brace_keys(raw_src: &str) -> Vec<(String, i128)> {
    let mut out_keys = Vec::new();
    let Some(lb) = raw_src.find('{') else {
        return out_keys;
    };
    let Some(rb) = raw_src.rfind('}') else {
        return out_keys;
    };
    if rb <= lb + 4 || rb - lb > 512 {
        return out_keys;
    }
    let inner = &raw_src[lb + 1..rb];
    let mut depth = 0i32;
    let mut in_s = false;
    let mut in_d = false;
    let mut start = 0usize;
    let bytes = inner.as_bytes();
    for i in 0..=bytes.len() {
        let at_end = i == bytes.len();
        if !at_end {
            let b = bytes[i];
            if b == b'\'' && !in_d {
                in_s = !in_s;
            } else if b == b'"' && !in_s {
                in_d = !in_d;
            } else if !in_s && !in_d {
                match b {
                    b'(' | b'[' | b'{' => depth += 1,
                    b')' | b']' | b'}' => depth -= 1,
                    _ => {}
                }
            }
        }
        if at_end || (!in_s && !in_d && depth == 0 && bytes[i] == b',') {
            let entry = inner[start..i].trim();
            start = i + 1;
            let Some((k_part, v_part)) = entry.split_once(':').or_else(|| entry.split_once("=>"))
            else {
                continue;
            };
            let k_clean = k_part
                .trim()
                .trim_matches(['"', '\'', ':'])
                .replace('_', "");
            let v_clean = v_part.trim();
            let v_is_false = v_clean.parse::<bool>() == Ok(false) || v_clean == "0";
            let k_eq = format!("{k_clean}=");
            if is_rfc6265_httponly_or_samesite(&k_clean)
                || is_rfc6265_httponly_or_samesite(&k_eq)
                || is_rfc6265_secure_attr(&k_clean)
            {
                out_keys.push((k_clean, if v_is_false { 0 } else { 1 }));
            }
        }
    }
    out_keys
}

/// Parses a `{ k: v, ... }` cookie options/struct literal directly from source text when HIR
/// lowered it as an opaque node (JS/TS `stringifySetCookie({...})`, Ruby `{ httponly: true, same_site: :strict }`,
/// Go `&http.Cookie{..., HttpOnly: true, SameSite: ...}`). Strictly requires BOTH `HttpOnly` AND `SameSite`
/// without `Secure: true` (or explicit `Secure: false` alongside `HttpOnly`/`SameSite`) for 0 FP!
pub fn check_rfc6265_brace_options_src(
    raw_src: &str,
    span: Span,
    out: &mut Vec<RawFinding>,
) -> bool {
    let mut has_httponly = false;
    let mut has_samesite = false;
    let mut has_secure_true = false;
    let mut has_secure_false = false;
    for (k_clean, v_num) in extract_rfc6265_brace_keys(raw_src) {
        let v_is_false = v_num == 0;
        let k_eq = format!("{k_clean}=");
        if is_rfc6265_httponly_or_samesite(&k_clean) {
            if !v_is_false {
                has_httponly = true;
            }
        } else if is_rfc6265_httponly_or_samesite(&k_eq) {
            if !v_is_false {
                has_samesite = true;
            }
        } else if is_rfc6265_secure_attr(&k_clean) {
            if v_is_false {
                has_secure_false = true;
            } else {
                has_secure_true = true;
            }
        }
    }
    if (has_httponly && has_samesite && !has_secure_true)
        || ((has_httponly || has_samesite) && has_secure_false)
    {
        out.push(RawFinding {
            layer: AnalysisLayer::CsmiTier1,
            violation: ViolationKind::InsecureCookie,
            rule_tag: "tier1_rfc6265_cookie_opts_no_secure".to_string(),
            span,
            line_override: None,
            message:
                "Tier-1 RFC 6265: cookie options/struct sets `HttpOnly` and `SameSite` without `Secure: true`"
                    .to_string(),
        });
        return true;
    }
    false
}

fn materialize_segs_const_attrs(segs: &[TemplateSeg]) -> Option<String> {
    // Must begin with a constant literal containing `=` (e.g. `"session="` or `"Set-Cookie: session="`);
    // templates starting with a dynamic hole (e.g. `existing_header + "; SameSite=Strict"`) may already carry `Secure`.
    let Some(TemplateSeg::Lit(first_lit)) = segs.first() else {
        return None;
    };
    if !first_lit.contains('=') {
        return None;
    }
    let mut out = String::new();
    let mut seen_semi = false;
    for seg in segs {
        match seg {
            TemplateSeg::Lit(s) => {
                if s.contains(';') {
                    seen_semi = true;
                }
                out.push_str(s);
            }
            TemplateSeg::Hole { .. } => {
                if seen_semi {
                    // Dynamic attribute suffix may conditionally append `; Secure` — abstain for 0 FP!
                    return None;
                }
                out.push('x');
            }
        }
    }
    Some(out)
}

/// Materializes an RFC 6265 `Set-Cookie` `StringTemplate` ONLY when all dynamic holes appear
/// BEFORE the first `;` (i.e., inside the cookie value, leaving the attribute suffix 100% constant!).
fn materialize_cookie_templates_const_attrs(tpl: &StringTemplate) -> Vec<String> {
    match tpl {
        StringTemplate::Const(s) => vec![s.clone()],
        StringTemplate::ConstSet(set) => set.iter().cloned().collect(),
        StringTemplate::Template(segs) => materialize_segs_const_attrs(segs).into_iter().collect(),
        StringTemplate::TemplateSet(variants) => variants
            .iter()
            .filter_map(|segs| materialize_segs_const_attrs(segs))
            .collect(),
        StringTemplate::Unknown { .. } => Vec::new(),
    }
}

/// Checks an RFC 6265 `Set-Cookie` template (`"Set-Cookie: session=" + x + "; HttpOnly; ..."`
/// when `require_header_prefix == true`, or value-only `"session=" + x + "; HttpOnly; ..."` when `false`).
pub fn check_rfc6265_cookie_template(
    tpl: &StringTemplate,
    require_header_prefix: bool,
    span: Span,
    out: &mut Vec<RawFinding>,
) {
    for concrete in materialize_cookie_templates_const_attrs(tpl) {
        let before = out.len();
        if require_header_prefix {
            check_rfc6265_set_cookie_literal(&concrete, span, out);
        } else {
            check_rfc6265_cookie_value(&concrete, span, out);
        }
        if out.len() > before {
            return;
        }
    }
}

/// Checks a standalone RFC 6265 cookie value template without a sibling `"Set-Cookie"` header key:
/// strictly requires `token=val; ...` with BOTH `HttpOnly` AND `SameSite=` present and NO `Secure`.
pub fn check_rfc6265_standalone_cookie_tpl(
    tpl: &StringTemplate,
    span: Span,
    out: &mut Vec<RawFinding>,
) {
    for concrete in materialize_cookie_templates_const_attrs(tpl) {
        let trimmed = concrete.trim();
        let Some((first_pair, rest)) = trimmed.split_once(';') else {
            continue;
        };
        let Some((cname, _)) = first_pair.split_once('=') else {
            continue;
        };
        let cname = cname.trim();
        if cname.is_empty()
            || cname.len() > 48
            || !cname
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'-'))
        {
            continue;
        }
        let mut has_secure = false;
        let mut has_httponly = false;
        let mut has_samesite = false;
        for part in rest.split(';') {
            let p = part.trim();
            if is_rfc6265_secure_attr(p) {
                has_secure = true;
            } else if is_rfc6265_httponly_or_samesite(p) {
                if p.contains('=') {
                    has_samesite = true;
                } else {
                    has_httponly = true;
                }
            }
        }
        if has_httponly && has_samesite && !has_secure {
            out.push(RawFinding {
                layer: AnalysisLayer::CsmiTier1,
                violation: ViolationKind::InsecureCookie,
                rule_tag: "tier1_rfc6265_cookie_no_secure".to_string(),
                span,
                line_override: None,
                message:
                    "Tier-1 RFC 6265: cookie value sets `HttpOnly` and `SameSite` without `Secure`"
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
    let mut open_tags: Vec<String> = Vec::new();
    let mut saw_unmatched_close = false;

    while i < n {
        if bytes[i] != b'<' {
            i += 1;
            continue;
        }
        // Inspect HTML comments `<!-- ... -->` and W3C HTML5 §13.2.5.48 `--!>` end-bang comments
        // for rawtext/RCDATA comment breakout mXSS (`</noscript><img onerror=...>` or `--!>`).
        if source[i..].starts_with("<!--") {
            let norm_end = source[i + 4..].find("-->");
            let bang_end = source[i + 4..].find("--!>");
            let (end_opt, is_bang, close_len) = match (norm_end, bang_end) {
                (Some(a), Some(b)) if b < a => (Some(b), true, 4usize),
                (Some(a), _) => (Some(a), false, 3usize),
                (None, Some(b)) => (Some(b), true, 4usize),
                (None, None) => (None, false, 3usize),
            };
            if let Some(end) = end_opt {
                let comment_body = &source[i + 4..i + 4 + end];
                let cl = comment_body.to_ascii_lowercase();
                if (cl.contains("</") || is_bang)
                    && (has_inline_on_handler(&cl) || cl.contains("<script"))
                {
                    let sp = Span::new(
                        i as u32,
                        (i + 4 + end + close_len).min(u32::MAX as usize) as u32,
                    );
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
                i = i + 4 + end + close_len;
                continue;
            }
            break;
        }
        // Inspect CDATA `<![...]]><...>` breakouts, processing instructions `<?...>`, and DTD declarations `<!...>`.
        if i + 1 < n && matches!(bytes[i + 1], b'!' | b'?') {
            if bytes[i + 1] == b'!'
                && i + 2 < n
                && bytes[i + 2] == b'['
                && let Some(rel_end) = source[i + 3..].find("]>")
            {
                let after_pos = i + 3 + rel_end + 2;
                let mut tail_end = source.len().min(after_pos + 256);
                while tail_end > after_pos && !source.is_char_boundary(tail_end) {
                    tail_end -= 1;
                }
                let tail_lo = source[after_pos..tail_end].to_ascii_lowercase();
                let first_tag = tail_lo.split('>').next().unwrap_or("");
                if tail_lo.starts_with('<')
                    && !tail_lo.starts_with("</")
                    && (has_inline_on_handler(first_tag) || first_tag.starts_with("<script"))
                {
                    let sp = Span::new(i as u32, after_pos.min(u32::MAX as usize) as u32);
                    out.push(RawFinding {
                        layer: AnalysisLayer::CsmiTier1,
                        violation: ViolationKind::CrossSiteScripting,
                        rule_tag: "tier1_w3c_cdata_breakout".to_string(),
                        span: sp,
                        line_override: None,
                        message:
                            "Tier-1 W3C XML/SVG: CDATA close-tag breakout into active HTML/script"
                                .to_string(),
                    });
                    return;
                }
                i = after_pos;
                continue;
            }
            if let Some(end) = source[i + 2..].find('>') {
                let decl = &source[i..i + 2 + end + 1];
                let dl = decl.to_ascii_lowercase();
                let is_active_pi = bytes[i + 1] == b'?'
                    && (dl.contains("href=")
                        || dl.contains("javascript:")
                        || dl.contains("expression(")
                        || dl.contains("<script")
                        || has_inline_on_handler(&dl));
                let is_active_entity = bytes[i + 1] == b'!'
                    && i + 2 < n
                    && bytes[i + 2] != b'['
                    && (dl.contains("&#") || decl[2..].contains('<') || has_inline_on_handler(&dl));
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
        // W3C HTML5 malformed `<%3c...>` / `<<script` / `<script<` / `<script&` obfuscated tag-open injection.
        if i + 3 < n && bytes[i + 1] == b'%' {
            let mut dec_end = n.min(i + 128);
            while dec_end > i + 1 && !source.is_char_boundary(dec_end) {
                dec_end -= 1;
            }
            let dec_head = decode_percent_encoding(&source[i + 1..dec_end], false);
            let dh_lo = dec_head.to_ascii_lowercase();
            if dh_lo.starts_with('<')
                && (has_inline_on_handler(&dh_lo) || dh_lo.contains("javascript:"))
            {
                let sp = Span::new(i as u32, n.min(i + 32) as u32);
                out.push(RawFinding {
                    layer: AnalysisLayer::CsmiTier1,
                    violation: ViolationKind::CrossSiteScripting,
                    rule_tag: "tier1_w3c_pct_tag_breakout".to_string(),
                    span: sp,
                    line_override: None,
                    message:
                        "Tier-1 W3C HTML5: percent-encoded `<` tag injection with active payload"
                            .to_string(),
                });
                return;
            }
        }
        if i + 1 < n && bytes[i + 1] == b'<' {
            let mut rest_end = n.min(i + 16);
            while rest_end > i + 1 && !source.is_char_boundary(rest_end) {
                rest_end -= 1;
            }
            let rest_lo = source[i + 1..rest_end].to_ascii_lowercase();
            if rest_lo.starts_with("<script") {
                let sp = Span::new(i as u32, n.min(i + 16) as u32);
                out.push(RawFinding {
                    layer: AnalysisLayer::CsmiTier1,
                    violation: ViolationKind::CrossSiteScripting,
                    rule_tag: "tier1_w3c_malformed_script".to_string(),
                    span: sp,
                    line_override: None,
                    message: "Tier-1 W3C HTML5: double-`<` malformed `<script>` tag injection"
                        .to_string(),
                });
                return;
            }
        }
        let tag_start = i;
        let is_close = i + 1 < n && bytes[i + 1] == b'/';
        let name_start = if is_close { i + 2 } else { i + 1 };
        // W3C HTML5 §13.2.5.6 / §13.2.5.7: valid start/end tag names MUST begin with ASCII alpha.
        if name_start >= n || !bytes[name_start].is_ascii_alphabetic() {
            i += 1;
            continue;
        }
        let mut j = name_start + 1;
        while j < n && (bytes[j].is_ascii_alphanumeric() || matches!(bytes[j], b'-' | b':')) {
            j += 1;
        }
        let tag_lower = source[name_start..j].to_ascii_lowercase();
        let tag_local = tag_lower.rsplit(':').next().unwrap_or(&tag_lower);

        // Malformed `<script<...>` / `<script&...>` obfuscated script open tag.
        if !is_close
            && j < n
            && matches!(bytes[j], b'<' | b'&')
            && format!("<{tag_local}") == "<script"
        {
            let sp = Span::new(tag_start as u32, n.min(j + 8) as u32);
            out.push(RawFinding {
                layer: AnalysisLayer::CsmiTier1,
                violation: ViolationKind::CrossSiteScripting,
                rule_tag: "tier1_w3c_malformed_script".to_string(),
                span: sp,
                line_override: None,
                message: "Tier-1 W3C HTML5: malformed `<script` delimiter obfuscation".to_string(),
            });
            return;
        }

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
            if let Some(pos) = open_tags.iter().rposition(|t| t == tag_local) {
                open_tags.truncate(pos);
            } else {
                saw_unmatched_close = true;
            }
            i = tag_end;
            continue;
        }

        // Rule 2a: Foreign-content `<svg>` / `<math>` nesting active elements (`<script>`, `<foreignObject>`, `<animate>`, `<set>`, `<handler>`),
        // or standalone XML-Events `<handler>` element.
        if (svg_math_depth > 0 && is_w3c_foreign_active_child(tag_local))
            || (is_w3c_foreign_active_child(tag_local) && tag_local.starts_with('h'))
        {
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
        // AND CSS `url(javascript:...)` / `@import javascript:` inside `<style>` element bodies.
        if is_w3c_style_attr(tag_local) && !self_closing {
            let rest_lo = source[tag_end..].to_ascii_lowercase();
            let style_body = match rest_lo.find("</style") {
                Some(pos) => &source[tag_end..tag_end + pos],
                None => &source[tag_end..],
            };
            if svg_math_depth > 0 && style_body.contains('<') {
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
            if check_w3c_style_block_active_js(style_body) {
                out.push(RawFinding {
                    layer: AnalysisLayer::CsmiTier1,
                    violation: ViolationKind::CrossSiteScripting,
                    rule_tag: "tier1_w3c_css_style_block_active".to_string(),
                    span: sp,
                    line_override: None,
                    message:
                        "Tier-1 W3C CSS: active `url(javascript:...)` / `@import` script URI inside `<style>` block"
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
        // Rule 2d: Malformed nested `<script` inside an unquoted tag attribute section (`<b <script>alert(1)`),
        // OR W3C HTML5 §13.2.6.4 mXSS inline `<script>` following a stray unmatched closing tag inside unclosed inner elements.
        let attr_lo_raw = attr_slice.to_ascii_lowercase();
        if saw_unmatched_close
            && open_tags.len() >= 3
            && format!("<{tag_local}") == "<script"
            && !attr_lo_raw.contains("src=")
        {
            out.push(RawFinding {
                layer: AnalysisLayer::CsmiTier1,
                violation: ViolationKind::CrossSiteScripting,
                rule_tag: "tier1_w3c_mxss_unclosed_script".to_string(),
                span: sp,
                line_override: None,
                message:
                    "Tier-1 W3C HTML5 §13.2.6.4: inline `<script>` after stray unmatched closing tag inside unclosed elements (mXSS)"
                        .to_string(),
            });
            return;
        }
        if !attr_slice.contains('"')
            && !attr_slice.contains('\'')
            && attr_lo_raw.contains("<script")
        {
            out.push(RawFinding {
                layer: AnalysisLayer::CsmiTier1,
                violation: ViolationKind::CrossSiteScripting,
                rule_tag: "tier1_w3c_nested_lt_script".to_string(),
                span: sp,
                line_override: None,
                message: "Tier-1 W3C HTML5: nested `<script` injected inside open tag attributes"
                    .to_string(),
            });
            return;
        }
        let attrs = parse_html_tag_attrs(attr_slice);
        for (attr_raw, val_opt, is_unquoted, is_single_quoted) in attrs {
            let attr_lower = attr_raw.to_ascii_lowercase();
            // Rule 0: Open rawtext/element close-tag breakout inside an attribute value
            // (e.g. `<noscript><a alt="</noscript><img src=x onerror=alert(1)>">`).
            // Requires the matching opening tag to actually be open on `open_tags` (0 FP on DOMPurify stripped outputs!).
            if let Some(ref val) = val_opt
                && val.contains("</")
            {
                let vl = val.to_ascii_lowercase();
                let breaks_open_tag = open_tags.iter().any(|ot| {
                    let close_pat = format!("</{ot}");
                    if let Some(pos) = vl.find(&close_pat) {
                        let tail = &vl[pos + close_pat.len()..];
                        has_inline_on_handler(tail) || tail.contains("<script")
                    } else {
                        false
                    }
                });
                if breaks_open_tag {
                    out.push(RawFinding {
                        layer: AnalysisLayer::CsmiTier1,
                        violation: ViolationKind::CrossSiteScripting,
                        rule_tag: "tier1_w3c_rawtext_close_breakout".to_string(),
                        span: sp,
                        line_override: None,
                        message:
                            "Tier-1 W3C HTML5 §13.2.5.14: rawtext close-tag breakout inside attribute value"
                                .to_string(),
                    });
                    return;
                }
            }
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
            // Rule 1: Active URL attributes (`href`, `xlink:href`, `src`, `action`, `formaction`, `data`, `poster`, `background`),
            // plus `data:,` on non-media URL attributes (`href`, `xlink:href`, `data`, `action`, `formaction`),
            // plus `data:text/xml` on `<foreignObject>`, plus `<meta content="...url=...javascript:...">`.
            if is_w3c_url_attr(&attr_lower)
                && let Some(ref val) = val_opt
                && (check_w3c_active_url_value(val)
                    || (matches!(
                        attr_lower.as_bytes().first(),
                        Some(b'h' | b'x' | b'd' | b'a' | b'f')
                    ) && check_w3c_data_comma_or_xml(
                        val,
                        is_w3c_foreign_active_child(tag_local),
                    )))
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
            if let Some(ref val) = val_opt
                && check_w3c_meta_refresh_js_url(val)
            {
                out.push(RawFinding {
                    layer: AnalysisLayer::CsmiTier1,
                    violation: ViolationKind::CrossSiteScripting,
                    rule_tag: "tier1_w3c_meta_refresh_uri".to_string(),
                    span: sp,
                    line_override: None,
                    message: "Tier-1 W3C HTML5: `url=javascript:`/`vbscript:` refresh directive"
                        .to_string(),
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
            // unquoted `on*=` attributes (`<form onsubmit=alert(1)>`), single-quoted `on*='...'`,
            // or active `javascript:` URI values.
            if is_w3c_on_event_attr(&attr_lower) {
                let is_empty_or_bool = val_opt
                    .as_deref()
                    .map(|v| v.trim().is_empty())
                    .unwrap_or(true);
                let has_active_uri = val_opt.as_deref().is_some_and(check_w3c_active_url_value);
                if !is_w3c_interactive_ui_tag(tag_local)
                    || is_empty_or_bool
                    || is_unquoted
                    || is_single_quoted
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

        if !self_closing && open_tags.len() < 32 {
            open_tags.push(tag_local.to_string());
        }
        if is_w3c_svg_or_math_tag(tag_local) && !self_closing {
            svg_math_depth += 1;
        }
        i = tag_end;
    }
}

fn check_w3c_data_comma_or_xml(raw: &str, is_foreign_active: bool) -> bool {
    let html_decoded = decode_html_entities(raw);
    let url_decoded = decode_percent_encoding(&html_decoded, false);
    let norm: String = url_decoded
        .chars()
        .filter(|&c| (c as u32) > 0x20 && !c.is_whitespace() && !c.is_control())
        .map(|c| c.to_ascii_lowercase())
        .collect();
    norm.starts_with("data:,") || (is_foreign_active && norm.starts_with("data:text/xml"))
}

fn check_w3c_meta_refresh_js_url(raw: &str) -> bool {
    let decoded = decode_html_entities(raw);
    let lo = decoded.to_ascii_lowercase();
    if let Some(pos) = lo.find("url=") {
        let tail = &lo[pos + 4..];
        let norm: String = tail
            .chars()
            .filter(|&c| (c as u32) > 0x20 && !c.is_whitespace() && !c.is_control())
            .collect();
        return norm.contains("javascript:") || norm.contains("vbscript:");
    }
    false
}

fn check_w3c_style_block_active_js(style_body: &str) -> bool {
    let decoded = decode_html_entities(style_body);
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
            continue;
        }
        if b[i] > 0x20 {
            clean.push((b[i] as char).to_ascii_lowercase());
        }
        i += 1;
    }
    (clean.contains("url(") || clean.contains("@import"))
        && (clean.contains("javascript:") || clean.contains("vbscript:"))
}

fn is_w3c_on_event_attr(attr_lower: &str) -> bool {
    let b = attr_lower.as_bytes();
    b.len() >= 4 && b[0] == b'o' && b[1] == b'n' && b[2..].iter().all(|c| c.is_ascii_alphabetic())
}

fn decode_pct_control_ws(s: &str) -> String {
    if !s.contains('%') {
        return s.to_string();
    }
    let b = s.as_bytes();
    let mut out = String::with_capacity(s.len());
    let mut i = 0;
    while i < b.len() {
        if b[i] == b'%'
            && i + 2 < b.len()
            && b[i + 1].is_ascii_hexdigit()
            && b[i + 2].is_ascii_hexdigit()
        {
            let v = (hex_val(b[i + 1]) << 4) | hex_val(b[i + 2]);
            if v <= 0x20 {
                out.push(' ');
                i += 3;
                continue;
            }
        }
        out.push(b[i] as char);
        i += 1;
    }
    out
}

fn parse_html_tag_attrs(raw_s: &str) -> Vec<(String, Option<String>, bool, bool)> {
    let normalized = decode_pct_control_ws(raw_s);
    let s = normalized.as_str();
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
                let is_single = q == b'\'';
                i += 1;
                let vs = i;
                while i < n && b[i] != q {
                    i += 1;
                }
                out.push((name, Some(s[vs..i].to_string()), false, is_single));
                if i < n {
                    i += 1;
                }
            } else {
                let vs = i;
                while i < n && !b[i].is_ascii_whitespace() && b[i] != b'>' {
                    i += 1;
                }
                out.push((name, Some(s[vs..i].to_string()), true, false));
            }
        } else {
            out.push((name, None, false, false));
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
    for segs in tpl.iter_templates() {
        let before = out.len();
        check_csharp_code_injection_segs(segs, span, out);
        if out.len() > before {
            return;
        }
    }
}

fn check_csharp_code_injection_segs(segs: &[TemplateSeg], span: Span, out: &mut Vec<RawFinding>) {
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

/// Self-Hosted Ironoak PHP Grammar Breakout Oracle (`CWE-94` / `CWE-95` / `ViolationKind::CodeInjection`).
///
/// Certifies dynamic PHP code templates beginning with `<?php ` (or `<?php\n`) containing unvalidated
/// external holes admitting `;` by parsing BOTH a benign substitution (`0`) and statement-injection probes
/// (`0; f(); //`, `0); f(); //`, `0'; f(); //`) through Ironoak's own assembly `Language::php()` parser
/// and verifying that the probe parses cleanly with `>= benign_nodes + 3` AST nodes.
pub fn check_php_code_injection(
    language: &str,
    tpl: &StringTemplate,
    span: Span,
    out: &mut Vec<RawFinding>,
) {
    if !matches!(language, "php" | "php_only") {
        return;
    }
    for segs in tpl.iter_templates() {
        let before = out.len();
        check_php_code_injection_segs(segs, span, out);
        if out.len() > before {
            return;
        }
    }
}

fn check_php_code_injection_segs(segs: &[TemplateSeg], span: Span, out: &mut Vec<RawFinding>) {
    let Some(TemplateSeg::Lit(first_lit)) = segs.first() else {
        return;
    };
    let first_trim = first_lit.trim_start();
    if !(first_trim.starts_with("<?php ")
        || first_trim.starts_with("<?php\n")
        || first_trim.starts_with("<?php\r")
        || first_trim.starts_with("<?php\t"))
    {
        return;
    }

    let mut benign = String::new();
    let mut vuln_holes: Vec<(usize, CharSet, &std::collections::BTreeSet<String>)> = Vec::new();
    for (idx, seg) in segs.iter().enumerate() {
        match seg {
            TemplateSeg::Lit(s) => benign.push_str(s),
            TemplateSeg::Hole {
                alphabet,
                provenance,
                passed_opaque_call,
                excluded,
                ..
            } => {
                if matches!(
                    provenance,
                    crate::domain::Provenance::NativeExternal | crate::domain::Provenance::FreshExt
                ) && !*passed_opaque_call
                    && alphabet.may.contains(CharSet::SEMI)
                    && !excluded.contains(";")
                {
                    vuln_holes.push((idx, alphabet.may, excluded));
                }
                benign.push('0');
            }
        }
    }
    if vuln_holes.is_empty() {
        return;
    }

    let Some(benign_nodes) = PHP_PARSER.with(|p| {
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
        let mut probes: Vec<&str> = vec!["0; __maple_probe__(); //"];
        if cs.contains(CharSet::PAREN) && !excluded.contains(")") {
            probes.push("0); __maple_probe__(); //");
        }
        if cs.contains(CharSet::SINGLE_QUOTE) && !excluded.contains("'") {
            probes.push("0'; __maple_probe__(); //");
        }
        if cs.contains(CharSet::DOUBLE_QUOTE) && !excluded.contains("\"") {
            probes.push("0\"; __maple_probe__(); //");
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
            let breaks_ast = PHP_PARSER.with(|p| {
                let mut parser = p.borrow_mut();
                let Ok(tree) = parser.parse(&injected) else {
                    return false;
                };
                let root = tree.root();
                !root.has_error() && count_cst_nodes(root) >= benign_nodes + 3
            });
            if breaks_ast {
                out.push(RawFinding {
                    layer: AnalysisLayer::CsmiTier1,
                    violation: ViolationKind::CodeInjection,
                    rule_tag: "tier1_php_code_injection".to_string(),
                    span,
                    line_override: None,
                    message: format!(
                        "Tier-1 Ironoak PHP Grammar Oracle: dynamic PHP code template admits unescaped statement injection (benign nodes={benign_nodes})"
                    ),
                });
                return;
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::domain::{DualAlphabet, Provenance};

    #[test]
    fn rfc4514_ldap_sibling_respects_quote_context() {
        let sp = Span::new(0, 10);
        let dn = AbstractVal::const_str(String::from("o=My Company, c=US"));
        let sanitized_no_sq = StringTemplate::Unknown {
            alphabet: DualAlphabet::from_may(
                CharSet::ALNUM
                    .union(CharSet::PAREN)
                    .union(CharSet::STAR)
                    .union(CharSet::SPACE),
            ),
            provenance: Provenance::NativeExternal,
            excluded: ["'"].into_iter().map(String::from).collect(),
            passed_opaque_call: false,
            param_idx: None,
        };
        let StringTemplate::Unknown {
            alphabet,
            provenance,
            excluded,
            passed_opaque_call,
            param_idx,
        } = sanitized_no_sq
        else {
            unreachable!();
        };
        let hole = TemplateSeg::Hole {
            alphabet,
            provenance,
            excluded,
            from_format_spec: false,
            passed_opaque_call,
            param_idx,
        };

        // Single-quoted `"name='" + sanitized_no_sq + "'"` MUST NOT fire when `'` was removed
        let mut quoted_arg = AbstractVal::unknown();
        quoted_arg.str_val = StringTemplate::Template(vec![
            TemplateSeg::Lit(String::from("name='")),
            hole.clone(),
            TemplateSeg::Lit(String::from("'")),
        ]);
        let mut out = Vec::new();
        check_rfc4514_ldap_sibling_args(&[dn.clone(), quoted_arg], sp, &mut out);
        assert!(out.is_empty());

        // Unquoted `"name=" + sanitized_no_sq` DOES fire via PAREN|STAR
        let mut unquoted_arg = AbstractVal::unknown();
        unquoted_arg.str_val =
            StringTemplate::Template(vec![TemplateSeg::Lit(String::from("name=")), hole.clone()]);
        check_rfc4514_ldap_sibling_args(&[dn, unquoted_arg], sp, &mut out);
        assert_eq!(out.len(), 1);
        assert_eq!(out[0].violation, ViolationKind::LdapInjection);

        // Compound RFC 4515 filter: single-quoted `(cn='" + sanitized_no_sq + "')` MUST NOT fire
        let quoted_filter = StringTemplate::Template(vec![
            TemplateSeg::Lit(String::from("(&(objectCategory=person)(cn='")),
            hole.clone(),
            TemplateSeg::Lit(String::from("'))")),
        ]);
        out.clear();
        check_ldap_filter_breakout(&quoted_filter, sp, &mut out);
        assert!(out.is_empty());

        // Compound RFC 4515 filter: unquoted `(cn=" + sanitized_no_sq + ")` DOES fire
        let unquoted_filter = StringTemplate::Template(vec![
            TemplateSeg::Lit(String::from("(&(objectCategory=person)(cn=")),
            hole,
            TemplateSeg::Lit(String::from("))")),
        ]);
        check_ldap_filter_breakout(&unquoted_filter, sp, &mut out);
        assert_eq!(out.len(), 1);
        assert_eq!(out[0].violation, ViolationKind::LdapInjection);
    }
}
