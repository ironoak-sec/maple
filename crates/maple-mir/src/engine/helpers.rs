//! Pure differential oracle, template affix/hole extraction, string-domain
//! safety, Base64, numeric limit/parser lookup, and type/name utilities.

use ironoak_hir::BinOp;
use maple_abi::{ALL_INJECTION_HAZ, ALL_SOURCE_BITS, HAZ_PATH, MapleCharSet128};
use maple_dataflow::charset::hazards_cleared_by_charset;
use maple_dataflow::oracle::{NoninterferenceWitness, SinkGrammar, check_noninterference};
use maple_lower::catalog;
use maple_lower::host_context::HtmlHostContext;

use crate::ir::{AllocKind, Callee, LocalId, MirFn, MirInstKind, MirType, Operand, Place, Rvalue};
use crate::state::val::ChannelKind;
use crate::state::{DeallocKind, MemFault, MirState, MirVal, NumInterval, StrDomain, StrPiece};
use crate::summary::SinkTemplate;

use super::exec::ExecState;

/// Runs Maple's Differential Noninterference Oracle over template `(prefix, suffix)`
/// constrained by attacker character set `charset` and `excluded_substrings`.
pub(super) fn run_differential_oracle(
    grammar: SinkGrammar,
    prefix: &str,
    suffix: &str,
    charset: MapleCharSet128,
    excluded_substrings: &[String],
) -> Option<NoninterferenceWitness> {
    let benign_token = benign_token_for_charset(charset);
    let benign_out = format!("{prefix}{benign_token}{suffix}");

    for &(_label, raw_probe) in grammar.adversarial_probes() {
        let filtered: String = raw_probe
            .bytes()
            .filter(|&b| b >= 128 || charset.contains_byte(b))
            .map(char::from)
            .collect();
        if filtered.is_empty() {
            continue;
        }
        if excluded_substrings
            .iter()
            .any(|excl| !excl.is_empty() && filtered.contains(excl.as_str()))
        {
            continue;
        }
        let attack_out = format!("{prefix}{filtered}{suffix}");
        if let Some(witness) = check_noninterference(grammar, &benign_out, &attack_out) {
            return Some(witness);
        }
    }
    None
}

pub(super) fn benign_token_for_charset(charset: MapleCharSet128) -> String {
    let candidate = "mapleval1";
    let filtered: String = candidate
        .bytes()
        .filter(|&b| charset.contains_byte(b))
        .map(char::from)
        .collect();
    if !filtered.is_empty() {
        return filtered;
    }
    for b in b'a'..=b'z' {
        if charset.contains_byte(b) {
            return (b as char).to_string();
        }
    }
    for b in b'0'..=b'9' {
        if charset.contains_byte(b) {
            return (b as char).to_string();
        }
    }
    "1".to_string()
}

/// Reconstructs `(prefix, suffix, has_concrete_context)` around the first tainted hole
/// of `dom`, optionally wrapping inside a host HTML5 syntactic slot.
pub(super) fn extract_template_affixes(
    dom: &StrDomain,
    html_host: Option<&HtmlHostContext>,
) -> (String, String, bool) {
    let mut prefix = String::new();
    let mut suffix = String::new();
    let mut saw_tainted_hole = false;

    for piece in &dom.pieces {
        match piece {
            StrPiece::Lit(s) => {
                if !saw_tainted_hole {
                    prefix.push_str(s);
                } else {
                    suffix.push_str(s);
                }
            }
            StrPiece::Hole { source_bits, .. } => {
                if !saw_tainted_hole && *source_bits != 0 {
                    saw_tainted_hole = true;
                } else if saw_tainted_hole {
                    suffix.push_str("mapleval");
                } else {
                    prefix.push_str("mapleval");
                }
            }
        }
    }

    let has_inner_context = !prefix.is_empty() || !suffix.is_empty();

    if let Some(host) = html_host {
        const MARKER: &str = "__MAPLE_H0__";
        let wrapped = host.wrap_template(&format!("{prefix}{MARKER}{suffix}"));
        if let Some((wp, ws)) = wrapped.split_once(MARKER) {
            return (wp.to_string(), ws.to_string(), true);
        }
    }

    (prefix, suffix, has_inner_context)
}

pub(super) fn extract_template_holes(
    tpl: &str,
    syntax: catalog::TemplateSyntax,
) -> Vec<(usize, usize, String, bool)> {
    let first_ident = |inner: &str| {
        inner
            .split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
            .find(|s| !s.is_empty())
            .unwrap_or("")
            .to_string()
    };
    let mut holes = Vec::new();
    match syntax {
        catalog::TemplateSyntax::BraceDouble => {
            let bytes = tpl.as_bytes();
            let mut i = 0usize;
            while i + 3 < bytes.len() {
                if let Some((open, close, force_raw)) = [
                    (b"{{{".as_slice(), "}}}", true),
                    (b"{!!".as_slice(), "!!}", true),
                    (b"{{".as_slice(), "}}", false),
                ]
                .into_iter()
                .find(|(o, _, _)| bytes[i..].starts_with(o))
                    && let Some(rel) = tpl[i + open.len()..].find(close)
                {
                    let inner = tpl[i + open.len()..i + open.len() + rel].trim();
                    let raw = force_raw
                        || inner.split('|').skip(1).any(|flt| {
                            matches!(
                                flt.trim().to_ascii_lowercase().as_str(),
                                "safe" | "raw" | "unescape"
                            )
                        });
                    let end = i + open.len() + rel + close.len();
                    holes.push((i, end, first_ident(inner), raw));
                    i = end;
                    continue;
                }
                i += 1;
            }
        }
        catalog::TemplateSyntax::Erb {
            require_explicit_escape,
        } => {
            let bytes = tpl.as_bytes();
            let mut i = 0usize;
            while i + 4 < bytes.len() {
                if bytes[i..].starts_with(b"<%=")
                    && let Some(rel) = tpl[i + 3..].find("%>")
                {
                    let inner = tpl[i + 3..i + 3 + rel].trim();
                    let low = inner.to_ascii_lowercase();
                    let raw = low.contains("raw(")
                        || low.contains(".html_safe")
                        || (require_explicit_escape
                            && !low.starts_with("h(")
                            && !low.contains("html_escape")
                            && !low.contains("escape_html"));
                    holes.push((i, i + 3 + rel + 2, first_ident(inner), raw));
                    i = i + 3 + rel + 2;
                    continue;
                }
                i += 1;
            }
        }
        catalog::TemplateSyntax::Xslt => {
            if tpl.to_ascii_lowercase().contains("disable-output-escaping") {
                holes.push((0, tpl.len(), String::new(), true));
            }
        }
    }
    holes
}

/// Recursively flattens leaf element values from nested array/list regions (bounded depth 3)
/// in deterministic index order so `new String[]{"echo", "hello"}` and `new String[]{bar}`
/// expose their exact elements cleanly.
pub(super) fn collect_region_leaf_vals(
    val: &MirVal,
    regions: &[crate::state::MemoryRegion],
    depth: usize,
    out: &mut Vec<MirVal>,
) {
    if depth >= 3 {
        out.push(val.clone());
        return;
    }
    if let Some(ptr) = &val.ptr
        && let Some(reg) = regions.get(ptr.region.index())
        && (!reg.elems.is_empty() || reg.any_elem.is_some())
    {
        let start_len = out.len();
        let mut keys: Vec<i64> = reg.elems.keys().copied().collect();
        keys.sort_unstable();
        for k in keys {
            if let Some(ev) = reg.elems.get(&k)
                && (ev.ptr.is_some()
                    || ev.str_dom.exact_lit.is_some()
                    || ev.str_dom.source_bits != 0)
            {
                collect_region_leaf_vals(ev, regions, depth + 1, out);
            }
        }
        if let Some(ref unk) = reg.any_elem
            && (unk.ptr.is_some()
                || unk.str_dom.exact_lit.is_some()
                || unk.str_dom.source_bits != 0)
        {
            collect_region_leaf_vals(unk, regions, depth + 1, out);
        }
        if out.len() > start_len {
            return;
        }
    }
    out.push(val.clone());
}

pub(super) fn base64_encode_bytes(input: &[u8]) -> String {
    const TABLE: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let mut out = String::with_capacity(input.len().div_ceil(3) * 4);
    for chunk in input.chunks(3) {
        let b0 = u32::from(chunk[0]);
        let b1 = u32::from(chunk.get(1).copied().unwrap_or(0));
        let b2 = u32::from(chunk.get(2).copied().unwrap_or(0));
        let n = (b0 << 16) | (b1 << 8) | b2;
        out.push(TABLE[((n >> 18) & 63) as usize] as char);
        out.push(TABLE[((n >> 12) & 63) as usize] as char);
        out.push(if chunk.len() > 1 {
            TABLE[((n >> 6) & 63) as usize] as char
        } else {
            '='
        });
        out.push(if chunk.len() > 2 {
            TABLE[(n & 63) as usize] as char
        } else {
            '='
        });
    }
    out
}

pub(super) fn base64_decode_str(input: &str) -> Option<String> {
    let mut bytes = Vec::with_capacity(input.len() * 3 / 4);
    let mut buf = 0u32;
    let mut bits = 0u32;
    for b in input.bytes() {
        if b.is_ascii_whitespace() || b == b'=' {
            continue;
        }
        let val = match b {
            b'A'..=b'Z' => b - b'A',
            b'a'..=b'z' => b - b'a' + 26,
            b'0'..=b'9' => b - b'0' + 52,
            b'+' | b'-' => 62,
            b'/' | b'_' => 63,
            _ => return None,
        };
        buf = (buf << 6) | u32::from(val);
        bits += 6;
        if bits >= 8 {
            bits -= 8;
            bytes.push(((buf >> bits) & 0xFF) as u8);
        }
    }
    String::from_utf8(bytes).ok()
}

pub(super) fn effective_hole_charset(dom: &StrDomain) -> MapleCharSet128 {
    let mut acc = MapleCharSet128::EMPTY;
    let mut saw_hole = false;
    for piece in &dom.pieces {
        if let StrPiece::Hole {
            source_bits,
            charset,
            ..
        } = piece
            && *source_bits != 0
        {
            acc = acc.union(*charset);
            saw_hole = true;
        }
    }
    if saw_hole { acc } else { dom.charset }
}

pub(super) fn effective_hole_exclusions(dom: &StrDomain) -> Vec<String> {
    let mut out = dom.excluded_substrings.clone();
    let mut hole_sets: Vec<&[String]> = Vec::new();
    for piece in &dom.pieces {
        if let StrPiece::Hole {
            source_bits,
            excluded_substrings,
            ..
        } = piece
            && *source_bits != 0
        {
            hole_sets.push(excluded_substrings.as_slice());
        }
    }
    if let Some((first, rest)) = hole_sets.split_first() {
        for excl in *first {
            if rest.iter().all(|s| s.contains(excl)) && !out.contains(excl) {
                out.push(excl.clone());
            }
        }
    }
    out
}

/// Extended safety check covering both outer `StrDomain` and per-piece `StrPiece::Hole`
/// exclusions (e.g. Python `if '../' in bar: return; open(f"/data/{bar}")`).
pub(super) fn str_dom_provably_safe(dom: &StrDomain, hazard_mask: u64) -> bool {
    if dom.is_provably_safe_for_hazard(hazard_mask) {
        return true;
    }
    if !dom.pieces.is_empty() {
        let mut saw_tainted_hole = false;
        let mut all_holes_safe = true;
        for piece in &dom.pieces {
            if let StrPiece::Hole {
                source_bits,
                charset,
                hazards,
                excluded_substrings,
                ..
            } = piece
                && *source_bits != 0
            {
                saw_tainted_hole = true;
                let remaining = (hazard_mask & *hazards) & !hazards_cleared_by_charset(*charset);
                let path_blocked =
                    remaining == HAZ_PATH && excluded_substrings.iter().any(|s| s == "..");
                if remaining != 0 && !path_blocked {
                    all_holes_safe = false;
                    break;
                }
            }
        }
        if saw_tainted_hole && all_holes_safe {
            return true;
        }
    }
    false
}

/// Checks if a single-argument HTTP header string starts with `"Location:"` (case-insensitive,
/// tolerating optional leading quotes/whitespace such as `header("'Location: " . $u . "'")`)
/// and returns a `MirVal` representing the redirect URL portion.
pub(super) fn extract_location_header_value(arg0: &MirVal) -> Option<MirVal> {
    let first_lit = match arg0.str_dom.pieces.first() {
        Some(StrPiece::Lit(s)) => s.as_str(),
        _ => return None,
    };
    if !crate::state::is_location_header_prefix(first_lit) {
        return None;
    }
    let after_colon = crate::state::strip_location_header_prefix(first_lit)?;
    let mut new_pieces = Vec::with_capacity(arg0.str_dom.pieces.len());
    if !after_colon.is_empty() {
        new_pieces.push(StrPiece::Lit(after_colon.to_string()));
    }
    new_pieces.extend(arg0.str_dom.pieces[1..].iter().cloned());

    let mut out = arg0.clone();
    out.str_dom.pieces = new_pieces;
    Some(out)
}

pub(super) fn wrap_val_with_template(cand: &MirVal, tmpl: &SinkTemplate) -> MirVal {
    if tmpl.prefix.is_empty() && tmpl.suffix.is_empty() {
        return cand.clone();
    }
    let mut parts = Vec::new();
    if !tmpl.prefix.is_empty() {
        parts.push(StrDomain::constant(tmpl.prefix.clone()));
    }
    parts.push(cand.str_dom.clone());
    if !tmpl.suffix.is_empty() {
        parts.push(StrDomain::constant(tmpl.suffix.clone()));
    }
    let mut out = cand.clone();
    out.str_dom = StrDomain::concat(&parts);
    out
}

pub(super) fn format_str_domain(fmt: &StrDomain, args: &[MirVal], mir: &MirState) -> StrDomain {
    let Some(fmt_lit) = &fmt.exact_lit else {
        let mut parts = vec![fmt.clone()];
        parts.extend(args.iter().map(|a| mir.resolve_str_domain(a)));
        return StrDomain::concat(&parts);
    };

    let bytes = fmt_lit.as_bytes();
    let mut parts = Vec::new();
    let mut lit_buf = String::new();
    let mut arg_idx = 0usize;
    let mut i = 0usize;

    while i < bytes.len() {
        if bytes[i] == b'%' && i + 1 < bytes.len() {
            if bytes[i + 1] == b'%' {
                lit_buf.push('%');
                i += 2;
                continue;
            }
            let mut j = i + 1;
            while j < bytes.len()
                && matches!(
                    bytes[j],
                    b'-' | b'+' | b' ' | b'#' | b'0'..=b'9' | b'.' | b'*' | b'h' | b'l' | b'z'
                )
            {
                j += 1;
            }
            if j < bytes.len() && bytes[j].is_ascii_alphabetic() {
                let spec = bytes[j];
                if !lit_buf.is_empty() {
                    parts.push(StrDomain::constant(std::mem::take(&mut lit_buf)));
                }
                if b"diuoxXfFeEgG".contains(&spec) {
                    parts.push(StrDomain::numeric_clean());
                } else if let Some(av) = args.get(arg_idx) {
                    parts.push(mir.resolve_str_domain(av));
                }
                arg_idx += 1;
                i = j + 1;
                continue;
            }
        }
        // Brace format placeholders (`{}`, `{0}`, `{:?}`, `{name}`) used in Rust/Python/C#.
        if bytes[i] == b'{' {
            if i + 1 < bytes.len() && bytes[i + 1] == b'{' {
                lit_buf.push('{');
                i += 2;
                continue;
            }
            if let Some(rel_close) = fmt_lit[i + 1..].find('}') {
                let inner = &fmt_lit[i + 1..i + 1 + rel_close];
                if !lit_buf.is_empty() {
                    parts.push(StrDomain::constant(std::mem::take(&mut lit_buf)));
                }
                let explicit_idx = inner
                    .split(':')
                    .next()
                    .and_then(|s| s.parse::<usize>().ok());
                let target_idx = explicit_idx.unwrap_or(arg_idx);
                if let Some(av) = args.get(target_idx) {
                    if av.ty.is_numeric() || matches!(av.ty, MirType::Bool) {
                        parts.push(StrDomain::numeric_clean());
                    } else {
                        parts.push(mir.resolve_str_domain(av));
                    }
                }
                if explicit_idx.is_none() {
                    arg_idx += 1;
                }
                i = i + 1 + rel_close + 1;
                continue;
            }
        }
        lit_buf.push(bytes[i] as char);
        i += 1;
    }
    if !lit_buf.is_empty() {
        parts.push(StrDomain::constant(lit_buf));
    }
    StrDomain::concat(&parts)
}

pub(super) fn is_stdout_stderr_receiver(recv_lower: Option<&str>) -> bool {
    let Some(clean) = recv_lower.map(str::trim) else {
        return false;
    };
    const STDOUT_RECVS: &str = "system.out system.err console stdout stderr std::cout std::cerr cout cerr process.stdout process.stderr sys.stdout sys.stderr";
    STDOUT_RECVS.split(' ').any(|r| r == clean)
        || clean.ends_with(".system.out")
        || clean.ends_with(".system.err")
}

/// Type-algebra fallback for HTTP request/response channels using generic RFC/protocol
/// type nouns (including namespace-qualified `\`/`::`/`.` forms such as `*\Request`,
/// `*\Response`, `*ServerRequestInterface`, and HTTP payload extractors on route handlers).
/// Contains zero third-party framework brand names.
pub(super) fn classify_extra_http_channel(
    lang: &str,
    ty_hint: Option<&str>,
    has_route_ann: bool,
) -> Option<ChannelKind> {
    let raw = ty_hint?.trim();
    if raw.is_empty() {
        return None;
    }
    let low = raw.to_ascii_lowercase();
    let head = low.split('<').next().unwrap_or(&low).trim();
    let norm = head
        .trim_start_matches("const ")
        .trim_start_matches("mut ")
        .trim_start_matches(['*', '&', '\\'])
        .trim_start_matches("mut ")
        .trim_end_matches(|c: char| c.is_ascii_whitespace() || matches!(c, '&' | '*' | '?'))
        .trim();
    let tail = norm.rsplit(['.', ':', '/', '\\']).next().unwrap_or(norm);

    if matches!(
        tail,
        "response" | "httpresponse" | "responseinterface" | "serverresponse"
    ) {
        return Some(ChannelKind::OutputHttp);
    }
    if matches!(
        tail,
        "request" | "httprequest" | "serverrequest" | "serverrequestinterface" | "requestinterface"
    ) {
        return Some(ChannelKind::InputHttp);
    }
    if lang == "rust" {
        let is_extractor_ns = norm.contains("extract::") || norm.contains("web::");
        if tail == "multipart"
            || ((has_route_ann || is_extractor_ns)
                && matches!(
                    tail,
                    "payload" | "bytes" | "query" | "path" | "form" | "json" | "headers"
                ))
        {
            return Some(ChannelKind::InputHttp);
        }
    }
    None
}

fn has_generic_http_context_type(raw: &str) -> bool {
    let clean = raw
        .trim()
        .to_ascii_lowercase()
        .trim_start_matches(['*', '&'])
        .trim_end_matches(['*', '&', '?'])
        .trim()
        .to_string();
    let tail = clean.rsplit(['.', ':', '/', '\\']).next().unwrap_or(&clean);
    matches!(
        tail,
        "context" | "ctx" | "httpcontext" | "routingcontext" | "applicationcall"
    )
}

/// Returns `true` when `param_id` is used in `func` with an RFC-9110/2046 HTTP protocol witness:
/// an HTTP status code (`100..=599` or `Status*` field), a MIME type literal (`text/...`,
/// `application/...`), an RFC-9110 header name (`Location`, `X-*`, `Content-Type`, ...),
/// or an explicit redirect/header protocol operation.
pub(super) fn param_has_http_protocol_witness(func: &MirFn, param_id: LocalId) -> bool {
    let mut status_locals: Vec<LocalId> = Vec::new();
    for bb in &func.blocks {
        for inst in &bb.insts {
            if let MirInstKind::Assign {
                dest,
                rvalue: Rvalue::Use(Operand::Copy(Place::Field { field, .. })),
            } = &inst.kind
                && field.starts_with("Status")
            {
                status_locals.push(*dest);
            }
        }
    }
    for bb in &func.blocks {
        for inst in &bb.insts {
            let MirInstKind::Call {
                callee: Callee::Method { receiver, method },
                args,
                ..
            } = &inst.kind
            else {
                continue;
            };
            if !matches!(receiver, Operand::Copy(Place::Local(id)) if *id == param_id) {
                continue;
            }
            let mlow = method.to_ascii_lowercase();
            if matches!(
                mlow.as_str(),
                "redirect" | "set_redirect" | "sendredirect" | "header" | "setheader" | "addheader"
            ) {
                return true;
            }
            for arg in args {
                match arg {
                    Operand::ConstInt(n, _) if (100..=599).contains(n) => return true,
                    Operand::ConstStr(s)
                        if super::channels::is_constant_http_header_name(s)
                            || super::channels::is_mime_content_type(s) =>
                    {
                        return true;
                    }
                    Operand::Copy(Place::Field { field, .. }) if field.starts_with("Status") => {
                        return true;
                    }
                    Operand::Copy(Place::Local(id)) if status_locals.contains(id) => return true,
                    _ => {}
                }
            }
        }
    }
    false
}

/// Returns `true` when parameter `param_id` of `func` has a generic context type (`Context`,
/// `Ctx`, `HttpContext`, ...) backed by an explicit HTTP protocol witness in `func` (or is
/// already named `HttpContext`/`RoutingContext`/`ApplicationCall`). Zero framework names.
pub(super) fn is_dual_http_context_param(func: &MirFn, param_id: LocalId) -> bool {
    let Some(raw_ty) = func
        .locals
        .get(param_id.index())
        .and_then(|l| l.type_name.as_deref())
    else {
        return false;
    };
    if !has_generic_http_context_type(raw_ty) {
        return false;
    }
    let clean = raw_ty
        .trim()
        .to_ascii_lowercase()
        .trim_start_matches(['*', '&'])
        .trim_end_matches(['*', '&', '?'])
        .trim()
        .to_string();
    let tail = clean.rsplit(['.', ':', '/', '\\']).next().unwrap_or(&clean);
    matches!(tail, "httpcontext" | "routingcontext" | "applicationcall")
        || param_has_http_protocol_witness(func, param_id)
}

/// Returns `true` when `receiver` is a protocol-witnessed dual-boundary HTTP context handle
/// acting as both inbound request reader and outbound response writer (zero framework names).
pub(super) fn is_dual_http_context_receiver(
    func: &MirFn,
    receiver: &Operand,
    recv_type_lower: Option<&str>,
) -> bool {
    if let Operand::Copy(Place::Local(id)) = receiver {
        return is_dual_http_context_param(func, *id);
    }
    recv_type_lower.is_some_and(|raw| {
        let clean = raw.trim().to_ascii_lowercase();
        let tail = clean.rsplit(['.', ':', '/', '\\']).next().unwrap_or(&clean);
        matches!(tail, "httpcontext" | "routingcontext" | "applicationcall")
    })
}

/// Returns `true` when `receiver` is an untyped `res` parameter paired with an `InputHttp`
/// request parameter or route decorator (e.g. Express `async function f(req, res)`).
pub(super) fn is_paired_response_receiver(
    func: &MirFn,
    lang: &str,
    receiver: &Operand,
    mir: &MirState,
) -> bool {
    if !matches!(
        lang,
        "javascript" | "typescript" | "python" | "ruby" | "php" | "php_only"
    ) {
        return false;
    }
    let Operand::Copy(Place::Local(id)) = receiver else {
        return false;
    };
    let Some(loc) = func.locals.get(id.index()) else {
        return false;
    };
    if !loc.is_param || !loc.name.trim_start_matches('$').eq_ignore_ascii_case("res") {
        return false;
    }
    let has_input_sibling = func.locals.iter().any(|p| {
        p.is_param
            && p.id != *id
            && mir
                .locals
                .get(p.id.index())
                .is_some_and(|v| v.channel == ChannelKind::InputHttp)
    });
    has_input_sibling
        || (!func.annotations.is_empty()
            && catalog::is_entrypoint_fn(lang, &func.name, &func.annotations, &[]))
}

/// Returns `true` for pure JSON response serialization methods (`application/json` MIME,
/// never HTML/JSONP).
pub(super) fn is_json_response_method(leaf_low: &str) -> bool {
    matches!(
        leaf_low,
        "json" | "indentedjson" | "purejson" | "securejson" | "asciijson"
    )
}

#[inline]
const fn int_ty(bits: u8, signed: bool) -> MirType {
    MirType::Int { bits, signed }
}

#[inline]
const fn flt_ty(bits: u8) -> MirType {
    MirType::Float { bits }
}

/// Maps a lowercase primitive numeric type identifier (`byte`, `int32`, `double`, etc.)
/// to its exact [`MirType`] in `lang`.
pub(super) fn primitive_numeric_type(lang: &str, name: &str) -> Option<MirType> {
    match name {
        "sbyte" => Some(int_ty(8, true)),
        "byte" => Some(int_ty(8, lang != "csharp")),
        "short" | "int16" => Some(int_ty(16, true)),
        "ushort" | "uint16" => Some(int_ty(16, false)),
        "int" | "int32" => Some(int_ty(32, true)),
        "uint" | "uint32" => Some(int_ty(32, false)),
        "long" | "int64" => Some(int_ty(64, true)),
        "ulong" | "uint64" => Some(int_ty(64, false)),
        "float" | "single" => Some(flt_ty(32)),
        "double" | "decimal" => Some(flt_ty(64)),
        _ => None,
    }
}

/// Resolves standard language numeric boundary constants (`Byte.MAX_VALUE`, `Integer.MAX_VALUE`,
/// `sbyte.MaxValue`, `double.MaxValue`, `CHAR_MAX`, `INT_MAX`, `i32::MAX`, etc.).
pub(super) fn lookup_numeric_limit_const(path: &str) -> Option<MirVal> {
    let norm_owned = path.replace("::", ".");
    let norm = norm_owned
        .strip_prefix("java.lang.")
        .or_else(|| norm_owned.strip_prefix("System."))
        .unwrap_or(norm_owned.as_str());
    match norm {
        "Byte.MAX_VALUE" | "sbyte.MaxValue" | "SByte.MaxValue" | "SCHAR_MAX" | "CHAR_MAX"
        | "i8.MAX" => Some(MirVal::from_int(i128::from(i8::MAX), int_ty(8, true))),
        "Byte.MIN_VALUE" | "sbyte.MinValue" | "SByte.MinValue" | "SCHAR_MIN" | "CHAR_MIN"
        | "i8.MIN" => Some(MirVal::from_int(i128::from(i8::MIN), int_ty(8, true))),
        "byte.MaxValue" | "Byte.MaxValue" | "UCHAR_MAX" | "u8.MAX" => {
            Some(MirVal::from_int(i128::from(u8::MAX), int_ty(8, false)))
        }
        "byte.MinValue" | "Byte.MinValue" | "u8.MIN" => Some(MirVal::from_int(0, int_ty(8, false))),
        "Short.MAX_VALUE" | "short.MaxValue" | "Int16.MaxValue" | "SHRT_MAX" | "i16.MAX" => {
            Some(MirVal::from_int(i128::from(i16::MAX), int_ty(16, true)))
        }
        "Short.MIN_VALUE" | "short.MinValue" | "Int16.MinValue" | "SHRT_MIN" | "i16.MIN" => {
            Some(MirVal::from_int(i128::from(i16::MIN), int_ty(16, true)))
        }
        "ushort.MaxValue" | "UInt16.MaxValue" | "USHRT_MAX" | "u16.MAX" => {
            Some(MirVal::from_int(i128::from(u16::MAX), int_ty(16, false)))
        }
        "ushort.MinValue" | "UInt16.MinValue" | "u16.MIN" => {
            Some(MirVal::from_int(0, int_ty(16, false)))
        }
        "Integer.MAX_VALUE" | "int.MaxValue" | "Int32.MaxValue" | "INT_MAX" | "i32.MAX" => {
            Some(MirVal::from_int(i128::from(i32::MAX), int_ty(32, true)))
        }
        "Integer.MIN_VALUE" | "int.MinValue" | "Int32.MinValue" | "INT_MIN" | "i32.MIN" => {
            Some(MirVal::from_int(i128::from(i32::MIN), int_ty(32, true)))
        }
        "uint.MaxValue" | "UInt32.MaxValue" | "UINT_MAX" | "u32.MAX" => {
            Some(MirVal::from_int(i128::from(u32::MAX), int_ty(32, false)))
        }
        "uint.MinValue" | "UInt32.MinValue" | "u32.MIN" => {
            Some(MirVal::from_int(0, int_ty(32, false)))
        }
        "Long.MAX_VALUE" | "long.MaxValue" | "Int64.MaxValue" | "LONG_MAX" | "LLONG_MAX"
        | "i64.MAX" => Some(MirVal::from_int(i128::from(i64::MAX), int_ty(64, true))),
        "Long.MIN_VALUE" | "long.MinValue" | "Int64.MinValue" | "LONG_MIN" | "LLONG_MIN"
        | "i64.MIN" => Some(MirVal::from_int(i128::from(i64::MIN), int_ty(64, true))),
        "ulong.MaxValue" | "UInt64.MaxValue" | "ULONG_MAX" | "ULLONG_MAX" | "SIZE_MAX"
        | "u64.MAX" => Some(MirVal::from_int(i128::from(u64::MAX), int_ty(64, false))),
        "ulong.MinValue" | "UInt64.MinValue" | "u64.MIN" => {
            Some(MirVal::from_int(0, int_ty(64, false)))
        }
        "Float.MAX_VALUE" | "float.MaxValue" | "Single.MaxValue" | "FLT_MAX" | "f32.MAX" => {
            Some(MirVal::from_float(f64::from(f32::MAX), flt_ty(32)))
        }
        "Float.MIN_VALUE" => Some(MirVal::from_float(f64::from(f32::MIN_POSITIVE), flt_ty(32))),
        "float.MinValue" | "Single.MinValue" | "f32.MIN" => {
            Some(MirVal::from_float(f64::from(f32::MIN), flt_ty(32)))
        }
        "Double.MAX_VALUE" | "double.MaxValue" | "Double.MaxValue" | "DBL_MAX" | "f64.MAX" => {
            Some(MirVal::from_float(f64::MAX, flt_ty(64)))
        }
        "Double.MIN_VALUE" => Some(MirVal::from_float(f64::MIN_POSITIVE, flt_ty(64))),
        "double.MinValue" | "Double.MinValue" | "f64.MIN" => {
            Some(MirVal::from_float(f64::MIN, flt_ty(64)))
        }
        _ => None,
    }
}

/// Unwraps a local copy or numeric cast chain (`(long)data`) to its underlying source [`Place`].
pub(super) fn unwrap_value_place(op: &Operand, state: &ExecState) -> Option<Place> {
    let Operand::Copy(mut place) = op.clone() else {
        return None;
    };
    for _ in 0..8 {
        if let Place::Local(id) = &place {
            if let Some(orig) = state.cast_sources.get(id) {
                place = orig.clone();
                continue;
            }
            if let Some(orig) = state.copy_aliases.get(id) {
                place = orig.clone();
                continue;
            }
        }
        break;
    }
    Some(place)
}

/// Resolves standard cross-language numeric parsers to `(exact_target_type, inherently_external)`.
pub(super) fn resolve_numeric_parser_type(
    lang: &str,
    leaf: &str,
    full: &str,
    is_random_recv: bool,
) -> Option<(MirType, bool)> {
    match leaf {
        // Java `Byte.parseByte`, `Short.parseShort`, `Integer.parseInt`, `Long.parseLong`, `Float.parseFloat`, `Double.parseDouble`
        "parsebyte" => Some((int_ty(8, true), false)),
        "parseshort" => Some((int_ty(16, true), false)),
        "parseint" => Some((int_ty(32, true), false)),
        "parselong" => Some((int_ty(64, true), false)),
        "parsefloat" => Some((flt_ty(32), false)),
        "parsedouble" => Some((flt_ty(64), false)),
        // C# `Convert.To*`
        "tosbyte" => Some((int_ty(8, true), false)),
        "tobyte" => Some((int_ty(8, false), false)),
        "toint16" => Some((int_ty(16, true), false)),
        "touint16" => Some((int_ty(16, false), false)),
        "toint32" => Some((int_ty(32, true), false)),
        "touint32" => Some((int_ty(32, false), false)),
        "toint64" => Some((int_ty(64, true), false)),
        "touint64" => Some((int_ty(64, false), false)),
        "tosingle" => Some((flt_ty(32), false)),
        "todouble" => Some((flt_ty(64), false)),
        // Java `Scanner.nextByte/nextShort/nextInt/nextLong/nextFloat/nextDouble` (NEVER on `Random`!)
        "nextbyte" if !is_random_recv => Some((int_ty(8, true), true)),
        "nextshort" if !is_random_recv => Some((int_ty(16, true), true)),
        "nextint" if !is_random_recv => Some((int_ty(32, true), true)),
        "nextlong" if !is_random_recv => Some((int_ty(64, true), true)),
        "nextfloat" if !is_random_recv => Some((flt_ty(32), true)),
        "nextdouble" if !is_random_recv => Some((flt_ty(64), true)),
        // C/C++ stdlib parsers
        "atoi" => Some((int_ty(32, true), false)),
        "atol" | "atoll" | "strtol" | "strtoll" => Some((int_ty(64, true), false)),
        "strtoul" | "strtoull" => Some((int_ty(64, false), false)),
        "strtof" => Some((flt_ty(32), false)),
        "atof" | "strtod" => Some((flt_ty(64), false)),
        // PHP / Python numeric casts
        "intval" | "int" => Some((int_ty(32, true), false)),
        "floatval" | "float" => Some((flt_ty(64), false)),
        // C# `T.Parse(...)`
        "parse" => {
            let prefix = full.rsplit_once('.').map(|(p, _)| p).unwrap_or("");
            let base = prefix.rsplit('.').next().unwrap_or(prefix);
            primitive_numeric_type(lang, base).map(|t| (t, false))
        }
        _ => None,
    }
}

pub(super) fn lookup_source_expr_flex(lang: &str, path: &str) -> Option<u64> {
    if let Some(m) = catalog::lookup_process_source_expr(lang, path) {
        return Some(m);
    }
    if matches!(lang, "php" | "php_only") && !path.starts_with('$') {
        let with_dollar = format!("${path}");
        if let Some(m) = catalog::lookup_process_source_expr(lang, &with_dollar) {
            return Some(m);
        }
    }
    None
}

pub(super) fn tainted_val_from_mask(
    mask: u64,
    origin_var: Option<String>,
    origin_span: Option<(u32, u32)>,
) -> MirVal {
    let src = mask & ALL_SOURCE_BITS;
    let haz = mask & ALL_INJECTION_HAZ;
    let mut v = MirVal::tainted_str(src, haz, origin_var, origin_span);
    v.num.external = true;
    v
}

/// Parses C/C++ wide or raw string literals, returning `(content, is_wide)`.
/// `is_wide == true` for `L"..."`, `u"..."`, `U"..."`, `LR"(...)"`, `uR"(...)"`, `UR"(...)"`.
pub(super) fn parse_wide_or_raw_c_string_tagged(text: &str) -> Option<(String, bool)> {
    let t = text.trim();
    let raw_split = t
        .strip_prefix("LR\"")
        .map(|s| (s, true))
        .or_else(|| t.strip_prefix("uR\"").map(|s| (s, true)))
        .or_else(|| t.strip_prefix("UR\"").map(|s| (s, true)))
        .or_else(|| t.strip_prefix("u8R\"").map(|s| (s, false)))
        .or_else(|| t.strip_prefix("R\"").map(|s| (s, false)));
    if let Some((rest, is_wide)) = raw_split
        && let Some(open_paren) = rest.find('(')
    {
        let delim = &rest[..open_paren];
        let close = format!("){delim}\"");
        if let Some(body) = rest[open_paren + 1..].strip_suffix(&close) {
            return Some((body.to_string(), is_wide));
        }
    }
    let (stripped, is_wide) = t
        .strip_prefix("L\"")
        .map(|s| (s, true))
        .or_else(|| t.strip_prefix("u\"").map(|s| (s, true)))
        .or_else(|| t.strip_prefix("U\"").map(|s| (s, true)))
        .or_else(|| t.strip_prefix("u8\"").map(|s| (s, false)))?;
    let body = stripped.strip_suffix('"')?;
    Some((body.to_string(), is_wide))
}

/// Returns `true` for irreducible JVM/CLR language-stdlib OS file-open stream constructors
/// (`FileInputStream`, `FileReader`, `StreamReader` — direct OS filesystem-read counterparts
/// of POSIX `fopen`/`open`). Stream wrappers inherit taint monotonically from their args.
pub(super) fn is_stdlib_file_input_open(cls_low: &str) -> bool {
    matches!(cls_low, "fileinputstream" | "filereader" | "streamreader")
}

/// Returns `true` when `s` is a constant SQL `SELECT` / `WITH ... SELECT` query string.
pub(super) fn is_sql_select_query(s: &str) -> bool {
    let up = s.trim_start().to_ascii_uppercase();
    (up.starts_with("SELECT ") && up.contains(" FROM "))
        || (up.starts_with("WITH ") && up.contains(" SELECT ") && up.contains(" FROM "))
}

/// Returns `true` when `v`'s backing region holds a SQL `SELECT` query in `str_dom` or any field.
pub(super) fn region_holds_sql_select(v: &MirVal, mir: &MirState) -> bool {
    v.ptr
        .as_ref()
        .and_then(|p| mir.regions.get(p.region.index()))
        .is_some_and(|r| {
            r.str_dom
                .exact_lit
                .as_deref()
                .is_some_and(is_sql_select_query)
                || r.fields.values().any(|fv| {
                    mir.resolve_str_domain(fv)
                        .exact_lit
                        .as_deref()
                        .is_some_and(is_sql_select_query)
                })
        })
}

/// Detects an immediate integer cast `(T)temp` on a compiler temporary (`_t*`) with `bits <= max_bits`
/// (e.g., `(char)RAND32()` sampling an 8-bit random value without false narrowing truncation).
pub(super) fn immediate_int_cast_target(
    func: &MirFn,
    temp_id: LocalId,
    max_bits: u8,
) -> Option<MirType> {
    if !func
        .locals
        .get(temp_id.index())
        .is_some_and(|l| l.name.starts_with("_t"))
    {
        return None;
    }
    for bb in &func.blocks {
        for inst in &bb.insts {
            if let MirInstKind::Assign {
                rvalue:
                    Rvalue::Cast {
                        operand: Operand::Copy(Place::Local(src)),
                        dst_ty,
                        ..
                    },
                ..
            } = &inst.kind
                && *src == temp_id
                && let MirType::Int { bits, .. } = dst_ty
                && *bits <= max_bits
            {
                return Some(dst_ty.clone());
            }
        }
    }
    None
}

pub(super) fn combine_ptr_idx(offset: &NumInterval, idx: &NumInterval) -> NumInterval {
    if offset.exact_val() == Some(0) {
        return idx.clone();
    }
    NumInterval::eval_binop(BinOp::Add, offset, idx, i64_type()).0
}

pub(super) fn flip_cmp(op: BinOp) -> Option<BinOp> {
    match op {
        BinOp::Eq => Some(BinOp::Eq),
        BinOp::Ne => Some(BinOp::Ne),
        BinOp::Lt => Some(BinOp::Gt),
        BinOp::Le => Some(BinOp::Ge),
        BinOp::Gt => Some(BinOp::Lt),
        BinOp::Ge => Some(BinOp::Le),
        _ => None,
    }
}

pub(super) fn alloc_kind_to_dealloc(kind: AllocKind) -> DeallocKind {
    match kind {
        AllocKind::NewScalar => DeallocKind::DeleteScalar,
        AllocKind::NewArray => DeallocKind::DeleteArray,
        _ => DeallocKind::Free,
    }
}

pub(super) fn fault_span(fault: &MemFault) -> (u32, u32) {
    match *fault {
        MemFault::NullDeref { span, .. }
        | MemFault::UseAfterFree { span, .. }
        | MemFault::DoubleFree { span, .. }
        | MemFault::InvalidFree { span, .. }
        | MemFault::OobRead { span, .. }
        | MemFault::BufferOverflow { span, .. }
        | MemFault::UninitializedRead { span, .. } => span,
    }
}

pub(super) fn mir_type_hint_str(ty: &MirType) -> Option<String> {
    match ty {
        MirType::Bool => Some("bool".into()),
        MirType::Int { bits, signed } => Some(format!("{}{bits}", if *signed { "i" } else { "u" })),
        MirType::Float { bits } => Some(format!("f{bits}")),
        MirType::Str => Some("string".into()),
        _ => None,
    }
}

pub(super) fn simple_type_name(raw: &str) -> &str {
    let base = raw.split('<').next().unwrap_or(raw).trim();
    base.rsplit([':', '.', '\\', '/'])
        .next()
        .unwrap_or(base)
        .trim()
}

pub(super) fn split_qualified(callee: &str) -> (Option<&str>, &str) {
    if let Some((prefix, tail)) = callee.rsplit_once("::") {
        let cls = simple_type_name(prefix);
        return ((!cls.is_empty()).then_some(cls), tail.trim());
    }
    if let Some((prefix, tail)) = callee.rsplit_once('.') {
        let cls = simple_type_name(prefix);
        return ((!cls.is_empty()).then_some(cls), tail.trim());
    }
    (None, callee)
}

#[inline]
pub(super) const fn u64_type() -> MirType {
    MirType::Int {
        bits: 64,
        signed: false,
    }
}

#[inline]
pub(super) const fn i64_type() -> MirType {
    MirType::Int {
        bits: 64,
        signed: true,
    }
}

#[cfg(test)]
mod tests {
    use super::parse_wide_or_raw_c_string_tagged;
    use crate::engine::{
        RULE_BUFFER_OVERFLOW, RULE_CMDI, RULE_HEADER, RULE_INT_OVERFLOW, RULE_OOB_READ,
        RULE_REDIRECT, RULE_RESOURCE_EXHAUSTION, RULE_XSS, analyze_workspace_mir,
        lower_file_to_mir,
    };

    fn rules(lang: &'static str, src: &str) -> Vec<u32> {
        let mut p = ironoak::Parser::new(ironoak::Language::by_name(lang).expect("lang"));
        let tree = p.parse(src).expect("parse");
        let m = lower_file_to_mir(0, lang, "sample", &tree, src);
        analyze_workspace_mir(&[m], &[None], 1)
            .findings
            .into_iter()
            .map(|f| f.rule_id)
            .collect()
    }

    #[test]
    fn os_file_stream_properties_and_ipc_db_result_propagation() {
        let java_props_bad = r#"class C { void f() throws Exception { Properties p = new Properties(); FileInputStream fis = new FileInputStream("../common/config.properties"); p.load(fis); String s = p.getProperty("data"); int n = Integer.parseInt(s.trim()); for (int i = 0; i < n; i++) {} } }"#;
        let java_props_safe = r#"class C { void f() throws Exception { Properties p = new Properties(); FileInputStream fis = new FileInputStream("../common/config.properties"); p.load(fis); String s = p.getProperty("data"); int n = Integer.parseInt(s.trim()); if (n > 0 && n <= 50) { for (int i = 0; i < n; i++) {} } } }"#;
        let java_fis_path = r#"class C { void doGet(HttpServletRequest req) throws Exception { FileInputStream fis = new FileInputStream("/var/data/" + req.getParameter("f")); } }"#;
        assert!(rules("java", java_props_bad).contains(&RULE_RESOURCE_EXHAUSTION));
        assert!(!rules("java", java_props_safe).contains(&RULE_RESOURCE_EXHAUSTION));
        assert!(rules("java", java_fis_path).contains(&4));

        let cs_db_loop = r#"class C { void F(SqlCommand cmd) { using (SqlDataReader dr = cmd.ExecuteReader()) { string s = dr.GetString(1); int c = int.Parse(s.Trim()); for (int i = 0; i < c; i++) {} } } }"#;
        let cs_db_dbl = r#"class C { byte F(SqlCommand cmd) { using (SqlDataReader dr = cmd.ExecuteReader()) { double d = dr.GetDouble(1); return (byte)d; } } }"#;
        let java_rs_sqli = r#"class C { void doGet(HttpServletRequest req, Statement st) throws Exception { ResultSet rs = st.executeQuery("SELECT * FROM u WHERE id='" + req.getParameter("id") + "'"); } }"#;
        let java_rs_dbl_bad = r#"class C { byte f(Statement st) throws Exception { ResultSet rs = st.executeQuery("SELECT x FROM t"); double d = rs.getDouble(1); return (byte)d; } }"#;
        let java_rs_dbl_safe = r#"class C { byte f(Statement st) throws Exception { ResultSet rs = st.executeQuery("SELECT x FROM t"); double d = rs.getDouble(1); if (d >= Byte.MIN_VALUE && d <= Byte.MAX_VALUE) { return (byte)d; } return 0; } }"#;
        assert!(rules("csharp", cs_db_loop).contains(&RULE_RESOURCE_EXHAUSTION));
        assert!(rules("csharp", cs_db_dbl).contains(&RULE_INT_OVERFLOW));
        assert!(rules("java", java_rs_sqli).contains(&1));
        assert!(rules("java", java_rs_dbl_bad).contains(&RULE_INT_OVERFLOW));
        assert!(!rules("java", java_rs_dbl_safe).contains(&RULE_INT_OVERFLOW));
    }

    #[test]
    fn c_rand32_rand64_and_wide_string_provenance() {
        let r32_bad = "void f(void) { char data = (char)RAND32(); char r = data + 1; (void)r; }";
        let r32_safe = "void f(void) { char data = (char)RAND32(); if (data < CHAR_MAX) { char r = data + 1; (void)r; } }";
        let r64_bad =
            "void f(void) { int64_t data = (int64_t)RAND64(); int64_t r = data + 1; (void)r; }";
        let r64_safe = "void f(void) { int64_t data = (int64_t)RAND64(); if (data < LLONG_MAX) { int64_t r = data + 1; (void)r; } }";
        assert!(rules("c", r32_bad).contains(&RULE_INT_OVERFLOW));
        assert!(rules("c", r32_safe).is_empty());
        assert!(rules("c", r64_bad).contains(&RULE_INT_OVERFLOW));
        assert!(rules("c", r64_safe).is_empty());

        for (lit, exp, wide) in [
            (r#"L"ABC""#, "ABC", true),
            (r#"u"AB""#, "AB", true),
            (r#"U"AB""#, "AB", true),
            (r#"LR"(WIDE)""#, "WIDE", true),
            (r#"uR"d(W)d""#, "W", true),
            (r#"UR"(W)""#, "W", true),
            (r#"u8"NAR""#, "NAR", false),
            (r#"R"(RAW)""#, "RAW", false),
        ] {
            assert_eq!(
                parse_wide_or_raw_c_string_tagged(lit),
                Some((exp.into(), wide))
            );
        }

        let cwe135_bad = "#define WIDE_STRING L\"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA\"\nvoid f(void) { void *data = (void *)WIDE_STRING; size_t n = strlen((char *)data); void *dest = (void *)ALLOCA((n + 1) * sizeof(wchar_t)); (void)wcscpy(dest, data); }";
        let cwe135_narrow_wcslen = "void f(void) { void *data = (void *)\"AAAAAAAAAAAAAAAA\"; size_t n = wcslen((wchar_t *)data); (void)n; }";
        let cwe135_safe_narrow = "void f(void) { void *data = (void *)\"AAAAAAAAAAAAAAAA\"; size_t n = strlen((char *)data); void *dest = (void *)ALLOCA((n + 1) * sizeof(char)); (void)strcpy((char *)dest, (char *)data); }";
        assert!(rules("c", cwe135_bad).contains(&RULE_BUFFER_OVERFLOW));
        assert!(rules("c", cwe135_narrow_wcslen).contains(&RULE_OOB_READ));
        assert!(rules("c", cwe135_safe_narrow).is_empty());
    }

    #[test]
    fn polyglot_protocol_witness_and_generic_http_channels() {
        let has = |l, s, r| rules(l, s).contains(&r);

        // 1. Go protocol-witnessed dual-context (works for any unseen package `acme.Context`, zero framework names;
        //    plain `context.Context` without HTTP status/MIME/header witnesses stays clean!).
        let ctx_xss = r#"package p
func H(c *acme.Context) {
    q := c.PostForm("q")
    c.String(200, "<h1>" + q + "</h1>")
}"#;
        let ctx_json_safe = r#"package p
func H(c *acme.Context) {
    q := c.Query("q")
    c.JSON(200, q)
}"#;
        let ctx_txt_safe = r#"package p
func H(c *acme.Context) {
    q := c.Param("q")
    c.Data(200, "text/plain", q)
}"#;
        let ctx_redir = r#"package p
func H(c *acme.Context) {
    u := c.GetHeader("Next")
    c.Redirect(302, u)
}"#;
        let ctx_hdr = r#"package p
func H(c *acme.Context) {
    v := c.Query("v")
    c.Header("X-Trace", v)
}"#;
        let non_http_ctx = r#"package p
func Helper(ctx context.Context) {
    v := ctx.Value("k")
    log.Println(v)
}"#;
        assert!(has("go", ctx_xss, RULE_XSS));
        assert!(!has("go", ctx_json_safe, RULE_XSS));
        assert!(!has("go", ctx_txt_safe, RULE_XSS));
        assert!(has("go", ctx_redir, RULE_REDIRECT));
        assert!(has("go", ctx_hdr, RULE_HEADER));
        assert!(!has("go", non_http_ctx, RULE_XSS));

        // 2. Rust route-annotated generic extractors (`Multipart` + `Query<Params>`), zero crate brand names.
        let rs_mp = r#"#[router::post("/upload")]
pub async fn upload(mut payload: net_mp::Multipart) {
    let field = payload.try_next();
    let name = field.content_disposition().get_filename();
    std::fs::read_to_string(format!("/srv/uploads/{}", name));
}"#;
        let rs_q = r#"#[router::get("/q")]
pub async fn q(query: web::Query<Params>) {
    std::fs::read_to_string(query.path);
}"#;
        assert!(has("rust", rs_mp, 4));
        assert!(has("rust", rs_q, 4));

        // 3. PHP protocol-noun `Request` (bare or arbitrary namespace `\Acme\Http\Request`).
        let php_simple = r#"<?php
class RunController {
    public function __invoke(Request $request) {
        $cmd = $request->json('cmd');
        system("tool " . $cmd);
    }
}
?>"#;
        let php_ns = r#"<?php
class ExportController {
    public function __invoke(\Acme\Http\Request $request) {
        $name = $request->input('file');
        file_get_contents("/var/data/" . $name);
    }
}
?>"#;
        assert!(has("php", php_simple, RULE_CMDI));
        assert!(has("php", php_ns, 4));

        // 4. JS/TS paired `(req, res)` structural response channel.
        let js_xss = r#"async function f(req, res) {
    const q = req.query.q;
    res.status(200).send("<p>" + q + "</p>");
}"#;
        let js_json_safe = r#"async function f(req, res) {
    const q = req.query.q;
    res.status(200).json({ q });
}"#;
        let js_helper_safe = r#"function helper(res) {
    res.send("ok");
}"#;
        assert!(has("javascript", js_xss, RULE_XSS));
        assert!(!has("javascript", js_json_safe, RULE_XSS));
        assert!(!has("javascript", js_helper_safe, RULE_XSS));
    }
}
