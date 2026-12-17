//! HTML (`html`) CST static security analyzer.

use std::collections::HashSet;

use ironoak::{NodeRef, Tree};

use crate::iac::IacFinding;

use super::helpers::{
    FindingTarget, emit_finding, node_span, node_text, truncate_label, unquote_simple,
};

#[derive(Debug, Clone)]
struct HtmlAttr {
    name_lower: String,
    value: String,
    has_value: bool,
    byte_span: (usize, usize),
}

pub(super) fn analyze_html(tree: &Tree<'_>, source: &str, findings: &mut Vec<IacFinding>) {
    let mut stack: Vec<NodeRef<'_, '_>> = vec![tree.root()];
    while let Some(node) = stack.pop() {
        match node.kind() {
            "comment" | "doctype" => continue,
            "start_tag" | "optional_start_tag" | "void_element" | "self_closing_element" => {
                let (tag_name, attrs) = extract_html_tag_header(node);
                if !tag_name.is_empty() {
                    check_html_element(&tag_name, &attrs, node_span(node), source, findings);
                }
                continue;
            }
            "script_element" => {
                let (_, attrs) = extract_html_tag_header(node);
                check_html_element("script", &attrs, node_span(node), source, findings);
                for child in node.children() {
                    if child.kind() == "raw_text" {
                        check_html_script_body(child, source, findings);
                    }
                }
                continue;
            }
            "style_element" => {
                let (_, attrs) = extract_html_tag_header(node);
                check_html_element("style", &attrs, node_span(node), source, findings);
                continue;
            }
            _ => {}
        }
        let mut kids: Vec<_> = node.children().collect();
        kids.reverse();
        stack.extend(kids);
    }
}

fn extract_html_tag_header(node: NodeRef<'_, '_>) -> (String, Vec<HtmlAttr>) {
    let mut tag_name = String::new();
    let mut attrs = Vec::new();
    let mut stack: Vec<NodeRef<'_, '_>> = node.children().collect();
    stack.reverse();
    while let Some(cur) = stack.pop() {
        match cur.kind() {
            "tag_name" | "void_tag_name" | "optional_end_tag_name" if tag_name.is_empty() => {
                tag_name = node_text(cur).trim().to_ascii_lowercase();
            }
            "attribute" => {
                if let Some(attr) = extract_html_attribute(cur) {
                    attrs.push(attr);
                }
            }
            "raw_text" => {}
            _ => {
                let mut kids: Vec<_> = cur.children().collect();
                kids.reverse();
                stack.extend(kids);
            }
        }
    }
    (tag_name, attrs)
}

fn extract_html_attribute(node: NodeRef<'_, '_>) -> Option<HtmlAttr> {
    let mut name = String::new();
    let mut value = String::new();
    let mut has_value = false;
    for child in node.children() {
        match child.kind() {
            "attribute_name" | "attribute_name_token" => {
                name = node_text(child).trim().to_ascii_lowercase();
            }
            "attribute_value" | "attribute_value_token" => {
                value = unquote_simple(node_text(child));
                has_value = true;
            }
            _ => {}
        }
    }
    if name.is_empty() {
        None
    } else {
        Some(HtmlAttr {
            name_lower: name,
            value,
            has_value,
            byte_span: node_span(node),
        })
    }
}

fn get_html_attr<'a>(attrs: &'a [HtmlAttr], name: &str) -> Option<&'a HtmlAttr> {
    attrs.iter().find(|a| a.name_lower == name)
}

fn is_html_event_handler_attr(name_lower: &str) -> bool {
    matches!(
        name_lower,
        "onabort"
            | "onafterprint"
            | "onanimationend"
            | "onanimationiteration"
            | "onanimationstart"
            | "onauxclick"
            | "onbeforeinput"
            | "onbeforeprint"
            | "onbeforeunload"
            | "onblur"
            | "oncanplay"
            | "oncanplaythrough"
            | "onchange"
            | "onclick"
            | "onclose"
            | "oncontextmenu"
            | "oncopy"
            | "oncut"
            | "ondblclick"
            | "ondrag"
            | "ondragend"
            | "ondragenter"
            | "ondragleave"
            | "ondragover"
            | "ondragstart"
            | "ondrop"
            | "ondurationchange"
            | "onended"
            | "onerror"
            | "onfocus"
            | "onfocusin"
            | "onfocusout"
            | "onformdata"
            | "onhashchange"
            | "oninput"
            | "oninvalid"
            | "onkeydown"
            | "onkeypress"
            | "onkeyup"
            | "onload"
            | "onloadeddata"
            | "onloadedmetadata"
            | "onloadstart"
            | "onmessage"
            | "onmousedown"
            | "onmouseenter"
            | "onmouseleave"
            | "onmousemove"
            | "onmouseout"
            | "onmouseover"
            | "onmouseup"
            | "onoffline"
            | "ononline"
            | "onpagehide"
            | "onpageshow"
            | "onpaste"
            | "onpause"
            | "onplay"
            | "onplaying"
            | "onpointercancel"
            | "onpointerdown"
            | "onpointerenter"
            | "onpointerleave"
            | "onpointermove"
            | "onpointerout"
            | "onpointerover"
            | "onpointerup"
            | "onpopstate"
            | "onreset"
            | "onresize"
            | "onscroll"
            | "onsearch"
            | "onselect"
            | "onstorage"
            | "onsubmit"
            | "ontoggle"
            | "ontouchcancel"
            | "ontouchend"
            | "ontouchmove"
            | "ontouchstart"
            | "ontransitionend"
            | "onunload"
            | "onwaiting"
            | "onwheel"
    )
}

fn is_external_http_url(url: &str) -> bool {
    let lower = url.trim().to_ascii_lowercase();
    if !(lower.starts_with("http://") || lower.starts_with("https://") || lower.starts_with("//")) {
        return false;
    }
    !is_local_or_namespace_url(&lower)
}

fn is_cleartext_http_url(url: &str) -> bool {
    let lower = url.trim().to_ascii_lowercase();
    lower.starts_with("http://") && !is_local_or_namespace_url(&lower)
}

fn is_local_or_namespace_url(lower_url: &str) -> bool {
    let rest = lower_url
        .strip_prefix("http://")
        .or_else(|| lower_url.strip_prefix("https://"))
        .or_else(|| lower_url.strip_prefix("//"))
        .unwrap_or(lower_url);
    let host_part = rest.split(['/', '?', '#']).next().unwrap_or("");
    let host_no_port = if host_part.starts_with('[') {
        host_part
            .split(']')
            .next()
            .unwrap_or("")
            .trim_start_matches('[')
    } else {
        host_part.split(':').next().unwrap_or("")
    };
    matches!(host_no_port, "localhost" | "127.0.0.1" | "::1")
        || host_no_port == "www.w3.org"
        || host_no_port.starts_with("schemas.")
        || host_no_port == "xmlns.com"
}

fn check_html_element(
    tag: &str,
    attrs: &[HtmlAttr],
    tag_span: (usize, usize),
    source: &str,
    findings: &mut Vec<IacFinding>,
) {
    // 1. MAPLE-HTML-001: Inline event handlers & dangerous URL schemes (CWE-79)
    for attr in attrs {
        if is_html_event_handler_attr(&attr.name_lower) && !attr.value.trim().is_empty() {
            emit_finding(
                findings,
                "MAPLE-HTML-001",
                None,
                FindingTarget::new(
                    "html",
                    "html.attribute",
                    &format!("<{tag} {}>", attr.name_lower),
                    attr.byte_span,
                ),
                source,
                format!(
                    "Inline JavaScript event handler `{}` on `<{tag}>` creates an XSS attack surface.",
                    attr.name_lower
                ),
            );
        }

        if matches!(
            attr.name_lower.as_str(),
            "href" | "src" | "action" | "formaction" | "xlink:href" | "data" | "poster"
        ) {
            let normalized: String = attr
                .value
                .chars()
                .filter(|c| !c.is_ascii_control() && !c.is_ascii_whitespace())
                .map(|c| c.to_ascii_lowercase())
                .collect();
            if normalized.starts_with("javascript:")
                || normalized.starts_with("vbscript:")
                || normalized.starts_with("data:text/html")
            {
                emit_finding(
                    findings,
                    "MAPLE-HTML-001",
                    None,
                    FindingTarget::new(
                        "html",
                        "html.attribute",
                        &format!("<{tag} {}>", attr.name_lower),
                        attr.byte_span,
                    ),
                    source,
                    format!(
                        "Dangerous executable URI scheme in `<{tag} {}=\"{}\">` enables XSS.",
                        attr.name_lower,
                        truncate_label(&attr.value, 48)
                    ),
                );
            }
        }
    }

    // 2. MAPLE-HTML-002: Reverse tabnabbing on external target="_blank" links (CWE-1022)
    if matches!(tag, "a" | "area")
        && let Some(target_attr) = get_html_attr(attrs, "target")
        && target_attr.value.trim().eq_ignore_ascii_case("_blank")
        && let Some(href_attr) = get_html_attr(attrs, "href")
        && is_external_http_url(&href_attr.value)
    {
        let has_safe_rel = get_html_attr(attrs, "rel").is_some_and(|rel| {
            rel.value.split_ascii_whitespace().any(|tok| {
                tok.eq_ignore_ascii_case("noopener") || tok.eq_ignore_ascii_case("noreferrer")
            })
        });
        if !has_safe_rel {
            emit_finding(
                findings,
                "MAPLE-HTML-002",
                None,
                FindingTarget::new(
                    "html",
                    "html.element",
                    &format!("<{tag} target=\"_blank\">"),
                    tag_span,
                ),
                source,
                format!(
                    "External `<{tag} target=\"_blank\">` link to `{}` is missing `rel=\"noopener\"`.",
                    truncate_label(&href_attr.value, 64)
                ),
            );
        }
    }

    // 3. MAPLE-HTML-003: Missing Subresource Integrity (SRI) on external scripts/stylesheets (CWE-353)
    if tag == "script"
        && let Some(src_attr) = get_html_attr(attrs, "src")
        && is_external_http_url(&src_attr.value)
    {
        let has_integrity =
            get_html_attr(attrs, "integrity").is_some_and(|a| !a.value.trim().is_empty());
        if !has_integrity {
            emit_finding(
                findings,
                "MAPLE-HTML-003",
                None,
                FindingTarget::new("html", "html.element", "<script>", tag_span),
                source,
                format!(
                    "External `<script src=\"{}\">` is missing a Subresource Integrity (`integrity`) attribute.",
                    truncate_label(&src_attr.value, 64)
                ),
            );
        }
    }
    if tag == "link"
        && let Some(rel_attr) = get_html_attr(attrs, "rel")
        && rel_attr
            .value
            .split_ascii_whitespace()
            .any(|t| t.eq_ignore_ascii_case("stylesheet"))
        && let Some(href_attr) = get_html_attr(attrs, "href")
        && is_external_http_url(&href_attr.value)
    {
        let has_integrity =
            get_html_attr(attrs, "integrity").is_some_and(|a| !a.value.trim().is_empty());
        if !has_integrity {
            emit_finding(
                findings,
                "MAPLE-HTML-003",
                None,
                FindingTarget::new("html", "html.element", "<link>", tag_span),
                source,
                format!(
                    "External stylesheet `<link href=\"{}\">` is missing a Subresource Integrity (`integrity`) attribute.",
                    truncate_label(&href_attr.value, 64)
                ),
            );
        }
    }

    // 4. MAPLE-HTML-004: Cleartext HTTP transport (CWE-319)
    let cleartext_attr = match tag {
        "form" => get_html_attr(attrs, "action"),
        "script" | "iframe" => get_html_attr(attrs, "src"),
        "link" => {
            let is_non_resource_rel = get_html_attr(attrs, "rel").is_some_and(|rel| {
                rel.value.split_ascii_whitespace().all(|t| {
                    matches!(
                        t.to_ascii_lowercase().as_str(),
                        "canonical" | "alternate" | "author" | "license" | "help" | "prev" | "next"
                    )
                })
            });
            if is_non_resource_rel {
                None
            } else {
                get_html_attr(attrs, "href")
            }
        }
        _ => None,
    };
    if let Some(url_attr) = cleartext_attr
        && is_cleartext_http_url(&url_attr.value)
    {
        emit_finding(
            findings,
            "MAPLE-HTML-004",
            None,
            FindingTarget::new(
                "html",
                "html.attribute",
                &format!("<{tag} {}>", url_attr.name_lower),
                url_attr.byte_span,
            ),
            source,
            format!(
                "Cleartext HTTP URL `{}` used in `<{tag} {}>`.",
                truncate_label(&url_attr.value, 64),
                url_attr.name_lower
            ),
        );
    }

    // 5. MAPLE-HTML-005 & MAPLE-HTML-006 on `<meta>`
    if tag == "meta" {
        if let Some(http_equiv) = get_html_attr(attrs, "http-equiv") {
            let eq_lower = http_equiv.value.trim().to_ascii_lowercase();
            let content = get_html_attr(attrs, "content")
                .map(|a| a.value.as_str())
                .unwrap_or("");
            if eq_lower == "refresh"
                && let Some(target_url) = extract_meta_refresh_url(content)
            {
                let target_lower = target_url.to_ascii_lowercase();
                if target_lower.starts_with("http://")
                    || target_lower.starts_with("https://")
                    || target_lower.starts_with("//")
                    || target_lower.starts_with("javascript:")
                    || target_url.contains("{{")
                    || target_url.contains("${")
                    || target_url.contains("<%")
                {
                    emit_finding(
                        findings,
                        "MAPLE-HTML-005",
                        None,
                        FindingTarget::new(
                            "html",
                            "html.element",
                            "<meta http-equiv=\"refresh\">",
                            tag_span,
                        ),
                        source,
                        format!(
                            "Meta refresh redirects to external or dynamic URL `{}`.",
                            truncate_label(&target_url, 64)
                        ),
                    );
                }
            } else if eq_lower == "content-security-policy" {
                check_weak_csp(content, tag_span, source, findings);
            }
        }

        if let Some(name_attr) = get_html_attr(attrs, "name")
            && name_attr.value.trim().eq_ignore_ascii_case("referrer")
            && let Some(content_attr) = get_html_attr(attrs, "content")
            && content_attr.value.trim().eq_ignore_ascii_case("unsafe-url")
        {
            emit_finding(
                findings,
                "MAPLE-HTML-006",
                None,
                FindingTarget::new("html", "html.element", "<meta name=\"referrer\">", tag_span),
                source,
                "Referrer policy `unsafe-url` leaks full URLs and query parameters across origins."
                    .to_string(),
            );
        }
    }

    // 6. MAPLE-HTML-006: Insecure iframe sandbox & password autocomplete="on"
    if tag == "iframe"
        && let Some(sb_attr) = get_html_attr(attrs, "sandbox")
        && sb_attr.has_value
    {
        let tokens: HashSet<String> = sb_attr
            .value
            .split_ascii_whitespace()
            .map(|t| t.to_ascii_lowercase())
            .collect();
        if tokens.contains("allow-scripts") && tokens.contains("allow-same-origin") {
            emit_finding(
    findings,
    "MAPLE-HTML-006",
    None,
    FindingTarget::new("html", "html.attribute", "<iframe sandbox>", sb_attr.byte_span),
    source,
    "Iframe `sandbox` combines `allow-scripts` and `allow-same-origin`, allowing sandbox escape."
                    .to_string(),
);
        } else if tokens.contains("allow-top-navigation") {
            emit_finding(
    findings,
    "MAPLE-HTML-006",
    None,
    FindingTarget::new("html", "html.attribute", "<iframe sandbox>", sb_attr.byte_span),
    source,
    "Iframe `sandbox` permits unrestricted `allow-top-navigation` without user activation."
                    .to_string(),
);
        }
    }

    if tag == "input"
        && let Some(type_attr) = get_html_attr(attrs, "type")
        && type_attr.value.trim().eq_ignore_ascii_case("password")
        && let Some(ac_attr) = get_html_attr(attrs, "autocomplete")
        && ac_attr.value.trim().eq_ignore_ascii_case("on")
    {
        emit_finding(
            findings,
            "MAPLE-HTML-006",
            None,
            FindingTarget::new(
                "html",
                "html.attribute",
                "<input type=\"password\" autocomplete=\"on\">",
                ac_attr.byte_span,
            ),
            source,
            "Password input explicitly sets `autocomplete=\"on\"`.".to_string(),
        );
    }
}

fn extract_meta_refresh_url(content: &str) -> Option<String> {
    let lower = content.to_ascii_lowercase();
    let idx = lower.find("url=")?;
    let rest = content[idx + 4..].trim();
    let unquoted = unquote_simple(rest);
    if unquoted.is_empty() {
        None
    } else {
        Some(unquoted)
    }
}

fn check_weak_csp(
    content: &str,
    span: (usize, usize),
    source: &str,
    findings: &mut Vec<IacFinding>,
) {
    let lower = content.to_ascii_lowercase();
    if lower.contains("'unsafe-inline'") || lower.contains("'unsafe-eval'") {
        emit_finding(
            findings,
            "MAPLE-HTML-006",
            None,
            FindingTarget::new(
                "html",
                "html.element",
                "<meta http-equiv=\"Content-Security-Policy\">",
                span,
            ),
            source,
            "Content-Security-Policy permits `'unsafe-inline'` or `'unsafe-eval'`.".to_string(),
        );
        return;
    }
    for directive in lower.split(';') {
        let mut tokens = directive.split_ascii_whitespace();
        let Some(name) = tokens.next() else {
            continue;
        };
        if matches!(name, "script-src" | "default-src") && tokens.any(|tok| tok == "*") {
            emit_finding(
                findings,
                "MAPLE-HTML-006",
                None,
                FindingTarget::new(
                    "html",
                    "html.element",
                    "<meta http-equiv=\"Content-Security-Policy\">",
                    span,
                ),
                source,
                format!("Content-Security-Policy `{name}` allows wildcard `*` source."),
            );
            return;
        }
    }
}

fn check_html_script_body(raw_node: NodeRef<'_, '_>, source: &str, findings: &mut Vec<IacFinding>) {
    let raw_text = node_text(raw_node);
    if raw_text.trim().is_empty() {
        return;
    }
    let cleaned = strip_js_comments_preserve_len(raw_text);
    let base_offset = raw_node.byte_range().start;

    let has_dom_source = [
        "location.search",
        "location.hash",
        "URLSearchParams",
        "document.URL",
        "document.documentURI",
        "document.referrer",
        "window.name",
    ]
    .iter()
    .any(|src| cleaned.contains(src));

    // Check DOM write / eval sinks with non-literal argument.
    for (pat, label) in [
        ("document.write(", "document.write"),
        ("document.writeln(", "document.writeln"),
        ("eval(", "eval"),
    ] {
        if let Some(rel) = find_js_call_site(&cleaned, pat) {
            let arg = extract_paren_arg_preview(&cleaned[rel + pat.len()..]);
            if !is_pure_js_static_literal(arg) {
                emit_finding(
                    findings,
                    "MAPLE-HTML-001",
                    None,
                    FindingTarget::new(
                        "html",
                        "html.script",
                        label,
                        (base_offset + rel, base_offset + rel + pat.len()),
                    ),
                    source,
                    format!(
                        "Inline `<script>` invokes dangerous DOM/code execution sink `{label}(...)`."
                    ),
                );
            }
        }
    }

    // Check `.innerHTML =` / `.outerHTML =` assignments with non-literal RHS.
    for prop in [".innerHTML", ".outerHTML"] {
        let mut search_from = 0;
        while let Some(rel) = cleaned[search_from..].find(prop) {
            let pos = search_from + rel;
            let after = &cleaned[pos + prop.len()..];
            let trimmed = after.trim_start();
            let rhs_opt = trimmed
                .strip_prefix("+=")
                .or_else(|| trimmed.strip_prefix('=').filter(|r| !r.starts_with('=')));
            if let Some(rhs) = rhs_opt {
                let expr = rhs.split([';', '\n']).next().unwrap_or("").trim();
                if !is_pure_js_static_literal(expr) {
                    emit_finding(
                        findings,
                        "MAPLE-HTML-001",
                        None,
                        FindingTarget::new(
                            "html",
                            "html.script",
                            prop,
                            (base_offset + pos, base_offset + pos + prop.len()),
                        ),
                        source,
                        format!(
                            "Inline `<script>` assigns dynamic HTML to `{prop}`, creating a DOM XSS sink."
                        ),
                    );
                    break;
                }
            }
            search_from = pos + prop.len();
        }
    }

    // Check `location.href =` / `location.assign(` / `location.replace(` when DOM taint source is present.
    if has_dom_source {
        for pat in ["location.href", "window.location"] {
            if let Some(pos) = cleaned.find(pat) {
                let after = cleaned[pos + pat.len()..].trim_start();
                if after.starts_with('=') && !after.starts_with("==") {
                    emit_finding(
                        findings,
                        "MAPLE-HTML-001",
                        None,
                        FindingTarget::new(
                            "html",
                            "html.script",
                            pat,
                            (base_offset + pos, base_offset + pos + pat.len()),
                        ),
                        source,
                        format!(
                            "Inline `<script>` assigns untrusted DOM input to `{pat}` (DOM XSS / open redirect)."
                        ),
                    );
                    break;
                }
            }
        }
    }
}

/// Replaces JS `//` and `/* ... */` comments with spaces while keeping byte
/// offsets identical and ignoring comment markers inside string literals.
fn strip_js_comments_preserve_len(src: &str) -> String {
    let b = src.as_bytes();
    let mut out = b.to_vec();
    let len = b.len();
    let mut i = 0;
    while i < len {
        match b[i] {
            b'\'' | b'"' | b'`' => {
                let q = b[i];
                i += 1;
                while i < len {
                    if b[i] == b'\\' && i + 1 < len {
                        i += 2;
                        continue;
                    }
                    if b[i] == q {
                        i += 1;
                        break;
                    }
                    i += 1;
                }
            }
            b'/' if i + 1 < len && b[i + 1] == b'/' => {
                while i < len && b[i] != b'\n' && b[i] != b'\r' {
                    out[i] = b' ';
                    i += 1;
                }
            }
            b'/' if i + 1 < len && b[i + 1] == b'*' => {
                out[i] = b' ';
                out[i + 1] = b' ';
                i += 2;
                while i + 1 < len && !(b[i] == b'*' && b[i + 1] == b'/') {
                    if b[i] != b'\n' && b[i] != b'\r' {
                        out[i] = b' ';
                    }
                    i += 1;
                }
                if i + 1 < len {
                    out[i] = b' ';
                    out[i + 1] = b' ';
                    i += 2;
                }
            }
            _ => i += 1,
        }
    }
    String::from_utf8(out).unwrap_or_default()
}

fn find_js_call_site(src: &str, pat: &str) -> Option<usize> {
    let mut offset = 0;
    while let Some(rel) = src[offset..].find(pat) {
        let pos = offset + rel;
        let prev_ok = pos == 0
            || !src.as_bytes()[pos - 1].is_ascii_alphanumeric()
                && src.as_bytes()[pos - 1] != b'_'
                && src.as_bytes()[pos - 1] != b'$';
        if prev_ok {
            return Some(pos);
        }
        offset = pos + 1;
    }
    None
}

fn extract_paren_arg_preview(after_lparen: &str) -> &str {
    let mut depth = 1usize;
    let bytes = after_lparen.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        match bytes[i] {
            b'\'' | b'"' | b'`' => {
                let q = bytes[i];
                i += 1;
                while i < bytes.len() {
                    if bytes[i] == b'\\' && i + 1 < bytes.len() {
                        i += 2;
                        continue;
                    }
                    if bytes[i] == q {
                        i += 1;
                        break;
                    }
                    i += 1;
                }
            }
            b'(' => {
                depth += 1;
                i += 1;
            }
            b')' => {
                depth -= 1;
                if depth == 0 {
                    return after_lparen[..i].trim();
                }
                i += 1;
            }
            _ => i += 1,
        }
    }
    after_lparen.trim()
}

fn is_pure_js_static_literal(expr: &str) -> bool {
    let t = expr.trim();
    if t.is_empty() {
        return true;
    }
    if t.len() >= 2
        && ((t.starts_with('"') && t.ends_with('"')) || (t.starts_with('\'') && t.ends_with('\'')))
    {
        let q = t.as_bytes()[0];
        let inner = &t.as_bytes()[1..t.len() - 1];
        let mut i = 0;
        while i < inner.len() {
            if inner[i] == b'\\' {
                i += 2;
                continue;
            }
            if inner[i] == q {
                // Multiple strings joined by `+` or similar -> not a single static literal.
                return false;
            }
            i += 1;
        }
        return true;
    }
    t.len() >= 2 && t.starts_with('`') && t.ends_with('`') && !t.contains("${")
}
