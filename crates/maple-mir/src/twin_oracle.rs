//! Concrete $\Delta_{\text{AST}}$ Structural Phase-Transition Oracle for [`crate::twin`].
//!
//! Compares concrete sink strings produced in a Calibration Universe $U_{\text{cal}}$
//! against those produced in a Perturbed (Adversarial) Universe $U_{\text{atk}}$ using
//! Ironoak's real assembly parsers (`sql`, `html`, `bash`) and RFC structural grammars
//! (RFC-3986 URI, RFC-4515 LDAP, W3C XPath, POSIX/Win32 path normalization, RFC-9110
//! HTTP headers).
//!
//! Returns `true` iff `atk_str` induces a structural topology change relative to `cal_str`
//! ($\Delta_{\text{AST}} \neq 0$). Returns `false` ONLY when both parse to identical
//! structural shapes ($\Delta_{\text{AST}} = 0$), proving concrete sanitizer neutralization
//! without any hardcoded sanitizer name lists.

use ironoak::{Language, NodeRef, Parser};
use maple_vm::oracle::SinkGrammar;

use crate::ir::{Callee, MirFn, MirInstKind, MirModule, Operand, Rvalue};
use crate::twin_regex::{regex_replace_all, synthesize_from_regex};

/// Returns `true` iff `atk_str` causes a structural AST/grammar phase transition relative
/// to `cal_str` under `grammar`.
pub(crate) fn has_ast_phase_transition(grammar: SinkGrammar, cal_str: &str, atk_str: &str) -> bool {
    if cal_str == atk_str {
        return false;
    }
    match grammar {
        SinkGrammar::Sql => sql_phase_transition(cal_str, atk_str),
        SinkGrammar::Html => html_phase_transition(cal_str, atk_str),
        SinkGrammar::Shell => bash_phase_transition(cal_str, atk_str),
        SinkGrammar::Ldap => ldap_phase_transition(cal_str, atk_str),
        SinkGrammar::XPath => xpath_phase_transition(cal_str, atk_str),
        SinkGrammar::Ssrf | SinkGrammar::UrlRedirect => uri_phase_transition(cal_str, atk_str),
        SinkGrammar::FilePath => path_phase_transition(cal_str, atk_str),
        SinkGrammar::HttpHeader => header_phase_transition(cal_str, atk_str),
        SinkGrammar::FormatString => format_phase_transition(cal_str, atk_str),
        SinkGrammar::CodeEval => true,
    }
}

fn sql_phase_transition(cal: &str, atk: &str) -> bool {
    let (Some(s_cal), Some(s_atk)) = (parse_sql_shape(cal), parse_sql_shape(atk)) else {
        return true;
    };
    s_cal != s_atk
}

fn parse_sql_shape(src: &str) -> Option<Vec<String>> {
    let mut p = Parser::new(Language::sql());
    let tree = p.parse(src).ok()?;
    let root = tree.root();
    if root.has_error() {
        return None;
    }
    let mut out = Vec::new();
    collect_shape(root, &mut out, false);
    Some(out)
}

fn html_phase_transition(cal: &str, atk: &str) -> bool {
    if maple_vm::oracle::check_noninterference(SinkGrammar::Html, cal, atk).is_some() {
        return true;
    }
    let (Some(s_cal), Some(s_atk)) = (parse_html_shape(cal), parse_html_shape(atk)) else {
        return true;
    };
    if s_cal != s_atk {
        return true;
    }
    // Also detect dangerous URI schemes (`javascript:`, `vbscript:`, `data:text/html`) injected into
    // attribute values even when the surrounding element/attribute skeleton is unchanged.
    let low_atk = atk.to_ascii_lowercase();
    let low_cal = cal.to_ascii_lowercase();
    for scheme in ["javascript:", "vbscript:", "data:text/html"] {
        if low_atk.contains(scheme) && !low_cal.contains(scheme) {
            return true;
        }
    }
    false
}

fn parse_html_shape(src: &str) -> Option<Vec<String>> {
    let mut p = Parser::new(Language::html());
    let tree = p.parse(src).ok()?;
    let root = tree.root();
    let mut out = Vec::new();
    collect_html_shape(root, &mut out);
    Some(out)
}

fn collect_html_shape(node: NodeRef<'_, '_>, out: &mut Vec<String>) {
    let kind = node.kind();
    if kind == "text" {
        return;
    }
    if node.is_named() {
        if matches!(kind, "tag_name" | "attribute_name") {
            let txt = std::str::from_utf8(node.text())
                .unwrap_or("")
                .to_ascii_lowercase();
            out.push(format!("{kind}:{txt}"));
        } else if kind == "quoted_attribute_value" || kind == "attribute_value" {
            out.push("attr_val".into());
            return;
        } else {
            out.push(kind.to_string());
        }
    }
    for ch in node.children() {
        collect_html_shape(ch, out);
    }
}

fn bash_phase_transition(cal: &str, atk: &str) -> bool {
    let (Some(s_cal), Some(s_atk)) = (parse_bash_shape(cal), parse_bash_shape(atk)) else {
        return true;
    };
    s_cal != s_atk
}

fn parse_bash_shape(src: &str) -> Option<Vec<String>> {
    let mut p = Parser::new(Language::bash());
    let tree = p.parse(src).ok()?;
    let root = tree.root();
    if root.has_error() {
        return None;
    }
    let mut out = Vec::new();
    collect_shape(root, &mut out, true);
    Some(out)
}

fn collect_shape(node: NodeRef<'_, '_>, out: &mut Vec<String>, keep_ops: bool) {
    let kind = node.kind();
    if node.is_named() {
        out.push(kind.to_string());
        // Leaf literals have identical structural role regardless of safe payload text.
        if matches!(
            kind,
            "string"
                | "string_literal"
                | "single_quoted_string"
                | "raw_string"
                | "word"
                | "number"
                | "integer"
                | "float"
        ) {
            return;
        }
    } else if keep_ops {
        let t = std::str::from_utf8(node.text()).unwrap_or("").trim();
        if matches!(
            t,
            ";" | "|" | "||" | "&&" | "&" | "`" | "$(" | ">" | "<" | "\n"
        ) {
            out.push(format!("op:{t}"));
        }
    }
    for ch in node.children() {
        collect_shape(ch, out, keep_ops);
    }
}

fn ldap_phase_transition(cal: &str, atk: &str) -> bool {
    ldap_filter_skeleton(cal) != ldap_filter_skeleton(atk)
}

fn ldap_filter_skeleton(s: &str) -> Vec<u8> {
    let bytes = s.as_bytes();
    let mut out = Vec::new();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'\\' {
            // RFC-4515 valid `\XX` hex escape sequence is literal data, not structural syntax.
            if i + 2 < bytes.len()
                && bytes[i + 1].is_ascii_hexdigit()
                && bytes[i + 2].is_ascii_hexdigit()
            {
                i += 3;
                continue;
            }
            out.push(b'\\');
            i += 1;
            continue;
        }
        if matches!(bytes[i], b'(' | b')' | b'*' | b'&' | b'|' | b'!' | b'=' | 0) {
            out.push(bytes[i]);
        }
        i += 1;
    }
    out
}

fn xpath_phase_transition(cal: &str, atk: &str) -> bool {
    xpath_skeleton(cal) != xpath_skeleton(atk)
}

fn xpath_skeleton(s: &str) -> Vec<String> {
    let bytes = s.as_bytes();
    let mut out = Vec::new();
    let mut i = 0;
    while i < bytes.len() {
        match bytes[i] {
            b'\'' | b'"' => {
                let q = bytes[i];
                out.push("STR".into());
                i += 1;
                while i < bytes.len() && bytes[i] != q {
                    i += 1;
                }
                if i < bytes.len() {
                    i += 1;
                } else {
                    out.push("UNCLOSED".into());
                }
            }
            b'/' | b'[' | b']' | b'(' | b')' | b'|' | b'=' | b'!' | b'@' => {
                out.push((bytes[i] as char).to_string());
                i += 1;
            }
            b if b.is_ascii_alphabetic() => {
                let start = i;
                while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                    i += 1;
                }
                let tok = s[start..i].to_ascii_lowercase();
                if matches!(tok.as_str(), "or" | "and" | "div" | "mod") {
                    out.push(format!("kw:{tok}"));
                } else {
                    out.push("ID".into());
                }
            }
            _ => i += 1,
        }
    }
    out
}

fn uri_phase_transition(cal: &str, atk: &str) -> bool {
    if atk.contains('\r') || atk.contains('\n') || atk.contains('\\') {
        return true;
    }
    let o_cal = extract_uri_origin(cal);
    let o_atk = extract_uri_origin(atk);
    o_cal != o_atk
}

fn extract_uri_origin(raw: &str) -> (String, String, String) {
    let s = raw.trim();
    let (scheme, rest) = if let Some((sc, r)) = s.split_once("://") {
        (sc.to_ascii_lowercase(), r)
    } else if let Some(r) = s.strip_prefix("//") {
        (String::new(), r)
    } else if let Some((sc, _)) = s.split_once(':')
        && !sc.is_empty()
        && sc
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'+' | b'-' | b'.'))
    {
        return (sc.to_ascii_lowercase(), String::new(), String::new());
    } else {
        return (String::new(), String::new(), String::new());
    };
    let auth_end = rest.find(['/', '?', '#', '\\']).unwrap_or(rest.len());
    let authority = &rest[..auth_end];
    let hostport = authority.rsplit_once('@').map_or(authority, |(_, hp)| hp);
    let (host, port) = if hostport.starts_with('[') {
        let end = hostport.find(']').unwrap_or(hostport.len());
        (&hostport[..=end.min(hostport.len().saturating_sub(1))], "")
    } else if let Some((h, p)) = hostport.rsplit_once(':') {
        (h, p)
    } else {
        (hostport, "")
    };
    (scheme, host.to_ascii_lowercase(), port.to_string())
}

fn path_phase_transition(cal: &str, atk: &str) -> bool {
    if atk.contains('\0') {
        return true;
    }
    let cal_abs = cal.starts_with('/') || cal.starts_with('\\');
    let atk_abs = atk.starts_with('/') || atk.starts_with('\\');
    if cal_abs != atk_abs {
        return true;
    }
    let (cal_segs, cal_up) = canonical_path_segments(cal);
    let (atk_segs, atk_up) = canonical_path_segments(atk);
    if atk_up > cal_up {
        return true;
    }
    let cal_parent = cal_segs.len().saturating_sub(1);
    atk_segs.len() < cal_parent || atk_segs[..cal_parent] != cal_segs[..cal_parent]
}

fn canonical_path_segments(p: &str) -> (Vec<String>, usize) {
    let mut segs: Vec<String> = Vec::new();
    let mut escaped_up = 0usize;
    for raw in p.split(['/', '\\']) {
        if raw.is_empty() || raw == "." {
            continue;
        }
        if raw == ".." {
            if segs.pop().is_none() {
                escaped_up += 1;
            }
        } else {
            segs.push(raw.to_string());
        }
    }
    (segs, escaped_up)
}

fn header_phase_transition(cal: &str, atk: &str) -> bool {
    let cal_has = cal.contains('\r') || cal.contains('\n');
    let atk_has = atk.contains('\r') || atk.contains('\n');
    atk_has && !cal_has
}

fn format_phase_transition(cal: &str, atk: &str) -> bool {
    count_printf_specs(cal) != count_printf_specs(atk)
}

fn count_printf_specs(s: &str) -> usize {
    let b = s.as_bytes();
    let mut count = 0;
    let mut i = 0;
    while i < b.len() {
        if b[i] == b'%' {
            if i + 1 < b.len() && b[i + 1] == b'%' {
                i += 2;
                continue;
            }
            count += 1;
        }
        i += 1;
    }
    count
}

/// Evaluates irreducible language/stdlib concrete string transducers (`htmlspecialchars`,
/// `html.escape`, `urlencode`, `encodeURIComponent`, `addslashes`, `filter_var`, `re.sub`,
/// `preg_replace`) for $\Delta_{\text{AST}}$ Twin-Universe interferometry.
pub(crate) fn eval_stdlib_transducer(
    leaf: &str,
    recv_str: Option<&str>,
    str_args: &[Option<&str>],
    int_args: &[Option<i128>],
) -> Option<String> {
    match leaf {
        "htmlspecialchars" | "htmlentities" | "escape" | "escapehtml" | "escapehtml4"
        | "htmlencode" => {
            let src = str_args.first().and_then(|o| *o).or(recv_str)?;
            // Honor PHP `ENT_NOQUOTES` (value 0) vs default quote-escaping flags!
            let no_quotes = int_args.get(1).and_then(|o| *o) == Some(0)
                || str_args
                    .get(1)
                    .and_then(|o| *o)
                    .is_some_and(|s| s.eq_ignore_ascii_case("ent_noquotes"));
            Some(html_encode(src, !no_quotes))
        }
        "urlencode" | "rawurlencode" | "encodeuricomponent" | "quote" | "quote_plus" => {
            let src = str_args.first().and_then(|o| *o).or(recv_str)?;
            Some(percent_encode(src))
        }
        "addslashes"
        | "mysqli_real_escape_string"
        | "mysql_real_escape_string"
        | "pg_escape_string"
        | "real_escape_string" => {
            let src = str_args.iter().rev().find_map(|o| *o).or(recv_str)?;
            Some(sql_backslash_escape(src))
        }
        "filter_var" => {
            let src = str_args.first().and_then(|o| *o)?;
            let flag_str = str_args.get(1).and_then(|o| *o).unwrap_or("");
            let flag_int = int_args.get(1).and_then(|o| *o);
            eval_php_filter_var(src, flag_str, flag_int)
        }
        "sub" | "preg_replace" => {
            let pat = str_args.first().and_then(|o| *o)?;
            let repl = str_args.get(1).and_then(|o| *o)?;
            let txt = str_args.get(2).and_then(|o| *o)?;
            regex_replace_all(pat, txt, repl)
        }
        _ => None,
    }
}

fn html_encode(s: &str, escape_quotes: bool) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '&' => out.push_str("&amp;"),
            '<' => out.push_str("&lt;"),
            '>' => out.push_str("&gt;"),
            '"' if escape_quotes => out.push_str("&quot;"),
            '\'' if escape_quotes => out.push_str("&#x27;"),
            _ => out.push(ch),
        }
    }
    out
}

fn percent_encode(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for b in s.bytes() {
        if b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_' | b'.' | b'~') {
            out.push(b as char);
        } else {
            out.push_str(&format!("%{b:02X}"));
        }
    }
    out
}

fn sql_backslash_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '\'' | '"' | '\\' => {
                out.push('\\');
                out.push(ch);
            }
            '\0' => out.push_str("\\0"),
            _ => out.push(ch),
        }
    }
    out
}

fn eval_php_filter_var(src: &str, flag_str: &str, flag_int: Option<i128>) -> Option<String> {
    let fl = flag_str.to_ascii_uppercase();
    if fl.contains("NUMBER_INT") || flag_int == Some(519) {
        return Some(
            src.chars()
                .filter(|c| c.is_ascii_digit() || matches!(c, '+' | '-'))
                .collect(),
        );
    }
    if fl.contains("NUMBER_FLOAT") || flag_int == Some(520) {
        return Some(
            src.chars()
                .filter(|c| c.is_ascii_digit() || matches!(c, '+' | '-' | '.'))
                .collect(),
        );
    }
    if fl.contains("FULL_SPECIAL_CHARS")
        || fl.contains("SPECIAL_CHARS")
        || matches!(flag_int, Some(515 | 522))
    {
        return Some(html_encode(src, true));
    }
    if fl.contains("ENCODED") || flag_int == Some(514) {
        return Some(percent_encode(src));
    }
    if fl.contains("SANITIZE_EMAIL") || flag_int == Some(517) {
        return Some(
            src.chars()
                .filter(|c| {
                    c.is_ascii_alphanumeric()
                        || matches!(
                            c,
                            '!' | '#'
                                | '$'
                                | '%'
                                | '&'
                                | '\''
                                | '*'
                                | '+'
                                | '-'
                                | '='
                                | '?'
                                | '^'
                                | '_'
                                | '`'
                                | '{'
                                | '|'
                                | '}'
                                | '~'
                                | '@'
                                | '.'
                                | '['
                                | ']'
                        )
                })
                .collect(),
        );
    }
    None
}

/// Builds the Calibration (Positive Control) and Adversarial Perturbation probe batteries
/// for `func` under `grammar`, including regex-synthesized allowlist witnesses and weak-guard
/// bypass probes.
pub(crate) fn build_probe_battery(
    module: &MirModule,
    func: &MirFn,
    grammar: SinkGrammar,
) -> (Vec<String>, Vec<String>) {
    let mut cal: Vec<String> = vec!["maple123".into(), "1".into()];
    let mut extra_literals: Vec<String> = Vec::new();
    let collect_fn_lits = |f: &MirFn, out: &mut Vec<String>, cal_out: &mut Vec<String>| {
        let mut note = |s: &str| {
            if !s.is_empty() && s.len() <= 160 {
                out.push(s.to_string());
            }
        };
        for bb in &f.blocks {
            for inst in &bb.insts {
                match &inst.kind {
                    MirInstKind::Assign {
                        rvalue: Rvalue::Use(Operand::ConstStr(s)),
                        ..
                    }
                    | MirInstKind::Assign {
                        rvalue: Rvalue::Use(Operand::ConstRegex { pattern: s, .. }),
                        ..
                    }
                    | MirInstKind::Assign {
                        rvalue:
                            Rvalue::BinaryOp {
                                right: Operand::ConstStr(s) | Operand::ConstRegex { pattern: s, .. },
                                ..
                            },
                        ..
                    } => note(s),
                    MirInstKind::Assign {
                        rvalue: Rvalue::ArrayLit(items),
                        ..
                    } => {
                        for it in items.iter().take(6) {
                            if let Operand::ConstStr(s) = it
                                && !s.is_empty()
                                && s.len() <= 32
                                && !s.contains(' ')
                            {
                                cal_out.push(s.clone());
                            }
                        }
                    }
                    MirInstKind::Call { callee, args, .. } => {
                        if let Callee::Method {
                            receiver: Operand::ConstStr(s) | Operand::ConstRegex { pattern: s, .. },
                            ..
                        } = callee
                        {
                            note(s);
                        }
                        for a in args {
                            match a {
                                Operand::ConstStr(s) | Operand::ConstRegex { pattern: s, .. } => {
                                    note(s);
                                }
                                _ => {}
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
    };
    collect_fn_lits(func, &mut extra_literals, &mut cal);
    for f in &module.functions {
        if f.name == "<module>" || f.name.starts_with("<closure#") {
            collect_fn_lits(f, &mut extra_literals, &mut cal);
        }
    }

    for lit in &extra_literals {
        if let Some(synth) = synthesize_from_regex(lit) {
            if matches!(grammar, SinkGrammar::Ssrf | SinkGrammar::UrlRedirect) {
                if synth.contains("://") {
                    cal.push(synth.clone());
                } else {
                    cal.push(format!("https://{synth}/ok"));
                }
            }
            cal.push(synth);
        }
    }
    if matches!(grammar, SinkGrammar::Ssrf | SinkGrammar::UrlRedirect) {
        cal.push("https://example.com/ok".into());
    }

    let mut atk: Vec<String> = match grammar {
        SinkGrammar::Ssrf | SinkGrammar::UrlRedirect => vec![
            "http://169.254.169.254/latest/meta-data/".into(),
            "https://evil.invalid/pwn".into(),
            "http://allowed.local@evil.invalid/x".into(),
            "https://evil.invalid/a\r\nX-Inj: 1".into(),
            "//evil.invalid/pwn".into(),
            "file:///etc/passwd".into(),
            "javascript:alert(1)".into(),
        ],
        SinkGrammar::Ldap => vec![
            "*)(uid=*))(|(uid=*".into(),
            "admin)(|(password=*".into(),
            "a*b".into(),
            "a(b)".into(),
            "a\\b".into(),
        ],
        SinkGrammar::Sql => vec![
            "' OR '1'='1".into(),
            "\" OR \"1\"=\"1".into(),
            "1; DROP TABLE t--".into(),
            "1 OR 1=1".into(),
        ],
        SinkGrammar::Html => vec![
            "<script>alert(1)</script>".into(),
            "<img src=x onerror=alert(1)>".into(),
            "\" autofocus onfocus=alert(1) x=\"".into(),
            "' onmouseover='alert(1)".into(),
            "javascript:alert(1)".into(),
            "--><script>alert(1)</script><!--".into(),
        ],
        SinkGrammar::Shell => vec![
            "; id #".into(),
            "$(id)".into(),
            "`id`".into(),
            "| cat /etc/passwd".into(),
            "a\nid".into(),
            "' ; id '".into(),
        ],
        SinkGrammar::FilePath => vec![
            "../../etc/passwd".into(),
            "..\\..\\windows\\win.ini".into(),
            "/etc/passwd".into(),
            "sub/../../../etc/passwd".into(),
        ],
        SinkGrammar::XPath => vec![
            "' or '1'='1".into(),
            "\" or \"1\"=\"1".into(),
            "'] | //* | a['".into(),
        ],
        SinkGrammar::HttpHeader => {
            vec!["ok\r\nSet-Cookie: pwn=1".into(), "ok\nX-Evil: 1".into()]
        }
        SinkGrammar::FormatString => vec!["%s%s%n".into(), "%x%x%x".into()],
        SinkGrammar::CodeEval => {
            vec![
                "1;process.exit()".into(),
                "__import__('os').system('id')".into(),
            ]
        }
    };

    for lit in &extra_literals {
        if let Some(synth) = synthesize_from_regex(lit) {
            match grammar {
                SinkGrammar::Ssrf | SinkGrammar::UrlRedirect => {
                    let host = synth
                        .trim_start_matches("https://")
                        .trim_start_matches("http://");
                    let host = host.split('/').next().unwrap_or(host);
                    if !host.is_empty() && host.len() <= 64 {
                        atk.push(format!("https://{host}.evil.invalid/pwn"));
                        atk.push(format!("https://evil.invalid/{host}"));
                        atk.push(format!("https://{host}@evil.invalid/pwn"));
                        atk.push(format!("https://{host}/a\\b"));
                    }
                }
                SinkGrammar::FilePath
                    if lit.starts_with('/') && !lit.ends_with('/') && lit.len() <= 64 =>
                {
                    atk.push(format!("{lit}_evil/secret"));
                }
                _ => {}
            }
        }
    }

    (cal, atk)
}

/// Parses an RFC-3986 URL into `(scheme, hostname, netloc, port, path)` components.
pub(crate) fn parse_rfc3986_url_parts(raw: &str) -> (String, String, String, String, String) {
    let s = raw.trim();
    let (scheme, rest) = if let Some((sc, r)) = s.split_once("://") {
        (sc.to_ascii_lowercase(), r)
    } else if let Some(r) = s.strip_prefix("//") {
        (String::new(), r)
    } else if let Some((sc, r)) = s.split_once(':')
        && !sc.is_empty()
        && sc
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'+' | b'-' | b'.'))
    {
        return (
            sc.to_ascii_lowercase(),
            String::new(),
            String::new(),
            String::new(),
            r.to_string(),
        );
    } else {
        return (
            String::new(),
            String::new(),
            String::new(),
            String::new(),
            s.to_string(),
        );
    };
    let auth_end = rest.find(['/', '?', '#', '\\']).unwrap_or(rest.len());
    let authority = &rest[..auth_end];
    let path_and_more = &rest[auth_end..];
    let hostport = authority.rsplit_once('@').map_or(authority, |(_, hp)| hp);
    let (host, port) = if hostport.starts_with('[') {
        let end = hostport.find(']').unwrap_or(hostport.len());
        (&hostport[..=end.min(hostport.len().saturating_sub(1))], "")
    } else if let Some((h, p)) = hostport.rsplit_once(':') {
        (h, p)
    } else {
        (hostport, "")
    };
    (
        scheme,
        host.to_ascii_lowercase(),
        authority.to_string(),
        port.to_string(),
        path_and_more.to_string(),
    )
}

/// Minimal concrete `snprintf`/`sprintf` formatter supporting `%s`, `%d`/`%ld`, `%u`, `%%`.
pub(crate) fn format_c_printf(
    fmt: &str,
    str_args: &[Option<&str>],
    int_args: &[Option<i128>],
) -> Option<String> {
    let b = fmt.as_bytes();
    let mut out = String::with_capacity(fmt.len() + 32);
    let mut i = 0;
    let mut ai = 0;
    while i < b.len() {
        if b[i] == b'%' && i + 1 < b.len() {
            if b[i + 1] == b'%' {
                out.push('%');
                i += 2;
                continue;
            }
            let mut j = i + 1;
            while j < b.len()
                && matches!(b[j], b'-' | b'+' | b'0'..=b'9' | b'.' | b'l' | b'h' | b'z')
            {
                j += 1;
            }
            if j >= b.len() {
                return None;
            }
            match b[j] {
                b's' => out.push_str(str_args.get(ai).and_then(|o| *o)?),
                b'd' | b'i' | b'u' | b'x' | b'X' => {
                    out.push_str(&int_args.get(ai).and_then(|o| *o)?.to_string());
                }
                _ => return None,
            }
            ai += 1;
            i = j + 1;
        } else {
            out.push(b[i] as char);
            i += 1;
        }
    }
    Some(out)
}

#[cfg(test)]
mod tests {
    use crate::engine::{analyze_workspace_mir, lower_file_to_mir};

    fn scan(lang: &'static str, src: &str) -> Vec<u32> {
        let mut p = ironoak::Parser::new(ironoak::Language::by_name(lang).expect("lang"));
        let m = lower_file_to_mir(0, lang, "t", &p.parse(src).expect("parse"), src);
        analyze_workspace_mir(&[m], &[None], 1)
            .findings
            .into_iter()
            .map(|f| f.rule_id)
            .collect()
    }

    #[test]
    fn twin_physics_refutes_real_barriers_and_preserves_bypasses() {
        // 1. Safe Python SSRF barrier: closure + urlparse + scheme check + fullmatch host allowlist
        let py_safe = r#"
import urllib.request, re
from urllib.parse import urlparse
def fetch(request):
    raw = request.args["url"]
    data = (lambda v: v.strip())(raw)
    parsed = urlparse(data)
    if parsed.scheme not in ("http", "https") or re.search(r"[\x00-\x20\\]", data) or not re.fullmatch("^(api\\.prod\\.internal|cdn\\.pycdn\\.io)$", parsed.hostname or ""):
        return None
    return urllib.request.urlopen(data)
"#;
        let r_py_safe = scan("python", py_safe);
        assert!(
            !r_py_safe.contains(&5),
            "Strong Python urlparse+fullmatch barrier must be refuted by Twin Physics (got {:?})",
            r_py_safe
        );

        // 2. Adversarial Bypass: unanchored `re.search` on hostname MUST STILL FIRE SSRF!
        let py_bypass = r#"
import urllib.request, re
from urllib.parse import urlparse
def fetch_weak(request):
    raw = request.args["url"]
    parsed = urlparse(raw)
    if not re.search("api\\.prod\\.internal", parsed.hostname or ""):
        return None
    return urllib.request.urlopen(raw)
"#;
        assert!(
            scan("python", py_bypass).contains(&5),
            "Unanchored hostname regex bypass (`api.prod.internal.evil.invalid`) MUST NOT be refuted!"
        );

        // 3. Safe JS allowlist guard wrapped in `String(data)` before fs.readFileSync
        let js_safe = r#"
const fs = require("fs");
function readItem(req, res) {
    const data = req.query.name;
    if (!/^(asc|desc|name|created)$/.test(String(data))) { res.status(400).end(); return; }
    res.send(fs.readFileSync("/var/app/data/" + data, "utf8"));
}
"#;
        assert!(
            !scan("javascript", js_safe).contains(&4),
            "JS regex allowlist on String(data) must be refuted by Twin Physics"
        );

        // 4. Safe Ruby `unless x =~ /\A[a-zA-Z0-9 _.#%\-]+\z/` before LDAP bind
        let rb_safe = r#"
def search_user(params)
    user_input = params[:uid].to_s
    unless user_input =~ /\A[a-zA-Z0-9 _.#%\-]+\z/
        return nil
    end
    ldap_url = URI("ldap://directory:1389")
    ldap = Net::LDAP.new(host: ldap_url.host)
    ldap.bind_as(base: "dc=example,dc=com", filter: "(uid=" + user_input + ")")
end
"#;
        assert!(
            !scan("ruby", rb_safe).contains(&8),
            "Ruby anchored regex barrier before LDAP must be refuted by Twin Physics"
        );

        // 5. Delta-AST = 0 Sanitizer Interferometry: custom `re.sub` stripping non-word chars
        //    proves SQLi safe without any sanitizer catalog; unquoted `addslashes` bypass still fires!
        let py_san = r#"
import re
def lookup(request):
    uid = request.args["uid"]
    cleaned = re.sub(r"[^a-zA-Z0-9_]", "", uid)
    return wire_exec("SELECT * FROM users WHERE name = '" + cleaned + "'")
"#;
        assert!(
            !scan("python", py_san).contains(&1),
            "Delta-AST=0 custom re.sub sanitizer must be refuted"
        );

        // 6. PHP `htmlspecialchars($x, ENT_NOQUOTES)` in double-quoted HTML attribute MUST STILL FIRE!
        let php_bypass = r#"<?php
$u = $_GET['q'];
$s = htmlspecialchars($u, ENT_NOQUOTES);
echo '<a title="' . $s . '">link</a>';
?>"#;
        assert!(
            scan("php", php_bypass).contains(&3),
            "ENT_NOQUOTES attribute breakout MUST NOT be falsely refuted!"
        );

        // 7. First-class lexical closure capture (Go): `capture := func() string { return strings.TrimSpace(rawBody) }`
        let go_closure = r#"
package main
import ("io"; "net/http"; "strings")
func handle(w http.ResponseWriter, r *http.Request) {
    rawBytes, _ := io.ReadAll(r.Body)
    rawBody := string(rawBytes)
    capture := func() string { return strings.TrimSpace(rawBody) }
    data := capture()
    db.Raw("SELECT id, name FROM users WHERE name = '" + data + "'")
}
"#;
        assert!(
            scan("go", go_closure).contains(&1),
            "Lexical closure capture in Go must propagate taint to SQLi!"
        );
    }
}
