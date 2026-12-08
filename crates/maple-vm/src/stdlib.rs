//! Universal Polyglot Operational Semantics for Core Language Standard Libraries.
//!
//! Instead of abstract sanitizer bitmasks, `stdlib.rs` executes the **real concrete
//! string, regex, numeric, and buffer semantics** of core language runtime operations
//! on dual concolic values inside Maple-MVM.

use crate::oracle::SinkGrammar;
use crate::solver::CompiledRegex;
use crate::value::NumType;

/// Exact classification of a standard-library sink call boundary.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct SinkSpec {
    pub grammar: SinkGrammar,
    /// Index of the primary argument flowing into the downstream interpreter.
    pub arg_index: usize,
    /// When true, `arg_index` is ignored if it's a parameterized call with bind args (e.g. SQL).
    pub allow_param_bind_second_arg: bool,
}

/// Identifies a standard-library external input source expression (e.g. `$_GET`, `req.query`).
pub fn is_source_ident_or_base(lang: &str, name: &str) -> bool {
    let lower = name.to_ascii_lowercase();
    match lang {
        "php" | "php_only" => matches!(
            name,
            "$_GET"
                | "$_POST"
                | "$_REQUEST"
                | "$_COOKIE"
                | "$_SESSION"
                | "$_SERVER"
                | "$_FILES"
                | "$argv"
        ),
        _ => matches!(
            lower.as_str(),
            "argv" | "stdin" | "os.environ" | "process.env" | "sys.argv"
        ),
    }
}

/// Identifies a standard-library external input source call (returns concrete probe or symbolic value).
pub fn is_external_source_call(
    lang: &str,
    full_callee: &str,
    method: &str,
) -> Option<&'static str> {
    let mlow = method.to_ascii_lowercase();
    let flow = full_callee.to_ascii_lowercase();

    // Direct HTTP / Web request input readers across Java, C#, Python, JS/TS, Go, Ruby, PHP
    if matches!(
        mlow.as_str(),
        "getparameter"
            | "getquerystring"
            | "getheader"
            | "getheaders"
            | "getcookies"
            | "getpathinfo"
            | "getrequesturi"
            | "getvalue"
            | "queryparam"
            | "formvalue"
            | "postformvalue"
            | "param"
            | "getproperty"
            | "getenv"
            | "getenvironmentvariable"
            | "readline"
            | "readtoend"
            | "readalltext"
            | "fgets"
            | "fgetws"
            | "gets"
            | "fread"
            | "file_get_contents"
            | "stream_get_contents"
            | "shell_exec"
            | "proc_open"
            | "getstring"
            | "executescalar"
    ) {
        // Avoid treating arbitrary map.getValue or unrelated calls as external unless appropriate
        if mlow == "getvalue" && !flow.contains("cookie") && !flow.contains("request") {
            return None;
        }
        if mlow == "param" && !flow.contains("req") && !flow.contains("ctx") && !flow.contains("c.")
        {
            return None;
        }
        return Some("external-input");
    }

    if lang == "python" && matches!(flow.as_str(), "input" | "raw_input" | "os.getenv") {
        return Some("external-input");
    }

    // Standard C/C++ network/stdin/file input calls (which often write into an out-buffer arg)
    if matches!(
        mlow.as_str(),
        "recv" | "recvfrom" | "read" | "scanf" | "fscanf" | "sscanf" | "wscanf" | "fwscanf"
    ) {
        return Some("c-io-input");
    }

    // Java/C# database / network stream reads
    if matches!(mlow.as_str(), "nextline" | "next" | "nextint")
        && (flow.contains("scanner") || flow.contains("reader") || flow.contains("stream"))
    {
        return Some("external-input");
    }

    // C# / Java / JS / Python property-style request readers lowered as calls or fields
    if flow.contains("request.querystring")
        || flow.contains("request.form")
        || flow.contains("request.params")
        || flow.contains("request.headers")
        || flow.contains("request.cookies")
        || flow.contains("request.args")
        || flow.contains("req.query")
        || flow.contains("req.body")
        || flow.contains("req.params")
        || (mlow == "get"
            && (flow.contains("params")
                || flow.contains("querystring")
                || flow.contains("headers")
                || flow.contains("cookies")
                || flow.contains("form")))
    {
        return Some("http-input");
    }

    None
}

/// Identifies standard-library sink boundaries and their formal [`SinkGrammar`].
pub fn lookup_sink_spec(
    lang: &str,
    full_callee: &str,
    method: &str,
    arg_count: usize,
) -> Option<SinkSpec> {
    let mlow = method.to_ascii_lowercase();
    let flow = full_callee.to_ascii_lowercase();

    // 1. SQL execution sinks
    if matches!(
        mlow.as_str(),
        "mysqli_query"
            | "mysql_query"
            | "pg_query"
            | "sqlite_query"
            | "sqlite3_exec"
            | "odbc_exec"
            | "oci_parse"
    ) {
        let arg_index = if matches!(
            mlow.as_str(),
            "mysqli_query" | "pg_query" | "odbc_exec" | "oci_parse"
        ) && arg_count >= 2
        {
            1
        } else {
            0
        };
        return Some(SinkSpec {
            grammar: SinkGrammar::Sql,
            arg_index,
            allow_param_bind_second_arg: false,
        });
    }
    if matches!(
        mlow.as_str(),
        "executequery"
            | "executeupdate"
            | "executebatch"
            | "addbatch"
            | "executenonquery"
            | "executereader"
            | "executescalar"
            | "rawquery"
            | "execsql"
            | "queryrow"
            | "preparestatement"
    ) {
        return Some(SinkSpec {
            grammar: SinkGrammar::Sql,
            arg_index: 0,
            allow_param_bind_second_arg: false,
        });
    }
    if matches!(mlow.as_str(), "execute" | "query" | "exec") {
        // Distinguish SQL vs XPath vs Shell vs LDAP using receiver context
        if flow.contains("xpath") || flow.contains("domxpath") {
            return Some(SinkSpec {
                grammar: SinkGrammar::XPath,
                arg_index: 0,
                allow_param_bind_second_arg: false,
            });
        }
        if flow.contains("runtime")
            || flow.contains("child_process")
            || flow.contains("process")
            || (lang == "php" && mlow == "exec")
            || (lang == "php_only" && mlow == "exec")
        {
            return Some(SinkSpec {
                grammar: SinkGrammar::Shell,
                arg_index: 0,
                allow_param_bind_second_arg: false,
            });
        }
        if flow.contains("cursor")
            || flow.contains("conn")
            || flow.contains("db")
            || flow.contains("sql")
            || flow.contains("stmt")
            || flow.contains("pdo")
            || flow.contains("pool")
            || flow.contains("client")
            || flow.contains("session")
        {
            return Some(SinkSpec {
                grammar: SinkGrammar::Sql,
                arg_index: 0,
                allow_param_bind_second_arg: true,
            });
        }
    }

    // 2. HTML / Response output sinks (XSS)
    if matches!(
        mlow.as_str(),
        "echo"
            | "print"
            | "printf"
            | "vprintf"
            | "send"
            | "write"
            | "writeln"
            | "println"
            | "render_template_string"
    ) {
        if matches!(lang, "php" | "php_only") && matches!(mlow.as_str(), "echo" | "print") {
            return Some(SinkSpec {
                grammar: SinkGrammar::Html,
                arg_index: 0,
                allow_param_bind_second_arg: false,
            });
        }
        if matches!(mlow.as_str(), "printf" | "vprintf") && matches!(lang, "c" | "cpp") {
            return Some(SinkSpec {
                grammar: SinkGrammar::FormatString,
                arg_index: 0,
                allow_param_bind_second_arg: false,
            });
        }
        if flow.contains("response")
            || flow.contains("resp")
            || flow.contains("res.")
            || flow.contains("writer")
            || flow.contains("getwriter")
            || flow.contains("document.")
        {
            return Some(SinkSpec {
                grammar: SinkGrammar::Html,
                arg_index: 0,
                allow_param_bind_second_arg: false,
            });
        }
        if mlow == "render_template_string" {
            return Some(SinkSpec {
                grammar: SinkGrammar::Html,
                arg_index: 0,
                allow_param_bind_second_arg: false,
            });
        }
    }

    // 3. XPath 1.0 sinks
    if matches!(
        mlow.as_str(),
        "xpath" | "selectnodes" | "selectsinglenode" | "evaluate" | "compile"
    ) && (mlow == "xpath"
        || mlow == "selectnodes"
        || mlow == "selectsinglenode"
        || flow.contains("xpath"))
    {
        return Some(SinkSpec {
            grammar: SinkGrammar::XPath,
            arg_index: 0,
            allow_param_bind_second_arg: false,
        });
    }

    // 4. LDAP sinks
    if matches!(mlow.as_str(), "ldap_search" | "ldap_list" | "ldap_read") {
        let arg_index = if arg_count >= 3 {
            2
        } else {
            arg_count.saturating_sub(1)
        };
        return Some(SinkSpec {
            grammar: SinkGrammar::Ldap,
            arg_index,
            allow_param_bind_second_arg: false,
        });
    }
    if mlow == "search" && (flow.contains("ldap") || flow.contains("ctx") || flow.contains("dir")) {
        let arg_index = if arg_count >= 2 { 1 } else { 0 };
        return Some(SinkSpec {
            grammar: SinkGrammar::Ldap,
            arg_index,
            allow_param_bind_second_arg: false,
        });
    }

    // 5. OS Command / Shell sinks
    if matches!(
        mlow.as_str(),
        "system"
            | "wsystem"
            | "_wsystem"
            | "popen"
            | "_popen"
            | "_wpopen"
            | "shell_exec"
            | "passthru"
            | "proc_open"
            | "execsync"
            | "spawnsync"
            | "execl"
            | "execlp"
            | "execle"
            | "execv"
            | "execvp"
            | "_execl"
            | "_execv"
            | "_wexecl"
            | "_wexecv"
            | "_wexeclp"
            | "_wexecvp"
    ) {
        return Some(SinkSpec {
            grammar: SinkGrammar::Shell,
            arg_index: 0,
            allow_param_bind_second_arg: false,
        });
    }
    if matches!(mlow.as_str(), "start" | "command")
        && (flow.contains("process") || flow.contains("processbuilder"))
    {
        return Some(SinkSpec {
            grammar: SinkGrammar::Shell,
            arg_index: 0,
            allow_param_bind_second_arg: false,
        });
    }

    // 6. Open Redirect sinks
    if matches!(mlow.as_str(), "http_redirect" | "sendredirect" | "redirect") {
        return Some(SinkSpec {
            grammar: SinkGrammar::UrlRedirect,
            arg_index: 0,
            allow_param_bind_second_arg: false,
        });
    }

    // 7. HTTP Header sinks
    if matches!(
        mlow.as_str(),
        "header"
            | "addheader"
            | "setheader"
            | "appendheader"
            | "addcookie"
            | "setcookie"
            | "httpcookie"
    ) {
        let arg_index = if matches!(mlow.as_str(), "addheader" | "setheader" | "appendheader")
            && arg_count >= 2
        {
            1
        } else {
            0
        };
        return Some(SinkSpec {
            grammar: SinkGrammar::HttpHeader,
            arg_index,
            allow_param_bind_second_arg: false,
        });
    }

    // 8. File Path / PHP include sinks
    if matches!(
        mlow.as_str(),
        "include"
            | "include_once"
            | "require"
            | "require_once"
            | "fopen"
            | "wfopen"
            | "_wfopen"
            | "file_get_contents"
            | "readfile"
            | "open"
            | "readfilesync"
    ) {
        return Some(SinkSpec {
            grammar: SinkGrammar::FilePath,
            arg_index: 0,
            allow_param_bind_second_arg: false,
        });
    }

    // 9. Format String sinks (C/C++/Java/C#)
    if matches!(
        mlow.as_str(),
        "wprintf"
            | "fprintf"
            | "fwprintf"
            | "sprintf"
            | "swprintf"
            | "snprintf"
            | "_snprintf"
            | "snwprintf"
            | "_snwprintf"
            | "vsnprintf"
            | "format"
    ) {
        let fmt_idx = if matches!(
            mlow.as_str(),
            "fprintf" | "fwprintf" | "sprintf" | "swprintf"
        ) {
            1
        } else if matches!(
            mlow.as_str(),
            "snprintf" | "_snprintf" | "snwprintf" | "_snwprintf" | "vsnprintf"
        ) {
            2
        } else {
            0
        };
        if arg_count > fmt_idx {
            return Some(SinkSpec {
                grammar: SinkGrammar::FormatString,
                arg_index: fmt_idx,
                allow_param_bind_second_arg: false,
            });
        }
    }

    // 10. Dynamic code evaluation sinks
    if matches!(mlow.as_str(), "eval" | "create_function" | "assert")
        && matches!(
            lang,
            "php" | "php_only" | "python" | "javascript" | "typescript" | "ruby"
        )
    {
        if mlow == "assert" && !matches!(lang, "php" | "php_only") {
            return None;
        }
        return Some(SinkSpec {
            grammar: SinkGrammar::CodeEval,
            arg_index: 0,
            allow_param_bind_second_arg: false,
        });
    }

    None
}

// =============================================================================
// Real Concrete Operational Semantics of String & Filter Primitives
// =============================================================================

/// Executes `htmlentities` / `htmlspecialchars` / `html.escape` / `HtmlEncode` faithfully.
pub fn exec_html_escape(s: &str, escape_single_quotes: bool, escape_double_quotes: bool) -> String {
    let mut out = String::with_capacity(s.len() + 16);
    for ch in s.chars() {
        match ch {
            '&' => out.push_str("&amp;"),
            '<' => out.push_str("&lt;"),
            '>' => out.push_str("&gt;"),
            '"' if escape_double_quotes => out.push_str("&quot;"),
            '\'' if escape_single_quotes => out.push_str("&#039;"),
            other => out.push(other),
        }
    }
    out
}

/// Executes PHP `addslashes` / `mysqli_real_escape_string` faithfully.
/// Notice: backslash-escaping `'` prevents MySQL `'...'` breakout, while STILL breaking
/// W3C XPath 1.0 `'...'` literals (where `\` is NOT an escape char)! The Differential
/// Oracle discovers this automatically from the concrete output!
pub fn exec_addslashes(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 8);
    for ch in s.chars() {
        match ch {
            '\'' => out.push_str("\\'"),
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\0' => out.push_str("\\0"),
            other => out.push(other),
        }
    }
    out
}

/// Executes `urlencode` / `rawurlencode` / `encodeURIComponent` faithfully per RFC 3986.
pub fn exec_urlencode(s: &str, space_as_plus: bool) -> String {
    let mut out = String::with_capacity(s.len() * 2);
    for b in s.bytes() {
        if b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_' | b'.' | b'~') {
            out.push(b as char);
        } else if b == b' ' && space_as_plus {
            out.push('+');
        } else {
            use std::fmt::Write as _;
            let _ = write!(out, "%{b:02X}");
        }
    }
    out
}

/// Executes `urldecode` / `rawurldecode` / `decodeURIComponent` / `URLDecoder.decode` faithfully.
pub fn exec_urldecode(s: &str, plus_as_space: bool) -> String {
    let b = s.as_bytes();
    let mut out = Vec::with_capacity(b.len());
    let mut i = 0;
    while i < b.len() {
        if b[i] == b'+' && plus_as_space {
            out.push(b' ');
            i += 1;
        } else if b[i] == b'%' && i + 2 < b.len() {
            if let (Some(hi), Some(lo)) = (hex_val(b[i + 1]), hex_val(b[i + 2])) {
                out.push((hi << 4) | lo);
                i += 3;
                continue;
            }
            out.push(b[i]);
            i += 1;
        } else {
            out.push(b[i]);
            i += 1;
        }
    }
    String::from_utf8_lossy(&out).into_owned()
}

#[inline]
fn hex_val(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}

/// Zero-dependency RFC 4648 Base64 encoder.
pub fn exec_base64_encode(input: &[u8]) -> String {
    const TBL: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let mut out = String::with_capacity(input.len().div_ceil(3) * 4);
    for chunk in input.chunks(3) {
        let b0 = chunk[0] as u32;
        let b1 = chunk.get(1).copied().unwrap_or(0) as u32;
        let b2 = chunk.get(2).copied().unwrap_or(0) as u32;
        let triple = (b0 << 16) | (b1 << 8) | b2;
        out.push(TBL[((triple >> 18) & 0x3F) as usize] as char);
        out.push(TBL[((triple >> 12) & 0x3F) as usize] as char);
        if chunk.len() > 1 {
            out.push(TBL[((triple >> 6) & 0x3F) as usize] as char);
        } else {
            out.push('=');
        }
        if chunk.len() > 2 {
            out.push(TBL[(triple & 0x3F) as usize] as char);
        } else {
            out.push('=');
        }
    }
    out
}

/// Zero-dependency RFC 4648 Base64 decoder.
pub fn exec_base64_decode(input: &str) -> String {
    let mut buf = Vec::with_capacity(input.len());
    let mut acc: u32 = 0;
    let mut bits: u32 = 0;
    for b in input.bytes() {
        let v = match b {
            b'A'..=b'Z' => b - b'A',
            b'a'..=b'z' => b - b'a' + 26,
            b'0'..=b'9' => b - b'0' + 52,
            b'+' | b'-' => 62,
            b'/' | b'_' => 63,
            b'=' | b' ' | b'\n' | b'\r' | b'\t' => continue,
            _ => continue,
        };
        acc = (acc << 6) | (v as u32);
        bits += 6;
        if bits >= 8 {
            bits -= 8;
            buf.push(((acc >> bits) & 0xFF) as u8);
        }
    }
    String::from_utf8_lossy(&buf).into_owned()
}

/// Executes `escapeshellarg` / `shlex.quote` faithfully (POSIX single-quote wrapping).
pub fn exec_shell_quote(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 8);
    out.push('\'');
    for ch in s.chars() {
        if ch == '\'' {
            out.push_str("'\\''");
        } else {
            out.push(ch);
        }
    }
    out.push('\'');
    out
}

/// Executes `escapeshellcmd` faithfully (backslash-escaping POSIX shell metacharacters).
pub fn exec_escapeshellcmd(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 8);
    for ch in s.chars() {
        if matches!(
            ch,
            '#' | '&'
                | ';'
                | '`'
                | '|'
                | '*'
                | '?'
                | '~'
                | '<'
                | '>'
                | '^'
                | '('
                | ')'
                | '['
                | ']'
                | '{'
                | '}'
                | '$'
                | '\\'
                | '\n'
                | '\r'
        ) {
            out.push('\\');
        }
        out.push(ch);
    }
    out
}

/// Executes PHP `strip_tags` faithfully (removes `<...>` tags while leaving quotes/JS/CSS intact).
pub fn exec_strip_tags(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let mut in_tag = false;
    for ch in s.chars() {
        match ch {
            '<' => in_tag = true,
            '>' if in_tag => in_tag = false,
            _ if !in_tag => out.push(ch),
            _ => {}
        }
    }
    out
}

/// Executes RFC 4515 LDAP filter hex escaping (`*`, `(`, `)`, `\`, `\0`).
pub fn exec_ldap_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 8);
    for b in s.bytes() {
        match b {
            b'\\' => out.push_str("\\5c"),
            b'*' => out.push_str("\\2a"),
            b'(' => out.push_str("\\28"),
            b')' => out.push_str("\\29"),
            0 => out.push_str("\\00"),
            other => out.push(other as char),
        }
    }
    out
}

/// Executes PHP `filter_var($val, $filter)` per official PHP `ext/filter` specification.
pub enum FilterVarResult {
    StringOut(String),
    BoolOut(bool),
}

pub fn exec_php_filter_var(input: &str, filter_name: &str) -> Option<FilterVarResult> {
    let upper = filter_name.trim().to_ascii_uppercase();
    match upper.as_str() {
        "FILTER_SANITIZE_FULL_SPECIAL_CHARS" => Some(FilterVarResult::StringOut(exec_html_escape(
            input, true, true,
        ))),
        "FILTER_SANITIZE_SPECIAL_CHARS" => {
            // PHP FILTER_SANITIZE_SPECIAL_CHARS HTML-encodes '"<>& and ASCII < 32
            let mut out = String::with_capacity(input.len() + 16);
            for b in input.bytes() {
                match b {
                    b'\'' => out.push_str("&#39;"),
                    b'"' => out.push_str("&#34;"),
                    b'<' => out.push_str("&#60;"),
                    b'>' => out.push_str("&#62;"),
                    b'&' => out.push_str("&#38;"),
                    0..=31 => {
                        use std::fmt::Write as _;
                        let _ = write!(out, "&#{b};");
                    }
                    other => out.push(other as char),
                }
            }
            Some(FilterVarResult::StringOut(out))
        }
        "FILTER_SANITIZE_NUMBER_INT" => {
            let out: String = input
                .chars()
                .filter(|c| c.is_ascii_digit() || *c == '+' || *c == '-')
                .collect();
            Some(FilterVarResult::StringOut(out))
        }
        "FILTER_SANITIZE_NUMBER_FLOAT" => {
            let out: String = input
                .chars()
                .filter(|c| c.is_ascii_digit() || matches!(c, '+' | '-' | '.'))
                .collect();
            Some(FilterVarResult::StringOut(out))
        }
        "FILTER_SANITIZE_EMAIL" => {
            // PHP ext/filter: allows A-Za-z0-9!#$%&'*+-=?^_`{|}~@.[]
            let out: String = input
                .chars()
                .filter(|c| c.is_ascii_alphanumeric() || "!#$%&'*+-=?^_`{|}~@.[]".contains(*c))
                .collect();
            Some(FilterVarResult::StringOut(out))
        }
        "FILTER_SANITIZE_URL" => {
            // PHP ext/filter: strips whitespace and control chars, keeps URL chars incl. quotes/slashes
            let out: String = input
                .chars()
                .filter(|c| {
                    c.is_ascii_alphanumeric() || "$-_.+!*'(),{}|\\^~[]`<>#%\";/?:@&=".contains(*c)
                })
                .collect();
            Some(FilterVarResult::StringOut(out))
        }
        "FILTER_SANITIZE_ADD_SLASHES" | "FILTER_SANITIZE_MAGIC_QUOTES" => {
            Some(FilterVarResult::StringOut(exec_addslashes(input)))
        }
        "FILTER_SANITIZE_STRING" | "FILTER_SANITIZE_STRIPPED" => {
            Some(FilterVarResult::StringOut(exec_strip_tags(input)))
        }
        "FILTER_VALIDATE_INT" => {
            let ok = input.trim().parse::<i128>().is_ok();
            Some(FilterVarResult::BoolOut(ok))
        }
        "FILTER_VALIDATE_FLOAT" => {
            let ok = input.trim().parse::<f64>().is_ok();
            Some(FilterVarResult::BoolOut(ok))
        }
        "FILTER_VALIDATE_BOOLEAN" => {
            let ok = matches!(
                input.trim().to_ascii_lowercase().as_str(),
                "1" | "true" | "on" | "yes" | "0" | "false" | "off" | "no" | ""
            );
            Some(FilterVarResult::BoolOut(ok))
        }
        "FILTER_VALIDATE_EMAIL" => {
            let ok = is_valid_rfc_email(input);
            Some(FilterVarResult::BoolOut(ok))
        }
        "FILTER_VALIDATE_URL" => {
            let ok = input.starts_with("http://") || input.starts_with("https://");
            Some(FilterVarResult::BoolOut(ok))
        }
        "FILTER_VALIDATE_IP" => {
            let ok = input.parse::<std::net::IpAddr>().is_ok();
            Some(FilterVarResult::BoolOut(ok))
        }
        _ => None,
    }
}

fn is_valid_rfc_email(s: &str) -> bool {
    let Some((local, domain)) = s.split_once('@') else {
        return false;
    };
    !local.is_empty()
        && !domain.is_empty()
        && domain.contains('.')
        && !s.bytes().any(|b| b.is_ascii_whitespace() || b < 0x20)
        && domain
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'.' || b == b'-')
}

/// Executes `sprintf` / `String.format` / Python `%` formatting concretely!
pub fn exec_sprintf(fmt_str: &str, args: &[String]) -> String {
    let bytes = fmt_str.as_bytes();
    let mut out = String::with_capacity(fmt_str.len() + 32);
    let mut i = 0;
    let mut arg_idx = 0;
    while i < bytes.len() {
        if bytes[i] == b'%' {
            if i + 1 < bytes.len() && bytes[i + 1] == b'%' {
                out.push('%');
                i += 2;
                continue;
            }
            let mut j = i + 1;
            while j < bytes.len()
                && matches!(
                    bytes[j],
                    b'-' | b'+' | b' ' | b'#' | b'0'..=b'9' | b'.' | b'h' | b'l' | b'z'
                )
            {
                j += 1;
            }
            if j < bytes.len() && bytes[j].is_ascii_alphabetic() {
                let spec = bytes[j];
                if let Some(arg) = args.get(arg_idx) {
                    match spec {
                        b'd' | b'i' | b'u' | b'x' | b'X' | b'o' => {
                            let n = arg.trim().parse::<i128>().unwrap_or(0);
                            out.push_str(&n.to_string());
                        }
                        b'f' | b'F' | b'e' | b'E' | b'g' | b'G' => {
                            let f = arg.trim().parse::<f64>().unwrap_or(0.0);
                            out.push_str(&f.to_string());
                        }
                        _ => out.push_str(arg),
                    }
                    arg_idx += 1;
                }
                i = j + 1;
                continue;
            }
        }
        let ch = fmt_str[i..].chars().next().unwrap_or('\0');
        out.push(ch);
        i += ch.len_utf8();
    }
    out
}

/// Executes `preg_replace` / `re.sub` / `replaceAll` concretely using our zero-dep regex engine.
pub fn exec_regex_replace(pattern: &str, replacement: &str, input: &str) -> String {
    if let Some(rx) = CompiledRegex::compile(pattern, false) {
        rx.replace_all(input, replacement)
    } else {
        input.to_string()
    }
}

/// Maps a numeric parse call name (`atoi`, `Integer.parseInt`, `Int32.Parse`, `intval`, etc.)
/// to the target [`NumType`].
pub fn numeric_parse_target(full_callee: &str, method: &str) -> Option<NumType> {
    let mlow = method.to_ascii_lowercase();
    let flow = full_callee.to_ascii_lowercase();
    match mlow.as_str() {
        "atoi" | "intval" => Some(NumType::I32),
        "atol" | "strtol" | "atoll" | "strtoll" => Some(NumType::I64),
        "strtoul" | "strtoull" => Some(NumType::U64),
        "atof" | "strtod" | "floatval" | "doubleval" => Some(NumType::F64),
        "strtof" => Some(NumType::F32),
        "parseint" | "toint32" => Some(NumType::I32),
        "parseshort" | "toint16" => Some(NumType::I16),
        "parsebyte" | "tosbyte" => Some(NumType::I8),
        "tobyte" => Some(NumType::U8),
        "parselong" | "toint64" => Some(NumType::I64),
        "touint16" => Some(NumType::U16),
        "touint32" => Some(NumType::U32),
        "touint64" => Some(NumType::U64),
        "parsefloat" | "tosingle" => Some(NumType::F32),
        "parsedouble" | "todouble" => Some(NumType::F64),
        "parse" | "tryparse" => {
            if flow.contains("sbyte") {
                Some(NumType::I8)
            } else if flow.contains("byte") {
                Some(NumType::U8)
            } else if flow.contains("int16") || flow.contains("short") {
                Some(NumType::I16)
            } else if flow.contains("uint16") || flow.contains("ushort") {
                Some(NumType::U16)
            } else if flow.contains("uint64") || flow.contains("ulong") {
                Some(NumType::U64)
            } else if flow.contains("int64") || flow.contains("long") {
                Some(NumType::I64)
            } else if flow.contains("uint32") || flow.contains("uint") {
                Some(NumType::U32)
            } else if flow.contains("float") || flow.contains("single") {
                Some(NumType::F32)
            } else if flow.contains("double") || flow.contains("decimal") {
                Some(NumType::F64)
            } else if flow.contains("int") {
                Some(NumType::I32)
            } else {
                None
            }
        }
        _ => None,
    }
}
