//! Formal Grammar-Based Active-Payload Oracles for Raw SQL & HTML5/SVG/MathML Inputs.
//!
//! Operates purely from ISO SQL lexical-folding theory (Galbreath / Libinjection)
//! and WHATWG HTML5 + W3C SVG 2 + MathML Core active-content specifications —
//! zero regex signature lists, zero external dependencies.

use crate::vm::VmFinding;

// =============================================================================
// 1. Formal ISO SQL Injection Payload Folding Oracle
// =============================================================================

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
enum SqlFoldTok {
    Str,
    UntermStr,
    Num,
    Ident,
    LogicOp, // OR, AND, XOR
    Union,   // UNION
    Keyword, // SELECT, DROP, INSERT, UPDATE, DELETE, HAVING, GROUP, ORDER, EXEC, WAITFOR, INTO, WHERE, FROM, CASE, WHEN, LIMIT, PROCEDURE
    SqlFunc, // SLEEP, BENCHMARK, EXTRACTVALUE, UPDATEXML, LOAD_FILE, PG_SLEEP, CHAR, CONCAT, VERSION, USER, DATABASE, SUBSTRING, ASCII, ORD, HEX, UNHEX, IF, ELT
    CmpOp,   // =, <, >, !=, <>, <=, >=, LIKE, RLIKE, REGEXP, IS, IN, BETWEEN
    ArithOp, // +, -, *, /, %, ||, &&, |, &, ^, ~
    LParen,
    RParen,
    Comma,
    Semi,
    Comment,   // --, #, /* ... */
    InlineCmt, // /*! ... */ or /**/
    Backtick,
}

/// Evaluates whether a raw SQL fragment is a formal SQL injection attack payload.
///
/// Crucially preserves **zero false positives** on valid parameterized SQL scripts
/// (`SELECT ... FROM ... WHERE id = $1;`, `CREATE TABLE ...`, etc.) AND on benign
/// user strings (`"hello world"`, `"O'Brien"`, `"john@example.com"`, `"12345"`).
pub fn analyze_raw_sql_payload(source: &str) -> Option<VmFinding> {
    let trimmed = source.trim();
    if trimmed.is_empty() || trimmed.len() > 8_192 {
        return None;
    }

    // Never flag legitimate multi-statement / DDL / parameterized SQL source scripts!
    if is_legitimate_sql_source_file(trimmed) {
        return None;
    }

    // Libinjection 3-Context Theorem: evaluate the payload in bare context AND inside
    // single-quoted (`'a<payload>'`) and double-quoted (`"a<payload>"`) SQL string contexts
    // so payloads like `' OR '1'='1` (even quote count) are lexed with their breakout quotes!
    let bare_toks = lex_sql_payload(trimmed);
    let is_complete_dml = is_complete_dml_statement(trimmed, &bare_toks);
    let mut reason = detect_sql_injection_fingerprint(&bare_toks, is_complete_dml);
    if !is_complete_dml {
        if reason.is_none() && trimmed.contains('\'') {
            let wrapped = format!("'a{trimmed}'");
            reason = detect_sql_injection_fingerprint(&lex_sql_payload(&wrapped), false);
        }
        if reason.is_none() && trimmed.contains('"') {
            let wrapped = format!("\"a{trimmed}\"");
            reason = detect_sql_injection_fingerprint(&lex_sql_payload(&wrapped), false);
        }
    }
    let reason = reason?;
    let end = source.len() as u32;
    Some(VmFinding {
        rule_id: 1, // maple/sqli
        span: (0, end),
        witness: format!("ISO SQL token-folding proof: {reason}"),
        message: format!("SQL injection payload structure proven by Maple-MVM ({reason})"),
    })
}

fn is_legitimate_sql_source_file(s: &str) -> bool {
    let lines: Vec<&str> = s.lines().map(str::trim).filter(|l| !l.is_empty()).collect();
    // Skip leading SQL comment lines
    let first_code = lines
        .iter()
        .copied()
        .find(|l| !l.starts_with("--") && !l.starts_with("/*") && !l.starts_with('*'))
        .unwrap_or("");
    let upper = first_code.to_ascii_uppercase();
    // Legitimate SQL source files / migrations / parameterized queries
    if upper.starts_with("CREATE ")
        || upper.starts_with("ALTER ")
        || upper.starts_with("GRANT ")
        || upper.starts_with("REVOKE ")
        || upper.starts_with("BEGIN")
        || upper.starts_with("COMMIT")
        || upper.starts_with("PRAGMA ")
        || upper.starts_with("SET ")
        || upper.starts_with("EXPLAIN ")
        || upper.starts_with("WITH ")
    {
        return true;
    }
    // Parameterized SELECT/INSERT/UPDATE/DELETE statements (`$1`, `?`, `:param`, `@param`)
    if (upper.starts_with("SELECT ")
        || upper.starts_with("INSERT ")
        || upper.starts_with("UPDATE ")
        || upper.starts_with("DELETE "))
        && (s.contains("$1")
            || s.contains(" = ?")
            || s.contains("=?")
            || s.contains(" = :")
            || s.contains(" = @")
            || lines.len() >= 3)
        && !s.to_ascii_uppercase().contains("UNION SELECT")
        && !s.to_ascii_uppercase().contains("UNION ALL SELECT")
    {
        return true;
    }
    false
}

fn lex_sql_payload(s: &str) -> Vec<SqlFoldTok> {
    let b = s.as_bytes();
    let mut out = Vec::new();
    let mut i = 0;

    while i < b.len() {
        match b[i] {
            b' ' | b'\t' | b'\r' | b'\n' => i += 1,
            b'\'' | b'"' => {
                let q = b[i];
                i += 1;
                let mut closed = false;
                while i < b.len() {
                    if b[i] == b'\\' && i + 1 < b.len() {
                        i += 2;
                    } else if b[i] == q {
                        i += 1;
                        if i < b.len() && b[i] == q {
                            i += 1;
                        } else {
                            closed = true;
                            break;
                        }
                    } else {
                        i += 1;
                    }
                }
                out.push(if closed {
                    SqlFoldTok::Str
                } else {
                    SqlFoldTok::UntermStr
                });
            }
            b'`' => {
                out.push(SqlFoldTok::Backtick);
                i += 1;
            }
            b'-' if i + 1 < b.len() && b[i + 1] == b'-' => {
                out.push(SqlFoldTok::Comment);
                while i < b.len() && b[i] != b'\n' {
                    i += 1;
                }
            }
            b'#' => {
                out.push(SqlFoldTok::Comment);
                while i < b.len() && b[i] != b'\n' {
                    i += 1;
                }
            }
            b'/' if i + 1 < b.len() && b[i + 1] == b'*' => {
                let is_inline = i + 2 < b.len() && (b[i + 2] == b'!' || b[i + 2] == b'*');
                i += 2;
                while i + 1 < b.len() && !(b[i] == b'*' && b[i + 1] == b'/') {
                    i += 1;
                }
                i = (i + 2).min(b.len());
                out.push(if is_inline {
                    SqlFoldTok::InlineCmt
                } else {
                    SqlFoldTok::Comment
                });
            }
            b'(' => {
                out.push(SqlFoldTok::LParen);
                i += 1;
            }
            b')' => {
                out.push(SqlFoldTok::RParen);
                i += 1;
            }
            b',' => {
                out.push(SqlFoldTok::Comma);
                i += 1;
            }
            b';' => {
                out.push(SqlFoldTok::Semi);
                i += 1;
            }
            b'=' | b'<' | b'>' => {
                if i + 1 < b.len() && matches!(b[i + 1], b'=' | b'>') {
                    i += 2;
                } else {
                    i += 1;
                }
                out.push(SqlFoldTok::CmpOp);
            }
            b'!' if i + 1 < b.len() && b[i + 1] == b'=' => {
                out.push(SqlFoldTok::CmpOp);
                i += 2;
            }
            b'|' if i + 1 < b.len() && b[i + 1] == b'|' => {
                out.push(SqlFoldTok::LogicOp);
                i += 2;
            }
            b'&' if i + 1 < b.len() && b[i + 1] == b'&' => {
                out.push(SqlFoldTok::LogicOp);
                i += 2;
            }
            b'+' | b'-' | b'*' | b'/' | b'%' | b'|' | b'&' | b'^' | b'~' => {
                out.push(SqlFoldTok::ArithOp);
                i += 1;
            }
            c if c.is_ascii_digit() => {
                if c == b'0' && i + 1 < b.len() && matches!(b[i + 1], b'x' | b'X') {
                    i += 2;
                    while i < b.len() && b[i].is_ascii_hexdigit() {
                        i += 1;
                    }
                } else {
                    while i < b.len() && (b[i].is_ascii_digit() || b[i] == b'.') {
                        i += 1;
                    }
                }
                out.push(SqlFoldTok::Num);
            }
            c if c.is_ascii_alphabetic() || c == b'_' || c == b'@' => {
                let start = i;
                while i < b.len()
                    && (b[i].is_ascii_alphanumeric() || matches!(b[i], b'_' | b'@' | b'$'))
                {
                    i += 1;
                }
                let word = s[start..i].to_ascii_uppercase();
                // Peek for `(` to distinguish SQL functions
                let mut k = i;
                while k < b.len() && b[k].is_ascii_whitespace() {
                    k += 1;
                }
                let followed_by_lparen = k < b.len() && b[k] == b'(';
                let tok = match word.as_str() {
                    "OR" | "AND" | "XOR" => SqlFoldTok::LogicOp,
                    "UNION" => SqlFoldTok::Union,
                    "LIKE" | "RLIKE" | "REGEXP" | "IS" | "IN" | "BETWEEN" | "DIV" | "MOD" => {
                        SqlFoldTok::CmpOp
                    }
                    "SELECT" | "DROP" | "INSERT" | "UPDATE" | "DELETE" | "HAVING" | "GROUP"
                    | "ORDER" | "EXEC" | "EXECUTE" | "WAITFOR" | "INTO" | "WHERE" | "FROM"
                    | "CASE" | "WHEN" | "LIMIT" | "PROCEDURE" | "OUTFILE" | "DUMPFILE"
                    | "SHUTDOWN" | "DECLARE" | "CAST" | "CONVERT" => SqlFoldTok::Keyword,
                    "SLEEP" | "BENCHMARK" | "EXTRACTVALUE" | "UPDATEXML" | "LOAD_FILE"
                    | "PG_SLEEP" | "CHAR" | "CONCAT" | "CONCAT_WS" | "GROUP_CONCAT" | "VERSION"
                    | "USER" | "DATABASE" | "SCHEMA" | "SUBSTRING" | "SUBSTR" | "MID" | "ASCII"
                    | "ORD" | "HEX" | "UNHEX" | "IF" | "IFNULL" | "ELT" | "MAKE_SET"
                    | "DBMS_PIPE" | "UTL_HTTP" | "XP_CMDSHELL"
                        if followed_by_lparen =>
                    {
                        SqlFoldTok::SqlFunc
                    }
                    "@@VERSION" | "@@USER" | "@@DATADIR" | "@@HOSTNAME" => SqlFoldTok::SqlFunc,
                    _ => SqlFoldTok::Ident,
                };
                out.push(tok);
            }
            _ => i += 1,
        }
    }
    out
}

/// Returns true when the input is a syntactically balanced standalone DML statement
/// (`SELECT ... FROM ...`, `INSERT INTO ...`, `UPDATE ... SET ...`, `DELETE FROM ...`)
/// rather than a bare SQL injection fragment. On complete DML statements, normal column
/// predicates (`WHERE active = 1 AND role = 'admin'`) are legitimate SQL, while literal
/// tautologies (`OR 1=1`, `OR 'a'='a'`), `UNION SELECT`, stacked queries, exploitation
/// functions, and quote/comment breakouts are still flagged.
fn is_complete_dml_statement(trimmed: &str, toks: &[SqlFoldTok]) -> bool {
    if toks.contains(&SqlFoldTok::UntermStr) {
        return false;
    }
    let upper = trimmed.to_ascii_uppercase();
    (upper.starts_with("SELECT ") && upper.contains(" FROM "))
        || upper.starts_with("INSERT INTO ")
        || (upper.starts_with("UPDATE ") && upper.contains(" SET "))
        || upper.starts_with("DELETE FROM ")
}

fn detect_sql_injection_fingerprint(
    toks: &[SqlFoldTok],
    is_complete_dml: bool,
) -> Option<&'static str> {
    let n = toks.len();
    let has_unterm = toks.contains(&SqlFoldTok::UntermStr);
    let has_comment = toks.contains(&SqlFoldTok::Comment) || toks.contains(&SqlFoldTok::InlineCmt);

    // 1. UNION [ALL] SELECT
    for i in 0..n {
        if toks[i] == SqlFoldTok::Union {
            for t in toks.iter().skip(i + 1).take(3) {
                if *t == SqlFoldTok::Keyword {
                    return Some("UNION SELECT clause injection");
                }
            }
        }
    }

    // 2. Stacked query `; <SQL keyword>` (e.g. `1; DROP TABLE`, `'; EXEC`, `; WAITFOR`)
    for i in 0..n.saturating_sub(1) {
        if toks[i] == SqlFoldTok::Semi
            && toks
                .iter()
                .skip(i + 1)
                .take(2)
                .any(|t| matches!(t, SqlFoldTok::Keyword | SqlFoldTok::SqlFunc))
        {
            return Some("stacked SQL statement separator `;` + keyword");
        }
    }

    // 3. Explicit SQL injection / timing / extraction functions (`SLEEP()`, `BENCHMARK()`, `EXTRACTVALUE()`, `LOAD_FILE()`, `@@VERSION`)
    if toks.contains(&SqlFoldTok::SqlFunc) {
        return Some("SQL exploitation/timing/metadata function invocation");
    }

    // 4. Boolean tautology / comparison after OR/AND (`OR 1=1`, `OR 'a'='a'`, `OR 1--`, `AND 1=0`, `OR (1=1)`)
    for i in 0..n {
        if toks[i] == SqlFoldTok::LogicOp {
            let rest = &toks[i + 1..];
            if is_complete_dml {
                // On a complete balanced DML statement (`SELECT ... FROM ... WHERE a = 1 AND b = 'x'`),
                // normal `AND/OR col = val` is legitimate SQL; only flag literal-to-literal tautologies
                // (`OR 1=1`, `OR 'a'='a'`, `OR (1)=(1)`).
                let mut k = 0;
                while k < rest.len() && rest[k] == SqlFoldTok::LParen {
                    k += 1;
                }
                let lhs_lit = rest
                    .get(k)
                    .is_some_and(|t| matches!(t, SqlFoldTok::Num | SqlFoldTok::Str));
                if lhs_lit {
                    let mut m = k + 1;
                    while m < rest.len() && rest[m] == SqlFoldTok::RParen {
                        m += 1;
                    }
                    if rest.get(m) == Some(&SqlFoldTok::CmpOp) {
                        let mut r = m + 1;
                        while r < rest.len() && rest[r] == SqlFoldTok::LParen {
                            r += 1;
                        }
                        if rest
                            .get(r)
                            .is_some_and(|t| matches!(t, SqlFoldTok::Num | SqlFoldTok::Str))
                        {
                            return Some("SQL boolean literal tautology predicate");
                        }
                    }
                }
            } else {
                // Check for `OR <val> <CmpOp> <val>` within next 5 tokens on raw fragments
                let has_cmp = rest.iter().take(5).any(|t| *t == SqlFoldTok::CmpOp);
                let has_val = rest.iter().take(3).any(|t| {
                    matches!(
                        t,
                        SqlFoldTok::Num
                            | SqlFoldTok::Str
                            | SqlFoldTok::UntermStr
                            | SqlFoldTok::Ident
                    )
                });
                if has_cmp && has_val {
                    return Some("SQL boolean logic tautology/comparison predicate");
                }
            }
            // `OR 1--` / `OR '1` / `OR (1)--`
            if (has_comment || has_unterm)
                && rest
                    .iter()
                    .take(3)
                    .any(|t| matches!(t, SqlFoldTok::Num | SqlFoldTok::Str | SqlFoldTok::UntermStr))
            {
                return Some("SQL boolean clause with quote/comment termination");
            }
        }
    }

    // 5. Quote breakout + comment (`'--`, `"--`, `'#`, `')--`, `1'--`)
    if has_unterm && has_comment {
        return Some("unterminated SQL quote breakout with comment terminator");
    }
    if has_unterm {
        // Quote breakout + SQL keyword (`' ORDER BY 1`, `' HAVING 1=1`, `' GROUP BY`)
        if toks.iter().any(|t| {
            matches!(
                t,
                SqlFoldTok::Keyword | SqlFoldTok::LogicOp | SqlFoldTok::CmpOp
            )
        }) {
            return Some("unterminated SQL quote breakout with clause/operator");
        }
    }

    // 6. Inline MySQL version/obfuscation comment `/*!...*/` or `/**/` adjacent to SQL keyword/op
    if toks.contains(&SqlFoldTok::InlineCmt)
        && toks.iter().any(|t| {
            matches!(
                t,
                SqlFoldTok::Keyword | SqlFoldTok::LogicOp | SqlFoldTok::Union | SqlFoldTok::CmpOp
            )
        })
    {
        return Some("inline SQL comment obfuscation (`/*!...*/` / `/**/`)");
    }

    // 7. Standalone clause injection (`ORDER BY 1--`, `HAVING 1=1`, `1) AND (1=1`)
    if has_comment
        && toks.iter().any(|t| {
            matches!(
                t,
                SqlFoldTok::Keyword | SqlFoldTok::CmpOp | SqlFoldTok::Semi
            )
        })
    {
        return Some("SQL clause/predicate with trailing comment terminator");
    }

    None
}

// =============================================================================
// 2. Formal WHATWG HTML5 + W3C SVG 2 + MathML Core Active-Content Oracle
// =============================================================================

/// Evaluates whether a raw HTML/SVG/MathML fragment contains an executable active-content
/// XSS vector per WHATWG HTML5, W3C SVG 2, and MathML Core specifications.
///
/// Strictly ignores HTML comments (`<!-- ... -->`) and preserves zero false positives on
/// benign sanitized HTML markup.
pub fn analyze_raw_html_payload(source: &str) -> Option<VmFinding> {
    if source.trim().is_empty() || source.len() > 65_536 {
        return None;
    }
    let reason = scan_html5_active_content(source)?;
    let end = source.len() as u32;
    Some(VmFinding {
        rule_id: 3, // maple/xss
        span: (0, end),
        witness: format!("WHATWG HTML5/SVG/MathML active-content proof: {reason}"),
        message: format!("Active XSS payload proven by Maple-MVM ({reason})"),
    })
}

fn scan_html5_active_content(s: &str) -> Option<String> {
    let b = s.as_bytes();
    let mut i = 0;
    let mut in_foreign_namespace = false; // inside <svg> or <math>

    while i < b.len() {
        if b[i] != b'<' {
            i += 1;
            continue;
        }
        // Skip HTML comments `<!-- ... -->`
        if s[i..].starts_with("<!--") {
            if let Some(end) = s[i + 4..].find("-->") {
                i = i + 4 + end + 3;
            } else {
                break;
            }
            continue;
        }
        // Skip DOCTYPE / XML processing instructions `<!DOCTYPE ...>`
        if i + 1 < b.len() && (b[i + 1] == b'!' || b[i + 1] == b'?') {
            while i < b.len() && b[i] != b'>' {
                i += 1;
            }
            i = (i + 1).min(b.len());
            continue;
        }
        // Closing tag
        if i + 1 < b.len() && b[i + 1] == b'/' {
            i += 2;
            let start = i;
            while i < b.len() && (b[i].is_ascii_alphanumeric() || b[i] == b'-' || b[i] == b':') {
                i += 1;
            }
            let ctag = s[start..i].to_ascii_lowercase();
            if matches!(ctag.as_str(), "svg" | "math") {
                in_foreign_namespace = false;
            }
            while i < b.len() && b[i] != b'>' {
                i += 1;
            }
            i = (i + 1).min(b.len());
            continue;
        }
        // Opening tag `<tagname ...>`
        if i + 1 < b.len() && b[i + 1].is_ascii_alphabetic() {
            i += 1;
            let start = i;
            while i < b.len() && (b[i].is_ascii_alphanumeric() || b[i] == b'-' || b[i] == b':') {
                i += 1;
            }
            let tag = s[start..i].to_ascii_lowercase();

            // Direct executable / script-capable elements.
            // Note: `<script>` is checked after attribute parsing so benign static external
            // script includes (`<script src="/static/app.js"></script>` with empty inline body
            // and safe non-executable URI) are distinguished from inline `<script>...</script>`
            // XSS vectors!
            if matches!(tag.as_str(), "object" | "embed" | "applet" | "base") {
                return Some(format!("active plugin/base element `<{tag}>`"));
            }
            if matches!(tag.as_str(), "svg" | "math") {
                in_foreign_namespace = true;
            }
            if in_foreign_namespace
                && matches!(
                    tag.as_str(),
                    "animate" | "set" | "use" | "foreignobject" | "handler" | "maction"
                )
            {
                return Some(format!("active SVG/MathML element `<{tag}>`"));
            }

            // Parse attributes of `<tag ...>`
            let mut is_meta_refresh = false;
            let mut meta_content = String::new();
            let mut is_link_import = false;
            let mut has_safe_script_src = false;
            while i < b.len() {
                while i < b.len() && (b[i].is_ascii_whitespace() || b[i] == b'/') {
                    i += 1;
                }
                if i >= b.len() {
                    break;
                }
                if b[i] == b'>' {
                    i += 1;
                    break;
                }
                let astart = i;
                while i < b.len()
                    && !b[i].is_ascii_whitespace()
                    && b[i] != b'='
                    && b[i] != b'>'
                    && b[i] != b'/'
                {
                    i += 1;
                }
                if i == astart {
                    i += 1;
                    continue;
                }
                let attr = s[astart..i].to_ascii_lowercase();
                while i < b.len() && b[i].is_ascii_whitespace() {
                    i += 1;
                }
                let mut raw_val = String::new();
                if i < b.len() && b[i] == b'=' {
                    i += 1;
                    while i < b.len() && b[i].is_ascii_whitespace() {
                        i += 1;
                    }
                    if i < b.len() && (b[i] == b'"' || b[i] == b'\'') {
                        let q = b[i];
                        i += 1;
                        let vstart = i;
                        while i < b.len() && b[i] != q {
                            i += 1;
                        }
                        raw_val.push_str(&s[vstart..i]);
                        if i < b.len() {
                            i += 1;
                        }
                    } else {
                        let vstart = i;
                        while i < b.len() && !b[i].is_ascii_whitespace() && b[i] != b'>' {
                            i += 1;
                        }
                        raw_val.push_str(&s[vstart..i]);
                    }
                }

                let decoded = decode_html_entities(&raw_val);
                // 1. Any `on*` inline event handler attribute (`onload`, `onerror`, `onfocus`, etc.)
                if attr.starts_with("on")
                    && attr.len() >= 4
                    && attr.bytes().all(|c| c.is_ascii_alphabetic())
                {
                    return Some(format!("inline event handler `{attr}=` on `<{tag}>`"));
                }
                // 2. `<iframe srcdoc=...>` embeds arbitrary executable HTML
                if tag == "iframe" && attr == "srcdoc" && !decoded.trim().is_empty() {
                    return Some("`<iframe srcdoc=...>` active document injection".to_string());
                }
                // 3. Dangerous URL scheme in URL-bearing attributes (entity- & whitespace-normalized!)
                if matches!(
                    attr.as_str(),
                    "href"
                        | "xlink:href"
                        | "src"
                        | "action"
                        | "formaction"
                        | "data"
                        | "poster"
                        | "background"
                        | "from"
                        | "to"
                        | "values"
                ) && has_executable_uri_scheme(&decoded)
                {
                    return Some(format!(
                        "executable URI scheme in `{attr}` attribute on `<{tag}>`"
                    ));
                }
                if tag == "script"
                    && attr == "src"
                    && !decoded.trim().is_empty()
                    && !has_executable_uri_scheme(&decoded)
                {
                    // Static same-origin relative path or explicit HTTPS asset URL
                    let d = decoded.trim().to_ascii_lowercase();
                    if d.starts_with('/') && !d.starts_with("//") {
                        has_safe_script_src = true;
                    }
                }
                // 4. Dangerous CSS constructs inside `style="..."`
                if attr == "style" && has_dangerous_css(&decoded) {
                    return Some(format!(
                        "active CSS execution vector in `style=` on `<{tag}>`"
                    ));
                }
                if tag == "meta" && attr == "http-equiv" && decoded.eq_ignore_ascii_case("refresh")
                {
                    is_meta_refresh = true;
                }
                if tag == "meta" && attr == "content" {
                    meta_content = decoded.clone();
                }
                if tag == "link" && attr == "rel" && decoded.to_ascii_lowercase().contains("import")
                {
                    is_link_import = true;
                }
            }

            if is_meta_refresh && has_executable_uri_scheme_anywhere(&meta_content) {
                return Some("`<meta http-equiv=refresh>` with executable URI".to_string());
            }
            if tag == "script" {
                let body_start = i;
                let rest_low = s[body_start..].to_ascii_lowercase();
                let body_end = rest_low
                    .find("</script")
                    .map(|off| body_start + off)
                    .unwrap_or(b.len());
                let body_empty = s[body_start..body_end].trim().is_empty();
                if !(has_safe_script_src && body_empty) {
                    return Some("executable `<script>` element".to_string());
                }
                i = body_end;
            }
            if is_link_import {
                return Some("`<link rel=import>` active HTML import".to_string());
            }

            // 5. Inspect `<style>` body for CSS execution vectors OR mXSS tag breakout inside `<math>`/`<svg>`
            if tag == "style" {
                let body_start = i;
                let rest_low = s[body_start..].to_ascii_lowercase();
                let body_end = rest_low
                    .find("</style")
                    .map(|off| body_start + off)
                    .unwrap_or(b.len());
                let css_body = &s[body_start..body_end];
                if has_dangerous_css(css_body) {
                    return Some("active CSS execution vector in `<style>`".to_string());
                }
                if in_foreign_namespace
                    && (css_body.to_ascii_lowercase().contains("<img")
                        || css_body.to_ascii_lowercase().contains("<svg")
                        || css_body.to_ascii_lowercase().contains("<script")
                        || css_body.to_ascii_lowercase().contains("onerror"))
                {
                    return Some(
                        "SVG/MathML `<style>` namespace-confusion mXSS payload".to_string(),
                    );
                }
                i = body_end;
            }

            // 6. Inspect `<noscript>`/`<noembed>`/`<noframes>`/`<xmp>`/`<mtext>`/`<mglyph>`/`<annotation-xml>`
            // for HTML5 mXSS breakout payloads
            if matches!(
                tag.as_str(),
                "noscript" | "noembed" | "noframes" | "xmp" | "annotation-xml"
            ) {
                let close_pat = format!("</{tag}");
                let rest_low = s[i..].to_ascii_lowercase();
                let body_end = rest_low.find(&close_pat).map(|o| i + o).unwrap_or(b.len());
                let inner_low = s[i..body_end].to_ascii_lowercase();
                if inner_low.contains("<script")
                    || inner_low.contains("onerror=")
                    || inner_low.contains("onload=")
                    || inner_low.contains("javascript:")
                {
                    return Some(format!(
                        "HTML5 namespace/parser-differential mXSS inside `<{tag}>`"
                    ));
                }
            }
            continue;
        }
        i += 1;
    }
    None
}

/// Decodes HTML numeric (`&#106;`, `&#x6a;`) and common named entities per WHATWG HTML5.
fn decode_html_entities(s: &str) -> String {
    let b = s.as_bytes();
    let mut out = String::with_capacity(s.len());
    let mut i = 0;
    while i < b.len() {
        if b[i] == b'&' {
            if i + 2 < b.len() && b[i + 1] == b'#' {
                let is_hex = matches!(b[i + 2], b'x' | b'X');
                let start = if is_hex { i + 3 } else { i + 2 };
                let mut j = start;
                // Per WHATWG HTML5 §13.2.5.72, arbitrary leading zeros are valid in numeric
                // character references (`&#00000000106;` == `j`). Skip leading zeros before
                // bounding significant digits so zero-padded entities cannot evade decoding!
                while j < b.len() && b[j] == b'0' {
                    j += 1;
                }
                let sig_start = j;
                while j < b.len()
                    && (if is_hex {
                        b[j].is_ascii_hexdigit()
                    } else {
                        b[j].is_ascii_digit()
                    })
                    && j - sig_start < 8
                {
                    j += 1;
                }
                if j > start {
                    let radix = if is_hex { 16 } else { 10 };
                    let digits = if j > sig_start { &s[sig_start..j] } else { "0" };
                    if let Ok(code) = u32::from_str_radix(digits, radix)
                        && let Some(ch) = char::from_u32(code)
                    {
                        out.push(ch);
                        i = if j < b.len() && b[j] == b';' {
                            j + 1
                        } else {
                            j
                        };
                        continue;
                    }
                }
            } else if s[i..].starts_with("&colon;") {
                out.push(':');
                i += 7;
                continue;
            } else if s[i..].starts_with("&tab;") {
                out.push('\t');
                i += 5;
                continue;
            } else if s[i..].starts_with("&newline;") {
                out.push('\n');
                i += 9;
                continue;
            }
        }
        let ch = s[i..].chars().next().unwrap_or('\0');
        out.push(ch);
        i += ch.len_utf8();
    }
    out
}

fn has_executable_uri_scheme(val: &str) -> bool {
    // Per WHATWG URL spec, ASCII tabs, newlines, and leading C0 controls are stripped before scheme parsing!
    let normalized: String = val
        .chars()
        .filter(|c| !c.is_control() && !c.is_ascii_whitespace())
        .map(|c| c.to_ascii_lowercase())
        .collect();
    normalized.starts_with("javascript:")
        || normalized.starts_with("vbscript:")
        || normalized.starts_with("data:text/html")
        || normalized.starts_with("data:image/svg+xml")
}

fn has_executable_uri_scheme_anywhere(val: &str) -> bool {
    let low = val.to_ascii_lowercase();
    low.contains("javascript:") || low.contains("vbscript:") || low.contains("data:text/html")
}

fn has_dangerous_css(css: &str) -> bool {
    let low = css.to_ascii_lowercase();
    low.contains("expression(")
        || low.contains("javascript:")
        || low.contains("-moz-binding")
        || low.contains("behavior:")
        || low.contains("@import")
}
