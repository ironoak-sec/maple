//! SQL (`sql`) CST and token-stream analyzer (entry point and injection checks).

use std::collections::HashSet;

use ironoak::Tree;

use crate::iac::IacFinding;

use super::helpers::{FindingTarget, emit_finding, line_for_byte, node_span, node_text};
use super::sql_checks::{
    check_sql_grants_and_users, check_sql_hardcoded_credentials, check_sql_insecure_config,
    check_sql_weak_hashes,
};
use super::sql_lexer::{
    SqlTok, SqlTokKind, find_matching_rparen, is_sql_identical_literal_eq, tokenize_sql,
    unquote_sql_string,
};

pub(super) fn analyze_sql(tree: &Tree<'_>, source: &str, findings: &mut Vec<IacFinding>) {
    // 1. CST-backed function call inspection (comments are already skipped trivia in Ironoak SQL).
    let mut cst_weak_hash_spans: HashSet<(usize, usize)> = HashSet::new();
    let mut stack = vec![tree.root()];
    while let Some(node) = stack.pop() {
        if node.kind() == "function_call" {
            let text = node_text(node);
            if let Some(lp) = text.find('(') {
                let fn_name = text[..lp].trim().to_ascii_uppercase();
                let short_name = fn_name.rsplit('.').next().unwrap_or(&fn_name);
                if matches!(
                    short_name,
                    "MD5" | "SHA1" | "SHA" | "PASSWORD" | "OLD_PASSWORD"
                ) {
                    let span = node_span(node);
                    cst_weak_hash_spans.insert(span);
                    emit_finding(
                        findings,
                        "MAPLE-SQL-004",
                        None,
                        FindingTarget::new("sql", "sql.function_call", short_name, span),
                        source,
                        format!(
                            "SQL query invokes weak cryptographic hash function `{short_name}(...)`."
                        ),
                    );
                }
            }
        }
        let mut kids: Vec<_> = node.children().collect();
        kids.reverse();
        stack.extend(kids);
    }

    // 2. Comment-stripped, quote-aware SQL token stream analysis across all SQL dialects.
    let toks = tokenize_sql(source);
    let mut dynamic_sql_vars: HashSet<String> = HashSet::new();

    // Split into statement slices on `;` (and track dynamic SQL variable assignments across statements).
    let mut statements: Vec<&[SqlTok]> = Vec::new();
    let mut stmt_start = 0usize;
    while stmt_start < toks.len() {
        let mut stmt_end = stmt_start;
        while stmt_end < toks.len() && toks[stmt_end].kind != SqlTokKind::Semi {
            stmt_end += 1;
        }
        let stmt = &toks[stmt_start..stmt_end];
        if !stmt.is_empty() {
            statements.push(stmt);
        }
        stmt_start = stmt_end + 1;
    }

    for idx in 0..statements.len() {
        let stmt = statements[idx];
        let next_stmt = statements.get(idx + 1).copied();
        analyze_sql_statement(
            stmt,
            next_stmt,
            &mut dynamic_sql_vars,
            &cst_weak_hash_spans,
            source,
            findings,
        );
    }
}

fn analyze_sql_statement(
    stmt: &[SqlTok],
    next_stmt: Option<&[SqlTok]>,
    dynamic_sql_vars: &mut HashSet<String>,
    cst_weak_hash_spans: &HashSet<(usize, usize)>,
    source: &str,
    findings: &mut Vec<IacFinding>,
) {
    // Track dynamic SQL string variable assignments (`SET @sql = ...`, `v_sql := ...`, `SELECT @sql = ...`)
    track_dynamic_sql_assignments(stmt, dynamic_sql_vars);

    // 1. MAPLE-SQL-001: Dynamic SQL injection & raw SQLi payloads
    check_sql_dynamic_exec(stmt, dynamic_sql_vars, source, findings);
    check_sql_raw_injection_payloads(stmt, next_stmt, source, findings);

    // 2. MAPLE-SQL-002 & MAPLE-SQL-003: GRANT / CREATE USER / CREATE POLICY access control
    check_sql_grants_and_users(stmt, source, findings);

    // 3. MAPLE-SQL-004: Weak hash functions (covers dialect statements not lowered into CST function_call)
    check_sql_weak_hashes(stmt, cst_weak_hash_spans, source, findings);

    // 4. MAPLE-SQL-005: Hardcoded credentials (`IDENTIFIED BY`, `WITH PASSWORD`, `PASSWORD =`)
    check_sql_hardcoded_credentials(stmt, source, findings);

    // 5. MAPLE-SQL-006: Insecure DB configuration / disabled controls
    check_sql_insecure_config(stmt, source, findings);
}

fn track_dynamic_sql_assignments(stmt: &[SqlTok], dynamic_sql_vars: &mut HashSet<String>) {
    let mut i = 0;
    while i + 2 < stmt.len() {
        let is_assign = (stmt[i].kind == SqlTokKind::Word
            && stmt[i + 1].kind == SqlTokKind::Assign)
            || (i > 0
                && matches!(stmt[i - 1].upper.as_str(), "SET" | "SELECT")
                && stmt[i].kind == SqlTokKind::Word
                && stmt[i + 1].kind == SqlTokKind::Eq);

        if is_assign {
            let var_name = stmt[i].upper.clone();
            // Collect RHS tokens up to next statement keyword (`EXEC`, `EXECUTE`, `PREPARE`, `SET`, `END`, `BEGIN`)
            let rhs_start = i + 2;
            let mut rhs_end = rhs_start;
            while rhs_end < stmt.len()
                && !matches!(
                    stmt[rhs_end].upper.as_str(),
                    "EXEC" | "EXECUTE" | "PREPARE" | "SET" | "END" | "BEGIN" | "RETURN"
                )
            {
                rhs_end += 1;
            }
            let rhs = &stmt[rhs_start..rhs_end];
            if expr_has_dynamic_sql_concat(rhs, dynamic_sql_vars) {
                dynamic_sql_vars.insert(var_name);
            } else if rhs.len() == 1 && rhs[0].kind == SqlTokKind::StringLit {
                dynamic_sql_vars.remove(&var_name);
            }
            i = rhs_end;
            continue;
        }
        i += 1;
    }
}

fn expr_has_dynamic_sql_concat(expr: &[SqlTok], dynamic_sql_vars: &HashSet<String>) -> bool {
    if expr.is_empty() {
        return false;
    }
    if expr.len() == 1
        && expr[0].kind == SqlTokKind::Word
        && dynamic_sql_vars.contains(&expr[0].upper)
    {
        return true;
    }
    let has_concat_op = expr
        .iter()
        .any(|t| matches!(t.kind, SqlTokKind::Plus | SqlTokKind::Concat))
        || expr
            .windows(2)
            .any(|w| w[0].upper == "CONCAT" && w[1].kind == SqlTokKind::LParen);
    if !has_concat_op {
        return false;
    }
    // Must combine with at least one variable / identifier (not pure `'a' || 'b'` literal concat).
    expr.iter().any(|t| {
        t.kind == SqlTokKind::Word
            && !matches!(
                t.upper.as_str(),
                "CONCAT"
                    | "CAST"
                    | "CONVERT"
                    | "COALESCE"
                    | "AS"
                    | "VARCHAR"
                    | "NVARCHAR"
                    | "TEXT"
                    | "CHAR"
                    | "NULL"
            )
    })
}

fn check_sql_dynamic_exec(
    stmt: &[SqlTok],
    dynamic_sql_vars: &HashSet<String>,
    source: &str,
    findings: &mut Vec<IacFinding>,
) {
    let mut i = 0;
    while i < stmt.len() {
        let u = stmt[i].upper.as_str();

        // Case 1: `EXECUTE IMMEDIATE <expr> [USING ...]`
        if u == "EXECUTE" && i + 2 < stmt.len() && stmt[i + 1].upper == "IMMEDIATE" {
            let expr_start = i + 2;
            let mut expr_end = expr_start;
            while expr_end < stmt.len()
                && !matches!(
                    stmt[expr_end].upper.as_str(),
                    "USING" | "INTO" | "BULK" | "END" | "EXECUTE" | "EXEC"
                )
            {
                expr_end += 1;
            }
            let expr = &stmt[expr_start..expr_end];
            if expr_has_dynamic_sql_concat(expr, dynamic_sql_vars) {
                emit_finding(
    findings,
    "MAPLE-SQL-001",
    None,
    FindingTarget::new("sql", "sql.statement", "EXECUTE IMMEDIATE", (stmt[i].start, stmt[expr_end - 1].end)),
    source,
    "Dynamic SQL statement constructed via string concatenation passed to `EXECUTE IMMEDIATE`."
                        .to_string(),
);
            }
            i = expr_end;
            continue;
        }

        // Case 2: `EXEC(...)` / `EXECUTE(...)`
        if matches!(u, "EXEC" | "EXECUTE")
            && i + 1 < stmt.len()
            && stmt[i + 1].kind == SqlTokKind::LParen
        {
            let rp = find_matching_rparen(stmt, i + 1);
            let inner = &stmt[i + 2..rp.min(stmt.len())];
            if expr_has_dynamic_sql_concat(inner, dynamic_sql_vars) {
                let end_byte = if rp < stmt.len() {
                    stmt[rp].end
                } else {
                    stmt[stmt.len() - 1].end
                };
                emit_finding(
                    findings,
                    "MAPLE-SQL-001",
                    None,
                    FindingTarget::new("sql", "sql.statement", u, (stmt[i].start, end_byte)),
                    source,
                    format!("Dynamic SQL string concatenation executed via `{u}(...)`."),
                );
            }
            i = (rp + 1).min(stmt.len());
            continue;
        }

        // Case 2b: PL/pgSQL `EXECUTE <concat_expr> [USING ...]` (without IMMEDIATE or parens)
        if u == "EXECUTE"
            && i + 1 < stmt.len()
            && !matches!(
                stmt[i + 1].upper.as_str(),
                "IMMEDIATE" | "PROCEDURE" | "FUNCTION"
            )
            && stmt[i + 1].kind != SqlTokKind::LParen
        {
            let expr_start = i + 1;
            let mut expr_end = expr_start;
            while expr_end < stmt.len()
                && !matches!(
                    stmt[expr_end].upper.as_str(),
                    "USING" | "INTO" | "END" | "EXECUTE" | "EXEC"
                )
            {
                expr_end += 1;
            }
            let expr = &stmt[expr_start..expr_end];
            if expr_has_dynamic_sql_concat(expr, dynamic_sql_vars) {
                emit_finding(
    findings,
    "MAPLE-SQL-001",
    None,
    FindingTarget::new("sql", "sql.statement", "EXECUTE", (stmt[i].start, stmt[expr_end - 1].end)),
    source,
    "Dynamic SQL statement constructed via string concatenation passed to `EXECUTE`."
                        .to_string(),
);
            }
            i = expr_end;
            continue;
        }

        // Case 3: `sp_executesql <first_arg> [, ...]`
        if u == "SP_EXECUTESQL" && i + 1 < stmt.len() {
            let arg_start = i + 1;
            let mut arg_end = arg_start;
            let mut depth = 0usize;
            while arg_end < stmt.len() {
                match stmt[arg_end].kind {
                    SqlTokKind::LParen => depth += 1,
                    SqlTokKind::RParen => depth = depth.saturating_sub(1),
                    SqlTokKind::Comma if depth == 0 => break,
                    _ => {}
                }
                if depth == 0 && matches!(stmt[arg_end].upper.as_str(), "END" | "EXEC" | "EXECUTE")
                {
                    break;
                }
                arg_end += 1;
            }
            let first_arg = &stmt[arg_start..arg_end];
            if expr_has_dynamic_sql_concat(first_arg, dynamic_sql_vars) {
                emit_finding(
    findings,
    "MAPLE-SQL-001",
    None,
    FindingTarget::new("sql", "sql.statement", "sp_executesql", (stmt[i].start, stmt[arg_end - 1].end)),
    source,
    "Dynamic SQL string concatenation passed to `sp_executesql` without parameterization."
                        .to_string(),
);
            }
            i = arg_end;
            continue;
        }

        // Case 4: `PREPARE <name> FROM <expr>`
        if u == "PREPARE" && i + 3 < stmt.len() && stmt[i + 2].upper == "FROM" {
            let expr = &stmt[i + 3..];
            if expr_has_dynamic_sql_concat(expr, dynamic_sql_vars) {
                emit_finding(
                    findings,
                    "MAPLE-SQL-001",
                    None,
                    FindingTarget::new(
                        "sql",
                        "sql.statement",
                        "PREPARE ... FROM",
                        (stmt[i].start, stmt[stmt.len() - 1].end),
                    ),
                    source,
                    "Dynamic SQL string concatenation passed to `PREPARE ... FROM`.".to_string(),
                );
            }
            break;
        }

        i += 1;
    }
}

fn trailing_line_comment(source: &str, after_byte: usize) -> Option<&str> {
    let rest = source.get(after_byte..)?;
    let line_end = rest.find(['\n', '\r']).unwrap_or(rest.len());
    let tail = rest[..line_end].trim();
    let tail = tail.strip_prefix(';').map(str::trim).unwrap_or(tail);
    if let Some(after_dash) = tail.strip_prefix("--") {
        Some(after_dash)
    } else {
        tail.strip_prefix('#')
    }
}

fn is_bare_comment_terminator(comment_body: &str) -> bool {
    let t = comment_body.trim();
    t.is_empty() || t == "-" || t == "--"
}

fn check_sql_raw_injection_payloads(
    stmt: &[SqlTok],
    next_stmt: Option<&[SqlTok]>,
    source: &str,
    findings: &mut Vec<IacFinding>,
) {
    let stmt_span = (stmt[0].start, stmt[stmt.len() - 1].end);

    // 1. Classic tautology inside a `WHERE` clause: `WHERE ... OR 1=1` / `OR '1'='1'` / `OR 'a'='a'`
    //    (Never flags `WHERE 1=1 AND ...` query-builder idiom or parameterized `WHERE id = ?`.)
    let mut i = 0;
    while i < stmt.len() {
        if stmt[i].upper == "WHERE" {
            let mut j = i + 1;
            let mut found_tautology = false;
            while j < stmt.len()
                && !matches!(
                    stmt[j].upper.as_str(),
                    "GROUP"
                        | "ORDER"
                        | "HAVING"
                        | "LIMIT"
                        | "OFFSET"
                        | "UNION"
                        | "INTERSECT"
                        | "EXCEPT"
                )
            {
                if stmt[j].upper == "OR" {
                    let mut k = j + 1;
                    while k < stmt.len() && stmt[k].kind == SqlTokKind::LParen {
                        k += 1;
                    }
                    if k + 2 < stmt.len()
                        && stmt[k + 1].kind == SqlTokKind::Eq
                        && is_sql_identical_literal_eq(&stmt[k], &stmt[k + 2])
                    {
                        emit_finding(
                            findings,
                            "MAPLE-SQL-001",
                            None,
                            FindingTarget::new(
                                "sql",
                                "sql.statement",
                                "WHERE ... OR tautology",
                                (stmt[j].start, stmt[k + 2].end),
                            ),
                            source,
                            format!(
                                "SQL `WHERE` clause contains tautological injection predicate `OR {} = {}`.",
                                stmt[k].text,
                                stmt[k + 2].text
                            ),
                        );
                        found_tautology = true;
                        break;
                    }
                }
                j += 1;
            }
            if found_tautology {
                break;
            }
            i = j;
            continue;
        }
        i += 1;
    }

    // 2. Injected `UNION [ALL] SELECT` with explicit injection indicators
    //    (Never flags legitimate `CREATE VIEW`, `WITH ... AS` CTEs, or normal `UNION SELECT` queries.)
    let starts_with_view_or_cte = matches!(stmt[0].upper.as_str(), "CREATE" | "WITH" | "ALTER");
    if !starts_with_view_or_cte {
        let mut u_idx = 0usize;
        while u_idx < stmt.len() {
            if stmt[u_idx].upper != "UNION" {
                u_idx += 1;
                continue;
            }
            let sel_idx = if u_idx + 1 < stmt.len() && stmt[u_idx + 1].upper == "SELECT" {
                Some(u_idx + 1)
            } else if u_idx + 2 < stmt.len()
                && stmt[u_idx + 1].upper == "ALL"
                && stmt[u_idx + 2].upper == "SELECT"
            {
                Some(u_idx + 2)
            } else {
                None
            };
            let Some(s_idx) = sel_idx else {
                u_idx += 1;
                continue;
            };

            // Locate the enclosing `SELECT ... WHERE` preceding this `UNION`
            let prev_select = stmt[..u_idx].iter().rposition(|t| t.upper == "SELECT");
            let prev_where = stmt[..u_idx].iter().rposition(|t| t.upper == "WHERE");
            let has_preceding_select_where = matches!(
                (prev_select, prev_where),
                (Some(ps), Some(pw)) if ps < pw
            );

            // Advance to the end of this `UNION SELECT` clause (stopping at a trailing line comment or next UNION).
            let mut end_idx = s_idx;
            while end_idx + 1 < stmt.len() {
                if trailing_line_comment(source, stmt[end_idx].end).is_some()
                    && line_for_byte(source, stmt[end_idx + 1].start)
                        > line_for_byte(source, stmt[end_idx].end)
                {
                    break;
                }
                if stmt[end_idx + 1].upper == "UNION" {
                    break;
                }
                end_idx += 1;
            }

            if has_preceding_select_where
                && let Some(w_idx) = prev_where
                && let Some(comment_body) = trailing_line_comment(source, stmt[end_idx].end)
            {
                let before_union = &stmt[w_idx..u_idx];
                let after_union = &stmt[s_idx + 1..=end_idx];

                let has_empty_quote_break = before_union.windows(2).any(|w| {
                    w[0].kind == SqlTokKind::Eq
                        && w[1].kind == SqlTokKind::StringLit
                        && unquote_sql_string(&w[1].text).is_empty()
                });
                let has_bare_terminator = is_bare_comment_terminator(comment_body);
                let has_metadata_exfil = after_union.iter().any(|t| {
                    matches!(
                        t.upper.as_str(),
                        "INFORMATION_SCHEMA"
                            | "SQLITE_MASTER"
                            | "SQLITE_SCHEMA"
                            | "PG_SHADOW"
                            | "PG_USER"
                            | "PG_TABLES"
                            | "SYSOBJECTS"
                            | "SYSCOLUMNS"
                            | "LOAD_FILE"
                            | "@@VERSION"
                            | "VERSION"
                            | "USER"
                            | "DATABASE"
                            | "CURRENT_USER"
                            | "SCHEMA"
                    )
                }) || after_union.windows(3).any(|w| {
                    w[0].upper == "MYSQL" && w[1].kind == SqlTokKind::Dot && w[2].upper == "USER"
                });
                let starts_with_placeholder_col = after_union
                    .first()
                    .is_some_and(|t| t.upper == "NULL" || t.kind == SqlTokKind::Number);

                if has_bare_terminator
                    || has_empty_quote_break
                    || has_metadata_exfil
                    || starts_with_placeholder_col
                {
                    emit_finding(
    findings,
    "MAPLE-SQL-001",
    None,
    FindingTarget::new("sql", "sql.statement", "UNION SELECT injection", (stmt[u_idx].start, stmt[end_idx].end)),
    source,
    "Raw SQL query contains an injected `UNION SELECT` payload with trailing comment terminator."
                            .to_string(),
);
                }
            }
            u_idx = end_idx + 1;
        }
    }

    // 3. Stacked same-line SQL injection (`SELECT ... WHERE ... ; DROP/DELETE/... --`)
    if !starts_with_view_or_cte
        && let Some(next) = next_stmt
        && !next.is_empty()
        && matches!(
            next[0].upper.as_str(),
            "DROP" | "DELETE" | "TRUNCATE" | "ALTER" | "INSERT" | "UPDATE" | "EXEC" | "SHUTDOWN"
        )
    {
        let stmt_end_line = line_for_byte(source, stmt_span.1);
        let next_start_line = line_for_byte(source, next[0].start);
        let next_end = next[next.len() - 1].end;
        if stmt_end_line == next_start_line && trailing_line_comment(source, next_end).is_some() {
            let same_line_start = stmt
                .iter()
                .position(|t| line_for_byte(source, t.start) == stmt_end_line)
                .unwrap_or(0);
            let same_line_slice = &stmt[same_line_start..];
            if same_line_slice.first().is_some_and(|t| t.upper == "SELECT")
                && same_line_slice.iter().any(|t| t.upper == "WHERE")
            {
                emit_finding(
                    findings,
                    "MAPLE-SQL-001",
                    None,
                    FindingTarget::new(
                        "sql",
                        "sql.statement",
                        "stacked SQL injection",
                        (same_line_slice[0].start, next_end),
                    ),
                    source,
                    format!(
                        "Raw SQL query contains a stacked `{}` statement terminated by an inline comment.",
                        next[0].upper
                    ),
                );
            }
        }
    }
}
