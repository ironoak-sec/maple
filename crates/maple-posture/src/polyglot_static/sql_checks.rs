//! SQL access-control, weak-hash, hardcoded-credential, and insecure-configuration checks.

use std::collections::HashSet;

use crate::iac::IacFinding;

use super::helpers::{FindingTarget, emit_finding, is_env_or_secret_ref, is_placeholder_secret};
use super::sql_lexer::{
    SqlTok, SqlTokKind, find_matching_rparen, is_sql_identical_literal_eq, unquote_sql_string,
};

pub(super) fn check_sql_grants_and_users(
    stmt: &[SqlTok],
    source: &str,
    findings: &mut Vec<IacFinding>,
) {
    let stmt_span = (stmt[0].start, stmt[stmt.len() - 1].end);

    if stmt[0].upper == "GRANT" {
        let to_idx = stmt
            .iter()
            .position(|t| t.upper == "TO")
            .unwrap_or(stmt.len());
        let priv_slice = &stmt[1..to_idx];

        // MAPLE-SQL-002: Excessive privileges
        let has_all = priv_slice.iter().any(|t| t.upper == "ALL");
        let has_super_or_dba = priv_slice
            .iter()
            .any(|t| matches!(t.upper.as_str(), "SUPER" | "DBA" | "SYSADMIN"));
        let has_control_server = priv_slice
            .windows(2)
            .any(|w| w[0].upper == "CONTROL" && w[1].upper == "SERVER");
        let has_grant_option = stmt
            .windows(3)
            .any(|w| w[0].upper == "WITH" && w[1].upper == "GRANT" && w[2].upper == "OPTION");

        if has_all || has_super_or_dba || has_control_server || has_grant_option {
            emit_finding(
    findings,
    "MAPLE-SQL-002",
    None,
    FindingTarget::new("sql", "sql.grant", "GRANT", stmt_span),
    source,
    "SQL `GRANT` assigns overly broad privileges (`ALL`, `SUPER`, `DBA`, or `WITH GRANT OPTION`)."
                    .to_string(),
);
        }

        // MAPLE-SQL-003: `GRANT ... ON *.*` (global server-wide wildcard privilege target)
        let on_wildcard_all = priv_slice.windows(4).any(|w| {
            w[0].upper == "ON"
                && w[1].text == "*"
                && w[2].kind == SqlTokKind::Dot
                && w[3].text == "*"
        });
        if on_wildcard_all {
            emit_finding(
                findings,
                "MAPLE-SQL-003",
                None,
                FindingTarget::new("sql", "sql.grant", "GRANT ON *.*", stmt_span),
                source,
                "SQL `GRANT ... ON *.*` grants global permissions across all databases and tables."
                    .to_string(),
            );
        }

        // MAPLE-SQL-003: `GRANT ... TO PUBLIC/anon/anonymous/guest/everyone` or wildcard host `@'%'`
        if to_idx < stmt.len() {
            let grantees_all = &stmt[to_idx + 1..];
            let grantee_end = grantees_all
                .iter()
                .position(|t| matches!(t.upper.as_str(), "WITH" | "IDENTIFIED" | "REQUIRE"))
                .unwrap_or(grantees_all.len());
            let grantees = &grantees_all[..grantee_end];

            let public_role = grantees.iter().find_map(|t| {
                let raw = match t.kind {
                    SqlTokKind::Word => t
                        .text
                        .trim_matches(|c| c == '"' || c == '`' || c == '[' || c == ']'),
                    SqlTokKind::StringLit => t.text.trim_matches('\''),
                    _ => return None,
                };
                match raw.to_ascii_uppercase().as_str() {
                    "PUBLIC" => Some("PUBLIC"),
                    "ANON" => Some("anon"),
                    "ANONYMOUS" => Some("anonymous"),
                    "GUEST" => Some("guest"),
                    "EVERYONE" => Some("everyone"),
                    _ => None,
                }
            });
            let to_wildcard_host = has_wildcard_host_spec(grantees);
            if public_role.is_some() || to_wildcard_host {
                emit_finding(
                    findings,
                    "MAPLE-SQL-003",
                    None,
                    FindingTarget::new(
                        "sql",
                        "sql.grant",
                        if let Some(role) = public_role {
                            if role == "PUBLIC" {
                                "GRANT TO PUBLIC"
                            } else {
                                "GRANT TO public/anon role"
                            }
                        } else {
                            "GRANT @'%'"
                        },
                        stmt_span,
                    ),
                    source,
                    if let Some(role) = public_role {
                        format!(
                            "SQL `GRANT` exposes database privileges to overly permissive role `{role}`."
                        )
                    } else {
                        "SQL `GRANT` permits database access from wildcard host `'%'`.".to_string()
                    },
                );
            }
        }
    }

    // `CREATE POLICY` / `ALTER POLICY` with unconditional `USING (true)` or `WITH CHECK (true)`
    if stmt.len() >= 4
        && matches!(stmt[0].upper.as_str(), "CREATE" | "ALTER")
        && stmt[1].upper == "POLICY"
    {
        let table_name = stmt
            .iter()
            .position(|t| t.upper == "ON")
            .and_then(|on_idx| {
                let mut idx = on_idx + 1;
                let mut last_word = None;
                while idx < stmt.len()
                    && !matches!(
                        stmt[idx].upper.as_str(),
                        "AS" | "FOR" | "TO" | "USING" | "WITH"
                    )
                {
                    if stmt[idx].kind == SqlTokKind::Word {
                        last_word = Some(
                            stmt[idx]
                                .text
                                .trim_matches(|c| c == '"' || c == '`' || c == '[' || c == ']')
                                .to_ascii_lowercase(),
                        );
                    }
                    idx += 1;
                }
                last_word
            })
            .unwrap_or_default();

        let is_select_only = stmt
            .windows(2)
            .any(|w| w[0].upper == "FOR" && w[1].upper == "SELECT");
        let is_explicitly_public_table = table_name.contains("public")
            || table_name.contains("catalog")
            || table_name.contains("lookup")
            || table_name.contains("reference");

        let has_using_true = has_sql_always_true_clause(stmt, &["USING"]);
        let has_with_check_true = has_sql_always_true_clause(stmt, &["WITH", "CHECK"]);

        if has_with_check_true
            || (has_using_true && !(is_select_only && is_explicitly_public_table))
        {
            let clause = if has_with_check_true && has_using_true {
                "USING (true) / WITH CHECK (true)"
            } else if has_with_check_true {
                "WITH CHECK (true)"
            } else {
                "USING (true)"
            };
            emit_finding(
                findings,
                "MAPLE-SQL-003",
                None,
                FindingTarget::new("sql", "sql.policy", "CREATE/ALTER POLICY", stmt_span),
                source,
                format!(
                    "Row-level security policy on `{}` uses unconditional `{clause}`, bypassing row access control.",
                    if table_name.is_empty() {
                        "table"
                    } else {
                        table_name.as_str()
                    }
                ),
            );
        }
    }

    // `CREATE USER ...@'%'` / `ALTER USER ...@'%'`
    if stmt.len() >= 3
        && matches!(stmt[0].upper.as_str(), "CREATE" | "ALTER")
        && stmt[1].upper == "USER"
        && has_wildcard_host_spec(&stmt[2..])
    {
        emit_finding(
            findings,
            "MAPLE-SQL-003",
            None,
            FindingTarget::new("sql", "sql.user", "CREATE/ALTER USER @'%'", stmt_span),
            source,
            "Database user account permits connections from any remote host (`@'%'`).".to_string(),
        );
    }
}

fn has_sql_always_true_clause(stmt: &[SqlTok], keywords: &[&str]) -> bool {
    let klen = keywords.len();
    if stmt.len() < klen + 3 {
        return false;
    }
    for i in 0..=stmt.len() - klen - 1 {
        let matched = keywords
            .iter()
            .enumerate()
            .all(|(off, kw)| stmt[i + off].upper == *kw);
        if !matched {
            continue;
        }
        let lp = i + klen;
        if lp >= stmt.len() || stmt[lp].kind != SqlTokKind::LParen {
            continue;
        }
        let rp = find_matching_rparen(stmt, lp);
        if rp <= lp + 1 || rp > stmt.len() {
            continue;
        }
        let inner = &stmt[lp + 1..rp];
        if inner.len() == 1 && inner[0].upper == "TRUE" {
            return true;
        }
        if inner.len() == 3
            && inner[1].kind == SqlTokKind::Eq
            && is_sql_identical_literal_eq(&inner[0], &inner[2])
        {
            return true;
        }
    }
    false
}

fn has_wildcard_host_spec(toks: &[SqlTok]) -> bool {
    toks.windows(2).any(|w| {
        w[0].kind == SqlTokKind::At
            && w[1].kind == SqlTokKind::StringLit
            && unquote_sql_string(&w[1].text) == "%"
    })
}

pub(super) fn check_sql_weak_hashes(
    stmt: &[SqlTok],
    cst_weak_hash_spans: &HashSet<(usize, usize)>,
    source: &str,
    findings: &mut Vec<IacFinding>,
) {
    let mut i = 0;
    while i + 1 < stmt.len() {
        if stmt[i].kind == SqlTokKind::Word && stmt[i + 1].kind == SqlTokKind::LParen {
            let fn_name = stmt[i].upper.as_str();
            let rp = find_matching_rparen(stmt, i + 1);
            let end_byte = if rp < stmt.len() {
                stmt[rp].end
            } else {
                stmt[i + 1].end
            };
            let span = (stmt[i].start, end_byte);

            if matches!(
                fn_name,
                "MD5" | "SHA1" | "SHA" | "PASSWORD" | "OLD_PASSWORD"
            ) {
                // Avoid duplicate if CST already emitted this exact span.
                let already_covered = cst_weak_hash_spans
                    .iter()
                    .any(|&(s, e)| s <= span.0 && span.0 <= e);
                if !already_covered {
                    emit_finding(
                        findings,
                        "MAPLE-SQL-004",
                        None,
                        FindingTarget::new("sql", "sql.function_call", fn_name, span),
                        source,
                        format!(
                            "SQL query invokes weak cryptographic hash function `{fn_name}(...)`."
                        ),
                    );
                }
            } else if fn_name == "HASHBYTES"
                && i + 2 < stmt.len()
                && stmt[i + 2].kind == SqlTokKind::StringLit
            {
                let alg = unquote_sql_string(&stmt[i + 2].text).to_ascii_uppercase();
                if matches!(alg.as_str(), "MD2" | "MD4" | "MD5" | "SHA" | "SHA1") {
                    emit_finding(
                        findings,
                        "MAPLE-SQL-004",
                        None,
                        FindingTarget::new("sql", "sql.function_call", "HASHBYTES", span),
                        source,
                        format!("SQL `HASHBYTES('{alg}', ...)` uses a broken hash algorithm."),
                    );
                }
            }
        }
        i += 1;
    }
}

pub(super) fn check_sql_hardcoded_credentials(
    stmt: &[SqlTok],
    source: &str,
    findings: &mut Vec<IacFinding>,
) {
    let mut i = 0;
    while i < stmt.len() {
        // `IDENTIFIED BY '<secret>'`
        if i + 2 < stmt.len()
            && stmt[i].upper == "IDENTIFIED"
            && stmt[i + 1].upper == "BY"
            && stmt[i + 2].kind == SqlTokKind::StringLit
        {
            let pwd = unquote_sql_string(&stmt[i + 2].text);
            if is_hardcoded_sql_password(&pwd) {
                emit_finding(
                    findings,
                    "MAPLE-SQL-005",
                    None,
                    FindingTarget::new(
                        "sql",
                        "sql.credential",
                        "IDENTIFIED BY",
                        (stmt[i].start, stmt[i + 2].end),
                    ),
                    source,
                    "SQL statement embeds a hardcoded password literal in `IDENTIFIED BY`."
                        .to_string(),
                );
            }
            i += 3;
            continue;
        }

        // `WITH [ENCRYPTED] PASSWORD '<secret>'`
        if stmt[i].upper == "WITH" {
            let pwd_idx = if i + 2 < stmt.len()
                && stmt[i + 1].upper == "PASSWORD"
                && stmt[i + 2].kind == SqlTokKind::StringLit
            {
                Some(i + 2)
            } else if i + 3 < stmt.len()
                && stmt[i + 1].upper == "ENCRYPTED"
                && stmt[i + 2].upper == "PASSWORD"
                && stmt[i + 3].kind == SqlTokKind::StringLit
            {
                Some(i + 3)
            } else {
                None
            };
            if let Some(idx) = pwd_idx {
                let pwd = unquote_sql_string(&stmt[idx].text);
                if is_hardcoded_sql_password(&pwd) {
                    emit_finding(
                        findings,
                        "MAPLE-SQL-005",
                        None,
                        FindingTarget::new(
                            "sql",
                            "sql.credential",
                            "WITH PASSWORD",
                            (stmt[i].start, stmt[idx].end),
                        ),
                        source,
                        "SQL statement embeds a hardcoded password literal in `WITH PASSWORD`."
                            .to_string(),
                    );
                }
                i = idx + 1;
                continue;
            }
        }

        // `PASSWORD = '<secret>'` (in CREATE/ALTER LOGIN/USER/ROLE/SERVER)
        if i + 2 < stmt.len()
            && stmt[i].upper == "PASSWORD"
            && stmt[i + 1].kind == SqlTokKind::Eq
            && stmt[i + 2].kind == SqlTokKind::StringLit
            && matches!(stmt[0].upper.as_str(), "CREATE" | "ALTER" | "GRANT" | "SET")
        {
            let pwd = unquote_sql_string(&stmt[i + 2].text);
            if is_hardcoded_sql_password(&pwd) {
                emit_finding(
                    findings,
                    "MAPLE-SQL-005",
                    None,
                    FindingTarget::new(
                        "sql",
                        "sql.credential",
                        "PASSWORD =",
                        (stmt[i].start, stmt[i + 2].end),
                    ),
                    source,
                    "SQL statement embeds a hardcoded password literal (`PASSWORD = '...'`)."
                        .to_string(),
                );
            }
            i += 3;
            continue;
        }

        i += 1;
    }
}

fn is_hardcoded_sql_password(pwd: &str) -> bool {
    let t = pwd.trim();
    if t.is_empty() {
        return false;
    }
    if matches!(t, "?" | "%s" | "$1" | "$2" | ":password" | ":pwd") {
        return false;
    }
    !is_env_or_secret_ref(t) && !is_placeholder_secret(t)
}

pub(super) fn check_sql_insecure_config(
    stmt: &[SqlTok],
    source: &str,
    findings: &mut Vec<IacFinding>,
) {
    let stmt_span = (stmt[0].start, stmt[stmt.len() - 1].end);

    // 1. `SET [GLOBAL] local_infile = 1|ON|TRUE`
    for w in stmt.windows(3) {
        if (w[0].upper == "LOCAL_INFILE" || w[0].upper.ends_with(".LOCAL_INFILE"))
            && w[1].kind == SqlTokKind::Eq
            && is_sql_truthy(&w[2])
        {
            emit_finding(
    findings,
    "MAPLE-SQL-006",
    None,
    FindingTarget::new("sql", "sql.config", "local_infile", (w[0].start, w[2].end)),
    source,
    "Enabling `local_infile` permits arbitrary client file reads via `LOAD DATA LOCAL`."
                    .to_string(),
);
        }
    }

    // 2. `SET TRUSTWORTHY ON`
    for w in stmt.windows(3) {
        if w[0].upper == "SET" && w[1].upper == "TRUSTWORTHY" && w[2].upper == "ON" {
            emit_finding(
    findings,
    "MAPLE-SQL-006",
    None,
    FindingTarget::new("sql", "sql.config", "SET TRUSTWORTHY ON", (w[0].start, w[2].end)),
    source,
    "Enabling `TRUSTWORTHY ON` expands database-to-instance privilege escalation scope."
                    .to_string(),
);
        }
    }

    // 3. `sp_configure 'xp_cmdshell', 1` or direct `xp_cmdshell` invocation
    for (idx, tok) in stmt.iter().enumerate() {
        if tok.upper == "SP_CONFIGURE"
            && idx + 3 < stmt.len()
            && stmt[idx + 1].kind == SqlTokKind::StringLit
            && stmt[idx + 2].kind == SqlTokKind::Comma
        {
            let opt = unquote_sql_string(&stmt[idx + 1].text).to_ascii_lowercase();
            let val_tok = &stmt[idx + 3];
            let bad = (opt == "xp_cmdshell" && is_sql_truthy(val_tok))
                || (opt == "ole automation procedures" && is_sql_truthy(val_tok))
                || (opt == "clr strict security" && is_sql_falsy(val_tok));
            if bad {
                emit_finding(
                    findings,
                    "MAPLE-SQL-006",
                    None,
                    FindingTarget::new("sql", "sql.config", &opt, (tok.start, val_tok.end)),
                    source,
                    format!("Insecure SQL Server configuration via `sp_configure '{opt}'`."),
                );
            }
        } else if tok.upper == "XP_CMDSHELL" {
            emit_finding(
                findings,
                "MAPLE-SQL-006",
                None,
                FindingTarget::new(
                    "sql",
                    "sql.config",
                    "xp_cmdshell",
                    (tok.start, stmt[stmt.len() - 1].end),
                ),
                source,
                "Invocation of `xp_cmdshell` executes operating system commands from SQL."
                    .to_string(),
            );
            break;
        }
    }

    // 4. `SET [GLOBAL|SESSION] sql_mode = ''`
    for w in stmt.windows(3) {
        if (w[0].upper == "SQL_MODE" || w[0].upper.ends_with(".SQL_MODE"))
            && w[1].kind == SqlTokKind::Eq
            && w[2].kind == SqlTokKind::StringLit
            && unquote_sql_string(&w[2].text).trim().is_empty()
        {
            emit_finding(
                findings,
                "MAPLE-SQL-006",
                None,
                FindingTarget::new("sql", "sql.config", "sql_mode", (w[0].start, w[2].end)),
                source,
                "Setting `sql_mode = ''` disables strict SQL data-integrity checks.".to_string(),
            );
        }
    }

    // 5. `REQUIRE NONE`
    for w in stmt.windows(2) {
        if w[0].upper == "REQUIRE" && w[1].upper == "NONE" {
            emit_finding(
                findings,
                "MAPLE-SQL-006",
                None,
                FindingTarget::new("sql", "sql.config", "REQUIRE NONE", (w[0].start, w[1].end)),
                source,
                "`REQUIRE NONE` disables TLS/SSL transport enforcement for the database user."
                    .to_string(),
            );
        }
    }

    // 6. `ALTER SYSTEM SET ssl = off` / `SET ssl = off`
    for w in stmt.windows(3) {
        if w[0].upper == "SSL" && w[1].kind == SqlTokKind::Eq && is_sql_falsy(&w[2]) {
            emit_finding(
                findings,
                "MAPLE-SQL-006",
                None,
                FindingTarget::new("sql", "sql.config", "ssl = off", (w[0].start, w[2].end)),
                source,
                "Database TLS/SSL encryption is explicitly disabled (`ssl = off`).".to_string(),
            );
        }
    }

    // 7. `DISABLE ROW LEVEL SECURITY`
    for w in stmt.windows(4) {
        if w[0].upper == "DISABLE"
            && w[1].upper == "ROW"
            && w[2].upper == "LEVEL"
            && w[3].upper == "SECURITY"
        {
            emit_finding(
                findings,
                "MAPLE-SQL-006",
                None,
                FindingTarget::new("sql", "sql.config", "DISABLE ROW LEVEL SECURITY", stmt_span),
                source,
                "Row-level security is explicitly disabled (`DISABLE ROW LEVEL SECURITY`)."
                    .to_string(),
            );
        }
    }

    // 8. SQLite `PRAGMA [schema.]trusted_schema = ON | 1 | TRUE` or `PRAGMA trusted_schema(ON | 1)`
    //    (Never flags `OFF` / `0` / `FALSE`!)
    if stmt[0].upper == "PRAGMA" {
        let mut emitted_trusted = false;
        for w in stmt.windows(3) {
            if w[0].upper == "TRUSTED_SCHEMA" && w[1].kind == SqlTokKind::Eq && is_sql_truthy(&w[2])
            {
                emit_finding(
    findings,
    "MAPLE-SQL-006",
    None,
    FindingTarget::new("sql", "sql.config", "PRAGMA trusted_schema", (stmt[0].start, w[2].end)),
    source,
    "SQLite `PRAGMA trusted_schema = ON` allows untrusted schema definitions to invoke dangerous SQL functions."
                        .to_string(),
);
                emitted_trusted = true;
                break;
            }
        }
        if !emitted_trusted {
            for w in stmt.windows(4) {
                if w[0].upper == "TRUSTED_SCHEMA"
                    && w[1].kind == SqlTokKind::LParen
                    && is_sql_truthy(&w[2])
                    && w[3].kind == SqlTokKind::RParen
                {
                    emit_finding(
    findings,
    "MAPLE-SQL-006",
    None,
    FindingTarget::new("sql", "sql.config", "PRAGMA trusted_schema", (stmt[0].start, w[3].end)),
    source,
    "SQLite `PRAGMA trusted_schema(ON)` allows untrusted schema definitions to invoke dangerous SQL functions."
                            .to_string(),
);
                    break;
                }
            }
        }
    }

    // 9. MySQL `SET [GLOBAL|SESSION|PERSIST] [@@[global.]]secure_file_priv = ''`
    if matches!(stmt[0].upper.as_str(), "SET" | "ALTER") {
        for w in stmt.windows(3) {
            if (w[0].upper == "SECURE_FILE_PRIV"
                || w[0].upper == "@@SECURE_FILE_PRIV"
                || w[0].upper.ends_with(".SECURE_FILE_PRIV"))
                && w[1].kind == SqlTokKind::Eq
                && w[2].kind == SqlTokKind::StringLit
                && unquote_sql_string(&w[2].text).trim().is_empty()
            {
                emit_finding(
    findings,
    "MAPLE-SQL-006",
    None,
    FindingTarget::new("sql", "sql.config", "secure_file_priv", (w[0].start, w[2].end)),
    source,
    "Setting `secure_file_priv = ''` permits unrestricted server-side file import/export (`LOAD_FILE` / `INTO OUTFILE`)."
                        .to_string(),
);
            }
        }
    }
}

fn is_sql_truthy(tok: &SqlTok) -> bool {
    match tok.kind {
        SqlTokKind::Number => tok.text == "1",
        SqlTokKind::Word => matches!(tok.upper.as_str(), "ON" | "TRUE"),
        SqlTokKind::StringLit => matches!(
            unquote_sql_string(&tok.text).to_ascii_uppercase().as_str(),
            "1" | "ON" | "TRUE"
        ),
        _ => false,
    }
}

fn is_sql_falsy(tok: &SqlTok) -> bool {
    match tok.kind {
        SqlTokKind::Number => tok.text == "0",
        SqlTokKind::Word => matches!(tok.upper.as_str(), "OFF" | "FALSE"),
        SqlTokKind::StringLit => matches!(
            unquote_sql_string(&tok.text).to_ascii_uppercase().as_str(),
            "0" | "OFF" | "FALSE"
        ),
        _ => false,
    }
}
