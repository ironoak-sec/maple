//! Comment-stripped, quote-aware SQL lexer and token utilities.

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum SqlTokKind {
    Word,
    StringLit,
    Number,
    LParen,
    RParen,
    Comma,
    Semi,
    Plus,
    Concat,
    Eq,
    Assign,
    At,
    Dot,
    Other,
}

#[derive(Debug, Clone)]
pub(super) struct SqlTok {
    pub(super) kind: SqlTokKind,
    pub(super) text: String,
    pub(super) upper: String,
    pub(super) start: usize,
    pub(super) end: usize,
}

pub(super) fn tokenize_sql(source: &str) -> Vec<SqlTok> {
    let b = source.as_bytes();
    let len = b.len();
    let mut toks = Vec::new();
    let mut i = 0;

    while i < len {
        match b[i] {
            b' ' | b'\t' | b'\r' | b'\n' => i += 1,
            // `--` line comment
            b'-' if i + 1 < len && b[i + 1] == b'-' => {
                i += 2;
                while i < len && b[i] != b'\n' && b[i] != b'\r' {
                    i += 1;
                }
            }
            // `/* ... */` block comment
            b'/' if i + 1 < len && b[i + 1] == b'*' => {
                i += 2;
                while i + 1 < len && !(b[i] == b'*' && b[i + 1] == b'/') {
                    i += 1;
                }
                i = if i + 1 < len { i + 2 } else { len };
            }
            // Single-quoted string literal (including T-SQL `N'...'` handled below)
            b'\'' => {
                let start = i;
                i += 1;
                while i < len {
                    if b[i] == b'\'' {
                        if i + 1 < len && b[i + 1] == b'\'' {
                            i += 2;
                            continue;
                        }
                        i += 1;
                        break;
                    }
                    i += 1;
                }
                let text = source[start..i].to_string();
                let upper = text.to_ascii_uppercase();
                toks.push(SqlTok {
                    kind: SqlTokKind::StringLit,
                    text,
                    upper,
                    start,
                    end: i,
                });
            }
            // T-SQL `N'...'` national string literal
            b'N' | b'n' if i + 1 < len && b[i + 1] == b'\'' => {
                let start = i;
                i += 2;
                while i < len {
                    if b[i] == b'\'' {
                        if i + 1 < len && b[i + 1] == b'\'' {
                            i += 2;
                            continue;
                        }
                        i += 1;
                        break;
                    }
                    i += 1;
                }
                let text = source[start..i].to_string();
                let upper = text.to_ascii_uppercase();
                toks.push(SqlTok {
                    kind: SqlTokKind::StringLit,
                    text,
                    upper,
                    start,
                    end: i,
                });
            }
            // Double-quoted or backtick identifier
            b'"' | b'`' => {
                let q = b[i];
                let start = i;
                i += 1;
                while i < len && b[i] != q {
                    i += 1;
                }
                if i < len {
                    i += 1;
                }
                let text = source[start..i].to_string();
                let upper = text.to_ascii_uppercase();
                toks.push(SqlTok {
                    kind: SqlTokKind::Word,
                    text,
                    upper,
                    start,
                    end: i,
                });
            }
            // Bracket identifier `[foo]`
            b'[' => {
                let start = i;
                i += 1;
                while i < len && b[i] != b']' {
                    i += 1;
                }
                if i < len {
                    i += 1;
                }
                let text = source[start..i].to_string();
                let upper = text.to_ascii_uppercase();
                toks.push(SqlTok {
                    kind: SqlTokKind::Word,
                    text,
                    upper,
                    start,
                    end: i,
                });
            }
            b'|' if i + 1 < len && b[i + 1] == b'|' => {
                toks.push(SqlTok {
                    kind: SqlTokKind::Concat,
                    text: "||".to_string(),
                    upper: "||".to_string(),
                    start: i,
                    end: i + 2,
                });
                i += 2;
            }
            b':' if i + 1 < len && b[i + 1] == b'=' => {
                toks.push(SqlTok {
                    kind: SqlTokKind::Assign,
                    text: ":=".to_string(),
                    upper: ":=".to_string(),
                    start: i,
                    end: i + 2,
                });
                i += 2;
            }
            b'(' => {
                toks.push(SqlTok {
                    kind: SqlTokKind::LParen,
                    text: "(".to_string(),
                    upper: "(".to_string(),
                    start: i,
                    end: i + 1,
                });
                i += 1;
            }
            b')' => {
                toks.push(SqlTok {
                    kind: SqlTokKind::RParen,
                    text: ")".to_string(),
                    upper: ")".to_string(),
                    start: i,
                    end: i + 1,
                });
                i += 1;
            }
            b',' => {
                toks.push(SqlTok {
                    kind: SqlTokKind::Comma,
                    text: ",".to_string(),
                    upper: ",".to_string(),
                    start: i,
                    end: i + 1,
                });
                i += 1;
            }
            b';' => {
                toks.push(SqlTok {
                    kind: SqlTokKind::Semi,
                    text: ";".to_string(),
                    upper: ";".to_string(),
                    start: i,
                    end: i + 1,
                });
                i += 1;
            }
            b'+' => {
                toks.push(SqlTok {
                    kind: SqlTokKind::Plus,
                    text: "+".to_string(),
                    upper: "+".to_string(),
                    start: i,
                    end: i + 1,
                });
                i += 1;
            }
            b'=' => {
                toks.push(SqlTok {
                    kind: SqlTokKind::Eq,
                    text: "=".to_string(),
                    upper: "=".to_string(),
                    start: i,
                    end: i + 1,
                });
                i += 1;
            }
            b'.' => {
                toks.push(SqlTok {
                    kind: SqlTokKind::Dot,
                    text: ".".to_string(),
                    upper: ".".to_string(),
                    start: i,
                    end: i + 1,
                });
                i += 1;
            }
            // `@var` / `@@var` vs standalone `@` (as in `'root'@'%'`)
            b'@' => {
                if i + 1 < len
                    && (b[i + 1].is_ascii_alphabetic() || b[i + 1] == b'_' || b[i + 1] == b'@')
                {
                    let start = i;
                    i += 1;
                    if i < len && b[i] == b'@' {
                        i += 1;
                    }
                    while i < len && (b[i].is_ascii_alphanumeric() || b[i] == b'_') {
                        i += 1;
                    }
                    let text = source[start..i].to_string();
                    let upper = text.to_ascii_uppercase();
                    toks.push(SqlTok {
                        kind: SqlTokKind::Word,
                        text,
                        upper,
                        start,
                        end: i,
                    });
                } else {
                    toks.push(SqlTok {
                        kind: SqlTokKind::At,
                        text: "@".to_string(),
                        upper: "@".to_string(),
                        start: i,
                        end: i + 1,
                    });
                    i += 1;
                }
            }
            b'0'..=b'9' => {
                let start = i;
                while i < len && (b[i].is_ascii_digit() || b[i] == b'.') {
                    i += 1;
                }
                let text = source[start..i].to_string();
                let upper = text.to_ascii_uppercase();
                toks.push(SqlTok {
                    kind: SqlTokKind::Number,
                    text,
                    upper,
                    start,
                    end: i,
                });
            }
            c if c.is_ascii_alphabetic() || c == b'_' || c == b'$' || c == b':' => {
                let start = i;
                i += 1;
                while i < len && (b[i].is_ascii_alphanumeric() || b[i] == b'_' || b[i] == b'$') {
                    i += 1;
                }
                let text = source[start..i].to_string();
                let upper = text.to_ascii_uppercase();
                toks.push(SqlTok {
                    kind: SqlTokKind::Word,
                    text,
                    upper,
                    start,
                    end: i,
                });
            }
            _ => {
                let start = i;
                i += 1;
                let text = source[start..i].to_string();
                let upper = text.to_ascii_uppercase();
                toks.push(SqlTok {
                    kind: SqlTokKind::Other,
                    text,
                    upper,
                    start,
                    end: i,
                });
            }
        }
    }
    toks
}

pub(super) fn unquote_sql_string(raw: &str) -> String {
    let t = raw.trim();
    let stripped = t
        .strip_prefix("N'")
        .or_else(|| t.strip_prefix("n'"))
        .map(|r| format!("'{r}"))
        .unwrap_or_else(|| t.to_string());
    if stripped.len() >= 2 && stripped.starts_with('\'') && stripped.ends_with('\'') {
        stripped[1..stripped.len() - 1].replace("''", "'")
    } else {
        stripped
    }
}

pub(super) fn find_matching_rparen(stmt: &[SqlTok], lparen_idx: usize) -> usize {
    let mut depth = 0usize;
    for (idx, tok) in stmt.iter().enumerate().skip(lparen_idx) {
        match tok.kind {
            SqlTokKind::LParen => depth += 1,
            SqlTokKind::RParen => {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    return idx;
                }
            }
            _ => {}
        }
    }
    stmt.len()
}

pub(super) fn is_sql_identical_literal_eq(lhs: &SqlTok, rhs: &SqlTok) -> bool {
    match (&lhs.kind, &rhs.kind) {
        (SqlTokKind::Number, SqlTokKind::Number) => lhs.text == rhs.text,
        (SqlTokKind::StringLit, SqlTokKind::StringLit) => {
            unquote_sql_string(&lhs.text) == unquote_sql_string(&rhs.text)
        }
        _ => false,
    }
}
