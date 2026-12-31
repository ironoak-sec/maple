//! Pure lexical `#define` macro collector for C/C++ object-like macros.
//!
//! Integrates ISO C `<limits.h>` constants (via [`maple_core::axioms::parse_c_limit_const`]),
//! in-repo header bounds (`Gamma_H` via [`maple_core::HeaderTable`]), and file-local
//! `#define NAME VALUE` directives (4-hop resolution, comments & string literals respected).

use std::collections::BTreeMap;

use maple_core::HeaderTable;
use maple_core::axioms::{parse_c_limit_const, parse_c_stdint_limit};

/// Evaluated value of a C/C++ object-like `#define` macro.
#[derive(Clone, Debug)]
pub enum MacroVal {
    Int {
        val: i128,
        is_unsigned: bool,
        is_64bit: bool,
    },
    Ident(String),
    Str(String),
    WideStr(String),
}

/// File-local `#define` symbol table merged with ISO C limits and in-repo `HeaderTable`.
#[derive(Clone, Debug, Default)]
pub struct MacroTable {
    pub defines: BTreeMap<String, MacroVal>,
}

impl MacroTable {
    /// Collect object-like `#define` directives from C/C++ source and fall back to `headers`.
    pub fn from_source(language: &str, source: &str, headers: &HeaderTable) -> Self {
        let mut table = Self::default();
        if !matches!(language, "c" | "cpp") {
            return table;
        }

        // Seed exact numeric constants from in-repo `.h`/`.hpp` headers (`Gamma_H`).
        for (k, b) in &headers.macro_consts {
            if let Some(v) = b.as_exact() {
                let is_64 = v > i32::MAX as i128 || v < i32::MIN as i128;
                table.defines.insert(
                    k.clone(),
                    MacroVal::Int {
                        val: v,
                        is_unsigned: false,
                        is_64bit: is_64,
                    },
                );
            }
        }

        // Scan line by line for file-local `#define NAME VALUE`, respecting conditional
        // `#ifdef` / `#ifndef` / `#if` / `#elif` / `#else` / `#endif` blocks.
        // Pure zero-literal rule: any `#ifdef M` where `M` is not defined in the current
        // file or header table evaluates to `false`, cleanly selecting the `#else` branch!
        let mut raw_defs: BTreeMap<String, String> = BTreeMap::new();
        let mut cond_stack: Vec<(bool, bool)> = Vec::new();
        let mut in_block_comment = false;
        for line in source.lines() {
            let cleaned = strip_line_comments(line, &mut in_block_comment);
            let trimmed = cleaned.trim();
            if !trimmed.starts_with('#') {
                continue;
            }
            let after_hash = trimmed[1..].trim_start();
            let parent_active = cond_stack.last().map(|&(_, b)| b).unwrap_or(true);
            if let Some(rest) = strip_preproc_kw(after_hash, b"ifdef") {
                let sym = first_c_ident(rest.trim_start());
                let is_def = !sym.is_empty()
                    && (raw_defs.contains_key(sym) || table.defines.contains_key(sym));
                cond_stack.push((parent_active, parent_active && is_def));
                continue;
            }
            if let Some(rest) = strip_preproc_kw(after_hash, b"ifndef") {
                let sym = first_c_ident(rest.trim_start());
                let is_def = !sym.is_empty()
                    && (raw_defs.contains_key(sym) || table.defines.contains_key(sym));
                cond_stack.push((parent_active, parent_active && !is_def));
                continue;
            }
            if let Some(rest) = strip_if_directive(after_hash) {
                let expr = rest.trim();
                let cond_true = expr != "0";
                cond_stack.push((parent_active, parent_active && cond_true));
                continue;
            }
            if let Some(rest) = strip_preproc_kw(after_hash, b"elif") {
                if let Some((p, b)) = cond_stack.last_mut() {
                    let expr = rest.trim();
                    *b = *p && !*b && expr != "0";
                }
                continue;
            }
            if is_bare_preproc_kw(after_hash, b"else") {
                if let Some((p, b)) = cond_stack.last_mut() {
                    *b = *p && !*b;
                }
                continue;
            }
            if is_bare_preproc_kw(after_hash, b"endif") {
                cond_stack.pop();
                continue;
            }
            if !parent_active {
                continue;
            }
            let Some(rest) = strip_define_kw(after_hash) else {
                continue;
            };
            let rest = rest.trim_start();
            let name_end = rest
                .find(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
                .unwrap_or(rest.len());
            if name_end == 0 {
                continue;
            }
            let name = &rest[..name_end];
            let after_name = &rest[name_end..];
            // Skip function-like macros `#define F(x) ...`.
            if after_name.starts_with('(') {
                continue;
            }
            let rhs = after_name.trim();
            raw_defs.insert(name.to_string(), rhs.to_string());
        }

        // Resolve up to 4 hops of macro chaining.
        for _ in 0..4 {
            for (name, rhs) in &raw_defs {
                if rhs.is_empty() {
                    continue;
                }
                let rhs_clean = trim_outer_parens(rhs);
                let is_wide = rhs_clean.starts_with("L\"");
                let str_rhs = rhs_clean.strip_prefix('L').unwrap_or(rhs_clean);
                if let Some((n, is_u, is_64)) = parse_c_int_expr(rhs_clean, &table.defines) {
                    table.defines.insert(
                        name.clone(),
                        MacroVal::Int {
                            val: n,
                            is_unsigned: is_u,
                            is_64bit: is_64,
                        },
                    );
                } else if str_rhs.starts_with('"') && str_rhs.ends_with('"') && str_rhs.len() >= 2 {
                    let s = unescape_c_macro_str(&str_rhs[1..str_rhs.len() - 1]);
                    table.defines.insert(
                        name.clone(),
                        if is_wide {
                            MacroVal::WideStr(s)
                        } else {
                            MacroVal::Str(s)
                        },
                    );
                } else if is_c_ident(rhs_clean) {
                    if let Some(resolved) = table.defines.get(rhs_clean).cloned() {
                        table.defines.insert(name.clone(), resolved);
                    } else if let Some(lim) = lookup_iso_c_limit(rhs_clean) {
                        table.defines.insert(name.clone(), lim);
                    } else {
                        table
                            .defines
                            .insert(name.clone(), MacroVal::Ident(rhs_clean.to_string()));
                    }
                }
            }
        }
        table
    }

    /// Looks up a file-local macro, in-repo header macro, or ISO C `<limits.h>`/`<stdint.h>` bound.
    pub fn lookup(&self, name: &str) -> Option<MacroVal> {
        if let Some(v) = self.defines.get(name) {
            return Some(v.clone());
        }
        lookup_iso_c_limit(name)
    }
}

fn lookup_iso_c_limit(name: &str) -> Option<MacroVal> {
    if let Some((val, bits)) = parse_c_limit_const(name) {
        return Some(MacroVal::Int {
            val,
            is_unsigned: false,
            is_64bit: bits >= 64,
        });
    }
    let (val, is_unsigned, is_64bit) = parse_c_stdint_limit(name)?;
    Some(MacroVal::Int {
        val,
        is_unsigned,
        is_64bit,
    })
}

fn strip_define_kw(s: &str) -> Option<&str> {
    strip_preproc_kw(s, b"define")
}

fn strip_preproc_kw<'a>(s: &'a str, kw: &[u8]) -> Option<&'a str> {
    let b = s.as_bytes();
    if b.len() > kw.len() && &b[..kw.len()] == kw && b[kw.len()].is_ascii_whitespace() {
        Some(&s[kw.len() + 1..])
    } else {
        None
    }
}

fn strip_if_directive(s: &str) -> Option<&str> {
    let b = s.as_bytes();
    if b.len() >= 3 && b[0] == b'i' && b[1] == b'f' && (b[2].is_ascii_whitespace() || b[2] == b'(')
    {
        Some(&s[2..])
    } else {
        None
    }
}

fn is_bare_preproc_kw(s: &str, kw: &[u8]) -> bool {
    let b = s.as_bytes();
    b.len() >= kw.len()
        && &b[..kw.len()] == kw
        && (b.len() == kw.len() || b[kw.len()].is_ascii_whitespace())
}

fn first_c_ident(s: &str) -> &str {
    let end = s
        .find(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
        .unwrap_or(s.len());
    &s[..end]
}

fn unescape_c_macro_str(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let mut chars = s.chars();
    while let Some(c) = chars.next() {
        if c == '\\' {
            match chars.next() {
                Some('\\') => out.push('\\'),
                Some('"') => out.push('"'),
                Some('n') => out.push('\n'),
                Some('r') => out.push('\r'),
                Some('t') => out.push('\t'),
                Some('0') => out.push('\0'),
                Some(other) => {
                    out.push('\\');
                    out.push(other);
                }
                None => out.push('\\'),
            }
        } else {
            out.push(c);
        }
    }
    out
}

fn strip_line_comments(line: &str, in_block: &mut bool) -> String {
    let bytes = line.as_bytes();
    let mut out = String::with_capacity(line.len());
    let mut i = 0;
    let mut in_str = false;
    while i < bytes.len() {
        if *in_block {
            if i + 1 < bytes.len() && bytes[i] == b'*' && bytes[i + 1] == b'/' {
                *in_block = false;
                i += 2;
            } else {
                i += 1;
            }
            continue;
        }
        if in_str {
            out.push(bytes[i] as char);
            if bytes[i] == b'\\' && i + 1 < bytes.len() {
                i += 1;
                out.push(bytes[i] as char);
            } else if bytes[i] == b'"' {
                in_str = false;
            }
            i += 1;
            continue;
        }
        if bytes[i] == b'"' {
            in_str = true;
            out.push('"');
            i += 1;
        } else if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'/' {
            break;
        } else if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'*' {
            *in_block = true;
            i += 2;
        } else {
            out.push(bytes[i] as char);
            i += 1;
        }
    }
    out
}

fn trim_outer_parens(mut s: &str) -> &str {
    loop {
        s = s.trim();
        if s.starts_with('(') && s.ends_with(')') && s.len() >= 2 {
            let mut depth = 0i32;
            let mut wraps_all = true;
            for (idx, ch) in s.char_indices() {
                if ch == '(' {
                    depth += 1;
                } else if ch == ')' {
                    depth -= 1;
                    if depth == 0 && idx + 1 < s.len() {
                        wraps_all = false;
                        break;
                    }
                }
            }
            if wraps_all && depth == 0 {
                s = &s[1..s.len() - 1];
                continue;
            }
        }
        return s;
    }
}

fn is_c_ident(s: &str) -> bool {
    let mut chars = s.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    (first.is_ascii_alphabetic() || first == '_')
        && chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
}

fn parse_c_int_literal(s: &str) -> Option<(i128, bool, bool)> {
    let s = s.trim();
    if s.is_empty() {
        return None;
    }
    let (neg, rest) = if let Some(r) = s.strip_prefix('-') {
        (true, r.trim())
    } else if let Some(r) = s.strip_prefix('+') {
        (false, r.trim())
    } else {
        (false, s)
    };
    let suffix_start = rest
        .char_indices()
        .rfind(|&(_, c)| !matches!(c, 'u' | 'U' | 'l' | 'L'))
        .map(|(i, c)| i + c.len_utf8())
        .unwrap_or(0);
    let clean = &rest[..suffix_start];
    let suffix = &rest[suffix_start..];
    let is_unsigned = suffix.contains('u') || suffix.contains('U');
    let is_64bit = suffix.contains('l') || suffix.contains('L');
    let clean_bytes = clean.as_bytes();
    let val =
        if clean_bytes.len() > 2 && clean_bytes[0] == b'0' && matches!(clean_bytes[1], b'x' | b'X')
        {
            i128::from_str_radix(&clean[2..], 16).ok()?
        } else if clean_bytes.len() > 2
            && clean_bytes[0] == b'0'
            && matches!(clean_bytes[1], b'b' | b'B')
        {
            i128::from_str_radix(&clean[2..], 2).ok()?
        } else if clean.starts_with('0')
            && clean.len() > 1
            && clean.chars().all(|c| ('0'..='7').contains(&c))
        {
            i128::from_str_radix(clean, 8).ok()?
        } else {
            clean.parse::<i128>().ok()?
        };
    let signed_val = if neg { -val } else { val };
    let wide = is_64bit || signed_val > i32::MAX as i128 || signed_val < i32::MIN as i128;
    Some((signed_val, is_unsigned, wide))
}

fn parse_c_int_expr(s: &str, env: &BTreeMap<String, MacroVal>) -> Option<(i128, bool, bool)> {
    let s = trim_outer_parens(s);
    if let Some(v) = parse_c_int_literal(s) {
        return Some(v);
    }
    if let Some(MacroVal::Int {
        val,
        is_unsigned,
        is_64bit,
    }) = env.get(s)
    {
        return Some((*val, *is_unsigned, *is_64bit));
    }
    if let Some(MacroVal::Int {
        val,
        is_unsigned,
        is_64bit,
    }) = lookup_iso_c_limit(s)
    {
        return Some((val, is_unsigned, is_64bit));
    }
    for op_str in ["<<", ">>", "+", "-", "*", "/"] {
        if let Some(pos) = s.rfind(op_str)
            && pos > 0
        {
            let lhs = s[..pos].trim();
            let rhs = s[pos + op_str.len()..].trim();
            if let (Some((a, ua, wa)), Some((b, ub, wb))) =
                (parse_c_int_expr(lhs, env), parse_c_int_expr(rhs, env))
            {
                let res = match op_str {
                    "<<" if (0..=62).contains(&b) => a.checked_shl(b as u32)?,
                    ">>" if (0..=62).contains(&b) => a >> (b as u32),
                    "+" => a.saturating_add(b),
                    "-" => a.saturating_sub(b),
                    "*" => a.saturating_mul(b),
                    "/" if b != 0 => a / b,
                    _ => return None,
                };
                return Some((res, ua || ub, wa || wb));
            }
        }
    }
    None
}
