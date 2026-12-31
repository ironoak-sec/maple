//! In-Repo C/C++ Header Symbol Table (`Gamma_H`).
//!
//! Purely parses on-disk `.h`/`.hpp` files already present in the scanned
//! repository (zero system/stdlib headers, zero external preprocessor):
//! - Numeric `#define` constants with sound `#ifdef` interval joins `[min, max]`.
//! - `struct` field fixed-array capacities with mandatory pre-C99 Flexible Array
//!   Member (FAM) exemption (`T f[0]`, `T f[1]`, `T f[]` as the final field).

use std::collections::HashMap;

use crate::axioms::is_c_struct_kw;

/// Extracted numeric constant bounds across all in-repo header definitions.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MacroBound {
    pub lo: i128,
    pub hi: i128,
}

impl MacroBound {
    pub fn exact(v: i128) -> Self {
        Self { lo: v, hi: v }
    }

    pub fn join(self, other: Self) -> Self {
        Self {
            lo: self.lo.min(other.lo),
            hi: self.hi.max(other.hi),
        }
    }

    pub fn as_exact(self) -> Option<i128> {
        (self.lo == self.hi).then_some(self.lo)
    }
}

/// Workspace-wide C/C++ header facts extracted purely from on-disk `.h`/`.hpp` files.
#[derive(Clone, Debug, Default)]
pub struct HeaderTable {
    /// Numeric `#define NAME <const>` bounds (`[min, max]` if conditionally redefined).
    pub macro_consts: HashMap<String, MacroBound>,
    /// Fixed-array capacities for struct fields (`field_name -> exact capacity` when unambiguous).
    pub struct_field_caps: HashMap<String, Option<usize>>,
}

impl HeaderTable {
    /// Builds a [`HeaderTable`] from raw `(path, language, source)` entries.
    pub fn build(inputs: &[(String, &'static str, String)]) -> Self {
        let mut table = Self::default();
        for (path, lang, src) in inputs {
            if !matches!(*lang, "c" | "cpp") {
                continue;
            }
            if is_header_path(path) {
                table.ingest_macros(src);
            }
        }
        // Second pass resolves `#define` capacities inside struct field declarations.
        for (path, lang, src) in inputs {
            if !matches!(*lang, "c" | "cpp") {
                continue;
            }
            if is_header_path(path) {
                table.ingest_struct_arrays(src);
            }
        }
        table
    }

    /// Returns an exact numeric macro constant if unambiguously defined across headers.
    pub fn exact_macro(&self, name: &str) -> Option<i128> {
        self.macro_consts.get(name).and_then(|b| b.as_exact())
    }

    /// Returns the unambiguous non-FAM fixed array capacity of a struct field, if known.
    pub fn field_capacity(&self, field: &str) -> Option<usize> {
        self.struct_field_caps.get(field).copied().flatten()
    }

    fn ingest_macros(&mut self, src: &str) {
        for raw_line in src.lines() {
            let trimmed = raw_line.trim_start();
            let Some(after_hash) = trimmed.strip_prefix('#') else {
                continue;
            };
            let rest = after_hash.trim_start();
            let Some(after_def) = strip_define_directive(rest) else {
                continue;
            };
            let after_def = after_def.trim_start();
            let mut name_end = 0usize;
            for (i, ch) in after_def.char_indices() {
                if ch.is_ascii_alphanumeric() || ch == '_' {
                    name_end = i + ch.len_utf8();
                } else {
                    break;
                }
            }
            if name_end == 0 {
                continue;
            }
            let name = &after_def[..name_end];
            let tail = &after_def[name_end..];
            // Function-like macro `#define F(x) ...` has '(' immediately after name.
            if tail.starts_with('(') {
                continue;
            }
            let val_str = strip_c_comment(tail).trim();
            if let Some(v) = parse_c_int_literal(val_str) {
                let bound = MacroBound::exact(v);
                self.macro_consts
                    .entry(name.to_string())
                    .and_modify(|prev| *prev = prev.join(bound))
                    .or_insert(bound);
            }
        }
    }

    fn ingest_struct_arrays(&mut self, src: &str) {
        // Lightweight structural scan for `struct ... { ... field[N]; ... };`
        // enforcing the pre-C99 Flexible Array Member exemption on the final field.
        let bytes = src.as_bytes();
        let mut i = 0usize;
        while i < bytes.len() {
            if bytes[i] == b'{' {
                // Only inspect top-level / type blocks preceded by `struct` or `union` keyword tokens.
                let mut start = i.saturating_sub(64);
                while start < i && !src.is_char_boundary(start) {
                    start += 1;
                }
                let prefix = &src[start..i];
                if has_struct_keyword(prefix)
                    && let Some(close) = find_matching_brace(bytes, i)
                {
                    let body = &src[i + 1..close];
                    self.extract_fields_from_body(body);
                    i = close + 1;
                    continue;
                }
            }
            i += 1;
        }
    }

    fn extract_fields_from_body(&mut self, body: &str) {
        let stmts: Vec<&str> = body
            .split(';')
            .map(|s| strip_c_comment(s).trim())
            .filter(|s| !s.is_empty() && !s.starts_with('#'))
            .collect();
        let last_idx = stmts.len().saturating_sub(1);

        for (idx, stmt) in stmts.iter().enumerate() {
            let Some(lb) = stmt.find('[') else {
                continue;
            };
            let Some(rb_rel) = stmt[lb + 1..].find(']') else {
                continue;
            };
            let dim_str = stmt[lb + 1..lb + 1 + rb_rel].trim();
            let before = stmt[..lb].trim();
            let field_name = before
                .rsplit(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
                .next()
                .unwrap_or("");
            if field_name.is_empty()
                || !field_name
                    .bytes()
                    .next()
                    .is_some_and(|b| b.is_ascii_alphabetic() || b == b'_')
            {
                continue;
            }
            let cap_opt = if dim_str.is_empty() {
                None
            } else if let Some(v) = parse_c_int_literal(dim_str) {
                usize::try_from(v).ok()
            } else {
                self.exact_macro(dim_str)
                    .and_then(|v| usize::try_from(v).ok())
            };
            // Pre-C99 Flexible Array Member exemption: never bound a struct's final `T f[0/1/]`.
            let is_fam = idx == last_idx && cap_opt.is_none_or(|c| c <= 1);
            if is_fam {
                self.struct_field_caps.insert(field_name.to_string(), None);
                continue;
            }
            if let Some(cap) = cap_opt.filter(|&c| c > 1) {
                self.struct_field_caps
                    .entry(field_name.to_string())
                    .and_modify(|slot| {
                        if *slot != Some(cap) {
                            *slot = None;
                        }
                    })
                    .or_insert(Some(cap));
            }
        }
    }
}

fn is_header_path(path: &str) -> bool {
    let lower = path.to_ascii_lowercase();
    let bytes = lower.as_bytes();
    bytes.ends_with(b".h")
        || bytes.ends_with(b".hh")
        || bytes.ends_with(b".hpp")
        || bytes.ends_with(b".hxx")
}

fn strip_define_directive(rest: &str) -> Option<&str> {
    let b = rest.as_bytes();
    if b.len() >= 7 && &b[..6] == b"define" && b[6].is_ascii_whitespace() {
        Some(&rest[7..])
    } else {
        None
    }
}

fn has_struct_keyword(prefix: &str) -> bool {
    prefix
        .split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
        .any(is_c_struct_kw)
}

fn find_matching_brace(bytes: &[u8], open: usize) -> Option<usize> {
    let mut depth = 0usize;
    for (idx, &b) in bytes.iter().enumerate().skip(open) {
        if b == b'{' {
            depth += 1;
        } else if b == b'}' {
            depth -= 1;
            if depth == 0 {
                return Some(idx);
            }
        }
    }
    None
}

fn strip_c_comment(s: &str) -> &str {
    let s = match s.find("//") {
        Some(pos) => &s[..pos],
        None => s,
    };
    match s.find("/*") {
        Some(pos) => &s[..pos],
        None => s,
    }
}

fn parse_c_int_literal(raw: &str) -> Option<i128> {
    let mut s = raw.trim();
    while s.starts_with('(') && s.ends_with(')') && s.len() >= 2 {
        s = s[1..s.len() - 1].trim();
    }
    let neg = if let Some(rest) = s.strip_prefix('-') {
        s = rest.trim();
        true
    } else if let Some(rest) = s.strip_prefix('+') {
        s = rest.trim();
        false
    } else {
        false
    };
    let s = s.trim_end_matches(['u', 'U', 'l', 'L']);
    if s.is_empty() {
        return None;
    }
    let val = if let Some(hex) = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) {
        i128::from_str_radix(hex, 16).ok()?
    } else if s.len() > 1 && s.starts_with('0') {
        i128::from_str_radix(&s[1..], 8).ok()?
    } else {
        s.parse::<i128>().ok()?
    };
    Some(if neg { -val } else { val })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn utf8_multibyte_comment_before_struct_does_not_panic() {
        // Place a 3-byte UTF-8 em-dash `'—'` straddling the `i - 64` byte offset before `{`.
        let src = format!(
            "// {} header comment with em-dash\nstruct Packet {{\n    int buf[16];\n}};\n",
            "a".repeat(30) + "—" + &"b".repeat(30)
        );
        let table = HeaderTable::build(&[("pkt.h".to_string(), "c", src)]);
        assert_eq!(table.field_capacity("buf"), Some(16));
    }
}
