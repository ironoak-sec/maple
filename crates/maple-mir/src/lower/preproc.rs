//! C/C++ preprocessor `#define` extraction & macro expansion, `union` detection,
//! strictly unevaluated `sizeof(...)`, and stack-array declaration parsing.

use std::collections::{HashMap, HashSet};

use ironoak_hir::{BinOp, HirArg, HirExpr, HirFile, HirLiteral};

use crate::ir::{MirInstKind, MirType, Operand, Place, Rvalue};

use super::{FnBuilder, MAX_DEFINE_DEPTH, parse_mir_type, slice_span};

// =============================================================================
// C/C++ Preprocessor `#define` & `union` Extraction
// =============================================================================

/// Extracts simple object-like C/C++ `#define NAME VALUE` definitions.
pub(super) fn extract_c_defines(source: &str) -> HashMap<String, String> {
    let mut out = HashMap::new();
    let logical_lines = join_backslash_lines(source);

    for line in logical_lines {
        let trimmed = line.trim_start();
        let Some(after_hash) = trimmed.strip_prefix('#') else {
            continue;
        };
        let after_hash = after_hash.trim_start();
        let Some(rest) = after_hash.strip_prefix("define") else {
            continue;
        };
        // Require horizontal whitespace after `define`.
        if !rest.starts_with([' ', '\t']) {
            continue;
        }
        let rest = rest.trim_start_matches([' ', '\t']);
        let name_len = rest
            .bytes()
            .take_while(|&b| b.is_ascii_alphanumeric() || b == b'_')
            .count();
        if name_len == 0 {
            continue;
        }
        let name = &rest[..name_len];
        let after_name = &rest[name_len..];
        // Skip function-like macros `#define FOO(x) ...` where `(` immediately follows `NAME`.
        if after_name.starts_with('(') {
            continue;
        }
        let stripped = strip_c_comments(after_name);
        let val = stripped.trim();
        if !val.is_empty() {
            out.insert(name.to_string(), val.to_string());
        }
    }
    out
}

fn join_backslash_lines(source: &str) -> Vec<String> {
    let mut result = Vec::new();
    let mut current = String::new();
    let mut continuing = false;

    for raw_line in source.lines() {
        let line = raw_line.trim_end_matches('\r');
        if let Some(prefix) = line.strip_suffix('\\') {
            current.push_str(prefix);
            current.push(' ');
            continuing = true;
        } else if continuing {
            current.push_str(line);
            result.push(std::mem::take(&mut current));
            continuing = false;
        } else {
            result.push(line.to_string());
        }
    }
    if continuing && !current.is_empty() {
        result.push(current);
    }
    result
}

/// Strips `// ...` and `/* ... */` comments outside string/char literals.
fn strip_c_comments(s: &str) -> String {
    let bytes = s.as_bytes();
    let mut out = String::with_capacity(s.len());
    let mut i = 0;
    let mut in_quote: Option<u8> = None;

    while i < bytes.len() {
        let b = bytes[i];
        if let Some(q) = in_quote {
            out.push(b as char);
            if b == b'\\' && i + 1 < bytes.len() {
                i += 1;
                out.push(bytes[i] as char);
            } else if b == q {
                in_quote = None;
            }
            i += 1;
            continue;
        }
        if b == b'"' || b == b'\'' {
            in_quote = Some(b);
            out.push(b as char);
            i += 1;
            continue;
        }
        if b == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'/' {
            break;
        }
        if b == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'*' {
            i += 2;
            while i + 1 < bytes.len() && !(bytes[i] == b'*' && bytes[i + 1] == b'/') {
                i += 1;
            }
            i = (i + 2).min(bytes.len());
            out.push(' ');
            continue;
        }
        out.push(b as char);
        i += 1;
    }
    out
}

/// Detects C/C++ `union` type names from both `source` and `hir.classes`.
pub(super) fn extract_c_unions(source: &str, hir: &HirFile) -> HashSet<String> {
    let mut unions = HashSet::new();

    for cls in &hir.classes {
        let slice = slice_span(source, cls.span).trim_start();
        if (slice.starts_with("union ")
            || slice.starts_with("union{")
            || slice.starts_with("typedef union"))
            && !cls.name.is_empty()
        {
            unions.insert(cls.name.clone());
            unions.insert(format!("union {}", cls.name));
        }
    }

    // Scan source tokens cleanly (ignoring string/char literals and comments).
    let bytes = source.as_bytes();
    let len = bytes.len();
    let mut i = 0;
    while i < len {
        // Skip comments and string literals.
        if bytes[i] == b'"' || bytes[i] == b'\'' {
            let q = bytes[i];
            i += 1;
            while i < len {
                if bytes[i] == b'\\' {
                    i += 2;
                    continue;
                }
                if bytes[i] == q {
                    i += 1;
                    break;
                }
                i += 1;
            }
            continue;
        }
        if bytes[i] == b'/' && i + 1 < len && bytes[i + 1] == b'/' {
            while i < len && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        if bytes[i] == b'/' && i + 1 < len && bytes[i + 1] == b'*' {
            i += 2;
            while i + 1 < len && !(bytes[i] == b'*' && bytes[i + 1] == b'/') {
                i += 1;
            }
            i = (i + 2).min(len);
            continue;
        }

        if is_ident_start(bytes[i]) {
            let start = i;
            while i < len && is_ident_continue(bytes[i]) {
                i += 1;
            }
            let word = &source[start..i];
            if word == "typedef" {
                let mut j = skip_ws_and_comments(bytes, i);
                if source[j..].starts_with("union")
                    && !bytes.get(j + 5).copied().is_some_and(is_ident_continue)
                {
                    j = skip_ws_and_comments(bytes, j + 5);
                    // Optional tag name before `{`.
                    if j < len && is_ident_start(bytes[j]) {
                        let tag_start = j;
                        while j < len && is_ident_continue(bytes[j]) {
                            j += 1;
                        }
                        let tag = &source[tag_start..j];
                        unions.insert(tag.to_string());
                        unions.insert(format!("union {tag}"));
                        j = skip_ws_and_comments(bytes, j);
                    }
                    // Skip balanced `{ ... }`.
                    if j < len && bytes[j] == b'{' {
                        j = skip_balanced_braces(bytes, j);
                        j = skip_ws_and_comments(bytes, j);
                        if j < len && is_ident_start(bytes[j]) {
                            let alias_start = j;
                            while j < len && is_ident_continue(bytes[j]) {
                                j += 1;
                            }
                            let alias = &source[alias_start..j];
                            unions.insert(alias.to_string());
                        }
                    }
                }
            } else if word == "union" {
                let mut j = skip_ws_and_comments(bytes, i);
                if j < len && is_ident_start(bytes[j]) {
                    let tag_start = j;
                    while j < len && is_ident_continue(bytes[j]) {
                        j += 1;
                    }
                    let tag = &source[tag_start..j];
                    let after_tag = skip_ws_and_comments(bytes, j);
                    if after_tag < len && bytes[after_tag] == b'{' {
                        unions.insert(tag.to_string());
                        unions.insert(format!("union {tag}"));
                    }
                }
            }
            continue;
        }
        i += 1;
    }

    unions
}

fn skip_ws_and_comments(bytes: &[u8], mut i: usize) -> usize {
    let len = bytes.len();
    while i < len {
        if bytes[i].is_ascii_whitespace() {
            i += 1;
        } else if bytes[i] == b'/' && i + 1 < len && bytes[i + 1] == b'/' {
            while i < len && bytes[i] != b'\n' {
                i += 1;
            }
        } else if bytes[i] == b'/' && i + 1 < len && bytes[i + 1] == b'*' {
            i += 2;
            while i + 1 < len && !(bytes[i] == b'*' && bytes[i + 1] == b'/') {
                i += 1;
            }
            i = (i + 2).min(len);
        } else {
            break;
        }
    }
    i
}

fn skip_balanced_braces(bytes: &[u8], mut i: usize) -> usize {
    let len = bytes.len();
    let mut depth = 0u32;
    while i < len {
        match bytes[i] {
            b'{' => depth += 1,
            b'}' => {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    return i + 1;
                }
            }
            b'"' | b'\'' => {
                let q = bytes[i];
                i += 1;
                while i < len {
                    if bytes[i] == b'\\' {
                        i += 2;
                        continue;
                    }
                    if bytes[i] == q {
                        break;
                    }
                    i += 1;
                }
            }
            _ => {}
        }
        i += 1;
    }
    len
}

pub(super) fn is_union_type(unions: &HashSet<String>, raw_ty: &str) -> bool {
    let mut s = raw_ty.trim();
    if s.is_empty() {
        return false;
    }
    if let Some(idx) = s.find('[') {
        s = s[..idx].trim();
    }
    s = s.trim_end_matches(&['*', '&', ' ', '\t'][..]).trim();
    let cleaned: Vec<&str> = s
        .split_whitespace()
        .filter(|t| {
            !matches!(
                *t,
                "const" | "volatile" | "static" | "extern" | "register" | "restrict"
            )
        })
        .collect();
    if cleaned.is_empty() {
        return false;
    }
    if cleaned[0] == "union" {
        return true;
    }
    let joined = cleaned.join(" ");
    unions.contains(&joined)
}

// =============================================================================
// C/C++ Stack Array Declaration Parsing & Standard POSIX Macros
// =============================================================================

/// Parsed C/C++ stack-allocated array declaration (`char buf[100]`, `char buf[FILENAME_MAX]`,
/// `int a[] = {1, 2}`, or VLA `char buf[n]`).
pub(super) struct StackArraySpec {
    pub(super) const_len: Option<u32>,
    pub(super) size_expr: String,
    pub(super) elem_ty_str: String,
}

/// Standard ISO C / POSIX buffer-size macro fallback values (used only when not overridden
/// by an explicit `#define` in the translation unit).
pub(super) fn standard_posix_buffer_macro(name: &str) -> Option<i128> {
    match name {
        "FILENAME_MAX" | "PATH_MAX" => Some(4096),
        "BUFSIZ" => Some(8192),
        "MAX_PATH" => Some(260),
        "NAME_MAX" => Some(255),
        "LINE_MAX" => Some(2048),
        "L_tmpnam" => Some(20),
        _ => None,
    }
}

/// Detects C/C++ stack array declarations (`char buf[100]`, `char buf[FILENAME_MAX] = BASEPATH`,
/// `int a[] = {1, 2}`, or runtime VLA `char buf[n]`).
pub(super) fn detect_stack_array(
    raw_ty: &str,
    decl_slice: &str,
    var_name: &str,
    init: Option<&HirExpr>,
    defines: &HashMap<String, String>,
) -> Option<StackArraySpec> {
    // 1. Check `raw_ty` (ironoak-hir attaches `[N]` to `ty` for C/C++ declarators).
    if let Some(open) = raw_ty.find('[')
        && let Some(rel_close) = raw_ty[open + 1..].find(']')
    {
        let elem_ty_str = raw_ty[..open].trim().to_string();
        let size_expr = raw_ty[open + 1..open + 1 + rel_close].trim();
        let const_len = resolve_array_len(size_expr, init, defines);
        if const_len.is_some() || !size_expr.is_empty() {
            return Some(StackArraySpec {
                const_len,
                size_expr: size_expr.to_string(),
                elem_ty_str,
            });
        }
    }

    // 2. Fallback: inspect LHS of `decl_slice` for `var_name[N]`.
    let lhs = decl_slice.split('=').next().unwrap_or(decl_slice);
    if let Some(name_pos) = lhs.find(var_name) {
        let after_name = lhs[name_pos + var_name.len()..].trim_start();
        if let Some(rest) = after_name.strip_prefix('[')
            && let Some(close) = rest.find(']')
        {
            let size_expr = rest[..close].trim();
            let const_len = resolve_array_len(size_expr, init, defines);
            if const_len.is_some() || !size_expr.is_empty() {
                let elem_ty_str = if !raw_ty.is_empty() {
                    raw_ty
                        .split('[')
                        .next()
                        .unwrap_or(raw_ty)
                        .trim()
                        .to_string()
                } else {
                    lhs[..name_pos].trim().to_string()
                };
                return Some(StackArraySpec {
                    const_len,
                    size_expr: size_expr.to_string(),
                    elem_ty_str,
                });
            }
        }
    }

    None
}

fn resolve_array_len(
    size_expr: &str,
    init: Option<&HirExpr>,
    defines: &HashMap<String, String>,
) -> Option<u32> {
    if !size_expr.is_empty() {
        return eval_const_int_expr(size_expr, defines, 0).and_then(|v| u32::try_from(v).ok());
    }
    // Unsized array with initializer: `int a[] = {1, 2, 3}`, `char s[] = "abc"`, or `#define`.
    match init? {
        HirExpr::List { elements, .. } => Some(elements.len() as u32),
        HirExpr::Lit {
            value: HirLiteral::Str(s),
            ..
        } => Some((s.len() + 1) as u32),
        HirExpr::Ident { name, .. } => {
            let def = defines.get(name)?;
            if let Some(Operand::ConstStr(s)) = parse_c_literal_operand(def) {
                Some((s.len() + 1) as u32)
            } else {
                None
            }
        }
        _ => None,
    }
}

// =============================================================================
// FnBuilder `#define` Macro Expansion & Unevaluated `sizeof(...)` Lowering
// =============================================================================

impl<'m, 'a> FnBuilder<'m, 'a> {
    pub(super) fn lower_define_value(
        &mut self,
        name: &str,
        sp: (u32, u32),
        depth: usize,
    ) -> Option<Operand> {
        if depth >= MAX_DEFINE_DEPTH {
            return None;
        }
        let raw = self.mctx.defines.get(name)?.clone();
        self.lower_c_expr_text(&raw, sp, depth + 1)
    }

    pub(super) fn lower_c_expr_text(
        &mut self,
        text: &str,
        sp: (u32, u32),
        depth: usize,
    ) -> Option<Operand> {
        if depth >= MAX_DEFINE_DEPTH {
            return None;
        }
        let s = strip_outer_parens(text.trim());
        if s.is_empty() {
            return None;
        }
        if let Some(op) = parse_c_literal_operand(s) {
            return Some(op);
        }
        if let Some(arg) = extract_sizeof_arg(s) {
            return Some(self.lower_sizeof_text(arg, sp));
        }
        if is_simple_ident(s) {
            if self.mctx.defines.contains_key(s)
                && let Some(op) = self.lower_define_value(s, sp, depth + 1)
            {
                return Some(op);
            }
            if let Some(v) = standard_posix_buffer_macro(s) {
                return Some(Operand::ConstInt(
                    v,
                    MirType::Int {
                        bits: 64,
                        signed: true,
                    },
                ));
            }
            if let Some(id) = self.lookup_local(s) {
                return Some(Operand::Copy(self.local_place(id)));
            }
            if let Some(&gid) = self.mctx.global_by_name.get(s) {
                return Some(Operand::Copy(Place::Global(gid)));
            }
            return Some(Operand::FnRef(s.to_string()));
        }

        // Parse simple binary arithmetic inside `#define` (e.g. `(3 * sizeof(data) + 2)`).
        if let Some((lhs_s, op, rhs_s)) = split_top_level_arith(s) {
            let lv = self.lower_c_expr_text(lhs_s, sp, depth + 1)?;
            let rv = self.lower_c_expr_text(rhs_s, sp, depth + 1)?;
            let ty = MirType::Int {
                bits: 64,
                signed: true,
            };
            let tmp = self.alloc_temp(ty.clone(), sp);
            self.emit(
                MirInstKind::Assign {
                    dest: tmp,
                    rvalue: Rvalue::BinaryOp {
                        op,
                        left: lv,
                        right: rv,
                        ty,
                    },
                },
                sp,
            );
            return Some(Operand::Copy(Place::Local(tmp)));
        }

        None
    }

    pub(super) fn resolve_define_callee(&self, name: &str, depth: usize) -> String {
        if depth >= MAX_DEFINE_DEPTH {
            return name.to_string();
        }
        if let Some(val) = self.mctx.defines.get(name) {
            let trimmed = strip_outer_parens(val.trim());
            if is_simple_ident(trimmed) {
                return self.resolve_define_callee(trimmed, depth + 1);
            }
        }
        name.to_string()
    }

    // -------------------------------------------------------------------------
    // Unevaluated `sizeof(...)` Lowering (ZERO Deref/Load emission!)
    // -------------------------------------------------------------------------

    pub(super) fn lower_sizeof_call(&mut self, args: &[HirArg], sp: (u32, u32)) -> Operand {
        let Some(first) = args.first() else {
            let tmp = self.alloc_temp(
                MirType::Int {
                    bits: 64,
                    signed: false,
                },
                sp,
            );
            self.emit(
                MirInstKind::Assign {
                    dest: tmp,
                    rvalue: Rvalue::SizeOf(MirType::Unknown),
                },
                sp,
            );
            return Operand::Copy(Place::Local(tmp));
        };
        self.lower_sizeof_expr(&first.value, sp)
    }

    fn lower_sizeof_expr(&mut self, operand: &HirExpr, sp: (u32, u32)) -> Operand {
        let usize_ty = MirType::Int {
            bits: 64,
            signed: false,
        };
        match operand {
            // `sizeof(*ptr)`: NEVER lower `Deref`; peel one pointer level from `ptr`'s type!
            HirExpr::Deref { expr, .. } => {
                let pointee = self.sizeof_pointee_type(expr);
                let tmp = self.alloc_temp(usize_ty, sp);
                self.emit(
                    MirInstKind::Assign {
                        dest: tmp,
                        rvalue: Rvalue::SizeOf(pointee),
                    },
                    sp,
                );
                Operand::Copy(Place::Local(tmp))
            }

            // `sizeof(buf)` or `sizeof(int)` or `sizeof(x)`
            HirExpr::Ident { name, .. } => self.lower_sizeof_ident(name, sp),

            // `sizeof(arr[0])`
            HirExpr::Index { base, .. } => {
                let elem_ty = self.sizeof_pointee_type(base);
                let tmp = self.alloc_temp(usize_ty, sp);
                self.emit(
                    MirInstKind::Assign {
                        dest: tmp,
                        rvalue: Rvalue::SizeOf(elem_ty),
                    },
                    sp,
                );
                Operand::Copy(Place::Local(tmp))
            }

            // `sizeof("hello")` -> `len + 1`
            HirExpr::Lit {
                value: HirLiteral::Str(s),
                ..
            } => Operand::ConstInt((s.len() + 1) as i128, usize_ty),

            // `sizeof(int *)` / `sizeof(unsigned long)` / `sizeof(*p)` as Raw
            HirExpr::Raw { text, .. } => self.lower_sizeof_text(text, sp),

            // Any other expression: infer type without evaluating!
            other => {
                let ty = self.infer_expr_type(other);
                let tmp = self.alloc_temp(usize_ty, sp);
                self.emit(
                    MirInstKind::Assign {
                        dest: tmp,
                        rvalue: Rvalue::SizeOf(ty),
                    },
                    sp,
                );
                Operand::Copy(Place::Local(tmp))
            }
        }
    }

    fn lower_sizeof_ident(&mut self, name: &str, sp: (u32, u32)) -> Operand {
        let usize_ty = MirType::Int {
            bits: 64,
            signed: false,
        };
        if let Some(id) = self.lookup_local(name) {
            if let Some(len) = self.locals[id.index()].stack_array_len {
                let elem_bytes = self
                    .local_raw_tys
                    .get(&id)
                    .map(|rt| {
                        let base = rt.split('[').next().unwrap_or(rt).trim();
                        parse_mir_type(self.mctx.lang, base)
                            .byte_width()
                            .unwrap_or(1)
                            .max(1)
                    })
                    .unwrap_or_else(|| {
                        self.locals[id.index()]
                            .ty
                            .pointee_type()
                            .byte_width()
                            .unwrap_or(1)
                            .max(1)
                    });
                return Operand::ConstInt((len as i128) * (elem_bytes as i128), usize_ty);
            }
            let ty = self.locals[id.index()].ty.clone();
            let tmp = self.alloc_temp(usize_ty, sp);
            self.emit(
                MirInstKind::Assign {
                    dest: tmp,
                    rvalue: Rvalue::SizeOf(ty),
                },
                sp,
            );
            return Operand::Copy(Place::Local(tmp));
        }

        if let Some(&gid) = self.mctx.global_by_name.get(name) {
            let ty = self.mctx.globals[gid.index()].ty.clone();
            let tmp = self.alloc_temp(usize_ty, sp);
            self.emit(
                MirInstKind::Assign {
                    dest: tmp,
                    rvalue: Rvalue::SizeOf(ty),
                },
                sp,
            );
            return Operand::Copy(Place::Local(tmp));
        }

        // Check `#define` type/value alias (e.g. `#define SRC_STRING "AAA"`).
        if let Some(def_val) = self.mctx.defines.get(name).cloned() {
            let trimmed = strip_outer_parens(def_val.trim());
            if let Some(Operand::ConstStr(s)) = parse_c_literal_operand(trimmed) {
                return Operand::ConstInt((s.len() + 1) as i128, usize_ty);
            }
            let ty = parse_mir_type(self.mctx.lang, trimmed);
            if ty != MirType::Unknown {
                let tmp = self.alloc_temp(usize_ty, sp);
                self.emit(
                    MirInstKind::Assign {
                        dest: tmp,
                        rvalue: Rvalue::SizeOf(ty),
                    },
                    sp,
                );
                return Operand::Copy(Place::Local(tmp));
            }
        }

        let ty = parse_mir_type(self.mctx.lang, name);
        let tmp = self.alloc_temp(usize_ty, sp);
        self.emit(
            MirInstKind::Assign {
                dest: tmp,
                rvalue: Rvalue::SizeOf(ty),
            },
            sp,
        );
        Operand::Copy(Place::Local(tmp))
    }

    pub(super) fn lower_sizeof_text(&mut self, text: &str, sp: (u32, u32)) -> Operand {
        let usize_ty = MirType::Int {
            bits: 64,
            signed: false,
        };
        let inner = strip_outer_parens(text.trim());
        // `sizeof(*ptr)` in raw text.
        if let Some(after_star) = inner.strip_prefix('*') {
            let var = strip_outer_parens(after_star.trim());
            let pointee = self.pointee_type_of_name(var);
            let tmp = self.alloc_temp(usize_ty, sp);
            self.emit(
                MirInstKind::Assign {
                    dest: tmp,
                    rvalue: Rvalue::SizeOf(pointee),
                },
                sp,
            );
            return Operand::Copy(Place::Local(tmp));
        }
        // `sizeof(arr[0])` in raw text.
        if let Some(br) = inner.find('[') {
            let base = inner[..br].trim();
            if is_simple_ident(base)
                && (self.lookup_local(base).is_some()
                    || self.mctx.global_by_name.contains_key(base))
            {
                let elem = self.pointee_type_of_name(base);
                let tmp = self.alloc_temp(usize_ty, sp);
                self.emit(
                    MirInstKind::Assign {
                        dest: tmp,
                        rvalue: Rvalue::SizeOf(elem),
                    },
                    sp,
                );
                return Operand::Copy(Place::Local(tmp));
            }
        }
        // `sizeof("abc")`
        if let Some(Operand::ConstStr(s)) = parse_c_literal_operand(inner) {
            return Operand::ConstInt((s.len() + 1) as i128, usize_ty);
        }
        if is_simple_ident(inner) {
            return self.lower_sizeof_ident(inner, sp);
        }
        let ty = parse_mir_type(self.mctx.lang, inner);
        let tmp = self.alloc_temp(usize_ty, sp);
        self.emit(
            MirInstKind::Assign {
                dest: tmp,
                rvalue: Rvalue::SizeOf(ty),
            },
            sp,
        );
        Operand::Copy(Place::Local(tmp))
    }

    fn sizeof_pointee_type(&self, expr: &HirExpr) -> MirType {
        match expr {
            HirExpr::Ident { name, .. } => self.pointee_type_of_name(name),
            HirExpr::Deref { expr: inner, .. } => {
                // `sizeof(**pp)` -> peel two pointer levels.
                let once = self.sizeof_pointee_type(inner);
                once.pointee_type()
            }
            HirExpr::Cast { ty, .. } => peel_one_pointer_type(self.mctx.lang, ty),
            other => self.infer_expr_type(other).pointee_type(),
        }
    }

    fn pointee_type_of_name(&self, name: &str) -> MirType {
        if let Some(id) = self.lookup_local(name) {
            if let Some(raw_ty) = self.local_raw_tys.get(&id) {
                return peel_one_pointer_type(self.mctx.lang, raw_ty);
            }
            return self.locals[id.index()].ty.pointee_type();
        }
        if let Some(&gid) = self.mctx.global_by_name.get(name) {
            if let Some(raw_ty) = self.mctx.global_raw_tys.get(&gid) {
                return peel_one_pointer_type(self.mctx.lang, raw_ty);
            }
            return self.mctx.globals[gid.index()].ty.pointee_type();
        }
        MirType::Unknown
    }
}

// =============================================================================
// C/C++ Literal, Expression & Identifier Parsing Helpers
// =============================================================================

pub(super) fn peel_one_pointer_type(lang: &str, raw_ty: &str) -> MirType {
    let s = raw_ty.trim();
    if let Some(br) = s.find('[') {
        return parse_mir_type(lang, s[..br].trim());
    }
    if let Some(stripped) = s.strip_suffix('&') {
        return peel_one_pointer_type(lang, stripped.trim());
    }
    if let Some(stripped) = s.strip_suffix('*') {
        return parse_mir_type(lang, stripped.trim());
    }
    parse_mir_type(lang, s).pointee_type()
}

pub(super) fn extract_sizeof_arg(text: &str) -> Option<&str> {
    let t = text.trim();
    let rest = t.strip_prefix("sizeof")?;
    if rest.starts_with(|c: char| c.is_ascii_alphanumeric() || c == '_') {
        return None;
    }
    let rest = rest.trim();
    if rest.is_empty() {
        return None;
    }
    Some(strip_outer_parens(rest))
}

pub(super) fn strip_outer_parens(mut s: &str) -> &str {
    loop {
        let t = s.trim();
        if t.len() >= 2 && t.starts_with('(') && t.ends_with(')') && parens_match_outer(t) {
            s = &t[1..t.len() - 1];
        } else {
            return t;
        }
    }
}

fn parens_match_outer(s: &str) -> bool {
    let bytes = s.as_bytes();
    let mut depth = 0i32;
    let mut in_quote: Option<u8> = None;
    for (i, &b) in bytes.iter().enumerate() {
        if let Some(q) = in_quote {
            if b == q && (i == 0 || bytes[i - 1] != b'\\') {
                in_quote = None;
            }
            continue;
        }
        if b == b'"' || b == b'\'' {
            in_quote = Some(b);
            continue;
        }
        if b == b'(' {
            depth += 1;
        } else if b == b')' {
            depth -= 1;
            if depth == 0 && i + 1 < bytes.len() {
                return false;
            }
        }
    }
    depth == 0
}

pub(super) fn parse_c_literal_operand(s: &str) -> Option<Operand> {
    let t = strip_outer_parens(s.trim());
    if t.is_empty() {
        return None;
    }
    if matches!(t, "NULL" | "nullptr") {
        return Some(Operand::ConstNull);
    }
    if t == "true" {
        return Some(Operand::ConstBool(true));
    }
    if t == "false" {
        return Some(Operand::ConstBool(false));
    }
    // Wide/UTF string literals: `"..."`, `L"..."`, `u"..."`, `U"..."`, `u8"..."`.
    let str_body = t
        .strip_prefix("u8\"")
        .or_else(|| t.strip_prefix("L\""))
        .or_else(|| t.strip_prefix("u\""))
        .or_else(|| t.strip_prefix("U\""))
        .or_else(|| t.strip_prefix('"'));
    if let Some(after_open) = str_body
        && let Some(inner) = after_open.strip_suffix('"')
    {
        return Some(Operand::ConstStr(unescape_c_str(inner)));
    }
    // Char literal `'x'` / `L'x'`.
    let char_body = t.strip_prefix("L'").or_else(|| t.strip_prefix('\''));
    if let Some(after_open) = char_body
        && let Some(inner) = after_open.strip_suffix('\'')
    {
        let unesc = unescape_c_str(inner);
        if let Some(ch) = unesc.chars().next() {
            return Some(Operand::ConstInt(
                ch as i128,
                MirType::Int {
                    bits: 8,
                    signed: true,
                },
            ));
        }
    }
    // Integer literal (decimal, hex, binary, octal, with optional sign & u/l suffixes).
    if let Some((v, signed)) = parse_c_int_literal(t) {
        return Some(Operand::ConstInt(v, MirType::Int { bits: 64, signed }));
    }
    // Float literal.
    let f_trim = t.trim_end_matches(['f', 'F', 'l', 'L']);
    if (f_trim.contains('.') || f_trim.contains('e') || f_trim.contains('E'))
        && let Ok(fv) = f_trim.parse::<f64>()
    {
        return Some(Operand::ConstFloat(fv, MirType::Float { bits: 64 }));
    }
    None
}

fn parse_c_int_literal(s: &str) -> Option<(i128, bool)> {
    let t = s.trim();
    let (neg, rest) = if let Some(r) = t.strip_prefix('-') {
        (true, r.trim_start())
    } else if let Some(r) = t.strip_prefix('+') {
        (false, r.trim_start())
    } else {
        (false, t)
    };
    let lower_suffix = rest.trim_end_matches(['u', 'U', 'l', 'L']);
    let unsigned = rest[lower_suffix.len()..].contains(['u', 'U']);
    if lower_suffix.is_empty() {
        return None;
    }
    let cleaned = lower_suffix.replace('\'', "");
    let raw = if let Some(hex) = cleaned
        .strip_prefix("0x")
        .or_else(|| cleaned.strip_prefix("0X"))
    {
        i128::from_str_radix(hex, 16).ok()?
    } else if let Some(bin) = cleaned
        .strip_prefix("0b")
        .or_else(|| cleaned.strip_prefix("0B"))
    {
        i128::from_str_radix(bin, 2).ok()?
    } else if cleaned.len() > 1
        && cleaned.starts_with('0')
        && cleaned.bytes().all(|b| (b'0'..=b'7').contains(&b))
    {
        i128::from_str_radix(&cleaned[1..], 8).ok()?
    } else {
        cleaned.parse::<i128>().ok()?
    };
    Some((if neg { -raw } else { raw }, !unsigned))
}

fn unescape_c_str(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let mut chars = s.chars();
    while let Some(c) = chars.next() {
        if c == '\\' {
            match chars.next() {
                Some('n') => out.push('\n'),
                Some('r') => out.push('\r'),
                Some('t') => out.push('\t'),
                Some('0') => out.push('\0'),
                Some('\\') => out.push('\\'),
                Some('"') => out.push('"'),
                Some('\'') => out.push('\''),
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

pub(super) fn eval_const_int_expr(
    s: &str,
    defines: &HashMap<String, String>,
    depth: usize,
) -> Option<i128> {
    if depth >= MAX_DEFINE_DEPTH {
        return None;
    }
    let t = strip_outer_parens(s.trim());
    if let Some((v, _)) = parse_c_int_literal(t) {
        return Some(v);
    }
    if is_simple_ident(t) {
        if let Some(def) = defines.get(t) {
            return eval_const_int_expr(def, defines, depth + 1);
        }
        return standard_posix_buffer_macro(t);
    }
    if let Some((lhs, op, rhs)) = split_top_level_arith(t) {
        let lv = eval_const_int_expr(lhs, defines, depth + 1)?;
        let rv = eval_const_int_expr(rhs, defines, depth + 1)?;
        return match op {
            BinOp::Add => lv.checked_add(rv),
            BinOp::Sub => lv.checked_sub(rv),
            BinOp::Mul => lv.checked_mul(rv),
            BinOp::Div if rv != 0 => lv.checked_div(rv),
            BinOp::Mod if rv != 0 => lv.checked_rem(rv),
            BinOp::Shl => u32::try_from(rv).ok().and_then(|s| lv.checked_shl(s)),
            BinOp::Shr => u32::try_from(rv).ok().and_then(|s| lv.checked_shr(s)),
            _ => None,
        };
    }
    None
}

/// Splits a simple arithmetic expression at the lowest-precedence top-level operator.
fn split_top_level_arith(s: &str) -> Option<(&str, BinOp, &str)> {
    let bytes = s.as_bytes();
    let mut best: Option<(usize, usize, BinOp, u8)> = None;
    let mut depth = 0i32;
    let mut in_quote: Option<u8> = None;
    let mut i = 0;

    while i < bytes.len() {
        let b = bytes[i];
        if let Some(q) = in_quote {
            if b == q && (i == 0 || bytes[i - 1] != b'\\') {
                in_quote = None;
            }
            i += 1;
            continue;
        }
        if b == b'"' || b == b'\'' {
            in_quote = Some(b);
            i += 1;
            continue;
        }
        if b == b'(' {
            depth += 1;
            i += 1;
            continue;
        }
        if b == b')' {
            depth -= 1;
            i += 1;
            continue;
        }
        if depth == 0 && i > 0 {
            let cand = if b == b'<' && i + 1 < bytes.len() && bytes[i + 1] == b'<' {
                Some((2, BinOp::Shl, 1u8))
            } else if b == b'>' && i + 1 < bytes.len() && bytes[i + 1] == b'>' {
                Some((2, BinOp::Shr, 1u8))
            } else if b == b'+' {
                Some((1, BinOp::Add, 2u8))
            } else if b == b'-' {
                Some((1, BinOp::Sub, 2u8))
            } else if b == b'*' {
                Some((1, BinOp::Mul, 3u8))
            } else if b == b'/' {
                Some((1, BinOp::Div, 3u8))
            } else if b == b'%' {
                Some((1, BinOp::Mod, 3u8))
            } else {
                None
            };
            if let Some((op_len, op, prec)) = cand {
                let lhs = s[..i].trim();
                let rhs = s[i + op_len..].trim();
                if !lhs.is_empty() && !rhs.is_empty() {
                    let take = match best {
                        None => true,
                        Some((_, _, _, best_prec)) => prec <= best_prec,
                    };
                    if take {
                        best = Some((i, op_len, op, prec));
                    }
                }
                i += op_len;
                continue;
            }
        }
        i += 1;
    }

    let (pos, op_len, op, _) = best?;
    Some((s[..pos].trim(), op, s[pos + op_len..].trim()))
}

#[inline]
pub(super) fn is_ident_start(b: u8) -> bool {
    b.is_ascii_alphabetic() || b == b'_'
}

#[inline]
pub(super) fn is_ident_continue(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

pub(super) fn is_simple_ident(s: &str) -> bool {
    let bytes = s.as_bytes();
    !bytes.is_empty()
        && is_ident_start(bytes[0])
        && bytes[1..].iter().all(|&b| is_ident_continue(b))
}

pub(super) fn contains_single_amp(s: &str) -> bool {
    let bytes = s.as_bytes();
    for i in 0..bytes.len() {
        if bytes[i] == b'&' {
            let prev_amp = i > 0 && bytes[i - 1] == b'&';
            let next_amp = i + 1 < bytes.len() && bytes[i + 1] == b'&';
            if !prev_amp && !next_amp {
                return true;
            }
        }
    }
    false
}

pub(super) fn count_leading_derefs(slice: &str) -> usize {
    let lhs = slice.split('=').next().unwrap_or(slice).trim_start();
    lhs.bytes().take_while(|&b| b == b'*').count()
}
