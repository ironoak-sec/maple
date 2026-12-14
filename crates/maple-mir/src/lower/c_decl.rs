//! Pure syntactic C/C++ inline local function-pointer declarator recovery & lowering.
//!
//! Handles ISO C/C++ inline function-pointer declarations of the form
//! `RetType (*name)(ParamTypes...) [= init];`:
//! - In C, `ironoak-hir` drops `declaration` nodes using `ordinary_function_pointer_declarator`,
//!   so we recover them from the function's C CST (fast-pathed when the function contains no `(*`)
//!   with exact `compound_statement` scoping and source-order interleaving.
//! - In C++, `ironoak-hir` lowers `void (*fp)(char *) = fn;` as `Assign { target: Wildcard, .. }`
//!   and uninitialized `void (*fp)(char *);` as `Expr(Call { .. })`, both of which carry the exact
//!   declaration span in `source`.

use ironoak::NodeRef;
use ironoak_hir::{HirExpr, Span};

use crate::ir::{MirInstKind, MirType, Operand, Place, Rvalue};

use super::preproc::{is_ident_continue, is_simple_ident, strip_outer_parens};
use super::stmt::LocalDecl;
use super::switch::with_cached_parser;
use super::{FnBuilder, slice_span, span_tuple};

#[derive(Clone, Debug)]
pub(super) struct PendingFnPtrDecl {
    pub(super) span: (u32, u32),
    pub(super) enclosing_block: (u32, u32),
    pub(super) is_outer_block: bool,
    pub(super) name: String,
    pub(super) init_rhs: Option<String>,
    pub(super) emitted: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct ParsedFnPtrDecl {
    pub(super) name: String,
    pub(super) init_rhs: Option<String>,
}

/// Scans a C function's CST for inline local function-pointer declarations
/// (`ordinary_function_pointer_declarator` inside `declaration`) that `ironoak-hir` dropped.
pub(super) fn extract_c_fn_ptr_decls(source: &str, fn_span: (u32, u32)) -> Vec<PendingFnPtrDecl> {
    let start = (fn_span.0 as usize).min(source.len());
    let end = (fn_span.1 as usize).min(source.len());
    if start >= end || !source.is_char_boundary(start) || !source.is_char_boundary(end) {
        return Vec::new();
    }
    let fn_text = &source[start..end];
    // Fast path: 99%+ of functions contain no function-pointer declarator.
    if !fn_text.contains('(') || !fn_text.contains('*') {
        return Vec::new();
    }

    with_cached_parser("c", |parser| {
        let Ok(tree) = parser.parse(fn_text) else {
            return Vec::new();
        };
        let mut out = Vec::new();
        walk_c_decls(tree.root(), fn_text, start, None, 0, &mut out);
        out
    })
    .unwrap_or_default()
}

fn walk_c_decls(
    node: NodeRef<'_, '_>,
    fn_text: &str,
    orig_base: usize,
    cur_block: Option<(u32, u32)>,
    block_depth: usize,
    out: &mut Vec<PendingFnPtrDecl>,
) {
    let kind = node.kind();
    if kind == "compound_statement" {
        let r = node.byte_range();
        let next_block = Some(((orig_base + r.start) as u32, (orig_base + r.end) as u32));
        for ch in node.children() {
            walk_c_decls(ch, fn_text, orig_base, next_block, block_depth + 1, out);
        }
        return;
    }

    if kind == "declaration"
        && let Some(block_span) = cur_block
        && has_direct_fn_ptr_declarator(node)
    {
        let r = node.byte_range();
        if r.start < r.end && r.end <= fn_text.len() {
            let decl_text = &fn_text[r.start..r.end];
            if let Some(parsed) = parse_c_fn_ptr_decl(decl_text) {
                out.push(PendingFnPtrDecl {
                    span: ((orig_base + r.start) as u32, (orig_base + r.end) as u32),
                    enclosing_block: block_span,
                    is_outer_block: block_depth == 1,
                    name: parsed.name,
                    init_rhs: parsed.init_rhs,
                    emitted: false,
                });
            }
        }
        return;
    }

    for ch in node.children() {
        walk_c_decls(ch, fn_text, orig_base, cur_block, block_depth, out);
    }
}

fn has_direct_fn_ptr_declarator(decl_node: NodeRef<'_, '_>) -> bool {
    for ch in decl_node.children() {
        match ch.kind() {
            "ordinary_function_pointer_declarator" => return true,
            "compound_statement" | "type_definition" => {}
            _ => {
                if has_direct_fn_ptr_declarator(ch) {
                    return true;
                }
            }
        }
    }
    false
}

/// Pure syntactic parser for C/C++ inline function-pointer declarators:
/// `<ret_type_specs> (* [qualifiers] <name>) (<param_list>) [= <init_expr>][;]`
pub(super) fn parse_c_fn_ptr_decl(slice: &str) -> Option<ParsedFnPtrDecl> {
    let s = slice.trim().trim_end_matches(';').trim();
    if s.is_empty() {
        return None;
    }

    // Reject typedefs and control-flow/jump statements.
    for kw in [
        "typedef", "return", "if", "while", "for", "switch", "case", "else", "do", "goto", "delete",
    ] {
        if starts_with_word(s, kw) {
            return None;
        }
    }

    let lp = s.find('(')?;
    let before = s[..lp].trim();
    // Must have a non-empty return-type specifier prefix (excludes calls like `(*fp)(x)`
    // and casts like `(void (*)(int))x`).
    if before.is_empty() || !is_valid_type_prefix(before) {
        return None;
    }

    let rp = find_matching_paren(s, lp)?;
    let inner = s[lp + 1..rp].trim();
    let name = extract_fn_ptr_name(inner)?;

    // Immediately after `(*name)` must be the parameter list `(...)`.
    let after_name = &s[rp + 1..];
    let ws_len = after_name.len() - after_name.trim_start().len();
    let param_lp = rp + 1 + ws_len;
    if !s[param_lp..].starts_with('(') {
        return None;
    }
    let param_rp = find_matching_paren(s, param_lp)?;

    let mut tail = s[param_rp + 1..].trim();
    // Allow trailing C++ `noexcept` specifier before `=` or end.
    if starts_with_word(tail, "noexcept") {
        tail = tail["noexcept".len()..].trim();
    }

    let init_rhs = if tail.is_empty() {
        None
    } else {
        let rest = tail.strip_prefix('=')?;
        if rest.starts_with('=') {
            return None;
        }
        let rhs = rest.trim();
        (!rhs.is_empty()).then(|| rhs.to_string())
    };

    Some(ParsedFnPtrDecl { name, init_rhs })
}

fn starts_with_word(s: &str, word: &str) -> bool {
    s.strip_prefix(word).is_some_and(|rest| {
        !rest
            .as_bytes()
            .first()
            .copied()
            .is_some_and(is_ident_continue)
    })
}

fn is_valid_type_prefix(prefix: &str) -> bool {
    let mut has_ident = false;
    for b in prefix.bytes() {
        if is_ident_continue(b) {
            has_ident = true;
        } else if !matches!(
            b,
            b' ' | b'\t' | b'\n' | b'\r' | b'*' | b'&' | b':' | b'<' | b'>'
        ) {
            return false;
        }
    }
    has_ident
}

fn find_matching_paren(s: &str, open_idx: usize) -> Option<usize> {
    let bytes = s.as_bytes();
    if bytes.get(open_idx) != Some(&b'(') {
        return None;
    }
    let mut depth = 0usize;
    let mut i = open_idx;
    while i < bytes.len() {
        match bytes[i] {
            b'(' => depth += 1,
            b')' => {
                depth -= 1;
                if depth == 0 {
                    return Some(i);
                }
            }
            b'"' | b'\'' => {
                let quote = bytes[i];
                i += 1;
                while i < bytes.len() {
                    if bytes[i] == b'\\' {
                        i += 1;
                    } else if bytes[i] == quote {
                        break;
                    }
                    i += 1;
                }
            }
            _ => {}
        }
        i += 1;
    }
    None
}

fn extract_fn_ptr_name(inner: &str) -> Option<String> {
    let mut rest = inner.trim();
    if !rest.starts_with('*') {
        return None;
    }
    while let Some(after) = rest.strip_prefix('*') {
        rest = after.trim_start();
    }
    // Strip optional pointer qualifiers / calling-convention tokens preceding the name.
    loop {
        let mut stripped = false;
        for qual in [
            "const",
            "volatile",
            "restrict",
            "__restrict",
            "__restrict__",
            "__cdecl",
            "__stdcall",
            "__fastcall",
            "WINAPI",
            "CALLBACK",
        ] {
            if starts_with_word(rest, qual) {
                rest = rest[qual.len()..].trim_start();
                stripped = true;
                break;
            }
        }
        if !stripped {
            break;
        }
    }
    is_simple_ident(rest).then(|| rest.to_string())
}

impl<'m, 'a> FnBuilder<'m, 'a> {
    /// Emits any pending C inline function-pointer declarations that belong to the same
    /// enclosing block and precede `stmt_span` in source order.
    pub(super) fn emit_pending_c_fn_ptr_decls_before(&mut self, stmt_span: Span) {
        if self.pending_c_fn_ptr_decls.is_empty() || stmt_span.start == 0 && stmt_span.end == 0 {
            return;
        }
        let len = self.pending_c_fn_ptr_decls.len();
        for idx in 0..len {
            let matches = {
                let d = &self.pending_c_fn_ptr_decls[idx];
                !d.emitted
                    && d.enclosing_block.0 <= stmt_span.start
                    && stmt_span.end <= d.enclosing_block.1
                    && d.span.0 < stmt_span.start
            };
            if matches {
                self.pending_c_fn_ptr_decls[idx].emitted = true;
                let (name, init_rhs, sp) = {
                    let d = &self.pending_c_fn_ptr_decls[idx];
                    (d.name.clone(), d.init_rhs.clone(), d.span)
                };
                self.emit_fn_ptr_local(name, init_rhs.as_deref(), None, sp);
            }
        }
    }

    /// Flushes any unemitted C inline function-pointer declarations belonging to `block_span`
    /// (e.g. a block whose last statement is an inline function-pointer declaration).
    pub(super) fn flush_pending_c_fn_ptr_decls_in_block(&mut self, block_span: (u32, u32)) {
        if self.pending_c_fn_ptr_decls.is_empty() || self.terminated {
            return;
        }
        let len = self.pending_c_fn_ptr_decls.len();
        for idx in 0..len {
            let matches = {
                let d = &self.pending_c_fn_ptr_decls[idx];
                !d.emitted && d.enclosing_block == block_span
            };
            if matches {
                self.pending_c_fn_ptr_decls[idx].emitted = true;
                let (name, init_rhs, sp) = {
                    let d = &self.pending_c_fn_ptr_decls[idx];
                    (d.name.clone(), d.init_rhs.clone(), d.span)
                };
                self.emit_fn_ptr_local(name, init_rhs.as_deref(), None, sp);
            }
        }
    }

    /// Flushes any unemitted outer-block C inline function-pointer declarations at function exit.
    pub(super) fn flush_outer_c_fn_ptr_decls(&mut self) {
        if self.pending_c_fn_ptr_decls.is_empty() || self.terminated {
            return;
        }
        let len = self.pending_c_fn_ptr_decls.len();
        for idx in 0..len {
            let matches = {
                let d = &self.pending_c_fn_ptr_decls[idx];
                !d.emitted && d.is_outer_block
            };
            if matches {
                self.pending_c_fn_ptr_decls[idx].emitted = true;
                let (name, init_rhs, sp) = {
                    let d = &self.pending_c_fn_ptr_decls[idx];
                    (d.name.clone(), d.init_rhs.clone(), d.span)
                };
                self.emit_fn_ptr_local(name, init_rhs.as_deref(), None, sp);
            }
        }
    }

    /// Attempts to lower a C/C++ inline function-pointer declaration that arrived as
    /// `HirStmt::Assign { target: Wildcard, .. }` or `HirStmt::Expr { .. }`.
    pub(super) fn try_lower_inline_fn_ptr_stmt(
        &mut self,
        span: Span,
        rhs_expr: Option<&HirExpr>,
        raw_text_fallback: Option<&str>,
    ) -> bool {
        if !matches!(self.mctx.lang, "c" | "cpp") {
            return false;
        }
        let slice = slice_span(self.mctx.source, span);
        let parsed =
            parse_c_fn_ptr_decl(slice).or_else(|| raw_text_fallback.and_then(parse_c_fn_ptr_decl));
        let Some(parsed) = parsed else {
            return false;
        };
        let sp = span_tuple(span);
        self.emit_fn_ptr_local(parsed.name, parsed.init_rhs.as_deref(), rhs_expr, sp);
        true
    }

    /// Lowers a function-pointer RHS expression or initializer text into an [`Operand`],
    /// resolving bare/address-of function identifiers cleanly to [`Operand::FnRef`].
    pub(super) fn lower_fn_ptr_rhs(
        &mut self,
        rhs_expr: Option<&HirExpr>,
        rhs_text: Option<&str>,
        sp: (u32, u32),
    ) -> Option<Operand> {
        if let Some(expr) = rhs_expr {
            match expr {
                HirExpr::Ident { name, .. } => {
                    return Some(self.resolve_fn_ptr_ident(name, sp));
                }
                HirExpr::AddressOf { expr: inner, .. } => {
                    if let HirExpr::Ident { name, .. } = inner.as_ref() {
                        return Some(self.resolve_fn_ptr_ident(name, sp));
                    }
                }
                _ => {}
            }
            return Some(self.lower_expr(expr));
        }

        let raw = rhs_text?.trim();
        if raw.is_empty() {
            return None;
        }
        let clean = strip_outer_parens(raw)
            .trim()
            .trim_start_matches('&')
            .trim();
        let clean = strip_outer_parens(clean).trim();
        if matches!(clean, "NULL" | "nullptr" | "0") {
            return Some(Operand::ConstNull);
        }
        if is_simple_ident(clean) {
            return Some(self.resolve_fn_ptr_ident(clean, sp));
        }
        if clean.contains("::")
            && clean
                .split("::")
                .all(|seg| seg.is_empty() || is_simple_ident(seg))
        {
            return Some(Operand::FnRef(clean.to_string()));
        }
        self.lower_c_expr_text(clean, sp, 0)
    }

    fn emit_fn_ptr_local(
        &mut self,
        name: String,
        init_rhs_text: Option<&str>,
        init_rhs_expr: Option<&HirExpr>,
        sp: (u32, u32),
    ) {
        let id = self.alloc_local(LocalDecl {
            name: name.clone(),
            ty: MirType::Ptr { elem_bits: None },
            type_name: None,
            is_param: false,
            is_ref_param: false,
            is_const: false,
            is_union: false,
            stack_array_len: None,
            span: sp,
        });
        self.callable_locals.insert(id);
        if let Some(op) = self.lower_fn_ptr_rhs(init_rhs_expr, init_rhs_text, sp) {
            self.emit(
                MirInstKind::Assign {
                    dest: id,
                    rvalue: Rvalue::Use(op),
                },
                sp,
            );
        }
        self.bind_name(&name, id);
    }

    fn resolve_fn_ptr_ident(&mut self, name: &str, sp: (u32, u32)) -> Operand {
        self.resolve_fn_ptr_ident_inner(name, sp, 0)
    }

    fn resolve_fn_ptr_ident_inner(&mut self, name: &str, sp: (u32, u32), depth: usize) -> Operand {
        if matches!(name, "NULL" | "nullptr" | "0") {
            return Operand::ConstNull;
        }
        if let Some(loc) = self.lookup_local(name) {
            return Operand::Copy(self.local_place(loc));
        }
        if let Some(place) = self.resolve_enclosing_class_field(name) {
            return Operand::Copy(place);
        }
        if depth < 8
            && let Some(raw) = self.mctx.defines.get(name).cloned()
        {
            let clean = strip_outer_parens(raw.trim()).trim();
            if is_simple_ident(clean) {
                return self.resolve_fn_ptr_ident_inner(clean, sp, depth + 1);
            }
            if let Some(op) = self.lower_define_value(name, sp, 0) {
                return op;
            }
        }
        if !self.mctx.known_fn_names.contains(name)
            && let Some(&gid) = self.mctx.global_by_name.get(name)
        {
            return Operand::Copy(Place::Global(gid));
        }
        Operand::FnRef(name.to_string())
    }
}
