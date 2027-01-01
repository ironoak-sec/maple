use crate::csmi::{FmtSlotKind, parse_format_literal};
use crate::domain::{
    AbstractVal, AllocOrigin, DualInterval, Env, INF, Interval, Provenance, StringTemplate,
    Typestate,
};
use crate::epistemic::{expr_key, is_null_lit};
use crate::preproc::{MacroTable, MacroVal};
use ironoak_hir::{BinOp, HirExpr, HirLiteral, HirType, HirTypeKind, parse_type};
use maple_core::axioms::{
    csharp_unsigned_primitive_bits, is_64bit_type_tok, is_c_static_or_extern_kw,
    is_string_type_name, is_unsigned_type_tok, parse_polyglot_int_limit,
    strip_c_type_qualifier_prefix,
};
use std::collections::BTreeSet;

use super::AnalyzeContext;
use super::expr::{eval_pure_const_num, eval_str_const_num, root_ident_of_expr};

pub(super) fn raw_ty_is_unsigned(raw_ty: &str) -> bool {
    raw_ty
        .split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
        .any(is_unsigned_type_tok)
}

pub(super) fn raw_ty_is_64bit(raw_ty: &str) -> bool {
    raw_ty
        .split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
        .any(is_64bit_type_tok)
}

pub(super) fn make_uninit_decl_val(
    ctx: &AnalyzeContext<'_>,
    parsed_ty: Option<&HirType>,
    raw_ty: Option<&str>,
) -> AbstractVal {
    let mut v = AbstractVal::unknown();
    if let Some(ty) = parsed_ty {
        v.hir_type = Some(ty.clone());
        v.is_unsigned = ty.is_signed_int() == Some(false) || raw_ty.is_some_and(raw_ty_is_unsigned);
        v.is_64bit = ty.bit_width().is_some_and(|w| w >= 64) || raw_ty.is_some_and(raw_ty_is_64bit);
        v.is_pointer = ty.is_pointer();
        if v.is_unsigned {
            v.num = DualInterval::may_only(0, INF);
        }
        let is_static_or_extern =
            raw_ty.is_some_and(|rt| rt.split_whitespace().any(is_c_static_or_extern_kw));
        if let Some(len) = resolve_array_len(ty, raw_ty, ctx.macros) {
            let es = ty.element_byte_size().unwrap_or(1);
            v.alloc_origin = if ctx.in_top_level || is_static_or_extern {
                AllocOrigin::GlobalOrLit
            } else {
                AllocOrigin::Stack
            };
            v.may_be_non_heap = true;
            if matches!(ctx.language, "c" | "cpp") && !ctx.in_top_level && !is_static_or_extern {
                v.elements_uninit = true;
            }
            if matches!(ctx.language, "c" | "cpp") && ty.kind == HirTypeKind::Char {
                v.is_wide_str = Some(is_wide_char_type(ty));
            }
            v.typestate = Typestate::Live {
                cap_bytes: Some(DualInterval::exact((len * es) as i128)),
                cap_elems: Some(DualInterval::exact(len as i128)),
                elem_size: Some(es),
                is_stack: !ctx.in_top_level && !is_static_or_extern,
                pointee_var: None,
                offset_elems: DualInterval::exact(0),
            };
            return v;
        } else if ty.is_array() && matches!(ctx.language, "c" | "cpp") {
            let es = ty.element_byte_size().unwrap_or(1);
            v.alloc_origin = if ctx.in_top_level || is_static_or_extern {
                AllocOrigin::GlobalOrLit
            } else {
                AllocOrigin::Stack
            };
            v.may_be_non_heap = true;
            v.typestate = Typestate::Live {
                cap_bytes: None,
                cap_elems: None,
                elem_size: Some(es),
                is_stack: !ctx.in_top_level && !is_static_or_extern,
                pointee_var: None,
                offset_elems: DualInterval::exact(0),
            };
            return v;
        }
        let raw_clean = clean_type_name(raw_ty.unwrap_or(""));
        if let Some(struct_fields) = ctx.summaries.structs.fields.get(&raw_clean) {
            v.class_name = Some(raw_clean);
            if !ty.is_pointer() {
                v.alloc_origin = if ctx.in_top_level || is_static_or_extern {
                    AllocOrigin::GlobalOrLit
                } else {
                    AllocOrigin::Stack
                };
                v.may_be_non_heap = true;
                // ISO C++ `[class.base.init]` / `[dcl.init]`: fail-closed on C++ structs whose
                // fields are unknown/empty or include template/qualified class members
                // (`std::vector`, `std::unordered_map`, `std::mutex`, `std::string`).
                let cpp_non_pod_or_unknown = ctx.language == "cpp"
                    && (struct_fields.is_empty()
                        || struct_fields.values().any(|ft| {
                            !ft.is_pointer() && (ft.raw.contains('<') || ft.raw.contains("::"))
                        }));
                if matches!(ctx.language, "c" | "cpp")
                    && !ctx.in_top_level
                    && !is_static_or_extern
                    && !cpp_non_pod_or_unknown
                {
                    v.elements_uninit = true;
                }
            }
            v.typestate = Typestate::Live {
                cap_bytes: None,
                cap_elems: None,
                elem_size: None,
                is_stack: !ctx.in_top_level && !is_static_or_extern,
                pointee_var: None,
                offset_elems: DualInterval::exact(0),
            };
            return v;
        }
        if ctx.language == "go" && !ctx.in_top_level && ty.is_pointer() {
            // Go Language Spec §The zero value: an uninitialized local `var p *T` is `nil`.
            v.typestate = Typestate::Null;
            v.go_zero_nil_ptr = true;
        } else if matches!(ctx.language, "c" | "cpp")
            && !ctx.in_top_level
            && !is_static_or_extern
            && !ty.raw.contains('<')
            && !raw_ty.is_some_and(|rt| rt.contains('<'))
            && (ty.is_primitive_scalar() || ty.is_pointer())
        {
            v.typestate = Typestate::Uninit;
            v.may_be_uninit = true;
        } else if matches!(ctx.language, "c" | "cpp")
            && !ctx.in_top_level
            && !is_static_or_extern
            && ty.kind == HirTypeKind::Named
            && !ty.is_pointer()
            && !ty.is_reference
            && !ty.is_array()
            && !ty.raw.contains('<')
            && !ty.raw.contains("::")
            && !ty.raw.contains('&')
            && !raw_ty.is_some_and(|rt| rt.contains('&') || rt.contains('<'))
        {
            if let Some(rt) = raw_ty {
                let anon_fields = parse_anon_c_struct_fields(rt);
                if !anon_fields.is_empty() {
                    v.uninit_struct_fields = anon_fields;
                } else {
                    v.elements_uninit = true;
                }
            } else {
                v.elements_uninit = true;
            }
        }
    }
    v
}

pub(super) fn apply_decl_type(
    ctx: &AnalyzeContext<'_>,
    parsed_ty: Option<&HirType>,
    raw_ty: Option<&str>,
    init_expr: Option<&HirExpr>,
    v: &mut AbstractVal,
) {
    if let Some(ty) = parsed_ty {
        v.hir_type = Some(ty.clone());
        v.is_unsigned = ty.is_signed_int() == Some(false) || raw_ty.is_some_and(raw_ty_is_unsigned);
        v.is_64bit = ty.bit_width().is_some_and(|w| w >= 64) || raw_ty.is_some_and(raw_ty_is_64bit);
        if !v.is_unsigned && !ty.is_pointer() && !ty.is_array() {
            v.signed_bits = ty.bit_width().or_else(|| {
                if ty.kind == HirTypeKind::Char {
                    Some(8)
                } else {
                    None
                }
            });
        }
        if ty.is_pointer() {
            v.is_pointer = true;
            let elem_sz = pointee_byte_size(ctx, ty, raw_ty);
            match &mut v.typestate {
                Typestate::MaybeNull {
                    cap_bytes: Some(cb),
                    cap_elems,
                    elem_size,
                    ..
                }
                | Typestate::Live {
                    cap_bytes: Some(cb),
                    cap_elems,
                    elem_size,
                    ..
                } => {
                    if elem_size.is_none()
                        && let Some(es) = elem_sz
                        && es > 0
                    {
                        *elem_size = Some(es);
                        *cap_elems = Some(DualInterval {
                            must: cb
                                .must
                                .map(|m| Interval::range(m.lo / es as i128, m.hi / es as i128)),
                            may: Interval::range(cb.may.lo / es as i128, cb.may.hi / es as i128),
                        });
                    }
                }
                _ => {}
            }
        }
        let is_static_or_extern =
            raw_ty.is_some_and(|rt| rt.split_whitespace().any(is_c_static_or_extern_kw));
        if let Some(len) = resolve_array_len(ty, raw_ty, ctx.macros) {
            let es = ty.element_byte_size().unwrap_or(1);
            v.alloc_origin = if ctx.in_top_level || is_static_or_extern {
                AllocOrigin::GlobalOrLit
            } else {
                AllocOrigin::Stack
            };
            v.may_be_non_heap = true;
            if matches!(ctx.language, "c" | "cpp") && ty.kind == HirTypeKind::Char {
                v.is_wide_str = Some(is_wide_char_type(ty));
            }
            v.typestate = Typestate::Live {
                cap_bytes: Some(DualInterval::exact((len * es) as i128)),
                cap_elems: Some(DualInterval::exact(len as i128)),
                elem_size: Some(es),
                is_stack: !ctx.in_top_level && !is_static_or_extern,
                pointee_var: None,
                offset_elems: DualInterval::exact(0),
            };
        } else if ty.is_array()
            && let Some(HirExpr::List { elements, .. }) = init_expr
        {
            let len = elements.len();
            let es = ty.element_byte_size().unwrap_or(4);
            v.alloc_origin = if ctx.in_top_level || is_static_or_extern {
                AllocOrigin::GlobalOrLit
            } else {
                AllocOrigin::Stack
            };
            v.may_be_non_heap = true;
            v.typestate = Typestate::Live {
                cap_bytes: Some(DualInterval::exact((len * es) as i128)),
                cap_elems: Some(DualInterval::exact(len as i128)),
                elem_size: Some(es),
                is_stack: !ctx.in_top_level && !is_static_or_extern,
                pointee_var: None,
                offset_elems: DualInterval::exact(0),
            };
        } else if ty.is_array() && matches!(ctx.language, "c" | "cpp") {
            // Symbolic/macro array dimension (e.g. `char buf[FILENAME_MAX] = "/tmp/"`):
            // capacity is unknown — do NOT inherit the initializer string literal's byte length!
            let es = ty.element_byte_size().unwrap_or(1);
            v.alloc_origin = if ctx.in_top_level || is_static_or_extern {
                AllocOrigin::GlobalOrLit
            } else {
                AllocOrigin::Stack
            };
            v.may_be_non_heap = true;
            v.typestate = Typestate::Live {
                cap_bytes: None,
                cap_elems: None,
                elem_size: Some(es),
                is_stack: !ctx.in_top_level && !is_static_or_extern,
                pointee_var: None,
                offset_elems: DualInterval::exact(0),
            };
        }
        if v.class_name.is_none()
            && let Some(rt) = raw_ty
        {
            let clean = clean_type_name(rt);
            if !clean.is_empty()
                && clean
                    .chars()
                    .next()
                    .is_some_and(|c| c.is_ascii_alphabetic() || c == '_')
            {
                v.class_name = Some(clean);
            }
        }
    }
}

fn resolve_array_len(ty: &HirType, raw_ty: Option<&str>, macros: &MacroTable) -> Option<usize> {
    if let Some(len) = ty.fixed_array_len() {
        return Some(len);
    }
    if let Some(raw) = raw_ty
        && let Some(lb) = raw.find('[')
        && let Some(rb) = raw[lb + 1..].find(']')
    {
        let dim = raw[lb + 1..lb + 1 + rb].trim();
        if let Ok(n) = dim.parse::<usize>() {
            return Some(n);
        }
        if let Some(MacroVal::Int { val: n, .. }) = macros.lookup(dim)
            && n >= 0
        {
            return Some(n as usize);
        }
        // Handle constant arithmetic array dimensions like `char buf[10+1];` or `char buf[N-1];`.
        if let Some(n) = eval_str_const_num(dim, &Env::default(), macros)
            && n >= 0
        {
            return usize::try_from(n).ok();
        }
    }
    None
}

pub(super) fn pointee_byte_size(
    ctx: &AnalyzeContext<'_>,
    ty: &HirType,
    raw_ty: Option<&str>,
) -> Option<usize> {
    if ty.pointer_depth > 1 {
        return Some(8);
    }
    match ty.kind {
        HirTypeKind::SignedInt(b) | HirTypeKind::UnsignedInt(b) | HirTypeKind::Float(b)
            if b > 0 =>
        {
            Some((b / 8) as usize)
        }
        HirTypeKind::Bool | HirTypeKind::Char => Some(1),
        HirTypeKind::Named => {
            let clean = clean_type_name(raw_ty.unwrap_or(&ty.raw));
            ctx.summaries.structs.struct_sizes.get(&clean).copied()
        }
        _ => None,
    }
}

pub(super) fn clean_type_name(raw: &str) -> String {
    let mut s = raw.trim();
    while let Some(rest) = strip_c_type_qualifier_prefix(s) {
        s = rest;
    }
    let s = s.trim_end_matches(['*', '&', ' ', '\t']);
    let s = s.split('<').next().unwrap_or(s).trim();
    let s = s.split('[').next().unwrap_or(s).trim();
    s.rsplit('.').next().unwrap_or(s).to_string()
}

pub(super) fn is_wide_char_type(ty: &HirType) -> bool {
    ty.kind == HirTypeKind::Char
        && ty
            .raw
            .split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
            .any(|tok| tok.starts_with('w'))
}

pub(super) fn is_all_caps_c_macro(name: &str) -> bool {
    let mut uppers = 0usize;
    for ch in name.chars() {
        if ch.is_ascii_lowercase() {
            return false;
        }
        if ch.is_ascii_uppercase() {
            uppers += 1;
        }
    }
    uppers >= 2
}

// =========================================================================
// Round 9 Pure-Language Epistemic Witnesses (W1, W2a-strict, W2b-fmt,
// Range-Span), CWE-197/789/400 Hazards, and PHP Double-Quoted Interpolation
// =========================================================================

/// Normalizes ECMA-334 §8.3.6 C# `byte` / `Byte` to `UnsignedInt(8)` (`[0, 255]`)
/// without adding any extra axiom string literals (reuses `parse_polyglot_int_limit`).
/// Extracts integer square-root bound `isqrt(C)` from structural `Cast?(Call(1 arg = C))`
/// (e.g. `(long)Math.sqrt(Byte.MAX_VALUE)` -> `11`, ZERO function names!).
pub(super) fn extract_isqrt_limit_call(
    expr: &HirExpr,
    env: &Env,
    macros: &MacroTable,
    language: &str,
    source: &str,
) -> Option<i128> {
    let inner = match expr {
        HirExpr::Cast { expr: e, .. } => e.as_ref(),
        other => other,
    };
    let HirExpr::Call { args, .. } = inner else {
        return None;
    };
    if args.len() != 1 {
        return None;
    }
    let c = eval_pure_const_num(&args[0].value, env, macros, language)
        .or_else(|| eval_polyglot_limit_expr_src(&args[0].value, language, source))?;
    if c < 127 {
        return None;
    }
    Some(isqrt_i128(c))
}

fn isqrt_i128(n: i128) -> i128 {
    if n <= 0 {
        return 0;
    }
    let mut x = (n as f64).sqrt() as i128;
    while x.saturating_add(1).saturating_mul(x.saturating_add(1)) <= n {
        x += 1;
    }
    while x.saturating_mul(x) > n {
        x -= 1;
    }
    x
}

pub(super) fn eval_polyglot_limit_expr_src(
    expr: &HirExpr,
    language: &str,
    source: &str,
) -> Option<i128> {
    if !matches!(language, "csharp" | "java") {
        return None;
    }
    let sp = expr.span();
    let raw = source
        .get(sp.start as usize..sp.end as usize)?
        .trim()
        .trim_start_matches('(')
        .trim_end_matches(')')
        .trim();
    if let Some((b, f)) = raw.split_once('.')
        && let Some((v, _, _)) = parse_polyglot_int_limit(language, b.trim(), f.trim())
    {
        return Some(v);
    }
    if let HirExpr::Binary {
        op, left, right, ..
    } = expr
    {
        let a = eval_polyglot_limit_expr_src(left, language, source).or_else(|| {
            if let HirExpr::Lit {
                value: HirLiteral::Int(n),
                ..
            } = left.as_ref()
            {
                Some(*n as i128)
            } else {
                None
            }
        })?;
        let b = eval_polyglot_limit_expr_src(right, language, source).or_else(|| {
            if let HirExpr::Lit {
                value: HirLiteral::Int(n),
                ..
            } = right.as_ref()
            {
                Some(*n as i128)
            } else {
                None
            }
        })?;
        return match op {
            BinOp::Add => Some(a.saturating_add(b)),
            BinOp::Sub => Some(a.saturating_sub(b)),
            BinOp::Mul => Some(a.saturating_mul(b)),
            BinOp::Div if b != 0 => Some(a / b),
            _ => None,
        };
    }
    None
}

pub(super) fn normalize_hir_type(language: &str, mut ty: HirType) -> HirType {
    if language == "typescript" && ty.is_nullable {
        let raw_t = ty.raw.trim();
        if !raw_t.ends_with('?') && !ts_type_has_top_level_nullish(raw_t) {
            ty.is_nullable = false;
        }
    }
    if language == "csharp"
        && !ty.is_pointer()
        && !ty.is_array()
        && let Some(bits) = csharp_unsigned_primitive_bits(&ty.raw)
    {
        ty.kind = HirTypeKind::UnsignedInt(bits);
    }
    if matches!(language, "c" | "cpp") && ty.kind == HirTypeKind::Named && !ty.raw.contains('{') {
        if raw_ty_is_unsigned(&ty.raw) {
            ty.kind = HirTypeKind::UnsignedInt(if raw_ty_is_64bit(&ty.raw) { 64 } else { 32 });
        } else if raw_ty_is_64bit(&ty.raw) {
            ty.kind = HirTypeKind::SignedInt(64);
        }
    }
    ty
}

/// Returns `true` iff a TypeScript type string contains a depth-0 union member (outside `{}`, `<>`,
/// `()`, `[]`) that is nullable (`null` / `undefined`), so `{ a: T | undefined }` is NOT nullable.
fn ts_type_has_top_level_nullish(raw: &str) -> bool {
    let mut depth = 0i32;
    let mut seg_start = 0usize;
    let check_seg = |seg: &str| {
        let clean = seg.trim().trim_matches(['(', ')']).trim();
        !clean.is_empty()
            && clean.bytes().all(|b| b.is_ascii_lowercase())
            && parse_type("typescript", &format!("T|{clean}")).is_nullable
    };
    for (i, ch) in raw.char_indices() {
        match ch {
            '{' | '<' | '(' | '[' => depth += 1,
            '}' | '>' | ')' | ']' => depth = (depth - 1).max(0),
            '|' if depth == 0 => {
                if check_seg(&raw[seg_start..i]) {
                    return true;
                }
                seg_start = i + 1;
            }
            _ => {}
        }
    }
    check_seg(&raw[seg_start..])
}

/// Parses field names declared inside an anonymous C/C++ local `struct { int id; int flags; }` specifier.
fn parse_anon_c_struct_fields(raw_ty: &str) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    let trimmed = raw_ty.trim();
    let first_tok = trimmed.split_whitespace().next().unwrap_or("");
    if !maple_core::axioms::is_c_struct_kw(first_tok) {
        return out;
    }
    let Some(lb) = trimmed.find('{') else {
        return out;
    };
    let Some(rb) = trimmed.rfind('}') else {
        return out;
    };
    if rb <= lb + 1 {
        return out;
    }
    let body = &trimmed[lb + 1..rb];
    if body.contains('{') {
        return out;
    }
    for decl in body.split(';') {
        let d = decl.trim();
        if d.is_empty() || d.contains('(') {
            continue;
        }
        // Handle comma-separated declarators like `int id, flags;`
        for piece in d.split(',') {
            let p = piece.split('[').next().unwrap_or("").trim();
            let p = p.split(':').next().unwrap_or("").trim();
            if let Some(tok) = p
                .split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
                .rfind(|t| !t.is_empty())
                && tok
                    .bytes()
                    .next()
                    .is_some_and(|b| b.is_ascii_alphabetic() || b == b'_')
            {
                out.insert(tok.to_string());
            }
        }
    }
    out
}

pub(super) fn primitive_type_bounds(ty: &HirType, language: &str) -> Option<(i128, i128, u8)> {
    if ty.is_pointer() || ty.is_array() {
        return None;
    }
    match ty.kind {
        HirTypeKind::SignedInt(8) => Some((i8::MIN as i128, i8::MAX as i128, 8)),
        HirTypeKind::SignedInt(16) => Some((i16::MIN as i128, i16::MAX as i128, 16)),
        HirTypeKind::SignedInt(32) | HirTypeKind::SignedInt(0) => {
            Some((i32::MIN as i128, i32::MAX as i128, 32))
        }
        HirTypeKind::SignedInt(64) => Some((i64::MIN as i128, i64::MAX as i128, 64)),
        HirTypeKind::UnsignedInt(8) => Some((0, u8::MAX as i128, 8)),
        HirTypeKind::UnsignedInt(16) => Some((0, u16::MAX as i128, 16)),
        HirTypeKind::UnsignedInt(32) => Some((0, u32::MAX as i128, 32)),
        HirTypeKind::UnsignedInt(64) | HirTypeKind::UnsignedInt(0) => {
            Some((0, u64::MAX as i128, 64))
        }
        HirTypeKind::Char => {
            if matches!(language, "c" | "cpp") {
                Some((i8::MIN as i128, i8::MAX as i128, 8))
            } else if matches!(language, "java" | "csharp") {
                Some((0, u16::MAX as i128, 16))
            } else {
                None
            }
        }
        HirTypeKind::Float(32) => Some((-(i32::MAX as i128), i32::MAX as i128, 32)),
        HirTypeKind::Float(64) => Some((-(i64::MAX as i128), i64::MAX as i128, 64)),
        _ => None,
    }
}

pub(super) fn expr_has_string_type(expr: &HirExpr, env: &Env) -> bool {
    match expr {
        HirExpr::Ident { name, .. } => env.vars.get(name).is_some_and(|v| {
            v.hir_type
                .as_ref()
                .is_some_and(|t| !t.is_array() && is_string_type_name(&t.raw))
        }),
        HirExpr::Call { callee, .. } => {
            if let HirExpr::Field { base, .. } = callee.as_ref() {
                expr_has_string_type(base, env)
            } else {
                false
            }
        }
        HirExpr::Index { base, .. } => {
            if let HirExpr::Ident { name, .. } = base.as_ref()
                && let Some(v) = env.vars.get(name)
                && v.hir_type.as_ref().is_some_and(|t| {
                    matches!(
                        t.kind,
                        HirTypeKind::SignedInt(_)
                            | HirTypeKind::UnsignedInt(_)
                            | HirTypeKind::Float(_)
                    )
                })
            {
                false
            } else {
                true
            }
        }
        HirExpr::Cast { expr: inner, .. } => expr_has_string_type(inner, env),
        _ => false,
    }
}

pub(super) fn expr_is_const_str(expr: &HirExpr, env: &Env) -> bool {
    match expr {
        HirExpr::Lit {
            value: HirLiteral::Str(_),
            ..
        } => true,
        HirExpr::Ident { name, .. } => env.vars.get(name).is_some_and(|v| {
            matches!(
                v.str_val,
                StringTemplate::Const(_) | StringTemplate::ConstSet(_)
            )
        }),
        HirExpr::Call { callee, .. } => {
            if let HirExpr::Field { base, .. } = callee.as_ref() {
                expr_is_const_str(base, env)
            } else {
                false
            }
        }
        _ => false,
    }
}

/// Round 9 `W1` Structural Parsing Witness (`String -> try/catch -> Primitive`).
/// Strictly enforces R6 Gate 1 (String-typed non-constant input; no arbitrary-precision Python ints)
/// and requires the parse call to occur inside a `HirStmt::Try` block assigning to a primitive
/// numeric variable declared before the `try` block.
pub(super) fn maybe_apply_w1_try_parse(
    value: &HirExpr,
    target_ty: &HirType,
    env: &Env,
    ctx: &AnalyzeContext<'_>,
    rhs: &mut AbstractVal,
) {
    if env.in_try_depth == 0
        || matches!(
            ctx.language,
            "python" | "ruby" | "javascript" | "typescript"
        )
        || rhs.num.as_exact().is_some()
    {
        return;
    }
    let Some((t_min, t_max, bits)) = primitive_type_bounds(target_ty, ctx.language) else {
        return;
    };
    let inner_val = match value {
        HirExpr::Cast { expr, .. } => expr.as_ref(),
        other => other,
    };
    let HirExpr::Call {
        callee,
        args,
        is_new: false,
        ..
    } = inner_val
    else {
        return;
    };
    if args.is_empty() || args.len() > 2 {
        return;
    }
    // Must be an external parse call (not an in-repo helper).
    if let HirExpr::Ident { name, .. } = callee.as_ref()
        && ctx
            .summaries
            .lookup_in_file(ctx.graph_file.file_id, None, name)
            .is_some()
    {
        return;
    }
    let a0 = &args[0].value;
    if expr_is_const_str(a0, env) || !expr_has_string_type(a0, env) {
        return;
    }
    rhs.feasible_core = Some(Interval::range(t_min, t_max));
    rhs.parse_witness = true;
    rhs.parsed_from_var = expr_key(a0).or_else(|| root_ident_of_expr(a0).map(str::to_string));
    rhs.neg_witness = t_min < 0;
    rhs.maybe_zero_fallthrough = t_min <= 0 && t_max >= 0;
    rhs.checked_lower_nonneg = false;
    rhs.checked_upper = false;
    rhs.checked_nonzero = false;
    if target_ty.is_signed_int() == Some(true)
        || matches!(target_ty.kind, HirTypeKind::Float(_))
        || (matches!(ctx.language, "c" | "cpp") && target_ty.kind == HirTypeKind::Char)
    {
        rhs.signed_bits = Some(bits);
    }
    rhs.is_64bit = bits >= 64;
}

/// Round 9 `W2a-strict` (`char buf[N]` -> `ext1(buf, ...)` -> `num = ext2(buf)`).
pub(super) fn maybe_apply_w2a_strict(
    value: &HirExpr,
    target_ty: &HirType,
    language: &str,
    env: &Env,
    rhs: &mut AbstractVal,
) {
    if rhs.num.as_exact().is_some() {
        return;
    }
    let Some((t_min, t_max, bits)) = primitive_type_bounds(target_ty, language) else {
        return;
    };
    let inner_val = match value {
        HirExpr::Cast { expr, .. } => expr.as_ref(),
        other => other,
    };
    let HirExpr::Call {
        args,
        is_new: false,
        ..
    } = inner_val
    else {
        return;
    };
    if args.is_empty() || args.len() > 3 {
        return;
    }
    let is_c99_radix_str_parse = args.len() == 3
        && is_null_lit(&args[1].value)
        && matches!(
            &args[2].value,
            HirExpr::Lit {
                value: HirLiteral::Int(radix),
                ..
            } if *radix == 0 || (2..=36).contains(radix)
        );
    let src_root = match &args[0].value {
        HirExpr::Ident { name, .. } => Some(name.as_str()),
        HirExpr::Call {
            callee,
            args: inner_args,
            ..
        } if inner_args.is_empty() => {
            if let HirExpr::Field { base, .. } = callee.as_ref() {
                root_ident_of_expr(base)
            } else {
                None
            }
        }
        _ => None,
    };
    let Some(buf_name) = src_root else {
        return;
    };
    let is_unsigned_target = target_ty.is_signed_int() == Some(false);
    let is_signed_or_float = target_ty.is_signed_int() == Some(true)
        || matches!(target_ty.kind, HirTypeKind::Float(_))
        || target_ty.kind == HirTypeKind::Char;
    if !(is_signed_or_float || is_unsigned_target) {
        return;
    }
    // W2a-strict requires an actual local `char buf[N]` array (not a `char*` pointer from `W2a-Offset`),
    // OR ISO C99 §7.20.1.4 3-arg radix string-to-integer parse `fn(non_const_str, NULL, radix)`.
    let Some(buf_v) = env.vars.get(buf_name) else {
        return;
    };
    let w2a_char_arr = env.c_filled_char_bufs.contains(buf_name)
        && buf_v
            .hir_type
            .as_ref()
            .is_some_and(|t| t.is_array() && t.kind == HirTypeKind::Char)
        && !(is_unsigned_target && args.len() == 1);
    // ISO C99 §7.20.1.4: 3-arg radix parse `fn(str, NULL, radix)` only parses a string/char buffer,
    // never a numeric scalar (e.g. `std::clamp(int_var, 0, 5)`).
    let buf_is_numeric_scalar = buf_v.hir_type.as_ref().is_some_and(|t| {
        !t.is_pointer()
            && !t.is_array()
            && matches!(
                t.kind,
                HirTypeKind::SignedInt(_)
                    | HirTypeKind::UnsignedInt(_)
                    | HirTypeKind::Float(_)
                    | HirTypeKind::Bool
            )
    });
    let w2a_radix_ext = is_c99_radix_str_parse
        && !buf_is_numeric_scalar
        && (is_unsigned_target || language == "cpp")
        && buf_v.str_val.as_const().is_none()
        && buf_v.num.as_exact().is_none();
    let w2a_cpp_str_parse = language == "cpp"
        && args.len() == 1
        && target_ty.is_signed_int() == Some(true)
        && matches!(
            &args[0].value,
            HirExpr::Call {
                args: inner_args,
                ..
            } if inner_args.is_empty()
        )
        && buf_v.str_val.provenance() == Provenance::FreshExt
        && !buf_v.str_val.passed_opaque_call();
    let w2a_c_fresh_str_parse = language == "c"
        && args.len() == 1
        && target_ty.is_signed_int() == Some(true)
        && target_ty.bit_width().is_none_or(|b| b <= 32)
        && buf_v.str_val.provenance() == Provenance::FreshExt
        && !buf_v.str_val.passed_opaque_call();
    if !w2a_char_arr && !w2a_radix_ext && !w2a_cpp_str_parse && !w2a_c_fresh_str_parse {
        return;
    }
    rhs.feasible_core = Some(Interval::range(t_min, t_max));
    rhs.parse_witness = true;
    rhs.neg_witness = t_min < 0;
    rhs.maybe_zero_fallthrough = t_min <= 0 && t_max >= 0;
    rhs.checked_lower_nonneg = false;
    rhs.checked_upper = false;
    rhs.checked_nonzero = false;
    rhs.signed_bits = Some(bits);
    rhs.is_64bit = bits >= 64;
}

/// Round 9 `W2b-fmt` (C/C++ format-specifier numeric scalar scan: `ext("...%d...", &num)`
/// and ISO C11 `<inttypes.h>` adjacent string+macro form `ext("%" SCNd64, &num)`).
/// Strictly rejects `&struct`, `&ptr`, `&arr`, and constant-string first arguments (`sscanf("42", ...)`).
pub(super) fn apply_w2b_fmt_witness(
    args: &[ironoak_hir::HirArg],
    arg_vals: &[AbstractVal],
    language: &str,
    source: &str,
    env: &mut Env,
) {
    let mut fmt_idx_opt: Option<usize> = None;
    let mut slots_vec: Vec<FmtSlotKind> = Vec::new();
    for (i, a) in args.iter().enumerate() {
        if let HirExpr::Lit {
            value: HirLiteral::Str(s),
            ..
        } = &a.value
            && s.contains('%')
        {
            if let Some((_, sl)) = parse_format_literal(s) {
                fmt_idx_opt = Some(i);
                slots_vec = sl;
                break;
            }
            // ISO C11 `<inttypes.h>` adjacent string-macro literal (`"%" SCNd64` / `"%" SCNu64`).
            let raw = source
                .get(a.value.span().start as usize..a.value.span().end as usize)
                .unwrap_or("");
            if raw.contains('%') && i + 1 < args.len() {
                fmt_idx_opt = Some(i);
                slots_vec.push(FmtSlotKind::Numeric);
                break;
            }
        } else {
            let raw = source
                .get(a.value.span().start as usize..a.value.span().end as usize)
                .unwrap_or("");
            if raw.contains("\"%\"") && i + 1 < args.len() {
                fmt_idx_opt = Some(i);
                slots_vec.push(FmtSlotKind::Numeric);
                break;
            }
        }
    }
    let Some(fmt_idx) = fmt_idx_opt else {
        return;
    };
    if fmt_idx > 0
        && arg_vals.first().is_some_and(|v| {
            matches!(
                v.str_val,
                StringTemplate::Const(_) | StringTemplate::ConstSet(_)
            )
        })
    {
        return;
    }
    let slots = &slots_vec;
    for (slot_kind, arg) in slots.iter().zip(args.iter().skip(fmt_idx + 1)) {
        if !matches!(slot_kind, FmtSlotKind::Numeric | FmtSlotKind::Char) {
            continue;
        }
        let HirExpr::AddressOf { expr: inner, .. } = &arg.value else {
            continue;
        };
        let HirExpr::Ident { name, .. } = inner.as_ref() else {
            continue;
        };
        let Some(existing) = env.vars.get(name).cloned() else {
            continue;
        };
        let Some(ref ty) = existing.hir_type else {
            continue;
        };
        if ty.is_pointer() || ty.is_array() || !ty.kind.is_primitive_scalar() {
            continue;
        }
        let Some((t_min, t_max, bits)) = primitive_type_bounds(ty, language) else {
            continue;
        };
        let mut updated = existing;
        updated.typestate = Typestate::Unknown;
        updated.num = DualInterval::TOP;
        updated.feasible_core = Some(Interval::range(t_min, t_max));
        updated.parse_witness = true;
        updated.neg_witness = t_min < 0;
        updated.maybe_zero_fallthrough = t_min <= 0 && t_max >= 0;
        updated.checked_lower_nonneg = false;
        updated.checked_upper = false;
        updated.checked_nonzero = false;
        updated.signed_bits = Some(bits);
        updated.is_64bit = bits >= 64;
        updated.param_tag = None;
        env.set_var_with_worlds(name.clone(), updated);
    }
}

/// Round 9 Range-Span Witness (`ext(MAX - MIN + 1) + MIN`, e.g. `SecureRandom.nextInt(MAX - MIN + 1) + MIN`).
pub(super) fn detect_range_span_witness(
    left: &HirExpr,
    right: &HirExpr,
    lv: &AbstractVal,
    rv: &AbstractVal,
    env: &Env,
    ctx: &AnalyzeContext<'_>,
) -> Option<(i128, i128)> {
    let check_pair = |call_e: &HirExpr, base_v: &AbstractVal| -> Option<(i128, i128)> {
        let base_lo = base_v.num.as_exact()?;
        if base_lo > -128 {
            return None;
        }
        let inner = match call_e {
            HirExpr::Cast { expr, .. } => expr.as_ref(),
            other => other,
        };
        let HirExpr::Call { args, .. } = inner else {
            return None;
        };
        let span_arg = args.first()?;
        let span_val = eval_pure_const_num(&span_arg.value, env, ctx.macros, ctx.language)?;
        if span_val >= 255 {
            let hi = base_lo.saturating_add(span_val).saturating_sub(1);
            if hi >= 127 {
                return Some((base_lo, hi));
            }
        }
        None
    };
    check_pair(left, rv).or_else(|| check_pair(right, lv))
}
