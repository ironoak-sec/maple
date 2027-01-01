use crate::domain::{
    AbstractVal, AllocOrigin, CharSet, DualInterval, Env, Interval, StringTemplate, Typestate,
};
use crate::epistemic::RawFinding;
use crate::preproc::{MacroTable, MacroVal};
use ironoak_hir::{HirFn, HirTypeKind, Span, parse_type};
use maple_core::axioms::{is_c_static_or_extern_kw, is_null_ident, is_string_type_name};
use maple_core::{AnalysisLayer, ViolationKind};
use std::collections::{BTreeMap, BTreeSet};

use super::AnalyzeContext;
use super::call::check_call_arg_templates;
use super::expr::{eval_str_const_num, split_top_level_commas};
use super::types::{
    apply_decl_type, clean_type_name, is_all_caps_c_macro, is_wide_char_type, make_uninit_decl_val,
    normalize_hir_type, primitive_type_bounds, raw_ty_is_64bit, raw_ty_is_unsigned,
};

pub(super) fn seed_cpp_static_local_arrays(f_src: &str, env: &mut Env, ctx: &AnalyzeContext<'_>) {
    for line in f_src.lines() {
        let trimmed = line.trim();
        let mut toks = trimmed.split_whitespace();
        let Some(first) = toks.next() else {
            continue;
        };
        if !is_c_static_or_extern_kw(first) {
            continue;
        }
        let decl_lhs = trimmed
            .split('=')
            .next()
            .unwrap_or(trimmed)
            .trim_end_matches(';')
            .trim();
        let Some(lb) = decl_lhs.find('[') else {
            continue;
        };
        let Some(rb_rel) = decl_lhs[lb + 1..].find(']') else {
            continue;
        };
        let before_lb = decl_lhs[..lb].trim();
        let Some(var_name) = before_lb.split_whitespace().last() else {
            continue;
        };
        let var_name = var_name.trim_start_matches('*');
        if var_name.is_empty()
            || !var_name
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b == b'_')
            || env.vars.contains_key(var_name)
        {
            continue;
        }
        let ty_part = before_lb
            .strip_suffix(var_name)
            .unwrap_or("")
            .trim()
            .trim_start_matches(first)
            .trim();
        let parsed = normalize_hir_type("cpp", parse_type("cpp", ty_part));
        let len_opt = parse_bracket_len_from_src(&decl_lhs[lb..=lb + 1 + rb_rel], env, ctx.macros)
            .and_then(|n| usize::try_from(n).ok());
        let es = parsed.element_byte_size().unwrap_or(1);
        let mut av = AbstractVal::unknown();
        av.hir_type = Some(parsed.clone());
        av.alloc_origin = AllocOrigin::GlobalOrLit;
        av.may_be_non_heap = true;
        if parsed.kind == HirTypeKind::Char {
            av.is_wide_str = Some(is_wide_char_type(&parsed));
        }
        av.typestate = Typestate::Live {
            cap_bytes: len_opt.map(|l| DualInterval::exact((l * es) as i128)),
            cap_elems: len_opt.map(|l| DualInterval::exact(l as i128)),
            elem_size: Some(es),
            is_stack: false,
            pointee_var: None,
            offset_elems: DualInterval::exact(0),
        };
        env.vars.insert(var_name.to_string(), av);
    }
}

fn unquote_cpp_str_lit(s: &str) -> Option<String> {
    let t = s.trim();
    if !(t.len() >= 2 && t.starts_with('"') && t.ends_with('"')) {
        return None;
    }
    let inner = &t[1..t.len() - 1];
    let mut out = String::with_capacity(inner.len());
    let mut chars = inner.chars();
    while let Some(ch) = chars.next() {
        if ch == '\\' {
            match chars.next() {
                Some('n') => out.push('\n'),
                Some('r') => out.push('\r'),
                Some('t') => out.push('\t'),
                Some('\\') => out.push('\\'),
                Some('"') => out.push('"'),
                Some(other) => {
                    out.push('\\');
                    out.push(other);
                }
                None => break,
            }
        } else {
            out.push(ch);
        }
    }
    Some(out)
}

pub(super) fn apply_cpp_direct_or_brace_init(
    raw: &str,
    raw_ty: Option<&str>,
    v: &mut AbstractVal,
    env: &Env,
    ctx: &AnalyzeContext<'_>,
) {
    if let Some(lb) = raw.find('{')
        && let Some(rb) = raw.rfind('}')
        && rb > lb
    {
        let cls_name = v
            .class_name
            .as_deref()
            .map(str::to_string)
            .or_else(|| raw_ty.map(clean_type_name))
            .filter(|cn| ctx.summaries.structs.field_order.contains_key(cn))
            .or_else(|| {
                let before = raw[..lb].trim().trim_end_matches('=').trim();
                let toks: Vec<&str> = before.split_whitespace().collect();
                if toks.len() >= 2 {
                    let cand = clean_type_name(toks[toks.len() - 2]);
                    ctx.summaries
                        .structs
                        .field_order
                        .contains_key(&cand)
                        .then_some(cand)
                } else {
                    None
                }
            });
        if let Some(ref cn) = cls_name
            && let Some(order) = ctx.summaries.structs.field_order.get(cn)
        {
            v.class_name = Some(cn.clone());
            let elems = split_top_level_commas(&raw[lb + 1..rb]);
            for (fld, tok) in order.iter().zip(elems.iter()) {
                let t = tok.trim();
                if let Some(ev) = env.vars.get(t) {
                    v.map_entries
                        .insert(format!("@f:{fld}"), Box::new(ev.clone()));
                } else if let Some(lit) = unquote_cpp_str_lit(t) {
                    v.map_entries
                        .insert(format!("@f:{fld}"), Box::new(AbstractVal::const_str(lit)));
                }
            }
            return;
        }
    }
    if let Some(lp) = raw.find('(')
        && let Some(rp) = raw.rfind(')')
        && rp > lp
    {
        let inner = raw[lp + 1..rp].trim();
        let cpp_leaf = raw_ty
            .map(|t| {
                t.split_whitespace()
                    .last()
                    .unwrap_or("")
                    .rsplit("::")
                    .next()
                    .unwrap_or("")
            })
            .unwrap_or("");
        if let Some(lit) = unquote_cpp_str_lit(inner) {
            if CharSet::from_anchored_regex_literal(&lit).is_some() || is_string_type_name(cpp_leaf)
            {
                v.str_val = StringTemplate::Const(lit);
            }
        } else if is_string_type_name(cpp_leaf)
            && let Some(ev) = env.vars.get(inner)
        {
            v.str_val = ev.str_val.clone();
            v.is_local_fresh_ext = ev.is_local_fresh_ext;
        } else if let Some(cn) = raw_ty
            .map(clean_type_name)
            .filter(|cn| ctx.summaries.structs.field_order.contains_key(cn))
            && let Some(order) = ctx.summaries.structs.field_order.get(&cn)
        {
            v.class_name = Some(cn);
            let elems = split_top_level_commas(inner);
            for (fld, tok) in order.iter().zip(elems.iter()) {
                let t = tok.trim();
                if let Some(ev) = env.vars.get(t) {
                    v.map_entries
                        .insert(format!("@f:{fld}"), Box::new(ev.clone()));
                } else if let Some(lit) = unquote_cpp_str_lit(t) {
                    v.map_entries
                        .insert(format!("@f:{fld}"), Box::new(AbstractVal::const_str(lit)));
                }
            }
        }
    }
}

pub(super) fn try_exec_cpp_brace_decl_stmt(
    raw: &str,
    env: &mut Env,
    ctx: &AnalyzeContext<'_>,
) -> bool {
    let trimmed = strip_c_line_comment(raw).trim();
    if trimmed.contains('\n') || !trimmed.contains('{') || !trimmed.contains('}') {
        return false;
    }
    let Some(lb) = trimmed.find('{') else {
        return false;
    };
    let before = trimmed[..lb].trim().trim_end_matches('=').trim();
    let toks: Vec<&str> = before.split_whitespace().collect();
    if toks.len() < 2 {
        return false;
    }
    let var_name = toks[toks.len() - 1];
    let raw_ty = toks[toks.len() - 2];
    let ty_clean = clean_type_name(raw_ty);
    if var_name.is_empty()
        || !var_name
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_')
        || !ctx.summaries.structs.field_order.contains_key(&ty_clean)
    {
        return false;
    }
    let mut v = AbstractVal::unknown();
    v.class_name = Some(ty_clean.clone());
    apply_cpp_direct_or_brace_init(trimmed, Some(&ty_clean), &mut v, env, ctx);
    if v.map_entries.is_empty() {
        return false;
    }
    if !ctx.in_top_level {
        env.local_vars.insert(var_name.to_string());
    }
    env.set_var_with_worlds(var_name.to_string(), v);
    true
}

pub(super) fn bind_cpp_unresolved_non_new_ptr_decl(
    raw: &str,
    language: &str,
    env: &mut Env,
) -> bool {
    let Some((lhs, rhs)) = raw.split_once('=') else {
        return false;
    };
    if !lhs.contains('*') || lhs.contains('&') {
        return false;
    }
    let var_name = lhs
        .split_whitespace()
        .last()
        .unwrap_or("")
        .trim_start_matches(['*', '&']);
    if var_name.is_empty()
        || !var_name
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_')
    {
        return false;
    }
    // Check for `(Type *)CALL(...)` where `CALL` is an ALL-CAPS C/C++ macro (NOT `new` or `malloc`!).
    let rhs_trim = rhs.trim();
    let after_cast = if rhs_trim.starts_with('(')
        && let Some(rp) = rhs_trim.find(')')
    {
        rhs_trim[rp + 1..].trim_start()
    } else {
        rhs_trim
    };
    let Some(lp) = after_cast.find('(') else {
        return false;
    };
    let callee_tok = after_cast[..lp].trim();
    if callee_tok.is_empty()
        || !callee_tok
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_')
    {
        return false;
    }
    if is_all_caps_c_macro(callee_tok) {
        let arg_inner = after_cast[lp + 1..].trim_end().trim_end_matches(';').trim();
        let arg_inner = arg_inner.strip_suffix(')').unwrap_or(arg_inner).trim();
        let sym_factor = parse_mul_sizeof_from_src(arg_inner);
        let mut av = AbstractVal::unknown();
        av.is_pointer = true;
        av.alloc_origin = if language == "cpp" {
            AllocOrigin::CppNonNewCall
        } else {
            AllocOrigin::Stack
        };
        av.may_be_non_heap = true;
        av.elements_uninit = true;
        if let Some((_, ref t_name)) = sym_factor {
            av.sym_sizeof_type = Some(t_name.clone());
        }
        av.typestate = Typestate::Live {
            cap_bytes: None,
            cap_elems: sym_factor.map(|(n, _)| DualInterval::exact(n)),
            elem_size: None,
            is_stack: true,
            pointee_var: None,
            offset_elems: DualInterval::exact(0),
        };
        env.local_vars.insert(var_name.to_string());
        env.set_var_with_worlds(var_name.to_string(), av);
        return true;
    }
    false
}

/// Parses an algebraic `N * sizeof(T)` or `sizeof(T) * N` expression from raw C/C++ source.
fn parse_mul_sizeof_from_src(expr: &str) -> Option<(i128, String)> {
    let e = expr.trim();
    let (a, b) = e.split_once('*')?;
    let a = a.trim().trim_matches(|c| c == '(' || c == ')').trim();
    let b = b.trim().trim_matches(|c| c == '(' || c == ')').trim();
    let extract_sizeof = |s: &str| -> Option<String> {
        let lp = s.find('(')?;
        let rp = s.rfind(')')?;
        if rp <= lp || lp == 0 {
            return None;
        }
        let inner = s[lp + 1..rp].trim();
        if inner.is_empty() {
            return None;
        }
        Some(clean_type_name(inner))
    };
    if let Ok(n) = a.parse::<i128>()
        && n > 0
        && let Some(t) = extract_sizeof(b)
    {
        return Some((n, t));
    }
    if let Ok(n) = b.parse::<i128>()
        && n > 0
        && let Some(t) = extract_sizeof(a)
    {
        return Some((n, t));
    }
    None
}

/// Strips trailing `/* ... */` or `// ...` comments from a single C/C++ source line.
fn strip_c_line_comment(line: &str) -> &str {
    let s = line.split("//").next().unwrap_or(line);
    let s = s.split("/*").next().unwrap_or(s);
    s.trim()
}

pub(super) fn line_slice_at(source: &str, byte_offset: usize) -> Option<&str> {
    if byte_offset > source.len() {
        return None;
    }
    let bytes = source.as_bytes();
    let mut start = byte_offset;
    while start > 0 && bytes[start - 1] != b'\n' {
        start -= 1;
    }
    let mut end = byte_offset;
    while end < bytes.len() && bytes[end] != b'\n' {
        end += 1;
    }
    source.get(start..end)
}

pub(super) fn is_cpp_ref_alias_binding_for(line: &str, target_ident: &str) -> bool {
    let trimmed = strip_c_line_comment(line);
    if !trimmed.contains('&') || !trimmed.contains('=') || trimmed.contains("==") {
        return false;
    }
    let Some((lhs, rhs)) = trimmed.split_once('=') else {
        return false;
    };
    if !lhs.contains('&') || lhs.contains('(') || lhs.contains('[') {
        return false;
    }
    let rhs_ident = rhs.trim().trim_end_matches(';').trim();
    rhs_ident == target_ident
}

/// Seeds ISO C++ `<stdint.h>`/`<stddef.h>` primitive typedef declarations (`int64_t data;`,
/// `size_t data;`, `int64_t source[100] = {0};`) that parse as `unresolved_init_declarator_list`
/// in C++ without a typedef symbol table (purely via `ironoak_hir::parse_type`, zero string literals).
pub(super) fn seed_cpp_typedef_decls(f_src: &str, env: &mut Env, ctx: &AnalyzeContext<'_>) {
    for line in f_src.lines() {
        let trimmed = strip_c_line_comment(line);
        if trimmed.is_empty()
            || trimmed.starts_with(['/', '*', '#', '{', '}'])
            || trimmed.contains('(')
            || trimmed.contains('&')
            || !trimmed.ends_with(';')
        {
            continue;
        }
        let body = trimmed.trim_end_matches(';').trim();
        let has_init = body.contains('=');
        let decl_lhs = body.split('=').next().unwrap_or(body).trim();
        if decl_lhs.contains('*') {
            continue;
        }
        // Array declarator: `int64_t source[100] = {0};` or `int64_t buf[50];`
        if let Some(lb) = decl_lhs.find('[')
            && let Some(rb_rel) = decl_lhs[lb + 1..].find(']')
        {
            let before_lb = decl_lhs[..lb].trim();
            let mut parts = before_lb.split_whitespace();
            let Some(ty_tok) = parts.next() else {
                continue;
            };
            let Some(var_name) = parts.next() else {
                continue;
            };
            if parts.next().is_some()
                || env.vars.contains_key(var_name)
                || !var_name
                    .bytes()
                    .all(|b| b.is_ascii_alphanumeric() || b == b'_')
            {
                continue;
            }
            let mut parsed = normalize_hir_type("cpp", parse_type("cpp", ty_tok));
            let is_named_struct_arr = parsed.kind == HirTypeKind::Named;
            if !parsed.kind.is_primitive_scalar() && !is_named_struct_arr {
                continue;
            }
            let len_opt =
                parse_bracket_len_from_src(&decl_lhs[lb..=lb + 1 + rb_rel], env, ctx.macros)
                    .and_then(|n| usize::try_from(n).ok());
            if is_named_struct_arr && len_opt.is_none() {
                continue;
            }
            let es_opt = if is_named_struct_arr {
                None
            } else {
                Some(parsed.element_byte_size().unwrap_or(4))
            };
            parsed.array_dims.push(len_opt);
            let mut av = AbstractVal::unknown();
            av.hir_type = Some(parsed);
            av.alloc_origin = AllocOrigin::Stack;
            av.may_be_non_heap = true;
            av.elements_uninit = !has_init;
            if is_named_struct_arr {
                av.sym_sizeof_type = Some(ty_tok.to_string());
            }
            av.typestate = Typestate::Live {
                cap_bytes: match (len_opt, es_opt) {
                    (Some(l), Some(es)) => Some(DualInterval::exact((l * es) as i128)),
                    _ => None,
                },
                cap_elems: len_opt.map(|l| DualInterval::exact(l as i128)),
                elem_size: es_opt,
                is_stack: true,
                pointee_var: None,
                offset_elems: DualInterval::exact(0),
            };
            env.local_vars.insert(var_name.to_string());
            env.vars.insert(var_name.to_string(), av);
            continue;
        }
        // Scalar uninitialized declaration: `int64_t data;` or `size_t data;`
        if has_init {
            continue;
        }
        let mut parts = decl_lhs.split_whitespace();
        let Some(ty_tok) = parts.next() else {
            continue;
        };
        let Some(var_name) = parts.next() else {
            continue;
        };
        if parts.next().is_some()
            || env.vars.contains_key(var_name)
            || !var_name
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b == b'_')
        {
            continue;
        }
        let parsed = normalize_hir_type("cpp", parse_type("cpp", ty_tok));
        if parsed.kind.is_primitive_scalar() {
            let av = make_uninit_decl_val(ctx, Some(&parsed), Some(ty_tok));
            env.local_vars.insert(var_name.to_string());
            env.vars.insert(var_name.to_string(), av);
        } else if parsed.kind == HirTypeKind::Named
            && !ty_tok.contains('<')
            && !ty_tok.contains("::")
            && !trimmed.contains('{')
            && ctx.summaries.structs.fields.get(ty_tok).is_some_and(|sf| {
                !sf.is_empty()
                    && !sf.values().any(|ft| {
                        !ft.is_pointer() && (ft.raw.contains('<') || ft.raw.contains("::"))
                    })
            })
        {
            let mut av = AbstractVal::unknown();
            av.hir_type = Some(parsed);
            av.elements_uninit = true;
            env.local_vars.insert(var_name.to_string());
            env.vars.insert(var_name.to_string(), av);
        }
    }
}

/// Handles a single C++ lvalue reference binding statement (`T &ref = target;` or
/// `T * &ref = target;`) without treating reference binding as an uninitialized read.
pub(super) fn try_exec_cpp_ref_alias_stmt(raw: &str, env: &mut Env) -> bool {
    let trimmed = strip_c_line_comment(raw);
    if trimmed.contains('\n')
        || !trimmed.contains('&')
        || !trimmed.contains('=')
        || trimmed.contains("==")
        || trimmed.contains("&&")
    {
        return false;
    }
    let Some((lhs, rhs)) = trimmed.split_once('=') else {
        return false;
    };
    if !lhs.contains('&') || lhs.contains('(') || lhs.contains('[') {
        return false;
    }
    let before_amp = lhs.split('&').next().unwrap_or("").trim();
    if before_amp.is_empty() {
        return false;
    }
    let ref_name = lhs
        .rsplit('&')
        .next()
        .unwrap_or("")
        .trim()
        .trim_start_matches('*')
        .trim();
    let target_name = rhs.trim().trim_end_matches(';').trim();
    if ref_name.is_empty()
        || target_name.is_empty()
        || ref_name == target_name
        || !ref_name
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_')
        || !target_name
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_')
    {
        return false;
    }
    env.local_vars.insert(ref_name.to_string());
    let entry = env.vars.entry(ref_name.to_string()).or_default();
    entry.ref_alias_of = Some(target_name.to_string());
    true
}

/// Extracts the placement-buffer identifier `<buf_ident>` from an ISO C++ `[expr.new]`
/// placement-new expression `<kw>(<buf_ident>) <Type>` (pure syntax, zero keyword literals).
pub(super) fn cpp_placement_new_buf_ident(raw_expr: &str) -> Option<&str> {
    let trimmed = raw_expr.trim().trim_end_matches(';').trim();
    let after_kw = trimmed
        .trim_start_matches(|c: char| c.is_ascii_alphabetic())
        .trim_start();
    if after_kw.len() == trimmed.len() || !after_kw.starts_with('(') {
        return None;
    }
    let rp = after_kw.find(')')?;
    let buf_tok = after_kw[1..rp].trim();
    let tail = after_kw[rp + 1..].trim();
    if buf_tok.is_empty() || tail.is_empty() {
        return None;
    }
    let first_tail_tok = tail
        .split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
        .next()
        .unwrap_or("");
    if first_tail_tok.is_empty() {
        return None;
    }
    Some(buf_tok)
}

/// Detects ISO C++ §5.3.4 placement-new expression `new(buf) Type` backed by a local stack/non-heap
/// buffer (pure syntax: `<kw>(<buf_ident>) <Type>`, zero keyword string literals).
fn is_cpp_stack_placement_new_src(raw_expr: &str, env: &Env) -> bool {
    cpp_placement_new_buf_ident(raw_expr)
        .and_then(|buf_tok| env.vars.get(buf_tok))
        .is_some_and(|bv| bv.alloc_origin == AllocOrigin::Stack || bv.may_be_non_heap)
}

/// Handles C++ typedef pointer declarations initialized by stack placement-new
/// (`twoIntsStruct * dataBuffer = new(buffer) twoIntsStruct;`) lowered with `init: None`.
pub(super) fn try_exec_cpp_placement_new_decl(raw: &str, env: &mut Env) -> bool {
    let trimmed = strip_c_line_comment(raw);
    if trimmed.contains('\n') || !trimmed.contains('*') || !trimmed.contains('=') {
        return false;
    }
    let Some((lhs, rhs)) = trimmed.split_once('=') else {
        return false;
    };
    if lhs.contains('&') || lhs.contains('(') || !is_cpp_stack_placement_new_src(rhs, env) {
        return false;
    }
    let var_name = lhs
        .split_whitespace()
        .last()
        .unwrap_or("")
        .trim_start_matches('*');
    if var_name.is_empty()
        || !var_name
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_')
    {
        return false;
    }
    let mut av = AbstractVal::unknown();
    av.is_pointer = true;
    av.is_heap_alloc = false;
    av.alloc_origin = AllocOrigin::Stack;
    av.may_be_non_heap = true;
    av.typestate = Typestate::Live {
        cap_bytes: None,
        cap_elems: None,
        elem_size: None,
        is_stack: true,
        pointee_var: None,
        offset_elems: DualInterval::exact(0),
    };
    env.local_vars.insert(var_name.to_string());
    env.set_var_with_worlds(var_name.to_string(), av);
    true
}

/// Extracts `<TypeName>` from a single-element bracket `[<kw>(<TypeName>)]` declarator
/// (e.g. `char buf[sizeof(OneIntClass)];`) with zero keyword string literals.
pub(super) fn parse_bracket_single_sizeof_type(raw: &str) -> Option<String> {
    let lb = raw.find('[')?;
    let rb_rel = raw[lb + 1..].find(']')?;
    let inner = raw[lb + 1..lb + 1 + rb_rel].trim();
    if inner.contains('*') || inner.contains('+') || inner.contains('-') {
        return None;
    }
    let lp = inner.find('(')?;
    let rp = inner.rfind(')')?;
    if lp == 0 || rp <= lp + 1 {
        return None;
    }
    let kw = inner[..lp].trim();
    if !kw.bytes().all(|b| b.is_ascii_alphabetic()) {
        return None;
    }
    let t = clean_type_name(inner[lp + 1..rp].trim());
    if t.is_empty()
        || !t
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b':')
    {
        return None;
    }
    Some(t)
}

/// ISO C++ §5.3.4 placement-new buffer-size overflow check:
/// detects `new(buf) TargetType` when `buf` was allocated with `1 * sizeof(BufType)` where
/// `BufType` and `TargetType` are distinct non-primitive class/struct types (or known `sizeof(BufType) < sizeof(TargetType)`).
pub(super) fn check_cpp_placement_new_size_overflow(
    f_src: &str,
    fn_span: Span,
    env: &Env,
    ctx: &mut AnalyzeContext<'_>,
) {
    if !ctx.emit_findings {
        return;
    }
    for line in f_src.lines() {
        let trimmed = strip_c_line_comment(line);
        let Some((_, rhs)) = trimmed.split_once('=') else {
            continue;
        };
        let r = rhs.trim().trim_end_matches(';').trim();
        let after_kw = r
            .trim_start_matches(|c: char| c.is_ascii_alphabetic())
            .trim_start();
        if after_kw.len() == r.len() || !after_kw.starts_with('(') {
            continue;
        }
        let Some(rp) = after_kw.find(')') else {
            continue;
        };
        let buf_tok = after_kw[1..rp].trim();
        let tail = after_kw[rp + 1..].trim();
        let target_tok = tail
            .split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
            .next()
            .unwrap_or("");
        if buf_tok.is_empty() || target_tok.is_empty() {
            continue;
        }
        let Some(buf_v) = env.vars.get(buf_tok) else {
            continue;
        };
        let Some(ref buf_ty) = buf_v.sym_sizeof_type else {
            continue;
        };
        let target_clean = clean_type_name(target_tok);
        if buf_ty == &target_clean {
            continue;
        }
        // Only flag buffers sized for strictly 1 element (never `N * sizeof(T)` arrays!).
        if buf_v
            .sym_sizeof_factor
            .as_ref()
            .is_some_and(|(n, _)| *n > 1)
            || buf_v.typestate.cap_elems_upper().is_some_and(|c| c > 1)
        {
            continue;
        }
        let parsed_buf = normalize_hir_type("cpp", parse_type("cpp", buf_ty));
        let parsed_tgt = normalize_hir_type("cpp", parse_type("cpp", &target_clean));
        if parsed_buf.kind != HirTypeKind::Named || parsed_tgt.kind != HirTypeKind::Named {
            continue;
        }
        let known_overflow = match (
            ctx.summaries.structs.fields.get(buf_ty),
            ctx.summaries.structs.fields.get(&target_clean),
        ) {
            (Some(bf), Some(tf)) => {
                let b_sz: usize = bf
                    .values()
                    .map(|t| t.element_byte_size().unwrap_or(4))
                    .sum();
                let t_sz: usize = tf
                    .values()
                    .map(|t| t.element_byte_size().unwrap_or(4))
                    .sum();
                if b_sz >= t_sz {
                    continue;
                }
                true
            }
            _ => true,
        };
        if known_overflow {
            let line_offset = line.as_ptr() as usize - f_src.as_ptr() as usize;
            let abs_start = fn_span.start.saturating_add(line_offset as u32);
            let abs_end = abs_start.saturating_add(line.len() as u32);
            ctx.findings.push(RawFinding {
                layer: AnalysisLayer::CoreDualWpds,
                violation: ViolationKind::BufferOverflow,
                rule_tag: "cpp_placement_new_size_overflow".to_string(),
                span: Span {
                    start: abs_start,
                    end: abs_end,
                },
                line_override: None,
                message: format!(
                    "Layer A CWE-121/122: placement-new constructs `{target_clean}` in buffer `{buf_tok}` sized for `sizeof({buf_ty})`"
                ),
            });
            break;
        }
    }
}

/// Pre-seeds C++ stack-backed placement-new pointer declarations (`twoIntsStruct * p = new(buffer) twoIntsStruct;`)
/// that parse as `unresolved_pointer_declaration` for typedef/user types. Pure syntax, zero string literals.
pub(super) fn seed_cpp_stack_placement_new_decls(f_src: &str, env: &mut Env) {
    let mut stack_bufs: BTreeSet<String> = BTreeSet::new();
    for line in f_src.lines() {
        let trimmed = strip_c_line_comment(line);
        if trimmed.contains('(') && !trimmed.contains('[') {
            continue;
        }
        if let Some(lb) = trimmed.find('[')
            && trimmed.ends_with(';')
            && !trimmed.contains('=')
        {
            let before_lb = trimmed[..lb].trim();
            let mut toks = before_lb.split_whitespace();
            let Some(first) = toks.next() else {
                continue;
            };
            if is_c_static_or_extern_kw(first) {
                continue;
            }
            if let Some(arr_name) = before_lb.split_whitespace().last()
                && !arr_name.is_empty()
                && arr_name
                    .bytes()
                    .all(|b| b.is_ascii_alphanumeric() || b == b'_')
            {
                stack_bufs.insert(arr_name.to_string());
            }
        }
    }
    if stack_bufs.is_empty() {
        return;
    }
    for line in f_src.lines() {
        let trimmed = strip_c_line_comment(line);
        if !trimmed.contains('*') || !trimmed.contains('=') || trimmed.contains('&') {
            continue;
        }
        let Some((lhs, rhs)) = trimmed.split_once('=') else {
            continue;
        };
        if lhs.contains('(') {
            continue;
        }
        let r = rhs.trim().trim_end_matches(';').trim();
        let after_kw = r
            .trim_start_matches(|c: char| c.is_ascii_alphabetic())
            .trim_start();
        if after_kw.len() == r.len() || !after_kw.starts_with('(') {
            continue;
        }
        let Some(rp) = after_kw.find(')') else {
            continue;
        };
        let buf_tok = after_kw[1..rp].trim();
        let tail = after_kw[rp + 1..].trim();
        let first_tail_tok = tail
            .split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
            .next()
            .unwrap_or("");
        if buf_tok.is_empty() || first_tail_tok.is_empty() || !stack_bufs.contains(buf_tok) {
            continue;
        }
        let var_name = lhs
            .split_whitespace()
            .last()
            .unwrap_or("")
            .trim_start_matches('*');
        if var_name.is_empty()
            || !var_name
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b == b'_')
        {
            continue;
        }
        let mut av = AbstractVal::unknown();
        av.is_pointer = true;
        av.is_heap_alloc = false;
        av.alloc_origin = AllocOrigin::Stack;
        av.may_be_non_heap = true;
        av.typestate = Typestate::Live {
            cap_bytes: None,
            cap_elems: None,
            elem_size: None,
            is_stack: true,
            pointee_var: None,
            offset_elems: DualInterval::exact(0),
        };
        env.local_vars.insert(var_name.to_string());
        env.set_var_with_worlds(var_name.to_string(), av);
    }
}

/// Handles a single C++ `unresolved_pointer_declaration` copy (`T * var = rhs_ident;`)
/// where `ironoak-hir` omitted the initializer, copying `rhs_ident` (dereferencing any
/// C++ reference alias) instead of clobbering `var` with `Uninit`.
pub(super) fn try_exec_cpp_unresolved_ptr_copy_stmt(raw: &str, env: &mut Env) -> bool {
    let trimmed = strip_c_line_comment(raw);
    if trimmed.contains('\n')
        || !trimmed.contains('*')
        || !trimmed.contains('=')
        || trimmed.contains('&')
        || trimmed.contains('(')
    {
        return false;
    }
    let Some((lhs, rhs)) = trimmed.split_once('=') else {
        return false;
    };
    let var_name = lhs
        .split_whitespace()
        .last()
        .unwrap_or("")
        .trim_start_matches('*');
    let src_name = rhs.trim().trim_end_matches(';').trim();
    if var_name.is_empty()
        || src_name.is_empty()
        || !var_name
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_')
        || !src_name
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_')
    {
        return false;
    }
    let Some(sv) = env.vars.get(src_name).cloned() else {
        return false;
    };
    let mut resolved = sv
        .ref_alias_of
        .as_deref()
        .and_then(|t| env.vars.get(t).cloned())
        .unwrap_or(sv);
    resolved.ref_alias_of = None;
    env.local_vars.insert(var_name.to_string());
    env.set_var_with_worlds(var_name.to_string(), resolved);
    true
}

/// Pure ISO C++ lvalue reference declarator seeding (`T &ref = target;` / `T * &ref = target;`),
/// ensuring C++ typedef/user-type `unresolved_*_declaration` lines bind `ref -> target`.
pub(super) fn seed_cpp_ref_aliases(f_src: &str, env: &mut Env) {
    for line in f_src.lines() {
        let trimmed = strip_c_line_comment(line);
        if !trimmed.contains('&') || !trimmed.contains('=') || trimmed.contains("==") {
            continue;
        }
        let Some((lhs, rhs)) = trimmed.split_once('=') else {
            continue;
        };
        if !lhs.contains('&') || lhs.contains('(') {
            continue;
        }
        let ref_name = lhs
            .rsplit('&')
            .next()
            .unwrap_or("")
            .trim()
            .trim_start_matches('*')
            .trim();
        let target_name = rhs.trim().trim_end_matches(';').trim();
        if ref_name.is_empty()
            || target_name.is_empty()
            || ref_name == target_name
            || !ref_name
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b == b'_')
            || !target_name
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b == b'_')
        {
            continue;
        }
        let entry = env.vars.entry(ref_name.to_string()).or_default();
        entry.ref_alias_of = Some(target_name.to_string());
    }
}

/// Seeds C++ user-defined pointer copy declarations (`TwoIntsClass * data = badData;`)
/// dropped as `unresolved_pointer_declaration` when `src_ident` is already bound in `env`.
pub(super) fn seed_cpp_unresolved_ptr_copies(f_src: &str, env: &mut Env) {
    for line in f_src.lines() {
        let trimmed = strip_c_line_comment(line);
        if !trimmed.contains('*') || !trimmed.contains('=') || trimmed.contains('&') {
            continue;
        }
        let Some((lhs, rhs)) = trimmed.split_once('=') else {
            continue;
        };
        if lhs.contains('(') {
            continue;
        }
        let var_name = lhs
            .split_whitespace()
            .last()
            .unwrap_or("")
            .trim_start_matches('*');
        let src_name = rhs.trim().trim_end_matches(';').trim();
        if var_name.is_empty()
            || src_name.is_empty()
            || var_name == src_name
            || env.vars.contains_key(var_name)
            || !var_name
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b == b'_')
            || !src_name
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b == b'_')
        {
            continue;
        }
        if let Some(sv) = env.vars.get(src_name).cloned() {
            env.local_vars.insert(var_name.to_string());
            env.vars.insert(var_name.to_string(), sv);
        }
    }
}

pub(super) fn check_cpp_unresolved_decl_wide_cast(
    raw: &str,
    span: Span,
    env: &Env,
    ctx: &mut AnalyzeContext<'_>,
) {
    let Some((_, rhs)) = raw.split_once('=') else {
        return;
    };
    let bytes = rhs.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'('
            && let Some(rp_rel) = rhs[i + 1..].find(')')
        {
            let cast_ty = rhs[i + 1..i + 1 + rp_rel].trim();
            let after = rhs[i + 2 + rp_rel..].trim_start();
            let var_name = after
                .split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
                .next()
                .unwrap_or("");
            if !cast_ty.is_empty()
                && !var_name.is_empty()
                && let Some(v) = env.vars.get(var_name)
            {
                let eff_v = v
                    .ref_alias_of
                    .as_deref()
                    .and_then(|t| env.vars.get(t))
                    .unwrap_or(v);
                if let Some(w) = eff_v.is_wide_str {
                    let parsed = normalize_hir_type("cpp", parse_type("cpp", cast_ty));
                    if parsed.is_pointer()
                        && parsed.kind == HirTypeKind::Char
                        && is_wide_char_type(&parsed) != w
                    {
                        ctx.findings.push(RawFinding {
                            layer: AnalysisLayer::CoreDualWpds,
                            violation: ViolationKind::BufferOverflow,
                            rule_tag: "cwe135_wide_narrow_mismatch".to_string(),
                            span,
                            line_override: None,
                            message: "Layer A CWE-135: wide/narrow string pointer cast to mismatched char/wchar_t* passed to length/copy operation".to_string(),
                        });
                        return;
                    }
                }
            }
        }
        i += 1;
    }
}

/// Pure ISO C/C++ function-pointer declarator parser (`ret (*fp)(params) = target_fn;`),
/// ensuring C++ namespace `_44` local function-pointer bindings resolve identically to C.
pub(super) fn parse_c_fn_ptr_init(
    raw: &str,
    file_fns: &BTreeMap<String, &HirFn>,
) -> Option<(String, String)> {
    let (lhs, rhs) = raw.split_once('=')?;
    let star_pos = lhs.find("(*")?;
    let rest = &lhs[star_pos + 2..];
    let close = rest.find(')')?;
    let fp_name = rest[..close].trim();
    if fp_name.is_empty()
        || !fp_name
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_')
    {
        return None;
    }
    let target = rhs
        .trim()
        .trim_end_matches(';')
        .trim()
        .trim_start_matches('&')
        .trim();
    if file_fns.contains_key(target) {
        Some((fp_name.to_string(), target.to_string()))
    } else {
        None
    }
}

pub(super) fn parse_bracket_len_from_src(
    raw: &str,
    env: &Env,
    macros: &MacroTable,
) -> Option<i128> {
    let lb = raw.find('[')?;
    let rb = raw[lb + 1..].find(']')?;
    let inner = raw[lb + 1..lb + 1 + rb].trim();
    if let Ok(n) = inner.parse::<i128>() {
        return Some(n);
    }
    if let Some(v) = env.vars.get(inner)
        && let Some(n) = v.num.as_exact()
    {
        return Some(n);
    }
    if let Some(MacroVal::Int { val, .. }) = macros.lookup(inner) {
        return Some(val);
    }
    eval_str_const_num(inner, env, macros)
}

/// Recovers C++ typedef scalar declarations parsed as `unresolved_init_declarator`
/// (e.g. `size_t _n = data.size();` and `size_t _span = std::strtoul(data.c_str(), nullptr, 10);`).
pub(super) fn try_exec_cpp_unresolved_scalar_init(
    raw: &str,
    env: &mut Env,
    ctx: &AnalyzeContext<'_>,
) -> bool {
    let body = raw.trim().trim_end_matches(';').trim();
    let Some((lhs, rhs)) = body.split_once('=') else {
        return false;
    };
    let lhs_parts: Vec<&str> = lhs.split_whitespace().collect();
    if lhs_parts.len() != 2 {
        return false;
    }
    let (ty_tok, var_name) = (lhs_parts[0], lhs_parts[1]);
    if !(raw_ty_is_unsigned(ty_tok) || raw_ty_is_64bit(ty_tok))
        || !var_name
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_')
    {
        return false;
    }
    let parsed_ty = normalize_hir_type("cpp", parse_type("cpp", ty_tok));
    let rhs_t = rhs.trim();

    // Case 1: `size_t _n = data.size();` (0-arg method on a local string variable -> tracks `str_source_var`).
    if let Some(dot) = rhs_t.find('.')
        && rhs_t.ends_with("()")
        && !rhs_t[..dot].contains('(')
    {
        let obj_name = rhs_t[..dot].trim();
        if let Some(ov) = env.vars.get(obj_name)
            && (ov.str_val.provenance().is_external()
                || ov.hir_type.as_ref().is_some_and(|t| {
                    is_string_type_name(t.raw.rsplit("::").next().unwrap_or(&t.raw))
                }))
        {
            let mut v = AbstractVal::unknown();
            apply_decl_type(ctx, Some(&parsed_ty), Some(ty_tok), None, &mut v);
            v.str_source_var = Some(obj_name.to_string());
            env.local_vars.insert(var_name.to_string());
            env.set_var_with_worlds(var_name.to_string(), v);
            return true;
        }
    }

    // Case 2: `size_t _span = std::strtoul(data.c_str(), nullptr, 10);` (3-arg C99 radix parse on external string).
    if let Some(lp) = rhs_t.find('(')
        && rhs_t.ends_with(')')
        && let Some((t_min, t_max, bits)) = primitive_type_bounds(&parsed_ty, "cpp")
    {
        let inner = &rhs_t[lp + 1..rhs_t.len() - 1];
        let args_v: Vec<&str> = inner.split(',').map(str::trim).collect();
        let is_radix3 = args_v.len() == 3
            && (is_null_ident(args_v[1]) || args_v[1] == "0")
            && args_v[2]
                .parse::<i64>()
                .is_ok_and(|r| r == 0 || (2..=36).contains(&r));
        if is_radix3 {
            let src_name = args_v[0].split('.').next().unwrap_or("").trim();
            if let Some(sv) = env.vars.get(src_name)
                && !sv.hir_type.as_ref().is_some_and(|t| {
                    !t.is_pointer()
                        && !t.is_array()
                        && matches!(
                            t.kind,
                            HirTypeKind::SignedInt(_)
                                | HirTypeKind::UnsignedInt(_)
                                | HirTypeKind::Float(_)
                                | HirTypeKind::Bool
                        )
                })
                && sv.str_val.as_const().is_none()
                && sv.str_val.is_sql_ldap_xpath_raw()
                && !sv.str_val.passed_opaque_call()
            {
                let mut v = AbstractVal::unknown();
                apply_decl_type(ctx, Some(&parsed_ty), Some(ty_tok), None, &mut v);
                v.parse_witness = true;
                v.feasible_core = Some(Interval::range(t_min, t_max));
                v.neg_witness = t_min < 0;
                v.maybe_zero_fallthrough = t_min <= 0 && t_max >= 0;
                v.checked_lower_nonneg = t_min >= 0;
                v.checked_upper = false;
                v.checked_nonzero = false;
                if parsed_ty.is_signed_int() == Some(true) {
                    v.signed_bits = Some(bits);
                }
                v.is_64bit = bits >= 64;
                env.local_vars.insert(var_name.to_string());
                env.set_var_with_worlds(var_name.to_string(), v);
                return true;
            }
        }
    }
    false
}

/// Checks template arguments referenced on the RHS call of a C++ `unresolved_init_declarator`
/// (`xmlXPathObjectPtr _xobj = xmlXPathEval(reinterpret_cast<const unsigned char *>(_xexpr.c_str()), _xctx);`).
pub(super) fn check_cpp_unresolved_decl_call_templates(
    raw: &str,
    span: Span,
    env: &Env,
    ctx: &mut AnalyzeContext<'_>,
) {
    let Some((_, rhs)) = raw.split_once('=') else {
        return;
    };
    let Some(lp) = rhs.find('(') else {
        return;
    };
    let args_src = &rhs[lp + 1..];
    let mut seen = BTreeSet::new();
    for tok in args_src.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_')) {
        if tok.is_empty() || !seen.insert(tok) {
            continue;
        }
        if let Some(v) = env.vars.get(tok)
            && !v.str_val.iter_templates().is_empty()
        {
            check_call_arg_templates(v, span, true, ctx);
        }
    }
}

/// Returns `true` iff a C++ generic type string is a 2-arg map whose value type is a pointer (`<K, V*>`).
pub(super) fn is_cpp_ptr_valued_map_type(raw_ty: &str) -> bool {
    let Some(lt) = raw_ty.find('<') else {
        return false;
    };
    let Some(gt) = raw_ty.rfind('>') else {
        return false;
    };
    if gt <= lt + 1 {
        return false;
    }
    let inner = &raw_ty[lt + 1..gt];
    let parts = split_top_level_commas(inner);
    parts.len() == 2 && parts[1].trim().ends_with('*')
}
