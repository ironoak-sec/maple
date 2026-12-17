//! Pure lattice, numeric range/parser, field-key, and evaluation helpers for MIR summary extraction.

use std::collections::HashMap;

use crate::charset;
use crate::oracle::{SinkGrammar, verify_bash_command_template};
use ironoak_hir::UnaryOp;
use maple_abi::{ALL_INJECTION_HAZ, ALL_SOURCE_BITS, MapleCharSet128};
use maple_lower::catalog;

use maple_ir::{AllocKind, MirType, Operand, Place};

use super::compose::StringTransform;
use super::env::AbsEnv;
use super::{
    MAX_STRING_TRANSFORMS, MAX_TEMPLATE_AFFIX_LEN, NumRangeEffect, ValueEffect, WorkspaceSummaries,
};

pub(super) fn const_operand_to_effect(op: &Operand) -> Option<ValueEffect> {
    match op {
        Operand::ConstInt(v, ty) => Some(ValueEffect::ConstInt(*v, ty.clone())),
        Operand::ConstBool(b) => Some(ValueEffect::ConstBool(*b)),
        Operand::ConstStr(s) => Some(ValueEffect::ConstStr(s.clone())),
        Operand::ConstNull => Some(ValueEffect::Null),
        _ => None,
    }
}

pub(super) fn const_operand_to_num_range(op: &Operand) -> Option<NumRangeEffect> {
    match op {
        Operand::ConstInt(v, ty) => Some(NumRangeEffect::exact_int(*v, ty.clone(), false)),
        Operand::ConstFloat(v, ty) => {
            let bits = match *ty {
                MirType::Float { bits } => bits,
                _ => 64,
            };
            let approx = if *v == 0.0 {
                0
            } else if *v > 0.0 && *v < 1.0 {
                1
            } else if *v < 0.0 && *v > -1.0 {
                -1
            } else if *v >= i128::MAX as f64 {
                i128::MAX
            } else if *v <= i128::MIN as f64 {
                i128::MIN
            } else {
                *v as i128
            };
            Some(NumRangeEffect::float_range(
                approx,
                approx,
                bits,
                false,
                *v == 0.0,
            ))
        }
        _ => None,
    }
}

pub(super) fn tainted_from_mask(mask: u64) -> ValueEffect {
    ValueEffect::Tainted {
        source_bits: mask & ALL_SOURCE_BITS,
        hazards: mask & ALL_INJECTION_HAZ,
        charset: MapleCharSet128::ALL,
    }
}

pub(super) fn lookup_source_expr_flex(lang: &str, path: &str) -> Option<u64> {
    if let Some(m) = catalog::lookup_process_source_expr(lang, path) {
        return Some(m);
    }
    if matches!(lang, "php" | "php_only") && !path.starts_with('$') {
        let with_dollar = format!("${path}");
        if let Some(m) = catalog::lookup_process_source_expr(lang, &with_dollar) {
            return Some(m);
        }
    }
    None
}

pub(super) fn effect_param_idx(eff: &ValueEffect) -> Option<usize> {
    match eff {
        ValueEffect::Param(p)
        | ValueEffect::ParamTransformed { param_idx: p, .. }
        | ValueEffect::DerefParam(p) => Some(*p),
        _ => None,
    }
}

pub(super) fn effect_depends_on_param(eff: &ValueEffect) -> bool {
    matches!(
        eff,
        ValueEffect::Param(_)
            | ValueEffect::ParamTransformed { .. }
            | ValueEffect::DerefParam(_)
            | ValueEffect::Alloc {
                cap_param: Some(_),
                ..
            }
    )
}

pub(super) fn eval_unary(op: UnaryOp, inner: ValueEffect, _ty: &MirType) -> ValueEffect {
    match (op, inner) {
        (UnaryOp::Neg, ValueEffect::ConstInt(v, t)) => ValueEffect::ConstInt(v.wrapping_neg(), t),
        (UnaryOp::Plus, v) => v,
        (UnaryOp::Not, ValueEffect::ConstBool(b)) => ValueEffect::ConstBool(!b),
        (UnaryOp::BitNot, ValueEffect::ConstInt(v, t)) => ValueEffect::ConstInt(!v, t),
        (_, t @ ValueEffect::Tainted { .. }) => t,
        _ => ValueEffect::Unknown,
    }
}

pub(super) fn eval_cast(inner: ValueEffect, dst_ty: &MirType) -> ValueEffect {
    if dst_ty.is_numeric() || *dst_ty == MirType::Bool {
        let num_cs = MapleCharSet128::digits().with_byte(b'-').with_byte(b'.');
        return match inner {
            ValueEffect::ConstInt(v, _) => ValueEffect::ConstInt(v, dst_ty.clone()),
            ValueEffect::Param(p) => ValueEffect::ParamTransformed {
                param_idx: p,
                clear_hazards: ALL_INJECTION_HAZ,
                charset: Some(num_cs),
                prefix: String::new(),
                suffix: String::new(),
                numeric_cast: Some(dst_ty.clone()),
            },
            ValueEffect::ParamTransformed { param_idx, .. } => ValueEffect::ParamTransformed {
                param_idx,
                clear_hazards: ALL_INJECTION_HAZ,
                charset: Some(num_cs),
                prefix: String::new(),
                suffix: String::new(),
                numeric_cast: Some(dst_ty.clone()),
            },
            ValueEffect::Tainted { source_bits, .. } => ValueEffect::Tainted {
                source_bits,
                hazards: 0,
                charset: num_cs,
            },
            other => other,
        };
    }
    inner
}

/// Returns `true` when casting from `src_ty` to `dst_ty` can truncate or sign-flip a value.
pub(super) fn is_narrowing_numeric_cast(src_ty: &MirType, dst_ty: &MirType) -> bool {
    match (src_ty, dst_ty) {
        (
            MirType::Int {
                bits: sb,
                signed: ss,
            },
            MirType::Int {
                bits: db,
                signed: ds,
            },
        ) => *db < *sb || (*db == *sb && ss != ds),
        (MirType::Float { .. }, MirType::Int { .. }) => true,
        (MirType::Float { bits: sb }, MirType::Float { bits: db }) => *db < *sb,
        (MirType::Unknown, MirType::Int { bits, .. }) => *bits <= 16,
        _ => false,
    }
}

/// Resolves standard language numeric boundary constants (`Byte.MAX_VALUE`, `INT_MAX`,
/// `double.MinValue`, `sbyte.MaxValue`, `i32::MAX`, etc.) to `(optional ValueEffect, NumRangeEffect)`.
pub(super) fn lookup_numeric_limit_range(
    path: &str,
) -> Option<(Option<ValueEffect>, NumRangeEffect)> {
    let i8_t = MirType::Int {
        bits: 8,
        signed: true,
    };
    let u8_t = MirType::Int {
        bits: 8,
        signed: false,
    };
    let i16_t = MirType::Int {
        bits: 16,
        signed: true,
    };
    let u16_t = MirType::Int {
        bits: 16,
        signed: false,
    };
    let i32_t = MirType::Int {
        bits: 32,
        signed: true,
    };
    let u32_t = MirType::Int {
        bits: 32,
        signed: false,
    };
    let i64_t = MirType::Int {
        bits: 64,
        signed: true,
    };
    let u64_t = MirType::Int {
        bits: 64,
        signed: false,
    };

    let int_hit = |v: i128, ty: MirType| {
        (
            Some(ValueEffect::ConstInt(v, ty.clone())),
            NumRangeEffect::exact_int(v, ty, false),
        )
    };

    let norm_owned = path.replace("::", ".");
    let norm = norm_owned
        .strip_prefix("java.lang.")
        .or_else(|| norm_owned.strip_prefix("System."))
        .unwrap_or(norm_owned.as_str());

    match norm {
        "Byte.MAX_VALUE" | "sbyte.MaxValue" | "SByte.MaxValue" | "SCHAR_MAX" | "CHAR_MAX"
        | "i8.MAX" => Some(int_hit(i128::from(i8::MAX), i8_t)),
        "Byte.MIN_VALUE" | "sbyte.MinValue" | "SByte.MinValue" | "SCHAR_MIN" | "CHAR_MIN"
        | "i8.MIN" => Some(int_hit(i128::from(i8::MIN), i8_t)),
        "byte.MaxValue" | "Byte.MaxValue" | "UCHAR_MAX" | "u8.MAX" => {
            Some(int_hit(i128::from(u8::MAX), u8_t))
        }
        "byte.MinValue" | "Byte.MinValue" | "u8.MIN" => Some(int_hit(0, u8_t)),
        "Short.MAX_VALUE" | "short.MaxValue" | "Int16.MaxValue" | "SHRT_MAX" | "i16.MAX" => {
            Some(int_hit(i128::from(i16::MAX), i16_t))
        }
        "Short.MIN_VALUE" | "short.MinValue" | "Int16.MinValue" | "SHRT_MIN" | "i16.MIN" => {
            Some(int_hit(i128::from(i16::MIN), i16_t))
        }
        "ushort.MaxValue" | "UInt16.MaxValue" | "USHRT_MAX" | "u16.MAX" => {
            Some(int_hit(i128::from(u16::MAX), u16_t))
        }
        "ushort.MinValue" | "UInt16.MinValue" | "u16.MIN" => Some(int_hit(0, u16_t)),
        "Integer.MAX_VALUE" | "int.MaxValue" | "Int32.MaxValue" | "INT_MAX" | "i32.MAX" => {
            Some(int_hit(i128::from(i32::MAX), i32_t))
        }
        "Integer.MIN_VALUE" | "int.MinValue" | "Int32.MinValue" | "INT_MIN" | "i32.MIN" => {
            Some(int_hit(i128::from(i32::MIN), i32_t))
        }
        "uint.MaxValue" | "UInt32.MaxValue" | "UINT_MAX" | "u32.MAX" => {
            Some(int_hit(i128::from(u32::MAX), u32_t))
        }
        "uint.MinValue" | "UInt32.MinValue" | "u32.MIN" => Some(int_hit(0, u32_t)),
        "Long.MAX_VALUE" | "long.MaxValue" | "Int64.MaxValue" | "LONG_MAX" | "LLONG_MAX"
        | "i64.MAX" => Some(int_hit(i128::from(i64::MAX), i64_t)),
        "Long.MIN_VALUE" | "long.MinValue" | "Int64.MinValue" | "LONG_MIN" | "LLONG_MIN"
        | "i64.MIN" => Some(int_hit(i128::from(i64::MIN), i64_t)),
        "ulong.MaxValue" | "UInt64.MaxValue" | "ULONG_MAX" | "ULLONG_MAX" | "SIZE_MAX"
        | "u64.MAX" => Some(int_hit(i128::from(u64::MAX), u64_t)),
        "ulong.MinValue" | "UInt64.MinValue" | "u64.MIN" => Some(int_hit(0, u64_t)),
        "Float.MAX_VALUE" | "float.MaxValue" | "Single.MaxValue" | "FLT_MAX" | "f32.MAX" => Some((
            None,
            NumRangeEffect::float_range(i128::MAX, i128::MAX, 32, false, false),
        )),
        "Float.MIN_VALUE" => Some((None, NumRangeEffect::float_range(1, 1, 32, false, false))),
        "float.MinValue" | "Single.MinValue" | "f32.MIN" => Some((
            None,
            NumRangeEffect::float_range(i128::MIN, i128::MIN, 32, false, false),
        )),
        "Double.MAX_VALUE" | "double.MaxValue" | "Double.MaxValue" | "DBL_MAX" | "f64.MAX" => {
            Some((
                None,
                NumRangeEffect::float_range(i128::MAX, i128::MAX, 64, false, false),
            ))
        }
        "Double.MIN_VALUE" => Some((None, NumRangeEffect::float_range(1, 1, 64, false, false))),
        "double.MinValue" | "Double.MinValue" | "f64.MIN" => Some((
            None,
            NumRangeEffect::float_range(i128::MIN, i128::MIN, 64, false, false),
        )),
        _ => None,
    }
}

/// Parses the target numeric [`MirType`] from a C `scanf`/`fscanf`/`sscanf` format string.
pub(super) fn parse_scanf_numeric_type(fmt: &str) -> Option<MirType> {
    if fmt.contains("%lf") || fmt.contains("%lg") || fmt.contains("%le") {
        return Some(MirType::Float { bits: 64 });
    }
    if fmt.contains("%f") || fmt.contains("%g") || fmt.contains("%e") {
        return Some(MirType::Float { bits: 32 });
    }
    if fmt.contains("%hhd") || fmt.contains("%hhi") {
        return Some(MirType::Int {
            bits: 8,
            signed: true,
        });
    }
    if fmt.contains("%hhu") {
        return Some(MirType::Int {
            bits: 8,
            signed: false,
        });
    }
    if fmt.contains("%hd") || fmt.contains("%hi") {
        return Some(MirType::Int {
            bits: 16,
            signed: true,
        });
    }
    if fmt.contains("%hu") {
        return Some(MirType::Int {
            bits: 16,
            signed: false,
        });
    }
    if fmt.contains("%lld") || fmt.contains("%lli") || fmt.contains("%ld") || fmt.contains("%li") {
        return Some(MirType::Int {
            bits: 64,
            signed: true,
        });
    }
    if fmt.contains("%llu") || fmt.contains("%lu") || fmt.contains("%zu") {
        return Some(MirType::Int {
            bits: 64,
            signed: false,
        });
    }
    if fmt.contains("%u") {
        return Some(MirType::Int {
            bits: 32,
            signed: false,
        });
    }
    if fmt.contains("%d") || fmt.contains("%i") || fmt.contains("%x") || fmt.contains("%X") {
        return Some(MirType::Int {
            bits: 32,
            signed: true,
        });
    }
    None
}

/// Resolves cross-language numeric parsers (`Byte.parseByte`, `Integer.parseInt`, C# `T.Parse`,
/// `Convert.To*`, `atoi`/`atol`/`strtol`, `Scanner.next*`, `Random.nextInt`/`Random.Next`, `rand`)
/// to a [`NumRangeEffect`].
pub(super) fn resolve_numeric_parser_range(
    lang: &str,
    leaf: &str,
    full: &str,
    recv_class_hint: Option<&str>,
    arg_effects: &[ValueEffect],
) -> Option<NumRangeEffect> {
    let i8_t = MirType::Int {
        bits: 8,
        signed: true,
    };
    let u8_t = MirType::Int {
        bits: 8,
        signed: false,
    };
    let i16_t = MirType::Int {
        bits: 16,
        signed: true,
    };
    let u16_t = MirType::Int {
        bits: 16,
        signed: false,
    };
    let i32_t = MirType::Int {
        bits: 32,
        signed: true,
    };
    let u32_t = MirType::Int {
        bits: 32,
        signed: false,
    };
    let i64_t = MirType::Int {
        bits: 64,
        signed: true,
    };
    let u64_t = MirType::Int {
        bits: 64,
        signed: false,
    };
    let f32_t = MirType::Float { bits: 32 };
    let f64_t = MirType::Float { bits: 64 };

    let leaf_low = leaf.to_ascii_lowercase();
    let full_low = full.to_ascii_lowercase().replace("::", ".");
    let is_random_recv = recv_class_hint.is_some_and(|c| {
        let cl = c.to_ascii_lowercase();
        cl.contains("random")
    }) || full_low.contains("random.")
        || full_low.contains("securerandom.");

    // Random numeric generators (`Random.nextInt`, `SecureRandom.nextInt`, C# `Random.Next`, C `rand`).
    if is_random_recv {
        match leaf_low.as_str() {
            "nextint" => {
                if let Some(ValueEffect::ConstInt(bound, _)) = arg_effects.first()
                    && *bound > 0
                {
                    return Some(NumRangeEffect::range(0, bound - 1, i32_t, true));
                }
                return Some(NumRangeEffect::full_type(i32_t, true));
            }
            "next" => {
                return match (arg_effects.first(), arg_effects.get(1)) {
                    (Some(ValueEffect::ConstInt(lo, _)), Some(ValueEffect::ConstInt(hi, _)))
                        if hi > lo =>
                    {
                        Some(NumRangeEffect::range(*lo, hi - 1, i32_t, true))
                    }
                    (Some(ValueEffect::ConstInt(hi, _)), None) if *hi > 0 => {
                        Some(NumRangeEffect::range(0, hi - 1, i32_t, true))
                    }
                    _ => Some(NumRangeEffect::range(0, i128::from(i32::MAX), i32_t, true)),
                };
            }
            "nextlong" => return Some(NumRangeEffect::full_type(i64_t, true)),
            "nextfloat" => return Some(NumRangeEffect::full_type(f32_t, true)),
            "nextdouble" => return Some(NumRangeEffect::full_type(f64_t, true)),
            _ => {}
        }
    }
    if matches!(lang, "c" | "cpp") && leaf_low == "rand" && arg_effects.is_empty() {
        return Some(NumRangeEffect::range(0, i128::from(i32::MAX), i32_t, true));
    }

    let (ty, inherently_external) = match leaf_low.as_str() {
        // Java `Byte.parseByte`, `Short.parseShort`, `Integer.parseInt`, `Long.parseLong`, `Float.parseFloat`, `Double.parseDouble`
        "parsebyte" => (i8_t, false),
        "parseshort" => (i16_t, false),
        "parseint" => (i32_t, false),
        "parselong" => (i64_t, false),
        "parsefloat" => (f32_t, false),
        "parsedouble" => (f64_t, false),
        // C# `Convert.To*`
        "tosbyte" => (i8_t, false),
        "tobyte" => (u8_t, false),
        "toint16" => (i16_t, false),
        "touint16" => (u16_t, false),
        "toint32" => (i32_t, false),
        "touint32" => (u32_t, false),
        "toint64" => (i64_t, false),
        "touint64" => (u64_t, false),
        "tosingle" => (f32_t, false),
        "todouble" => (f64_t, false),
        // Java `Scanner.nextByte/nextShort/nextInt/nextLong/nextFloat/nextDouble`
        "nextbyte" => (i8_t, true),
        "nextshort" => (i16_t, true),
        "nextint" => (i32_t, true),
        "nextlong" => (i64_t, true),
        "nextfloat" => (f32_t, true),
        "nextdouble" => (f64_t, true),
        // C/C++ stdlib parsers
        "atoi" => (i32_t, false),
        "atol" | "atoll" | "strtol" | "strtoll" => (i64_t, false),
        "strtoul" | "strtoull" => (u64_t, false),
        "strtof" => (f32_t, false),
        "atof" | "strtod" => (f64_t, false),
        // PHP / Python numeric casts
        "intval" | "int" => (i32_t, false),
        "floatval" | "float" => (f64_t, false),
        // C# `T.Parse(...)` / `T.TryParse(...)`
        "parse" => {
            let prefix = full_low.rsplit_once('.').map(|(p, _)| p).unwrap_or("");
            let base = prefix.rsplit('.').next().unwrap_or(prefix);
            match base {
                "sbyte" => (i8_t, false),
                "byte" => (if lang == "csharp" { u8_t } else { i8_t }, false),
                "short" | "int16" => (i16_t, false),
                "ushort" | "uint16" => (u16_t, false),
                "int" | "int32" => (i32_t, false),
                "uint" | "uint32" => (u32_t, false),
                "long" | "int64" => (i64_t, false),
                "ulong" | "uint64" => (u64_t, false),
                "float" | "single" => (f32_t, false),
                "double" | "decimal" => (f64_t, false),
                _ => return None,
            }
        }
        _ => return None,
    };

    // If parsing a constant string literal (e.g. `Integer.parseInt("42")`), fold cleanly.
    if !inherently_external && let Some(ValueEffect::ConstStr(lit)) = arg_effects.first() {
        if ty.is_int()
            && let Ok(parsed) = lit.trim().parse::<i128>()
        {
            return Some(NumRangeEffect::exact_int(parsed, ty, false));
        }
        if ty.is_float()
            && let Ok(parsed) = lit.trim().parse::<f64>()
        {
            return const_operand_to_num_range(&Operand::ConstFloat(parsed, ty));
        }
    }

    // Any non-literal input (tainted, parameter, global, field, unknown I/O string) is external.
    let external = inherently_external
        || !matches!(
            arg_effects.first(),
            Some(ValueEffect::ConstStr(_) | ValueEffect::ConstInt(..))
        );
    Some(NumRangeEffect::full_type(ty, external))
}

/// Returns `true` if `class_name` is a standard collection constructor whose first
/// integer parameter controls initial backing capacity (`new ArrayList(n)`, `new HashMap(n)`, ...).
pub(super) fn is_collection_capacity_ctor(class_name: &str) -> bool {
    let base = class_name
        .split('<')
        .next()
        .unwrap_or(class_name)
        .rsplit(['.', ':'])
        .next()
        .unwrap_or(class_name)
        .trim()
        .to_ascii_lowercase();
    matches!(
        base.as_str(),
        "arraylist"
            | "hashmap"
            | "hashset"
            | "hashtable"
            | "vector"
            | "list"
            | "dictionary"
            | "linkedhashmap"
            | "linkedhashset"
            | "concurrenthashmap"
            | "arraydeque"
            | "priorityqueue"
    )
}

/// Returns `true` if `method_leaf` is a C/C++ POSIX/Win32 `exec*` family sink.
pub(super) fn is_c_exec_family(method_leaf: &str) -> bool {
    let low = method_leaf.to_ascii_lowercase();
    matches!(
        low.as_str(),
        "execl"
            | "execlp"
            | "execle"
            | "execv"
            | "execvp"
            | "execve"
            | "_execl"
            | "_execlp"
            | "_execle"
            | "_execv"
            | "_execvp"
            | "_execve"
            | "_wexecl"
            | "_wexeclp"
            | "_wexecle"
            | "_wexecv"
            | "_wexecvp"
            | "_wexecve"
    )
}

pub(super) fn apply_transform_to_effect(
    base: &ValueEffect,
    clear_hazards: u64,
    cs_opt: Option<MapleCharSet128>,
    prefix: &str,
    suffix: &str,
    numeric_cast: Option<&MirType>,
) -> ValueEffect {
    let mut effective_clear = clear_hazards;
    if numeric_cast.is_some_and(MirType::is_numeric) {
        effective_clear |= ALL_INJECTION_HAZ;
    }
    if let Some(cs) = cs_opt {
        effective_clear |= charset::hazards_cleared_by_charset(cs);
    }

    match base {
        ValueEffect::Tainted {
            source_bits,
            hazards,
            charset: prev_cs,
        } => ValueEffect::Tainted {
            source_bits: *source_bits,
            hazards: *hazards & !effective_clear,
            charset: cs_opt.map_or(*prev_cs, |cs| prev_cs.intersect(cs)),
        },
        ValueEffect::Param(p) => ValueEffect::ParamTransformed {
            param_idx: *p,
            clear_hazards: effective_clear,
            charset: cs_opt,
            prefix: cap_str(prefix.to_string()),
            suffix: cap_str(suffix.to_string()),
            numeric_cast: numeric_cast.cloned(),
        },
        ValueEffect::ParamTransformed {
            param_idx,
            clear_hazards: prev_clear,
            charset: prev_cs,
            prefix: prev_pre,
            suffix: prev_suf,
            numeric_cast: prev_nc,
        } => {
            let mut new_pre = prefix.to_string();
            append_capped(&mut new_pre, prev_pre);
            let mut new_suf = prev_suf.clone();
            append_capped(&mut new_suf, suffix);
            let merged_cs = match (*prev_cs, cs_opt) {
                (Some(a), Some(b)) => Some(a.intersect(b)),
                (Some(a), None) => Some(a),
                (None, Some(b)) => Some(b),
                (None, None) => None,
            };
            ValueEffect::ParamTransformed {
                param_idx: *param_idx,
                clear_hazards: *prev_clear | effective_clear,
                charset: merged_cs,
                prefix: new_pre,
                suffix: new_suf,
                numeric_cast: numeric_cast.cloned().or_else(|| prev_nc.clone()),
            }
        }
        ValueEffect::ConstStr(s) => {
            let mut out = prefix.to_string();
            append_capped(&mut out, s);
            append_capped(&mut out, suffix);
            ValueEffect::ConstStr(out)
        }
        other => other.clone(),
    }
}

pub(super) fn build_replace_transform(
    lang: &str,
    leaf_low: &str,
    subj_eff: &ValueEffect,
    pat_op: &Operand,
    pat_eff: &ValueEffect,
    repl_eff: &ValueEffect,
    xforms: &mut Vec<StringTransform>,
) -> Option<(ValueEffect, Vec<StringTransform>)> {
    let ValueEffect::ConstStr(repl) = repl_eff else {
        return None;
    };

    let (is_regex, pattern_str) = match (pat_op, pat_eff) {
        (Operand::ConstRegex { pattern, flags }, _) => {
            let full = if flags.is_empty() {
                format!("/{pattern}/")
            } else {
                format!("/{pattern}/{flags}")
            };
            (true, full)
        }
        (_, ValueEffect::ConstStr(s)) => (
            matches!(leaf_low, "replaceall" | "preg_replace" | "sub" | "gsub"),
            s.clone(),
        ),
        _ => return None,
    };

    let mut narrowed_cs: Option<MapleCharSet128> = None;
    if repl.is_empty() {
        if is_regex {
            let require_global = leaf_low == "replace";
            narrowed_cs =
                charset::charset_for_regex_strip_for_lang(&pattern_str, lang, require_global);
        } else if !matches!(lang, "javascript" | "typescript") || leaf_low == "replaceall" {
            narrowed_cs = charset::charset_for_removed_substring(&pattern_str);
        }
    }

    if xforms.len() < MAX_STRING_TRANSFORMS {
        if let Some(cs) = narrowed_cs {
            xforms.push(StringTransform::StripCharset(cs));
        } else if !is_regex
            && (!matches!(lang, "javascript" | "typescript") || leaf_low == "replaceall")
        {
            xforms.push(StringTransform::ReplaceLiteral {
                needle: pattern_str,
                replacement: repl.clone(),
            });
        }
    }

    let cleared = narrowed_cs
        .map(charset::hazards_cleared_by_charset)
        .unwrap_or(0);
    let transformed = apply_transform_to_effect(subj_eff, cleared, narrowed_cs, "", "", None);
    Some((transformed, xforms.clone()))
}

pub(super) fn extract_alloc_capacity(
    arg_op: Option<&Operand>,
    arg_eff: Option<&ValueEffect>,
    env: &AbsEnv,
) -> (Option<i128>, Option<(usize, u32)>) {
    if let Some(Operand::Copy(Place::Local(loc))) = arg_op
        && let Some(&scaled) = env.param_scales.get(loc)
    {
        return (None, Some(scaled));
    }
    match arg_eff {
        Some(ValueEffect::ConstInt(n, _)) if *n >= 0 => (Some(*n), None),
        Some(ValueEffect::Param(p)) => (None, Some((*p, 1))),
        _ => (None, None),
    }
}

pub(super) fn deallocator_kind(lang: &str, method_leaf: &str) -> Option<AllocKind> {
    if !matches!(lang, "c" | "cpp") {
        return None;
    }
    match method_leaf {
        "free" => Some(AllocKind::Malloc),
        "delete" => Some(AllocKind::NewScalar),
        "delete[]" | "delete_array" => Some(AllocKind::NewArray),
        _ => None,
    }
}

pub(super) fn format_field_key(field: &str, index: Option<i64>) -> String {
    match index {
        Some(i) => format!("{field}[{i}]"),
        None => field.to_string(),
    }
}

pub(super) fn parse_field_key(key: &str) -> (&str, Option<i64>) {
    if let Some(open) = key.rfind('[')
        && let Some(inner) = key[open + 1..].strip_suffix(']')
        && let Ok(idx) = inner.parse::<i64>()
    {
        return (&key[..open], Some(idx));
    }
    (key, None)
}

pub(super) fn lookup_obj_field(
    obj_fields: &HashMap<(u32, String, Option<i64>), ValueEffect>,
    oid: u32,
    field_key: &str,
) -> Option<ValueEffect> {
    let (fname, fidx) = parse_field_key(field_key);
    if let Some(exact) = obj_fields.get(&(oid, fname.to_string(), fidx)) {
        return Some(exact.clone());
    }
    if fidx.is_some() {
        if let Some(whole) = obj_fields.get(&(oid, fname.to_string(), None)) {
            return Some(whole.clone());
        }
        return None;
    }
    let mut acc: Option<ValueEffect> = None;
    for ((id, f, idx), eff) in obj_fields {
        if *id == oid && f == fname && idx.is_some() {
            acc = Some(match acc {
                None => eff.clone(),
                Some(prev) => prev.join(eff),
            });
        }
    }
    acc
}

pub(super) fn lookup_class_field_init(
    ws: &WorkspaceSummaries,
    cls: &str,
    field_key: &str,
) -> Option<ValueEffect> {
    if let Some(exact) = ws
        .class_field_inits
        .get(&(cls.to_string(), field_key.to_string()))
    {
        return Some(exact.clone());
    }
    let (fname, fidx) = parse_field_key(field_key);
    if fidx.is_some() {
        return ws
            .class_field_inits
            .get(&(cls.to_string(), fname.to_string()))
            .cloned();
    }
    None
}

pub(super) fn append_capped(buf: &mut String, extra: &str) {
    if buf.len() >= MAX_TEMPLATE_AFFIX_LEN {
        return;
    }
    let remaining = MAX_TEMPLATE_AFFIX_LEN - buf.len();
    if extra.len() <= remaining {
        buf.push_str(extra);
    } else {
        for ch in extra.chars() {
            if buf.len() + ch.len_utf8() > MAX_TEMPLATE_AFFIX_LEN {
                break;
            }
            buf.push(ch);
        }
    }
}

pub(super) fn cap_str(s: String) -> String {
    if s.len() <= MAX_TEMPLATE_AFFIX_LEN {
        s
    } else {
        let mut out = String::with_capacity(MAX_TEMPLATE_AFFIX_LEN);
        append_capped(&mut out, &s);
        out
    }
}

// =============================================================================
// Multi-Grammar Embedded Template Classifier (Zero-Rule Boundary Inference)
// =============================================================================

const POSIX_SHELL_COMMANDS: &[&str] = &[
    "rm",
    "cp",
    "mv",
    "ls",
    "cat",
    "tar",
    "gzip",
    "gunzip",
    "zip",
    "unzip",
    "curl",
    "wget",
    "chmod",
    "chown",
    "find",
    "grep",
    "egrep",
    "fgrep",
    "sed",
    "awk",
    "ping",
    "dig",
    "nslookup",
    "whois",
    "ssh",
    "scp",
    "rsync",
    "git",
    "docker",
    "kubectl",
    "ffmpeg",
    "convert",
    "mysqldump",
    "pg_dump",
    "psql",
    "mysql",
    "sqlite3",
    "openssl",
    "gpg",
    "env",
    "kill",
    "pkill",
    "systemctl",
    "service",
    "mkdir",
    "rmdir",
    "touch",
    "head",
    "tail",
    "wc",
    "sort",
    "uniq",
    "cut",
    "tr",
    "tee",
    "xargs",
    "echo",
    "printf",
    "ln",
    "df",
    "du",
    "ps",
    "id",
    "uname",
    "whoami",
    "hostname",
    "ifconfig",
    "ip",
    "netstat",
    "ss",
    "nc",
    "ncat",
    "socat",
    "python",
    "python3",
    "perl",
    "ruby",
    "node",
    "php",
    "make",
    "gcc",
    "clang",
];

fn is_sql_template_grammar(template: &str) -> bool {
    let up = template.to_ascii_uppercase();
    let trimmed = up.trim_start_matches(|c: char| c.is_ascii_whitespace() || c == ';');
    (trimmed.starts_with("SELECT ") && trimmed.contains(" FROM "))
        || trimmed.starts_with("INSERT INTO ")
        || (trimmed.starts_with("UPDATE ") && trimmed.contains(" SET "))
        || trimmed.starts_with("DELETE FROM ")
        || (trimmed.starts_with("WITH ")
            && trimmed.contains(" SELECT ")
            && trimmed.contains(" FROM "))
        || trimmed.starts_with("EXEC ")
        || crate::oracle::is_odbc_call_escape(template)
}

fn has_xpath_predicate_body(s: &str) -> bool {
    let Some(open) = s.find('[') else {
        return false;
    };
    let rest = &s[open + 1..];
    rest.contains('=')
        || rest.contains('@')
        || rest.contains('\'')
        || rest.contains('"')
        || rest.contains("contains(")
        || rest.contains("text(")
        || rest.contains("position(")
        || rest.contains(" and ")
        || rest.contains(" or ")
        || rest.contains('<')
        || rest.contains('>')
}

/// W3C XPath 1.0 path/predicate template classifier.
/// Checked strictly BEFORE HTML5 tag detection so XPath queries (including predicates
/// containing `<` comparisons or `contains()`/`text()=`) never misclassify as `maple/xss`.
fn is_xpath_template_grammar(template: &str) -> bool {
    let trimmed = template.trim_start();
    let low = trimmed.to_ascii_lowercase();
    if low.starts_with("http://") || low.starts_with("https://") {
        return false;
    }
    // Descendant XPath: `//node[...`, `//*[...`, `//user/text()`, `//item[contains(...`
    if let Some(after_slashes) = trimmed.strip_prefix("//") {
        let starts_xml_name = after_slashes
            .as_bytes()
            .first()
            .is_some_and(|&b| b.is_ascii_alphabetic() || b == b'_' || b == b'*');
        if starts_xml_name
            && (after_slashes.contains('[')
                || after_slashes.contains("/text()")
                || after_slashes.contains("text()=")
                || after_slashes.contains("contains("))
        {
            return true;
        }
    }
    // Absolute XPath: `/root/node[name='...']`, `/users/user[@id='...']`
    if let Some(after_slash) = trimmed.strip_prefix('/') {
        let starts_xml_name = after_slash
            .as_bytes()
            .first()
            .is_some_and(|&b| b.is_ascii_alphabetic() || b == b'_' || b == b'*');
        if starts_xml_name && has_xpath_predicate_body(after_slash) {
            return true;
        }
    }
    // Attribute predicates, `text()=`, XPath axes, or embedded `//node[...` inside functions (`count(//...)`).
    if trimmed.contains("[@")
        || trimmed.contains("/text()")
        || trimmed.contains("text()=")
        || trimmed.contains("text() =")
        || (trimmed.contains('[') && trimmed.contains("contains("))
        || trimmed.contains("ancestor::")
        || trimmed.contains("descendant::")
        || trimmed.contains("following-sibling::")
        || trimmed.contains("preceding-sibling::")
        || trimmed.contains("child::")
        || trimmed.contains("attribute::")
    {
        return true;
    }
    if let Some(pos) = trimmed.find("//") {
        let after = &trimmed[pos + 2..];
        let starts_xml = after
            .as_bytes()
            .first()
            .is_some_and(|&b| b.is_ascii_alphabetic() || b == b'_' || b == b'*');
        if starts_xml && has_xpath_predicate_body(after) {
            return true;
        }
    }
    false
}

/// RFC-4515 LDAP filter & RFC-4514 DN template classifier.
/// Checked AFTER SQL and XPath so `SELECT ... WHERE name='...'` always classifies as SQL.
fn is_ldap_template_grammar(template: &str) -> bool {
    let trimmed = template.trim();
    let low = trimmed.to_ascii_lowercase();
    if low.contains("://") || low.contains('<') || low.contains('>') || low.contains('?') {
        return false;
    }
    // RFC-4515 compound boolean filters: `(&(`, `(|(`, `(!(` and `(&attr=...)`, `(|attr=...)`, `(!attr=...)`.
    if low.starts_with("(&(")
        || low.starts_with("(|(")
        || low.starts_with("(!(")
        || ((low.starts_with("(&") || low.starts_with("(|") || low.starts_with("(!"))
            && low.contains('='))
    {
        return true;
    }
    // Strip optional leading NOT operator `!` (`!(name=...)`, `!name='...'`, `!cn='...'`, `!uid='...'`).
    let body = low
        .strip_prefix('!')
        .map(str::trim_start)
        .unwrap_or(low.as_str());
    // RFC-4515 parenthesized attribute filters: `(cn=...`, `!(name=...`, `(uid=...`, `(objectClass=...`
    if body.starts_with('(')
        && [
            "(uid=",
            "(cn=",
            "(sn=",
            "(mail=",
            "(objectclass=",
            "(samaccountname=",
            "(memberof=",
            "(member=",
            "(ou=",
            "(dc=",
            "(userprincipalname=",
            "(givenname=",
            "(displayname=",
            "(userpassword=",
            "(name=",
            "(distinguishedname=",
            "(dn=",
            "(description=",
            "(department=",
            "(title=",
        ]
        .iter()
        .any(|pat| body.contains(pat))
    {
        return true;
    }
    // RFC-4514 Distinguished Name (DN): `cn=...,ou=...,dc=...`
    if low.contains("dc=")
        && (low.contains("ou=")
            || low.contains("cn=")
            || low.contains("uid=")
            || low.contains("o="))
    {
        return true;
    }
    // Standalone LDAP attribute-assertion syntax (`cn='<HOLE>'`, `!name='<HOLE>'`, `!uid='<HOLE>'`)
    // guarded against query strings (`&`), command lists (`;`), and SQL clauses.
    if !body.contains('&')
        && !body.contains(';')
        && !body.contains(" where ")
        && !body.contains(" from ")
        && !body.contains(" select ")
        && !body.contains(" update ")
        && !body.contains(" insert ")
        && !body.contains(" delete ")
    {
        let explicit_ldap_attr = [
            "cn=",
            "uid=",
            "sn=",
            "ou=",
            "dc=",
            "objectclass=",
            "samaccountname=",
            "distinguishedname=",
            "memberof=",
            "userprincipalname=",
            "givenname=",
            "displayname=",
            "mail=",
        ]
        .iter()
        .any(|p| body.starts_with(p));
        if explicit_ldap_attr || body.starts_with("name='") || body.starts_with("name=\"") {
            return true;
        }
    }
    false
}

fn is_html_template_grammar(template: &str) -> bool {
    let low = template.to_ascii_lowercase();
    if low.contains("<!--") {
        return true;
    }
    let bytes = low.as_bytes();
    let mut i = 0usize;
    while i + 2 < bytes.len() {
        if bytes[i] == b'<' {
            let next = bytes[i + 1];
            if (next.is_ascii_alphabetic() || (next == b'/' && bytes[i + 2].is_ascii_alphabetic()))
                && low[i + 1..].contains('>')
            {
                return true;
            }
        }
        i += 1;
    }
    for attr in ["href=", "src=", "style=", "action=", "formaction="] {
        if low.contains(attr) {
            return true;
        }
    }
    for (idx, _) in low.match_indices("on") {
        let preceded_ok = idx == 0 || matches!(bytes[idx - 1], b' ' | b'\t' | b'\n' | b'\r' | b'<');
        if preceded_ok {
            let rest = &bytes[idx + 2..];
            let alpha_len = rest.iter().take_while(|b| b.is_ascii_alphabetic()).count();
            if alpha_len >= 3 && rest.get(alpha_len) == Some(&b'=') {
                return true;
            }
        }
    }
    false
}

fn has_cli_flag_token(s: &str) -> bool {
    let b = s.as_bytes();
    for i in 0..b.len().saturating_sub(2) {
        if b[i].is_ascii_whitespace()
            && b[i + 1] == b'-'
            && (b[i + 2].is_ascii_alphabetic() || b[i + 2] == b'-')
        {
            return true;
        }
    }
    false
}

fn has_posix_shell_operator_or_path(s: &str) -> bool {
    s.contains(" && ")
        || s.contains(" || ")
        || s.contains(" | ")
        || s.contains("; ")
        || s.contains(" > ")
        || s.contains(" >> ")
        || s.contains(" 2>&1")
        || s.contains("$(")
        || [
            " /bin/", " /usr/", " /var/", " /tmp/", " /etc/", " /home/", " /opt/", " /srv/",
            " /dev/", " ./",
        ]
        .iter()
        .any(|p| s.contains(p))
}

/// Strict Bash/Shell compound-command grammar detector.
/// Requires concrete shell binary/command structure + flags/operators/paths AND confirms
/// both valid Bash CST structure and real AST noninterference violation via Ironoak's
/// `Language::bash()` parser (`verify_bash_command_template`) so English prose never fires.
fn is_shell_compound_template(prefix: &str, suffix: &str, full_template: &str) -> bool {
    let trimmed = full_template.trim_start();
    if trimmed.is_empty() {
        return false;
    }
    let low = trimmed.to_ascii_lowercase();

    // 1. Explicit POSIX system binary path (`/bin/...`, `/usr/bin/...`, `/sbin/...`) + args.
    let explicit_bin = [
        "/bin/",
        "/usr/bin/",
        "/sbin/",
        "/usr/sbin/",
        "/usr/local/bin/",
    ]
    .iter()
    .any(|root| trimmed.starts_with(root))
        && trimmed.contains(' ');

    // 2. Explicit shell interpreter invocation (`sh -c `, `bash -c `, `cmd /c `, `powershell -c `).
    let shell_interp = [
        "sh -c ",
        "bash -c ",
        "zsh -c ",
        "dash -c ",
        "ksh -c ",
        "cmd /c ",
        "cmd.exe /c ",
        "powershell -c ",
        "powershell -command ",
        "pwsh -c ",
    ]
    .iter()
    .any(|p| low.starts_with(p));

    // 3. Standard lowercase POSIX command verb + concrete CLI flag, shell operator, or POSIX path.
    let first_word = trimmed.split_ascii_whitespace().next().unwrap_or("");
    let cmd_with_syntax = trimmed.len() > first_word.len()
        && POSIX_SHELL_COMMANDS.contains(&first_word)
        && (has_cli_flag_token(trimmed) || has_posix_shell_operator_or_path(trimmed));

    if !(explicit_bin || shell_interp || cmd_with_syntax) {
        return false;
    }

    // Final proof gate: Ironoak's real `Language::bash()` parser MUST confirm valid command AST
    // AND structural AST noninterference violation under adversarial shell probes!
    verify_bash_command_template(prefix, suffix)
}

fn is_filepath_template_grammar(prefix: &str) -> bool {
    let p = prefix.trim_start();
    if p.starts_with("./") || p.starts_with("../") || p.starts_with(".\\") || p.starts_with("..\\")
    {
        return true;
    }
    let bytes = p.as_bytes();
    if bytes.len() >= 3
        && bytes[0].is_ascii_alphabetic()
        && bytes[1] == b':'
        && matches!(bytes[2], b'\\' | b'/')
    {
        return true;
    }
    let low = p.to_ascii_lowercase();
    [
        "/var/",
        "/tmp/",
        "/etc/",
        "/home/",
        "/opt/",
        "/srv/",
        "/usr/",
        "/data/",
        "/mnt/",
        "/app/",
        "/uploads/",
        "/files/",
        "/public/",
        "/static/",
    ]
    .iter()
    .any(|root| low.starts_with(root))
}

/// Enhanced zero-rule Multi-Grammar Embedded Template Inference:
/// classifies `(prefix, suffix, full_template)` into `(rule_id, SinkGrammar)` in strict
/// disambiguation order: SQL -> XPath -> LDAP -> HTML5 -> Location Redirect -> SSRF ->
/// Ironoak-verified Bash/Shell -> FilePath.
pub(crate) fn infer_embedded_grammar_enhanced(
    prefix: &str,
    suffix: &str,
    full_template: &str,
) -> Option<(u32, SinkGrammar)> {
    if is_sql_template_grammar(full_template) {
        return Some((1, SinkGrammar::Sql));
    }
    if is_xpath_template_grammar(full_template) {
        return Some((9, SinkGrammar::XPath));
    }
    if is_ldap_template_grammar(full_template) {
        return Some((8, SinkGrammar::Ldap));
    }
    if is_html_template_grammar(full_template) {
        return Some((3, SinkGrammar::Html));
    }
    if crate::string::is_location_header_prefix(prefix) {
        return Some((11, SinkGrammar::UrlRedirect));
    }
    let low_trim = full_template.trim_start().to_ascii_lowercase();
    if low_trim.starts_with("http://") || low_trim.starts_with("https://") {
        return Some((5, SinkGrammar::Ssrf));
    }
    if is_shell_compound_template(prefix, suffix, full_template) {
        return Some((2, SinkGrammar::Shell));
    }
    if is_filepath_template_grammar(prefix) {
        return Some((4, SinkGrammar::FilePath));
    }
    None
}

#[cfg(test)]
mod grammar_tests {
    use super::*;

    #[test]
    fn bash_compound_command_detection_and_prose_rejection() {
        assert_eq!(
            infer_embedded_grammar_enhanced(
                "rm -rf /var/cache/",
                " && echo done",
                "rm -rf /var/cache/__HOLE__ && echo done",
            ),
            Some((2, SinkGrammar::Shell))
        );
        assert_eq!(
            infer_embedded_grammar_enhanced("sh -c ", "", "sh -c __HOLE__"),
            Some((2, SinkGrammar::Shell))
        );
        assert_eq!(
            infer_embedded_grammar_enhanced("tar -czf ", " /tmp/out", "tar -czf __HOLE__ /tmp/out",),
            Some((2, SinkGrammar::Shell))
        );
        assert_eq!(
            infer_embedded_grammar_enhanced("/bin/ls -la ", "", "/bin/ls -la __HOLE__"),
            Some((2, SinkGrammar::Shell))
        );
        // Ordinary English prose must NEVER trigger Shell!
        assert_eq!(
            infer_embedded_grammar_enhanced("Hello ", " | welcome", "Hello __HOLE__ | welcome"),
            None
        );
        assert_eq!(
            infer_embedded_grammar_enhanced(
                "find your favorite ",
                " today",
                "find your favorite __HOLE__ today",
            ),
            None
        );
        // Pure filesystem paths still classify as FilePath, NOT Shell!
        assert_eq!(
            infer_embedded_grammar_enhanced("/var/uploads/", "", "/var/uploads/__HOLE__"),
            Some((4, SinkGrammar::FilePath))
        );
    }

    #[test]
    fn xpath_disambiguated_before_html5() {
        assert_eq!(
            infer_embedded_grammar_enhanced(
                "/root/node[name='",
                "']",
                "/root/node[name='__HOLE__']",
            ),
            Some((9, SinkGrammar::XPath))
        );
        assert_eq!(
            infer_embedded_grammar_enhanced(
                "/users/user[age<10 and name='",
                "']",
                "/users/user[age<10 and name='__HOLE__']",
            ),
            Some((9, SinkGrammar::XPath))
        );
        assert_eq!(
            infer_embedded_grammar_enhanced(
                "//item[contains(title, '",
                "')]",
                "//item[contains(title, '__HOLE__')]",
            ),
            Some((9, SinkGrammar::XPath))
        );
        assert_eq!(
            infer_embedded_grammar_enhanced("//user[text()='", "']", "//user[text()='__HOLE__']",),
            Some((9, SinkGrammar::XPath))
        );
        assert_eq!(
            infer_embedded_grammar_enhanced(
                "<div class='x'>",
                "</div>",
                "<div class='x'>__HOLE__</div>"
            ),
            Some((3, SinkGrammar::Html))
        );
    }

    #[test]
    fn ldap_rfc4515_and_attribute_assertion_without_sql_collision() {
        assert_eq!(
            infer_embedded_grammar_enhanced("(cn=", ")", "(cn=__HOLE__)"),
            Some((8, SinkGrammar::Ldap))
        );
        assert_eq!(
            infer_embedded_grammar_enhanced(
                "(&(objectClass=user)(uid=",
                "))",
                "(&(objectClass=user)(uid=__HOLE__))"
            ),
            Some((8, SinkGrammar::Ldap))
        );
        assert_eq!(
            infer_embedded_grammar_enhanced("name='", "'", "name='__HOLE__'"),
            Some((8, SinkGrammar::Ldap))
        );
        assert_eq!(
            infer_embedded_grammar_enhanced("cn='", "'", "cn='__HOLE__'"),
            Some((8, SinkGrammar::Ldap))
        );
        assert_eq!(
            infer_embedded_grammar_enhanced("uid='", "'", "uid='__HOLE__'"),
            Some((8, SinkGrammar::Ldap))
        );
        // Negated LDAP NOT filters (`!name='...'`, `!cn='...'`, `!uid='...'`, `!(name=...)`, `(!uid=...)`)
        for (pre, suf, tpl) in [
            ("!name='", "'", "!name='__HOLE__'"),
            ("!cn='", "'", "!cn='__HOLE__'"),
            ("!uid='", "'", "!uid='__HOLE__'"),
            ("!(name=", ")", "!(name=__HOLE__)"),
            ("(!uid=", ")", "(!uid=__HOLE__)"),
        ] {
            assert_eq!(
                infer_embedded_grammar_enhanced(pre, suf, tpl),
                Some((8, SinkGrammar::Ldap)),
                "{tpl} must classify as LDAP"
            );
        }
        // Non-LDAP negations must NOT collide!
        assert_eq!(
            infer_embedded_grammar_enhanced("(!", ")", "(!__HOLE__)"),
            None
        );
        assert_eq!(
            infer_embedded_grammar_enhanced("name!='", "'", "name!='__HOLE__'"),
            None
        );
        // SQL WHERE name='...' MUST still classify as SQL first!
        assert_eq!(
            infer_embedded_grammar_enhanced(
                "SELECT * FROM users WHERE name='",
                "'",
                "SELECT * FROM users WHERE name='__HOLE__'",
            ),
            Some((1, SinkGrammar::Sql))
        );
        // URL query string MUST classify as SSRF, NOT LDAP!
        assert_eq!(
            infer_embedded_grammar_enhanced(
                "https://api.example.com/u?uid=",
                "",
                "https://api.example.com/u?uid=__HOLE__",
            ),
            Some((5, SinkGrammar::Ssrf))
        );
    }

    #[test]
    fn quoted_location_header_detected_as_redirect() {
        assert_eq!(
            infer_embedded_grammar_enhanced("'Location: ", "'", "'Location: __HOLE__'"),
            Some((11, SinkGrammar::UrlRedirect))
        );
    }
}
