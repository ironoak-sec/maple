//! Buffer, stream, and formatting helpers for ISO C / POSIX micro-models.

use maple_ir::AllocKind;

use crate::libc_models::FailureClass;
use crate::value::{ConcreteRegion, ConcreteVal, MAX_STR_LEN};
use crate::vm::MirVm;
use crate::{FaultKind, ObservedFault};

/// Returns `true` iff `ptr` points into a live, non-parameter region whose
/// storage is provably initialized before the call executes.
pub(crate) fn ptr_region_is_preinit(
    vm: &MirVm<'_>,
    ptr: &ConcreteVal,
    needed_bytes: Option<usize>,
) -> bool {
    let ConcreteVal::Ptr { region, offset } = ptr else {
        return false;
    };
    if *offset < 0 {
        return false;
    }
    let Some(reg) = vm.heap.get(*region) else {
        return false;
    };
    if !reg.alive || reg.alloc_kind == AllocKind::Param || reg.cap_elems == 0 {
        return false;
    }
    if reg.init_len >= reg.cap_elems {
        return true;
    }
    if let Some(bytes) = needed_bytes {
        let elem = reg.elem_bytes.max(1);
        let need_elems = bytes.div_ceil(elem);
        if need_elems > 0 {
            let off_elems = (*offset as usize).saturating_add(need_elems);
            return off_elems <= reg.init_len;
        }
    }
    false
}

/// Records whether all destination pointers of a failing reader call were
/// provably pre-initialized before the call executed.
pub(crate) fn record_reader_dst_init(
    vm: &mut MirVm<'_>,
    ptrs: &[&ConcreteVal],
    needed_bytes: Option<usize>,
) {
    if !ptrs.is_empty()
        && ptrs
            .iter()
            .all(|p| ptr_region_is_preinit(vm, p, needed_bytes))
    {
        vm.failed_dst_preinit = true;
    } else {
        vm.failed_dst_uninit = true;
    }
}

pub(crate) fn alloc_or_null(vm: &mut MirVm<'_>, reg: ConcreteRegion) -> ConcreteVal {
    match vm.heap.alloc(reg) {
        Some(region) => ConcreteVal::Ptr { region, offset: 0 },
        None => ConcreteVal::Null,
    }
}

pub(crate) fn check_ptr_alive(vm: &mut MirVm<'_>, ptr: &ConcreteVal, span: (u32, u32), role: &str) {
    match ptr {
        ConcreteVal::Null => vm.observed.push(ObservedFault {
            kind: FaultKind::NullDeref,
            span,
            detail: format!("null {role}"),
        }),
        ConcreteVal::Uninit => vm.observed.push(ObservedFault {
            kind: FaultKind::UninitRead,
            span,
            detail: format!("uninitialized {role}"),
        }),
        ConcreteVal::Ptr { region, .. } if vm.heap.get(*region).is_some_and(|r| !r.alive) => {
            vm.observed.push(ObservedFault {
                kind: FaultKind::UseAfterFree,
                span,
                detail: format!("freed {role} r{region}"),
            });
        }
        _ => {}
    }
}

pub(crate) fn check_stream_alive(
    vm: &mut MirVm<'_>,
    stream: &ConcreteVal,
    span: (u32, u32),
    leaf: &str,
) {
    check_ptr_alive(vm, stream, span, &format!("FILE* stream passed to {leaf}"));
}

pub(crate) fn eval_memcpy(
    vm: &mut MirVm<'_>,
    args: &[ConcreteVal],
    span: (u32, u32),
    check_overlap: bool,
) -> ConcreteVal {
    let (Some(dst), Some(src), Some(n)) = (
        args.first(),
        args.get(1),
        args.get(2).and_then(ConcreteVal::as_int),
    ) else {
        vm.saw_unknown = true;
        return ConcreteVal::Unknown;
    };
    check_ptr_alive(vm, dst, span, "memcpy destination");
    check_ptr_alive(vm, src, span, "memcpy source");
    if n < 0 {
        vm.observed.push(ObservedFault {
            kind: FaultKind::BufferOverflow,
            span,
            detail: format!("memcpy negative count {n}"),
        });
        return dst.clone();
    }
    let need = n as usize;
    if check_overlap
        && need > 0
        && let (
            ConcreteVal::Ptr {
                region: dr,
                offset: dof,
            },
            ConcreteVal::Ptr {
                region: sr,
                offset: sof,
            },
        ) = (dst, src)
        && dr == sr
    {
        let d0 = (*dof).max(0) as usize;
        let s0 = (*sof).max(0) as usize;
        if d0 < s0.saturating_add(need) && s0 < d0.saturating_add(need) {
            vm.observed.push(ObservedFault {
                kind: FaultKind::BufferOverflow,
                span,
                detail: format!("memcpy source and destination overlap ({need} bytes in r{dr})"),
            });
        }
    }
    if let ConcreteVal::Ptr { region, offset } = src
        && let Some(reg) = vm.heap.get(*region)
    {
        let avail = reg.byte_cap().saturating_sub((*offset).max(0) as usize);
        if need > avail {
            vm.observed.push(ObservedFault {
                kind: FaultKind::OobRead,
                span,
                detail: format!("memcpy reads {need} bytes from capacity {avail}"),
            });
        }
    }
    if let ConcreteVal::Ptr { region, offset } = dst
        && let Some(reg) = vm.heap.get_mut(*region)
    {
        let avail = reg.byte_cap().saturating_sub((*offset).max(0) as usize);
        if need > avail {
            vm.observed.push(ObservedFault {
                kind: FaultKind::BufferOverflow,
                span,
                detail: format!("memcpy writes {need} bytes into capacity {avail}"),
            });
        }
        reg.init_len = reg.init_len.max(
            ((*offset).max(0) as usize)
                .saturating_add(need)
                .min(reg.cap_elems),
        );
    }
    dst.clone()
}

pub(crate) fn eval_memset(
    vm: &mut MirVm<'_>,
    args: &[ConcreteVal],
    span: (u32, u32),
) -> ConcreteVal {
    let (Some(dst), Some(ch), Some(n)) = (
        args.first(),
        args.get(1).and_then(as_char_byte),
        args.get(2).and_then(ConcreteVal::as_int),
    ) else {
        vm.saw_unknown = true;
        return ConcreteVal::Unknown;
    };
    check_ptr_alive(vm, dst, span, "memset destination");
    if n < 0 {
        vm.observed.push(ObservedFault {
            kind: FaultKind::BufferOverflow,
            span,
            detail: format!("memset negative count {n}"),
        });
        return dst.clone();
    }
    let need = n as usize;
    if let ConcreteVal::Ptr { region, offset } = dst
        && let Some(reg) = vm.heap.get_mut(*region)
    {
        let off = (*offset).max(0) as usize;
        let avail = reg.byte_cap().saturating_sub(off);
        if need > avail {
            vm.observed.push(ObservedFault {
                kind: FaultKind::BufferOverflow,
                span,
                detail: format!("memset writes {need} bytes into capacity {avail}"),
            });
        } else if ch == 0 && off == 0 && need >= reg.byte_cap() {
            reg.zero_init();
        } else {
            reg.init_len = reg
                .init_len
                .max(off.saturating_add(need).min(reg.cap_elems));
        }
    }
    dst.clone()
}

pub(crate) fn eval_sprintf(
    vm: &mut MirVm<'_>,
    args: &[ConcreteVal],
    span: (u32, u32),
) -> ConcreteVal {
    let (Some(dst), Some(fmt_v)) = (args.first(), args.get(1)) else {
        vm.saw_unknown = true;
        return ConcreteVal::Unknown;
    };
    let Some(fmt) = vm.heap.read_c_string(fmt_v, span, &mut vm.observed) else {
        vm.saw_unknown = true;
        return ConcreteVal::Unknown;
    };
    let formatted = format_c_string(vm, &fmt, &args[2..], span);
    vm.heap
        .write_c_string(dst, &formatted, None, span, &mut vm.observed);
    ConcreteVal::i32(formatted.len() as i32)
}

pub(crate) fn eval_snprintf(
    vm: &mut MirVm<'_>,
    args: &[ConcreteVal],
    span: (u32, u32),
    fail_here: bool,
    record_fail: impl FnOnce(&mut MirVm<'_>, FailureClass) -> Option<FailureClass>,
) -> (ConcreteVal, Option<FailureClass>) {
    let (Some(dst), Some(cap_v), Some(fmt_v)) = (args.first(), args.get(1), args.get(2)) else {
        vm.saw_unknown = true;
        return (ConcreteVal::Unknown, None);
    };
    let cap = cap_v.as_int().unwrap_or(0);
    if cap < 0 {
        vm.observed.push(ObservedFault {
            kind: FaultKind::BufferOverflow,
            span,
            detail: format!("snprintf negative size {cap}"),
        });
        return (ConcreteVal::i32(-1), None);
    }
    let cap_u = cap as usize;
    if cap_u > 0 {
        check_ptr_alive(vm, dst, span, "snprintf destination");
    }
    let fmt = vm
        .heap
        .read_c_string(fmt_v, span, &mut vm.observed)
        .unwrap_or_default();
    let formatted = format_c_string(vm, &fmt, args.get(3..).unwrap_or(&[]), span);
    if cap_u > 0 {
        let take = cap_u.saturating_sub(1).min(formatted.len());
        vm.heap
            .write_c_string(dst, &formatted[..take], None, span, &mut vm.observed);
    }
    if fail_here {
        if let Some(trunc_ret) = vm.injection.snprintf_trunc_return {
            let cls = record_fail(vm, FailureClass::NegInt { eof_sentinel: true });
            return (ConcreteVal::Int(trunc_ret, 32, true), cls);
        }
        let cls = record_fail(vm, FailureClass::NegInt { eof_sentinel: true });
        return (ConcreteVal::i32(-1), cls);
    }
    (ConcreteVal::i32(formatted.len() as i32), None)
}

pub(crate) fn eval_fgets(
    vm: &mut MirVm<'_>,
    args: &[ConcreteVal],
    span: (u32, u32),
    fail_here: bool,
    record_fail: impl FnOnce(&mut MirVm<'_>, FailureClass) -> Option<FailureClass>,
) -> (ConcreteVal, Option<FailureClass>) {
    let (Some(dst), Some(size_v), Some(stream)) = (args.first(), args.get(1), args.get(2)) else {
        vm.saw_unknown = true;
        return (ConcreteVal::Unknown, None);
    };
    check_ptr_alive(vm, dst, span, "fgets destination");
    check_stream_alive(vm, stream, span, "fgets");
    let size = size_v.as_int().unwrap_or(0);
    if fail_here {
        // Under failure injection, fgets returns NULL and leaves `dst` untouched.
        let need = (size > 0).then_some(size as usize);
        record_reader_dst_init(vm, &[dst], need);
        let cls = record_fail(vm, FailureClass::NullPtr);
        return (ConcreteVal::Null, cls);
    }
    if size <= 0 {
        return (ConcreteVal::Null, None);
    }
    if let ConcreteVal::Ptr { region, offset } = dst
        && let Some(reg) = vm.heap.get(*region)
    {
        let avail = reg.byte_cap().saturating_sub((*offset).max(0) as usize);
        if size as usize > avail {
            vm.observed.push(ObservedFault {
                kind: FaultKind::BufferOverflow,
                span,
                detail: format!("fgets size {size} exceeds buffer capacity {avail}"),
            });
        }
    }
    let sample = "ok";
    let take = (size as usize).saturating_sub(1).min(sample.len());
    vm.heap
        .write_c_string(dst, &sample[..take], None, span, &mut vm.observed);
    (dst.clone(), None)
}

pub(crate) fn eval_fread_fwrite(
    vm: &mut MirVm<'_>,
    leaf: &str,
    args: &[ConcreteVal],
    span: (u32, u32),
    fail_here: bool,
    record_fail: impl FnOnce(&mut MirVm<'_>, FailureClass) -> Option<FailureClass>,
) -> (ConcreteVal, Option<FailureClass>) {
    let Some(buf) = args.first() else {
        vm.saw_unknown = true;
        return (ConcreteVal::Unknown, None);
    };
    if let Some(stream) = args.get(3) {
        check_stream_alive(vm, stream, span, leaf);
    }
    check_ptr_alive(vm, buf, span, &format!("{leaf} buffer"));
    let size = args
        .get(1)
        .and_then(ConcreteVal::as_int)
        .unwrap_or(0)
        .max(0) as usize;
    let nmemb = args
        .get(2)
        .and_then(ConcreteVal::as_int)
        .unwrap_or(0)
        .max(0) as usize;
    let total = size.saturating_mul(nmemb);
    if fail_here {
        if leaf == "fread" {
            let need = (total > 0).then_some(total);
            record_reader_dst_init(vm, &[buf], need);
        }
        let cls = record_fail(vm, FailureClass::UnsignedCount);
        return (ConcreteVal::u64(0), cls);
    }
    if leaf == "fread"
        && total > 0
        && let ConcreteVal::Ptr { region, offset } = buf
        && let Some(reg) = vm.heap.get_mut(*region)
    {
        let off = (*offset).max(0) as usize;
        if total > reg.byte_cap().saturating_sub(off) {
            vm.observed.push(ObservedFault {
                kind: FaultKind::BufferOverflow,
                span,
                detail: format!("fread writes {total} bytes past buffer capacity"),
            });
        } else {
            reg.init_len = reg
                .init_len
                .max(off.saturating_add(total).min(reg.cap_elems));
        }
    }
    (ConcreteVal::u64(nmemb as u64), None)
}

fn format_c_string(
    vm: &mut MirVm<'_>,
    fmt: &str,
    args: &[ConcreteVal],
    span: (u32, u32),
) -> String {
    let mut out = String::new();
    let mut chars = fmt.chars().peekable();
    let mut arg_idx = 0usize;
    while let Some(ch) = chars.next() {
        if out.len() >= MAX_STR_LEN {
            break;
        }
        if ch != '%' {
            out.push(ch);
            continue;
        }
        if chars.peek() == Some(&'%') {
            chars.next();
            out.push('%');
            continue;
        }
        while let Some(&c) = chars.peek() {
            if matches!(
                c,
                '0'..='9' | '-' | '+' | ' ' | '#' | '.' | 'l' | 'h' | 'j' | 'z' | 't'
            ) {
                chars.next();
            } else if c == '*' {
                chars.next();
                if matches!(args.get(arg_idx), Some(ConcreteVal::Unknown)) {
                    vm.saw_unknown = true;
                }
                arg_idx += 1;
            } else {
                break;
            }
        }
        let spec = chars.next().unwrap_or('\0');
        let arg = args.get(arg_idx);
        arg_idx += 1;
        match (spec, arg) {
            ('s', Some(ConcreteVal::Unknown))
            | ('d' | 'i' | 'u' | 'x' | 'X' | 'c' | 'p', Some(ConcreteVal::Unknown)) => {
                vm.saw_unknown = true;
            }
            ('s', Some(v)) => {
                if let Some(s) = vm.heap.read_c_string(v, span, &mut vm.observed) {
                    out.push_str(&s);
                }
            }
            ('d' | 'i' | 'u' | 'x' | 'X', Some(ConcreteVal::Int(n, _, _))) => {
                if spec == 'x' {
                    out.push_str(&format!("{n:x}"));
                } else if spec == 'X' {
                    out.push_str(&format!("{n:X}"));
                } else {
                    out.push_str(&n.to_string());
                }
            }
            ('c', Some(ConcreteVal::Int(n, _, _))) => out.push((*n as u8) as char),
            ('p', Some(ConcreteVal::Null)) => out.push_str("(nil)"),
            ('p', Some(ConcreteVal::Ptr { .. })) => out.push_str("0x1000"),
            _ => {}
        }
    }
    out.truncate(MAX_STR_LEN);
    out
}

/// ISO C11 §7.22.1.4 integer prefix parser supporting bases 0 and 2..=36.
/// Returns `(parsed_value, bytes_consumed, parsed_any_digit)`.
pub(crate) fn parse_c_int_radix(s: &str, base: i32) -> (i128, usize, bool) {
    let bytes = s.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() && bytes[i].is_ascii_whitespace() {
        i += 1;
    }
    let mut neg = false;
    if i < bytes.len() && (bytes[i] == b'-' || bytes[i] == b'+') {
        neg = bytes[i] == b'-';
        i += 1;
    }
    let eff_base: u32 = if base == 0 {
        if i + 1 < bytes.len() && bytes[i] == b'0' && matches!(bytes[i + 1], b'x' | b'X') {
            i += 2;
            16
        } else if i < bytes.len() && bytes[i] == b'0' {
            8
        } else {
            10
        }
    } else if (2..=36).contains(&base) {
        let b = base as u32;
        if b == 16 && i + 1 < bytes.len() && bytes[i] == b'0' && matches!(bytes[i + 1], b'x' | b'X')
        {
            i += 2;
        }
        b
    } else {
        return (0, 0, false);
    };
    let start = i;
    while i < bytes.len() && (bytes[i] as char).is_digit(eff_base) {
        i += 1;
    }
    if i == start {
        if eff_base == 16 && start >= 2 && matches!(bytes[start - 1], b'x' | b'X') {
            return (0, start - 1, true);
        }
        return (0, 0, false);
    }
    let digits = &s[start..i];
    let raw = u128::from_str_radix(digits, eff_base).unwrap_or(i128::MAX as u128);
    let val = if neg {
        -(raw.min(i128::MAX as u128) as i128)
    } else {
        raw.min(i128::MAX as u128) as i128
    };
    (val, i, true)
}

fn read_byte_slice_checked(
    vm: &mut MirVm<'_>,
    ptr: &ConcreteVal,
    n: usize,
    span: (u32, u32),
    role: &str,
) -> Option<Vec<u8>> {
    match ptr {
        ConcreteVal::Str(s) => {
            let b = s.as_bytes();
            let avail = b.len().saturating_add(1);
            if n > avail {
                vm.observed.push(ObservedFault {
                    kind: FaultKind::OobRead,
                    span,
                    detail: format!("{role} reads {n} bytes from string capacity {avail}"),
                });
                return None;
            }
            let mut out = Vec::with_capacity(n);
            for i in 0..n {
                out.push(b.get(i).copied().unwrap_or(0));
            }
            Some(out)
        }
        ConcreteVal::Ptr { region, offset } => {
            let reg = vm.heap.get(*region)?;
            if !reg.alive {
                vm.observed.push(ObservedFault {
                    kind: FaultKind::UseAfterFree,
                    span,
                    detail: format!("{role} reads freed region r{region}"),
                });
                return None;
            }
            if *offset < 0 {
                vm.observed.push(ObservedFault {
                    kind: FaultKind::OobRead,
                    span,
                    detail: format!("{role} negative pointer offset {offset}"),
                });
                return None;
            }
            let off = *offset as usize;
            let avail = reg.byte_cap().saturating_sub(off);
            if n > avail {
                vm.observed.push(ObservedFault {
                    kind: FaultKind::OobRead,
                    span,
                    detail: format!("{role} reads {n} bytes from capacity {avail}"),
                });
                return None;
            }
            let mut out = Vec::with_capacity(n);
            for i in 0..n {
                let slot = off + i;
                if let Some(s) = &reg.str_val {
                    let sb = s.as_bytes();
                    if slot < sb.len() {
                        out.push(sb[slot]);
                        continue;
                    }
                    if slot == sb.len() {
                        out.push(0);
                        continue;
                    }
                }
                let v = if slot < reg.elems.len() {
                    &reg.elems[slot]
                } else {
                    &reg.default_val
                };
                match v {
                    ConcreteVal::Int(b, _, _) => out.push(*b as u8),
                    ConcreteVal::Uninit => {
                        vm.observed.push(ObservedFault {
                            kind: FaultKind::UninitRead,
                            span,
                            detail: format!("{role} reads uninitialized byte at r{region}[{slot}]"),
                        });
                        return None;
                    }
                    _ => {
                        vm.saw_unknown = true;
                        return None;
                    }
                }
            }
            Some(out)
        }
        _ => {
            vm.saw_unknown = true;
            None
        }
    }
}

pub(crate) fn eval_memcmp(
    vm: &mut MirVm<'_>,
    args: &[ConcreteVal],
    span: (u32, u32),
) -> ConcreteVal {
    let (Some(a), Some(b), Some(n)) = (
        args.first(),
        args.get(1),
        args.get(2).and_then(ConcreteVal::as_int),
    ) else {
        vm.saw_unknown = true;
        return ConcreteVal::Unknown;
    };
    check_ptr_alive(vm, a, span, "memcmp lhs");
    check_ptr_alive(vm, b, span, "memcmp rhs");
    if n < 0 {
        vm.observed.push(ObservedFault {
            kind: FaultKind::OobRead,
            span,
            detail: format!("memcmp negative length {n}"),
        });
        return ConcreteVal::Unknown;
    }
    if n == 0 {
        return ConcreteVal::i32(0);
    }
    let need = (n as usize).min(MAX_STR_LEN);
    let ba = read_byte_slice_checked(vm, a, need, span, "memcmp");
    let bb = read_byte_slice_checked(vm, b, need, span, "memcmp");
    let (Some(lhs), Some(rhs)) = (ba, bb) else {
        return ConcreteVal::Unknown;
    };
    if n as usize > MAX_STR_LEN {
        vm.saw_unknown = true;
        return ConcreteVal::Unknown;
    }
    let v = match lhs.cmp(&rhs) {
        std::cmp::Ordering::Less => -1,
        std::cmp::Ordering::Equal => 0,
        std::cmp::Ordering::Greater => 1,
    };
    ConcreteVal::i32(v)
}

pub(crate) fn eval_strncmp(
    vm: &mut MirVm<'_>,
    args: &[ConcreteVal],
    span: (u32, u32),
) -> ConcreteVal {
    let (Some(a), Some(b), Some(n)) = (
        args.first(),
        args.get(1),
        args.get(2).and_then(ConcreteVal::as_int),
    ) else {
        vm.saw_unknown = true;
        return ConcreteVal::Unknown;
    };
    check_ptr_alive(vm, a, span, "strncmp lhs");
    check_ptr_alive(vm, b, span, "strncmp rhs");
    if n < 0 {
        vm.observed.push(ObservedFault {
            kind: FaultKind::OobRead,
            span,
            detail: format!("strncmp negative length {n}"),
        });
        return ConcreteVal::Unknown;
    }
    if n == 0 {
        return ConcreteVal::i32(0);
    }
    let limit = (n as usize).min(MAX_STR_LEN);
    let read_prefix = |vm: &mut MirVm<'_>, ptr: &ConcreteVal| -> Option<Vec<u8>> {
        if let ConcreteVal::Str(s) = ptr {
            let take = limit.min(s.len());
            return Some(s.as_bytes()[..take].to_vec());
        }
        let ConcreteVal::Ptr { region, offset } = ptr else {
            vm.saw_unknown = true;
            return None;
        };
        let reg = vm.heap.get(*region)?;
        if !reg.alive || *offset < 0 {
            return None;
        }
        let off = *offset as usize;
        if let Some(s) = &reg.str_val {
            let start = off.min(s.len());
            let sb = &s.as_bytes()[start..];
            return Some(sb[..limit.min(sb.len())].to_vec());
        }
        let mut out = Vec::new();
        for i in 0..limit {
            let slot = off + i;
            if slot >= reg.byte_cap() {
                vm.observed.push(ObservedFault {
                    kind: FaultKind::OobRead,
                    span,
                    detail: format!("strncmp read past capacity {}", reg.byte_cap()),
                });
                return None;
            }
            let v = if slot < reg.elems.len() {
                &reg.elems[slot]
            } else {
                &reg.default_val
            };
            match v {
                ConcreteVal::Int(0, _, _) => break,
                ConcreteVal::Int(ch, _, _) => out.push(*ch as u8),
                ConcreteVal::Uninit => {
                    vm.observed.push(ObservedFault {
                        kind: FaultKind::UninitRead,
                        span,
                        detail: format!("strncmp reads uninitialized byte at r{region}[{slot}]"),
                    });
                    return None;
                }
                _ => {
                    vm.saw_unknown = true;
                    return None;
                }
            }
        }
        Some(out)
    };
    let lhs = read_prefix(vm, a);
    let rhs = read_prefix(vm, b);
    let (Some(sa), Some(sb)) = (lhs, rhs) else {
        return ConcreteVal::Unknown;
    };
    if n as usize > MAX_STR_LEN {
        vm.saw_unknown = true;
        return ConcreteVal::Unknown;
    }
    let v = match sa.cmp(&sb) {
        std::cmp::Ordering::Less => -1,
        std::cmp::Ordering::Equal => 0,
        std::cmp::Ordering::Greater => 1,
    };
    ConcreteVal::i32(v)
}

fn ptr_at_offset(src: &ConcreteVal, idx: usize) -> ConcreteVal {
    match src {
        ConcreteVal::Ptr { region, offset } => ConcreteVal::Ptr {
            region: *region,
            offset: offset.saturating_add(idx as i64),
        },
        ConcreteVal::Str(s) => ConcreteVal::Str(s[idx.min(s.len())..].to_string()),
        _ => ConcreteVal::Unknown,
    }
}

fn as_char_byte(val: &ConcreteVal) -> Option<u8> {
    match val {
        ConcreteVal::Int(n, _, _) => Some(*n as u8),
        ConcreteVal::Bool(b) => Some(u8::from(*b)),
        ConcreteVal::Str(s) if s.is_empty() => Some(0),
        ConcreteVal::Str(s) if s.len() == 1 => Some(s.as_bytes()[0]),
        _ => None,
    }
}

pub(crate) fn eval_strchr_family(
    vm: &mut MirVm<'_>,
    leaf: &str,
    args: &[ConcreteVal],
    span: (u32, u32),
) -> ConcreteVal {
    let Some(src) = args.first() else {
        vm.saw_unknown = true;
        return ConcreteVal::Unknown;
    };
    match leaf {
        "strchr" | "strrchr" => {
            let Some(needle) = args.get(1).and_then(as_char_byte) else {
                vm.saw_unknown = true;
                return ConcreteVal::Unknown;
            };
            let Some(s) = vm.heap.read_c_string(src, span, &mut vm.observed) else {
                return ConcreteVal::Unknown;
            };
            if needle == 0 {
                return ptr_at_offset(src, s.len());
            }
            let pos = if leaf == "strchr" {
                s.as_bytes().iter().position(|&b| b == needle)
            } else {
                s.as_bytes().iter().rposition(|&b| b == needle)
            };
            pos.map_or(ConcreteVal::Null, |idx| ptr_at_offset(src, idx))
        }
        "strstr" => {
            let Some(needle_arg) = args.get(1) else {
                vm.saw_unknown = true;
                return ConcreteVal::Unknown;
            };
            let (Some(hay), Some(needle)) = (
                vm.heap.read_c_string(src, span, &mut vm.observed),
                vm.heap.read_c_string(needle_arg, span, &mut vm.observed),
            ) else {
                return ConcreteVal::Unknown;
            };
            if needle.is_empty() {
                return src.clone();
            }
            hay.find(&needle)
                .map_or(ConcreteVal::Null, |idx| ptr_at_offset(src, idx))
        }
        "memchr" => {
            let (Some(needle), Some(n)) = (
                args.get(1).and_then(as_char_byte),
                args.get(2).and_then(ConcreteVal::as_int),
            ) else {
                vm.saw_unknown = true;
                return ConcreteVal::Unknown;
            };
            check_ptr_alive(vm, src, span, "memchr buffer");
            if n < 0 {
                vm.observed.push(ObservedFault {
                    kind: FaultKind::OobRead,
                    span,
                    detail: format!("memchr negative length {n}"),
                });
                return ConcreteVal::Null;
            }
            if n == 0 {
                return ConcreteVal::Null;
            }
            let need = (n as usize).min(MAX_STR_LEN);
            let Some(bytes) = read_byte_slice_checked(vm, src, need, span, "memchr") else {
                return ConcreteVal::Unknown;
            };
            match bytes.iter().position(|&b| b == needle) {
                Some(idx) => ptr_at_offset(src, idx),
                None if n as usize > MAX_STR_LEN => {
                    vm.saw_unknown = true;
                    ConcreteVal::Unknown
                }
                None => ConcreteVal::Null,
            }
        }
        _ => ConcreteVal::Unknown,
    }
}

pub(crate) fn eval_realloc_region(
    vm: &mut MirVm<'_>,
    args: &[ConcreteVal],
    span: (u32, u32),
) -> ConcreteVal {
    let new_size = args.get(1).and_then(ConcreteVal::as_int).unwrap_or(1);
    if new_size < 0 {
        vm.observed.push(ObservedFault {
            kind: FaultKind::IntUnderflow,
            span,
            detail: format!("realloc negative size {new_size}"),
        });
        return ConcreteVal::Null;
    }
    let new_cap = new_size as usize;
    match args.first() {
        Some(ConcreteVal::Null) | None => {
            let reg =
                ConcreteRegion::new(AllocKind::Malloc, 1, new_cap, ConcreteVal::Uninit, 0, span);
            alloc_or_null(vm, reg)
        }
        Some(ConcreteVal::Uninit) => {
            vm.observed.push(ObservedFault {
                kind: FaultKind::UninitRead,
                span,
                detail: "realloc of uninitialized pointer".to_string(),
            });
            ConcreteVal::Null
        }
        Some(ConcreteVal::Ptr { region, offset }) => {
            if *offset != 0 {
                vm.observed.push(ObservedFault {
                    kind: FaultKind::InvalidFree,
                    span,
                    detail: format!("realloc of offset pointer r{region}+{offset}"),
                });
                return ConcreteVal::Null;
            }
            let Some(old) = vm.heap.get_mut(*region) else {
                vm.observed.push(ObservedFault {
                    kind: FaultKind::InvalidFree,
                    span,
                    detail: format!("realloc of unknown region r{region}"),
                });
                return ConcreteVal::Null;
            };
            if !matches!(
                old.alloc_kind,
                AllocKind::Malloc | AllocKind::NewScalar | AllocKind::NewArray
            ) {
                vm.observed.push(ObservedFault {
                    kind: FaultKind::InvalidFree,
                    span,
                    detail: format!("realloc of non-heap {:?} region r{region}", old.alloc_kind),
                });
                return ConcreteVal::Null;
            }
            if !old.alive {
                vm.observed.push(ObservedFault {
                    kind: FaultKind::UseAfterFree,
                    span,
                    detail: "realloc on freed pointer".to_string(),
                });
                return ConcreteVal::Null;
            }
            let old_cap = old.cap_elems;
            if new_cap > old_cap && !matches!(old.default_val, ConcreteVal::Uninit) {
                let keep = old_cap.min(crate::value::MAX_MATERIALIZED_ELEMS);
                if old.elems.len() < keep {
                    old.elems.resize(keep, old.default_val.clone());
                }
                old.default_val = ConcreteVal::Uninit;
            }
            old.cap_elems = new_cap;
            old.init_len = old.init_len.min(new_cap);
            args[0].clone()
        }
        Some(ConcreteVal::Unknown) => {
            vm.saw_unknown = true;
            ConcreteVal::Unknown
        }
        Some(other) => {
            vm.observed.push(ObservedFault {
                kind: FaultKind::InvalidFree,
                span,
                detail: format!("realloc of non-pointer value {other}"),
            });
            ConcreteVal::Null
        }
    }
}
