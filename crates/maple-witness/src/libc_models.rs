//! Pure ISO C / POSIX / Win32 concrete micro-models executed by [`crate::MirVm`].

use ironoak_hir::BinOp;
use maple_ir::AllocKind;

use crate::libc_io::{
    alloc_or_null, check_ptr_alive, check_stream_alive, eval_fgets, eval_fread_fwrite, eval_memcmp,
    eval_memcpy, eval_memset, eval_realloc_region, eval_snprintf, eval_sprintf, eval_strchr_family,
    eval_strncmp, parse_c_int_radix, record_reader_dst_init,
};
use crate::value::{ConcreteRegion, ConcreteVal, MAX_STR_LEN};
use crate::vm::MirVm;
use crate::{FaultKind, ObservedFault};

/// Return failure-sentinel classification for a fallible C / POSIX / Win32 call.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub(crate) enum FailureClass {
    NullPtr,
    NegInt { eof_sentinel: bool },
    ZeroOk { eq_zero_wrong: bool },
    UnsignedCount,
    Win32InvalidHandle,
    Win32Bool,
}

/// Returns `true` for privilege, identity, or permission-changing calls whose
/// ignored/incorrect error check must never be refuted soundly.
pub(crate) fn is_security_critical_call(leaf: &str) -> bool {
    matches!(
        leaf,
        "setuid"
            | "seteuid"
            | "setgid"
            | "setegid"
            | "setregid"
            | "setreuid"
            | "setresuid"
            | "setresgid"
            | "setgroups"
            | "initgroups"
            | "chroot"
            | "chmod"
            | "fchmod"
            | "chown"
            | "fchown"
            | "lchown"
            | "impersonateself"
            | "impersonatenamedpipeclient"
            | "rpcimpersonateclient"
    )
}

pub(crate) fn flip_cmp(op: BinOp) -> Option<BinOp> {
    match op {
        BinOp::Eq => Some(BinOp::Eq),
        BinOp::Ne => Some(BinOp::Ne),
        BinOp::Lt => Some(BinOp::Gt),
        BinOp::Le => Some(BinOp::Ge),
        BinOp::Gt => Some(BinOp::Lt),
        BinOp::Ge => Some(BinOp::Le),
        _ => None,
    }
}

/// Pure ISO C / POSIX / Win32 sentinel mismatch checker.
pub(crate) fn check_wrong_sentinel(
    cls: FailureClass,
    op: BinOp,
    rhs_is_null: bool,
    rhs_int: Option<i128>,
) -> Option<&'static str> {
    use BinOp::{Eq, Ge, Gt, Le, Lt, Ne};
    match (cls, op, rhs_is_null, rhs_int) {
        (FailureClass::NullPtr, Lt | Le | Gt | Ge, _, Some(0 | -1)) => {
            Some("pointer checked with ordering op")
        }
        (FailureClass::NullPtr, Eq | Ne, _, Some(-1)) => Some("pointer compared to -1/EOF"),
        (FailureClass::NegInt { .. }, _, true, _) => Some("integer return compared to NULL"),
        (FailureClass::NegInt { eof_sentinel: true }, Eq, _, Some(0)) => {
            Some("EOF-returning call checked against == 0")
        }
        (FailureClass::ZeroOk { .. }, _, true, _) => Some("0-on-success call compared to NULL"),
        (FailureClass::ZeroOk { .. }, Gt | Le, _, Some(0)) => {
            Some("0-on-success checked with > 0 or <= 0")
        }
        (
            FailureClass::ZeroOk {
                eq_zero_wrong: true,
            },
            Eq,
            _,
            Some(0),
        ) => Some("0-on-success call checked against == 0"),
        (FailureClass::UnsignedCount, _, true, _) => Some("unsigned count compared to NULL"),
        (FailureClass::UnsignedCount, Lt | Ge, _, Some(0))
        | (FailureClass::UnsignedCount, Eq | Ne | Le, _, Some(-1)) => {
            Some("unsigned size_t cannot be < 0 or EOF")
        }
        (FailureClass::Win32InvalidHandle, _, true, _) => {
            Some("INVALID_HANDLE_VALUE call compared to NULL")
        }
        (FailureClass::Win32InvalidHandle, Eq | Ne | Lt | Le | Gt | Ge, false, Some(0)) => {
            Some("INVALID_HANDLE_VALUE call compared to 0")
        }
        (FailureClass::Win32Bool, _, true, _) => Some("Win32 BOOL return compared to NULL"),
        (FailureClass::Win32Bool, Lt | Le | Gt | Ge, _, Some(0 | -1)) => {
            Some("Win32 BOOL checked with ordering op")
        }
        (FailureClass::Win32Bool, Eq | Ne, _, Some(-1)) => Some("Win32 BOOL compared to -1/EOF"),
        _ => None,
    }
}

/// Evaluates a modeled ISO C / POSIX call; returns `None` if `leaf` is unmodeled.
pub(crate) fn eval_libc_call(
    vm: &mut MirVm<'_>,
    leaf: &str,
    args: &[ConcreteVal],
    span: (u32, u32),
    fail_here: bool,
) -> Option<(ConcreteVal, Option<FailureClass>)> {
    let record_fail = |vm: &mut MirVm<'_>, cls: FailureClass| {
        vm.injected_failure = true;
        vm.failed_call_name = Some(leaf.to_string());
        if vm.failed_call_observed_from.is_none() {
            vm.failed_call_observed_from = Some(vm.observed.len());
        }
        Some(cls)
    };

    match leaf {
        "malloc" | "alloca" => {
            let size = args.first().and_then(ConcreteVal::as_int).unwrap_or(1);
            if fail_here && leaf == "malloc" {
                let cls = record_fail(vm, FailureClass::NullPtr);
                return Some((ConcreteVal::Null, cls));
            }
            if size < 0 {
                vm.observed.push(ObservedFault {
                    kind: FaultKind::IntUnderflow,
                    span,
                    detail: format!("{leaf} negative size {size}"),
                });
                return Some((ConcreteVal::Null, None));
            }
            let kind = if leaf == "alloca" {
                AllocKind::Stack
            } else {
                AllocKind::Malloc
            };
            let reg = ConcreteRegion::new(kind, 1, size as usize, ConcreteVal::Uninit, 0, span);
            Some((alloc_or_null(vm, reg), None))
        }
        "calloc" => {
            if fail_here {
                let cls = record_fail(vm, FailureClass::NullPtr);
                return Some((ConcreteVal::Null, cls));
            }
            let cnt = args.first().and_then(ConcreteVal::as_int).unwrap_or(1);
            let elem = args.get(1).and_then(ConcreteVal::as_int).unwrap_or(1);
            if cnt < 0 || elem < 0 {
                vm.observed.push(ObservedFault {
                    kind: FaultKind::IntUnderflow,
                    span,
                    detail: format!("calloc negative argument ({cnt}, {elem})"),
                });
                return Some((ConcreteVal::Null, None));
            }
            let Some(total) = (cnt as u64).checked_mul(elem as u64) else {
                vm.observed.push(ObservedFault {
                    kind: FaultKind::IntOverflow,
                    span,
                    detail: "calloc multiplication overflow".to_string(),
                });
                return Some((ConcreteVal::Null, None));
            };
            let reg = ConcreteRegion::new(
                AllocKind::Malloc,
                1,
                total.min(usize::MAX as u64) as usize,
                ConcreteVal::Int(0, 8, true),
                total.min(usize::MAX as u64) as usize,
                span,
            );
            Some((alloc_or_null(vm, reg), None))
        }
        "realloc" => {
            if fail_here {
                let cls = record_fail(vm, FailureClass::NullPtr);
                return Some((ConcreteVal::Null, cls));
            }
            Some((eval_realloc_region(vm, args, span), None))
        }
        "strdup" => {
            let Some(src) = args.first() else {
                vm.saw_unknown = true;
                return Some((ConcreteVal::Unknown, None));
            };
            let Some(s) = vm.heap.read_c_string(src, span, &mut vm.observed) else {
                return Some((ConcreteVal::Unknown, None));
            };
            if fail_here {
                let cls = record_fail(vm, FailureClass::NullPtr);
                return Some((ConcreteVal::Null, cls));
            }
            let mut reg = ConcreteRegion::new(
                AllocKind::Malloc,
                1,
                s.len().saturating_add(1),
                ConcreteVal::Int(0, 8, true),
                s.len().saturating_add(1),
                span,
            );
            reg.str_val = Some(s);
            Some((alloc_or_null(vm, reg), None))
        }
        "free" => {
            if let Some(ptr) = args.first() {
                vm.heap.free_ptr(ptr, span, &mut vm.observed);
            }
            Some((ConcreteVal::Int(0, 32, true), None))
        }
        "strcpy" | "gets" => {
            let dst = args.first()?;
            let data = if leaf == "gets" {
                "A".repeat(128)
            } else {
                let src = args.get(1)?;
                vm.heap
                    .read_c_string(src, span, &mut vm.observed)
                    .unwrap_or_else(|| {
                        vm.saw_unknown = true;
                        String::new()
                    })
            };
            if fail_here && leaf == "gets" {
                let cls = record_fail(vm, FailureClass::NullPtr);
                return Some((ConcreteVal::Null, cls));
            }
            vm.heap
                .write_c_string(dst, &data, None, span, &mut vm.observed);
            Some((dst.clone(), None))
        }
        "strncpy" => {
            let dst = args.first()?;
            let src = args.get(1)?;
            let n = args.get(2).and_then(ConcreteVal::as_int)?;
            if n < 0 {
                vm.observed.push(ObservedFault {
                    kind: FaultKind::BufferOverflow,
                    span,
                    detail: format!("strncpy negative length {n}"),
                });
                return Some((dst.clone(), None));
            }
            let data = vm
                .heap
                .read_c_string(src, span, &mut vm.observed)
                .unwrap_or_default();
            vm.heap
                .write_c_string(dst, &data, Some(n as usize), span, &mut vm.observed);
            Some((dst.clone(), None))
        }
        "strcat" | "strncat" => {
            let dst = args.first()?;
            let src = args.get(1)?;
            let existing = vm
                .heap
                .read_c_string(dst, span, &mut vm.observed)
                .unwrap_or_default();
            let add = vm
                .heap
                .read_c_string(src, span, &mut vm.observed)
                .unwrap_or_default();
            let appended = if leaf == "strncat" {
                let n = args
                    .get(2)
                    .and_then(ConcreteVal::as_int)
                    .unwrap_or(0)
                    .max(0) as usize;
                &add[..n.min(add.len())]
            } else {
                add.as_str()
            };
            let mut combined = format!("{existing}{appended}");
            combined.truncate(MAX_STR_LEN);
            vm.heap
                .write_c_string(dst, &combined, None, span, &mut vm.observed);
            Some((dst.clone(), None))
        }
        "memcpy" | "memmove" => Some((eval_memcpy(vm, args, span, leaf == "memcpy"), None)),
        "memset" => Some((eval_memset(vm, args, span), None)),
        "strlen" => {
            let Some(src) = args.first() else {
                vm.saw_unknown = true;
                return Some((ConcreteVal::Unknown, None));
            };
            let Some(s) = vm.heap.read_c_string(src, span, &mut vm.observed) else {
                return Some((ConcreteVal::Unknown, None));
            };
            Some((ConcreteVal::u64(s.len() as u64), None))
        }
        "strcmp" => {
            let (Some(a_arg), Some(b_arg)) = (args.first(), args.get(1)) else {
                vm.saw_unknown = true;
                return Some((ConcreteVal::Unknown, None));
            };
            let (Some(a), Some(b)) = (
                vm.heap.read_c_string(a_arg, span, &mut vm.observed),
                vm.heap.read_c_string(b_arg, span, &mut vm.observed),
            ) else {
                return Some((ConcreteVal::Unknown, None));
            };
            let v = match a.as_bytes().cmp(b.as_bytes()) {
                std::cmp::Ordering::Less => -1,
                std::cmp::Ordering::Equal => 0,
                std::cmp::Ordering::Greater => 1,
            };
            Some((ConcreteVal::i32(v), None))
        }
        "strncmp" => Some((eval_strncmp(vm, args, span), None)),
        "memcmp" | "bcmp" => Some((eval_memcmp(vm, args, span), None)),
        "strchr" | "strrchr" | "strstr" | "memchr" => {
            if fail_here && matches!(leaf, "strchr" | "strrchr" | "strstr" | "memchr") {
                let cls = record_fail(vm, FailureClass::NullPtr);
                return Some((ConcreteVal::Null, cls));
            }
            Some((eval_strchr_family(vm, leaf, args, span), None))
        }
        "sprintf" => Some((eval_sprintf(vm, args, span), None)),
        "snprintf" | "vsnprintf" => Some(eval_snprintf(vm, args, span, fail_here, record_fail)),
        "fgets" => Some(eval_fgets(vm, args, span, fail_here, record_fail)),
        "fread" | "fwrite" => Some(eval_fread_fwrite(
            vm,
            leaf,
            args,
            span,
            fail_here,
            record_fail,
        )),
        "read" | "recv" | "recvfrom" => {
            let buf = args.get(1);
            let n = args.get(2).and_then(ConcreteVal::as_int).unwrap_or(0);
            if let Some(b) = buf {
                check_ptr_alive(vm, b, span, "I/O buffer");
            }
            if fail_here {
                if let Some(b) = buf {
                    let need = (n > 0).then_some(n as usize);
                    record_reader_dst_init(vm, &[b], need);
                } else {
                    vm.failed_dst_uninit = true;
                }
                let cls = record_fail(
                    vm,
                    FailureClass::NegInt {
                        eof_sentinel: false,
                    },
                );
                return Some((ConcreteVal::i32(-1), cls));
            }
            if let Some(b) = buf
                && n > 0
            {
                let sample = "x".repeat((n as usize).min(4));
                vm.heap
                    .write_c_string(b, &sample, Some(sample.len()), span, &mut vm.observed);
                return Some((ConcreteVal::Int(sample.len() as i128, 64, true), None));
            }
            Some((ConcreteVal::Int(0, 64, true), None))
        }
        "write" => {
            if let Some(b) = args.get(1) {
                check_ptr_alive(vm, b, span, "write buffer");
            }
            if fail_here {
                let cls = record_fail(
                    vm,
                    FailureClass::NegInt {
                        eof_sentinel: false,
                    },
                );
                return Some((ConcreteVal::i32(-1), cls));
            }
            let n = args
                .get(2)
                .and_then(ConcreteVal::as_int)
                .unwrap_or(0)
                .max(0);
            Some((ConcreteVal::Int(n, 64, true), None))
        }
        "scanf" | "fscanf" | "sscanf" => {
            let (fmt_idx, src_idx) = if leaf == "scanf" {
                (0usize, None)
            } else {
                (1, Some(0))
            };
            if let Some(si) = src_idx
                && let Some(src) = args.get(si)
            {
                if leaf == "fscanf" {
                    check_stream_alive(vm, src, span, leaf);
                } else {
                    let _ = vm.heap.read_c_string(src, span, &mut vm.observed);
                }
            }
            if !fail_here
                && let Some(fmt_v) = args.get(fmt_idx)
                && let Some(fmt_s) = vm.heap.read_c_string(fmt_v, span, &mut vm.observed)
            {
                check_scanf_bounds_concrete(vm, leaf, &fmt_s, &args[fmt_idx + 1..], span);
            }
            if fail_here {
                let out_ptrs: Vec<&ConcreteVal> = args.iter().skip(fmt_idx + 1).collect();
                record_reader_dst_init(vm, &out_ptrs, None);
                // Unchecked external stream scan failure leaves caller state indeterminate.
                if matches!(leaf, "scanf" | "fscanf") {
                    vm.saw_unknown = true;
                }
                let cls = record_fail(vm, FailureClass::NegInt { eof_sentinel: true });
                return Some((ConcreteVal::i32(-1), cls));
            }
            // Formatted input reads nondeterministic external values; never fabricate constants.
            vm.saw_unknown = true;
            for out_ptr in args.iter().skip(fmt_idx + 1) {
                vm.heap
                    .write_index(out_ptr, 0, ConcreteVal::Unknown, span, &mut vm.observed);
            }
            Some((ConcreteVal::Unknown, None))
        }
        "fopen" | "fdopen" | "freopen" | "tmpfile" => {
            if leaf == "freopen"
                && let Some(old_fp) = args.get(2)
            {
                check_stream_alive(vm, old_fp, span, leaf);
                if let ConcreteVal::Ptr { region, .. } = old_fp
                    && let Some(reg) = vm.heap.get_mut(*region)
                    && reg.alloc_kind == AllocKind::Object
                {
                    reg.alive = false;
                }
            }
            if fail_here {
                let cls = record_fail(vm, FailureClass::NullPtr);
                return Some((ConcreteVal::Null, cls));
            }
            let reg = ConcreteRegion::new(AllocKind::Object, 8, 1, ConcreteVal::i32(1), 1, span);
            Some((alloc_or_null(vm, reg), None))
        }
        "open" => {
            if fail_here {
                let cls = record_fail(
                    vm,
                    FailureClass::NegInt {
                        eof_sentinel: false,
                    },
                );
                return Some((ConcreteVal::i32(-1), cls));
            }
            Some((ConcreteVal::i32(3), None))
        }
        "close" => {
            if fail_here {
                let cls = record_fail(
                    vm,
                    FailureClass::NegInt {
                        eof_sentinel: false,
                    },
                );
                return Some((ConcreteVal::i32(-1), cls));
            }
            Some((ConcreteVal::i32(0), None))
        }
        "ferror" | "feof" | "clearerr" | "rewind" | "fileno" => {
            if let Some(s) = args.first() {
                check_stream_alive(vm, s, span, leaf);
            }
            if leaf == "fileno" {
                if fail_here {
                    let cls = record_fail(
                        vm,
                        FailureClass::NegInt {
                            eof_sentinel: false,
                        },
                    );
                    return Some((ConcreteVal::i32(-1), cls));
                }
                return Some((ConcreteVal::i32(3), None));
            }
            Some((ConcreteVal::i32(0), None))
        }
        "fgetc" | "getc" | "fflush" | "ftell" | "fseek" | "fseeko" | "fsetpos" => {
            if let Some(s) = args.first() {
                check_stream_alive(vm, s, span, leaf);
            }
            if fail_here {
                let (val, cls) = if matches!(leaf, "fseek" | "fseeko" | "fsetpos") {
                    (
                        ConcreteVal::i32(-1),
                        record_fail(
                            vm,
                            FailureClass::ZeroOk {
                                eq_zero_wrong: false,
                            },
                        ),
                    )
                } else {
                    (
                        ConcreteVal::i32(-1),
                        record_fail(vm, FailureClass::NegInt { eof_sentinel: true }),
                    )
                };
                return Some((val, cls));
            }
            let ok = if leaf == "fgetc" || leaf == "getc" {
                b'a' as i32
            } else {
                0
            };
            Some((ConcreteVal::i32(ok), None))
        }
        "fclose" => {
            if let Some(s) = args.first() {
                match s {
                    ConcreteVal::Ptr { region, .. }
                        if vm
                            .heap
                            .get(*region)
                            .is_some_and(|r| !r.alive && r.alloc_kind == AllocKind::Object) =>
                    {
                        vm.observed.push(ObservedFault {
                            kind: FaultKind::DoubleFree,
                            span,
                            detail: format!("double fclose on FILE* stream r{region}"),
                        });
                    }
                    _ => check_stream_alive(vm, s, span, leaf),
                }
                if let ConcreteVal::Ptr { region, .. } = s
                    && let Some(reg) = vm.heap.get_mut(*region)
                {
                    reg.alive = false;
                }
            }
            if fail_here {
                let cls = record_fail(vm, FailureClass::NegInt { eof_sentinel: true });
                return Some((ConcreteVal::i32(-1), cls));
            }
            Some((ConcreteVal::i32(0), None))
        }
        "fputs" => {
            if let Some(s) = args.first() {
                let _ = vm.heap.read_c_string(s, span, &mut vm.observed);
            }
            if let Some(stream) = args.get(1) {
                check_stream_alive(vm, stream, span, leaf);
            }
            if fail_here {
                let cls = record_fail(vm, FailureClass::NegInt { eof_sentinel: true });
                return Some((ConcreteVal::i32(-1), cls));
            }
            Some((ConcreteVal::i32(0), None))
        }
        "fprintf" | "vfprintf" => {
            if let Some(stream) = args.first() {
                check_stream_alive(vm, stream, span, leaf);
            }
            if let Some(fmt) = args.get(1) {
                let _ = vm.heap.read_c_string(fmt, span, &mut vm.observed);
            }
            if fail_here {
                let cls = record_fail(vm, FailureClass::NegInt { eof_sentinel: true });
                return Some((ConcreteVal::i32(-1), cls));
            }
            Some((ConcreteVal::i32(0), None))
        }
        "puts" => {
            let s = args
                .first()
                .and_then(|p| vm.heap.read_c_string(p, span, &mut vm.observed));
            if fail_here {
                let cls = record_fail(vm, FailureClass::NegInt { eof_sentinel: true });
                return Some((ConcreteVal::i32(-1), cls));
            }
            let len = s.map_or(0, |t| t.len() as i32);
            Some((ConcreteVal::i32(len), None))
        }
        "printf" | "vprintf" => {
            if let Some(fmt) = args.first() {
                let _ = vm.heap.read_c_string(fmt, span, &mut vm.observed);
            }
            if fail_here {
                let cls = record_fail(vm, FailureClass::NegInt { eof_sentinel: true });
                return Some((ConcreteVal::i32(-1), cls));
            }
            Some((ConcreteVal::i32(0), None))
        }
        "putchar" | "fputc" | "putc" => {
            if leaf != "putchar"
                && let Some(stream) = args.get(1)
            {
                check_stream_alive(vm, stream, span, leaf);
            }
            if fail_here {
                let cls = record_fail(vm, FailureClass::NegInt { eof_sentinel: true });
                return Some((ConcreteVal::i32(-1), cls));
            }
            let ch = args.first().and_then(ConcreteVal::as_int).unwrap_or(0);
            Some((ConcreteVal::Int(ch, 32, true), None))
        }
        "atoi" | "atol" | "atoll" | "strtol" | "strtoul" => {
            let Some(arg) = args.first() else {
                vm.saw_unknown = true;
                return Some((ConcreteVal::Unknown, None));
            };
            let Some(s) = vm.heap.read_c_string(arg, span, &mut vm.observed) else {
                return Some((ConcreteVal::Unknown, None));
            };
            let is_strto = matches!(leaf, "strtol" | "strtoul");
            let base = if is_strto {
                args.get(2).and_then(ConcreteVal::as_int).unwrap_or(10) as i32
            } else {
                10
            };
            let (parsed, consumed, _) = parse_c_int_radix(&s, base);
            if is_strto
                && let Some(endptr) = args.get(1)
                && !matches!(endptr, ConcreteVal::Null | ConcreteVal::Int(0, _, _))
            {
                let target_ptr = match arg {
                    ConcreteVal::Ptr { region, offset } => ConcreteVal::Ptr {
                        region: *region,
                        offset: offset.saturating_add(consumed as i64),
                    },
                    ConcreteVal::Str(st) => {
                        ConcreteVal::Str(st[consumed.min(st.len())..].to_string())
                    }
                    _ => ConcreteVal::Unknown,
                };
                vm.heap
                    .write_index(endptr, 0, target_ptr, span, &mut vm.observed);
            }
            let bits = if leaf == "atoi" { 32 } else { 64 };
            let signed = leaf != "strtoul";
            Some((ConcreteVal::Int(parsed, bits, signed), None))
        }
        "createmutex" | "createmutexa" | "createmutexw" => {
            if fail_here {
                let cls = record_fail(vm, FailureClass::NullPtr);
                return Some((ConcreteVal::Null, cls));
            }
            let reg = ConcreteRegion::new(AllocKind::Object, 8, 1, ConcreteVal::i32(1), 1, span);
            Some((alloc_or_null(vm, reg), None))
        }
        "createnamedpipe" | "createnamedpipea" | "createnamedpipew" => {
            if fail_here {
                let cls = record_fail(vm, FailureClass::Win32InvalidHandle);
                return Some((ConcreteVal::Int(-1, 64, true), cls));
            }
            Some((ConcreteVal::Int(4, 64, true), None))
        }
        "impersonateself" | "impersonatenamedpipeclient" => {
            if fail_here {
                let cls = record_fail(vm, FailureClass::Win32Bool);
                return Some((ConcreteVal::i32(0), cls));
            }
            Some((ConcreteVal::i32(1), None))
        }
        "rpcimpersonateclient" => {
            if fail_here {
                let cls = record_fail(
                    vm,
                    FailureClass::ZeroOk {
                        eq_zero_wrong: true,
                    },
                );
                return Some((ConcreteVal::i32(1), cls));
            }
            Some((ConcreteVal::i32(0), None))
        }
        _ => None,
    }
}

/// Checks ISO C11 §7.21.6.2 `%s` / `%[...]` conversion specifiers during concrete execution
/// and records `FaultKind::BufferOverflow` for unbounded or over-wide conversions.
fn check_scanf_bounds_concrete(
    vm: &mut MirVm<'_>,
    leaf: &str,
    fmt: &str,
    out_args: &[ConcreteVal],
    span: (u32, u32),
) {
    let bytes = fmt.as_bytes();
    let mut arg_idx = 0usize;
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] != b'%' {
            i += 1;
            continue;
        }
        i += 1;
        if i >= bytes.len() || bytes[i] == b'%' {
            i += usize::from(i < bytes.len());
            continue;
        }
        let suppressed = if bytes[i] == b'*' {
            i += 1;
            true
        } else {
            false
        };
        let ws = i;
        while i < bytes.len() && bytes[i].is_ascii_digit() {
            i += 1;
        }
        let width = (i > ws)
            .then(|| {
                std::str::from_utf8(&bytes[ws..i])
                    .ok()?
                    .parse::<usize>()
                    .ok()
            })
            .flatten();
        while i < bytes.len() && matches!(bytes[i], b'h' | b'l' | b'j' | b'z' | b't' | b'L') {
            i += 1;
        }
        if i >= bytes.len() {
            break;
        }
        let conv = bytes[i];
        i += 1;
        if conv == b'[' {
            if i < bytes.len() && bytes[i] == b'^' {
                i += 1;
            }
            if i < bytes.len() && bytes[i] == b']' {
                i += 1;
            }
            while i < bytes.len() && bytes[i] != b']' {
                i += 1;
            }
            if i < bytes.len() {
                i += 1;
            }
        }
        if !suppressed {
            if (conv == b's' || conv == b'[')
                && let Some(dst) = out_args.get(arg_idx)
            {
                let cap = match dst {
                    ConcreteVal::Ptr { region, offset } => vm
                        .heap
                        .get(*region)
                        .map(|r| r.cap_elems.saturating_sub((*offset).max(0) as usize)),
                    _ => None,
                };
                match (width, cap) {
                    (None, Some(c)) => vm.observed.push(ObservedFault {
                        kind: FaultKind::BufferOverflow,
                        span,
                        detail: format!("unbounded {leaf} %s overflows capacity {c}"),
                    }),
                    (None, None) => vm.observed.push(ObservedFault {
                        kind: FaultKind::BufferOverflow,
                        span,
                        detail: format!("unbounded {leaf} %s without field width"),
                    }),
                    (Some(w), Some(c)) if w.saturating_add(1) > c => {
                        vm.observed.push(ObservedFault {
                            kind: FaultKind::BufferOverflow,
                            span,
                            detail: format!("{leaf} %{w}s (+ NUL) exceeds capacity {c}"),
                        });
                    }
                    _ => {}
                }
            }
            arg_idx += 1;
        }
    }
}
