//! Pure ISO C / POSIX / Win32 Return-Sentinel & Non-Null Obligation Lattice
//! (CWE-252 / CWE-253 / CWE-690).

use ironoak_hir::BinOp;

/// Canonical Maple rule ID for `maple/wrong-return-check` (CWE-253 / CWE-252).
pub const RULE_WRONG_RETURN_CHECK: u32 = 34;

/// Return-value failure sentinel class for a fallible OS / stdlib API.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum SentinelKind {
    NullPtr,
    NegInt(bool),
    ZeroOkNonZeroErr(bool),
    UnsignedCount(Option<i128>),
}

/// Flips a relational comparison operator when swapping operands (`a < b` <=> `b > a`).
#[inline]
pub const fn flip_cmp(op: BinOp) -> Option<BinOp> {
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

/// Classifies a fallible ISO C / POSIX function into `(sentinel, must_check_discarded, stream_arg_idx)`.
pub fn classify_fallible_c_call(
    lang: &str,
    leaf: &str,
) -> Option<(SentinelKind, bool, Option<usize>)> {
    use SentinelKind::{NegInt, NullPtr, UnsignedCount, ZeroOkNonZeroErr};
    if !matches!(lang, "c" | "cpp") {
        return None;
    }
    match leaf {
        "malloc" | "calloc" | "realloc" | "strdup" | "strndup" | "wcsdup" | "getenv"
        | "wgetenv" | "_wgetenv" | "strchr" | "strrchr" | "strstr" | "memchr" | "wcschr"
        | "wcsrchr" | "wcsstr" => Some((NullPtr, false, None)),
        "fopen" | "_wfopen" | "fdopen" | "freopen" | "tmpfile" | "fgets" | "fgetws" => {
            Some((NullPtr, true, None))
        }
        "fputs" | "fputws" | "puts" | "putchar" | "putc" | "fputc" | "scanf" | "fscanf"
        | "sscanf" | "wscanf" | "fwscanf" | "swscanf" => Some((NegInt(true), true, None)),
        "fprintf" | "fwprintf" => Some((NegInt(true), true, Some(0))),
        "snprintf" | "_snprintf" | "vsnprintf" | "swprintf" | "snwprintf" | "_snwprintf"
        | "recv" | "recvfrom" | "send" | "sendto" | "read" | "write" | "ftell" => {
            Some((NegInt(false), true, None))
        }
        "remove" | "_wremove" | "rename" | "_wrename" => Some((ZeroOkNonZeroErr(true), true, None)),
        "fseek" | "fgetpos" | "fsetpos" => Some((ZeroOkNonZeroErr(false), true, None)),
        "fclose" | "fflush" | "unlink" | "rmdir" | "chmod" | "chown" | "mkdir" | "chdir"
        | "setuid" | "setgid" | "seteuid" | "setegid" => {
            Some((ZeroOkNonZeroErr(false), false, None))
        }
        "fread" | "fwrite" => Some((UnsignedCount(None), true, None)),
        _ => None,
    }
}

/// Checks whether comparing a fallible return value of `s` via `op` against `rn` (NULL)
/// or integer constant `rc` uses the wrong error sentinel (CWE-253).
pub fn wrong_sentinel_reason(
    s: SentinelKind,
    op: BinOp,
    rn: bool,
    rc: Option<i128>,
) -> Option<&'static str> {
    use BinOp::{Eq, Ge, Gt, Le, Lt, Ne};
    use SentinelKind::{NegInt, NullPtr, UnsignedCount, ZeroOkNonZeroErr};
    match (s, op, rn, rc) {
        (NullPtr, Lt | Le | Gt | Ge, _, Some(0 | -1)) => Some("pointer checked with ordering op"),
        (NullPtr, Eq | Ne, _, Some(-1)) => Some("pointer compared to -1/EOF"),
        (NegInt(_), _, true, _) => Some("integer return compared to NULL"),
        (NegInt(true), Eq, _, Some(0)) => Some("EOF-returning call checked against == 0"),
        (ZeroOkNonZeroErr(_), _, true, _) => Some("0-on-success call compared to NULL"),
        (ZeroOkNonZeroErr(_), Gt | Le, _, Some(0)) => Some("0-on-success checked with > 0 or <= 0"),
        (ZeroOkNonZeroErr(true), Eq, _, Some(0)) => Some("0-on-success call checked against == 0"),
        (UnsignedCount(_), _, true, _) => Some("unsigned count compared to NULL"),
        (UnsignedCount(_), Lt | Ge, _, Some(0)) | (UnsignedCount(_), Eq | Ne | Le, _, Some(-1)) => {
            Some("unsigned size_t cannot be < 0 or EOF")
        }
        (UnsignedCount(Some(n)), Eq, _, Some(0)) if n > 1 => {
            Some("multi-item fread/fwrite checked only against == 0")
        }
        _ => None,
    }
}

/// Argument indices that must be non-null per ISO C / POSIX specifications (CWE-690).
pub fn non_null_c_arg_indices(leaf: &str) -> &'static [usize] {
    match leaf {
        "strcpy" | "strncpy" | "strcat" | "strncat" | "wcscpy" | "wcsncpy" | "wcscat"
        | "wcsncat" | "memcpy" | "memmove" | "wmemcpy" | "wmemmove" | "strcmp" | "strncmp"
        | "wcscmp" | "wcsncmp" | "memcmp" | "fputs" | "fputws" | "fprintf" | "fwprintf"
        | "rename" | "_wrename" => &[0, 1],
        "strlen" | "wcslen" | "strnlen" | "memset" | "wmemset" | "sprintf" | "snprintf"
        | "_snprintf" | "swprintf" | "snwprintf" | "fclose" | "fflush" | "fseek" | "ftell"
        | "fgetpos" | "fsetpos" | "fscanf" | "fwscanf" | "sscanf" | "swscanf" | "atoi" | "atol"
        | "atoll" | "atof" | "strtol" | "strtoul" | "strtod" | "remove" | "_wremove" => &[0],
        "fgets" | "fgetws" => &[0, 2],
        "fread" | "fwrite" => &[0, 3],
        _ => &[],
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sentinel_algebra_checks() {
        let ok = |c, op, rn, rc| {
            wrong_sentinel_reason(classify_fallible_c_call("c", c).unwrap().0, op, rn, rc).is_some()
        };
        assert!(ok("fgets", BinOp::Lt, false, Some(0)) && !ok("fgets", BinOp::Eq, true, None));
        assert!(ok("fputs", BinOp::Eq, true, None) && ok("fputs", BinOp::Eq, false, Some(0)));
        assert!(
            ok("fscanf", BinOp::Eq, false, Some(0)) && !ok("fscanf", BinOp::Eq, false, Some(-1))
        );
        assert!(
            !ok("fscanf", BinOp::Lt, false, Some(0)) && !ok("fscanf", BinOp::Ne, false, Some(1))
        );
        assert!(!ok("fputs", BinOp::Lt, false, Some(0)) && ok("rename", BinOp::Gt, false, Some(0)));
        assert!(!ok("rename", BinOp::Ne, false, Some(0)) && ok("fread", BinOp::Lt, false, Some(0)));
        for c in ["remove", "_wremove", "rename", "_wrename"] {
            assert!(ok(c, BinOp::Eq, false, Some(0)));
            assert!(ok(c, BinOp::Gt, false, Some(0)));
            assert!(ok(c, BinOp::Le, false, Some(0)));
            assert!(!ok(c, BinOp::Ne, false, Some(0)));
            assert!(!ok(c, BinOp::Lt, false, Some(0)));
        }
        assert!(!ok("fseek", BinOp::Eq, false, Some(0)));
        assert!(
            !ok("fread", BinOp::Eq, false, Some(0)) && non_null_c_arg_indices("free").is_empty()
        );
        assert_eq!(non_null_c_arg_indices("strcpy"), &[0usize, 1][..]);
    }
}
