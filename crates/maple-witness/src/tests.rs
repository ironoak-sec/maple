use ironoak::{Language, Parser};
use maple_ir::{MirModule, lower_hir_to_mir};

use crate::{
    CandidateFinding, FaultKind, RULE_BUFFER_OVERFLOW, RULE_INT_OVERFLOW, RULE_NULL_DEREF,
    RULE_WRONG_RETURN_CHECK, WitnessVerdict, verify_candidate,
};

fn lower_c(src: &str) -> Vec<MirModule> {
    let lang = Language::by_name("c").expect("c language");
    let mut parser = Parser::new(lang);
    let tree = parser.parse(src).expect("parse c");
    let hir = ironoak_hir::lower_to_hir("c", &tree, src);
    vec![lower_hir_to_mir(0, "test.c", &hir, src)]
}

fn span_of(src: &str, needle: &str) -> (u32, u32) {
    let start = src
        .find(needle)
        .unwrap_or_else(|| panic!("missing needle {needle:?} in:\n{src}"));
    (start as u32, (start + needle.len()) as u32)
}

#[test]
fn strcpy_overflow_proven_and_strncpy_refuted() {
    let bad_src = r#"
void copy_bad(const char *src) {
    char dst[16];
    strcpy(dst, src);
}
"#;
    let mods = lower_c(bad_src);
    let out = verify_candidate(
        &mods,
        &CandidateFinding {
            file_id: 0,
            rule_id: RULE_BUFFER_OVERFLOW,
            span: span_of(bad_src, "strcpy(dst, src)"),
            message: "buffer overflow".to_string(),
        },
    );
    assert!(
        matches!(out.verdict, WitnessVerdict::Proven { .. }),
        "expected Proven for strcpy overflow, got {out:?}"
    );
    assert!(
        out.observed
            .iter()
            .any(|o| o.kind == FaultKind::BufferOverflow)
    );

    let safe_src = r#"
void copy_safe(const char *src) {
    char dst[16];
    strncpy(dst, src, 15);
    dst[15] = '\0';
}
"#;
    let mods = lower_c(safe_src);
    let out = verify_candidate(
        &mods,
        &CandidateFinding {
            file_id: 0,
            rule_id: RULE_BUFFER_OVERFLOW,
            span: span_of(safe_src, "strncpy(dst, src, 15)"),
            message: "buffer overflow".to_string(),
        },
    );
    assert_eq!(
        out.verdict,
        WitnessVerdict::Inconclusive,
        "parameterized strncpy must stay Inconclusive under sound refutation, got {out:?}"
    );
}

#[test]
fn malloc_unchecked_null_deref_proven_and_checked_refuted() {
    let bad_src = r#"
void alloc_bad(void) {
    int *p = malloc(sizeof(int));
    *p = 42;
}
"#;
    let mods = lower_c(bad_src);
    let out = verify_candidate(
        &mods,
        &CandidateFinding {
            file_id: 0,
            rule_id: RULE_NULL_DEREF,
            span: span_of(bad_src, "*p = 42"),
            message: "null deref".to_string(),
        },
    );
    assert!(
        matches!(out.verdict, WitnessVerdict::Proven { .. }),
        "expected Proven for unchecked malloc deref, got {out:?}"
    );
    assert!(out.observed.iter().any(|o| o.kind == FaultKind::NullDeref));

    let safe_src = r#"
void alloc_safe(void) {
    int *p = malloc(sizeof(int));
    if (!p) return;
    *p = 42;
}
"#;
    let mods = lower_c(safe_src);
    let out = verify_candidate(
        &mods,
        &CandidateFinding {
            file_id: 0,
            rule_id: RULE_NULL_DEREF,
            span: span_of(safe_src, "*p = 42"),
            message: "null deref".to_string(),
        },
    );
    assert!(
        matches!(out.verdict, WitnessVerdict::Refuted { .. }),
        "expected Refuted for null-checked malloc, got {out:?}"
    );
}

#[test]
fn int_add_overflow_proven_and_bounded_refuted() {
    let bad_src = r#"
int add_bad(int a, int b) {
    return a + b;
}
"#;
    let mods = lower_c(bad_src);
    let out = verify_candidate(
        &mods,
        &CandidateFinding {
            file_id: 0,
            rule_id: RULE_INT_OVERFLOW,
            span: span_of(bad_src, "a + b"),
            message: "int overflow".to_string(),
        },
    );
    match &out.verdict {
        WitnessVerdict::Proven { witness } => {
            assert!(
                witness.contains("2147483647"),
                "expected i32::MAX witness, got {witness}"
            );
        }
        other => panic!(
            "expected Proven for add_bad, got {other:?} ({:?})",
            out.observed
        ),
    }

    // Signed upper-only guard `a < 100 && b < 100` STILL underflows at (i32::MIN, -1).
    let half_guard_src = r#"
int add_half_guard(int a, int b) {
    if (a < 100 && b < 100) {
        return a + b;
    }
    return 0;
}
"#;
    let mods = lower_c(half_guard_src);
    let out = verify_candidate(
        &mods,
        &CandidateFinding {
            file_id: 0,
            rule_id: RULE_INT_OVERFLOW,
            span: span_of(half_guard_src, "a + b"),
            message: "int overflow".to_string(),
        },
    );
    assert!(
        matches!(out.verdict, WitnessVerdict::Proven { .. }),
        "expected Proven (signed underflow) for upper-only guard, got {out:?}"
    );

    // Bounded guard `0 <= a < 100 && 0 <= b < 100` on parameterized function is NOT Proven
    // and stays Inconclusive under sound under-approximation refutation.
    let safe_src = r#"
int add_safe(int a, int b) {
    if (a >= 0 && a < 100 && b >= 0 && b < 100) {
        return a + b;
    }
    return 0;
}
"#;
    let mods = lower_c(safe_src);
    let out = verify_candidate(
        &mods,
        &CandidateFinding {
            file_id: 0,
            rule_id: RULE_INT_OVERFLOW,
            span: span_of(safe_src, "a + b"),
            message: "int overflow".to_string(),
        },
    );
    assert_eq!(
        out.verdict,
        WitnessVerdict::Inconclusive,
        "parameterized bounded signed add must stay Inconclusive, got {out:?}"
    );
}

#[test]
fn fgets_zero_init_refuted_and_uninit_proven() {
    let safe_src = r#"
void read_safe(FILE *fp) {
    char buf[64] = {0};
    fgets(buf, 64, fp);
    puts(buf);
}
"#;
    let mods = lower_c(safe_src);
    let out = verify_candidate(
        &mods,
        &CandidateFinding {
            file_id: 0,
            rule_id: RULE_WRONG_RETURN_CHECK,
            span: span_of(safe_src, "fgets(buf, 64, fp)"),
            message: "unchecked fgets".to_string(),
        },
    );
    assert!(
        matches!(out.verdict, WitnessVerdict::Refuted { .. }),
        "expected Refuted for zero-initialized fgets buffer, got {out:?}"
    );

    let bad_src = r#"
void read_bad(FILE *fp) {
    char buf[64];
    fgets(buf, 64, fp);
    puts(buf);
}
"#;
    let mods = lower_c(bad_src);
    let out = verify_candidate(
        &mods,
        &CandidateFinding {
            file_id: 0,
            rule_id: RULE_WRONG_RETURN_CHECK,
            span: span_of(bad_src, "fgets(buf, 64, fp)"),
            message: "unchecked fgets".to_string(),
        },
    );
    assert!(
        matches!(out.verdict, WitnessVerdict::Proven { .. }),
        "expected Proven for uninitialized fgets buffer, got {out:?}"
    );
    assert!(out.observed.iter().any(|o| o.kind == FaultKind::UninitRead));
}

#[test]
fn snprintf_discarded_refuted_and_trunc_index_proven() {
    let safe_src = r#"
void fmt_safe(const char *s) {
    char buf[32];
    snprintf(buf, 32, "%s", s);
    puts(buf);
}
"#;
    let mods = lower_c(safe_src);
    let out = verify_candidate(
        &mods,
        &CandidateFinding {
            file_id: 0,
            rule_id: RULE_WRONG_RETURN_CHECK,
            span: span_of(safe_src, "snprintf(buf, 32, \"%s\", s)"),
            message: "discarded snprintf".to_string(),
        },
    );
    assert!(
        matches!(out.verdict, WitnessVerdict::Refuted { .. }),
        "expected Refuted for discarded snprintf, got {out:?}"
    );

    let bad_src = r#"
void fmt_bad(const char *s) {
    char buf[16];
    int n = snprintf(buf, 16, "%s", s);
    buf[n] = 'x';
}
"#;
    let mods = lower_c(bad_src);
    let out = verify_candidate(
        &mods,
        &CandidateFinding {
            file_id: 0,
            rule_id: RULE_WRONG_RETURN_CHECK,
            span: span_of(bad_src, "snprintf(buf, 16, \"%s\", s)"),
            message: "unchecked snprintf return".to_string(),
        },
    );
    assert!(
        matches!(out.verdict, WitnessVerdict::Proven { .. }),
        "expected Proven for truncated snprintf index write, got {out:?}"
    );
    assert!(
        out.observed
            .iter()
            .any(|o| o.kind == FaultKind::BufferOverflow)
    );
}

#[test]
fn fopen_wrong_sentinel_proven_and_external_call_inconclusive() {
    let sentinel_src = r#"
void open_bad(const char *p) {
    FILE *f = fopen(p, "r");
    if (f == (FILE *)-1) return;
    fgetc(f);
}
"#;
    let mods = lower_c(sentinel_src);
    let out = verify_candidate(
        &mods,
        &CandidateFinding {
            file_id: 0,
            rule_id: RULE_WRONG_RETURN_CHECK,
            span: span_of(sentinel_src, "fopen(p, \"r\")"),
            message: "wrong sentinel check".to_string(),
        },
    );
    assert!(
        matches!(out.verdict, WitnessVerdict::Proven { .. }),
        "expected Proven for fopen == (FILE*)-1 wrong sentinel, got {out:?}"
    );
    assert!(out.observed.iter().any(|o| o.kind == FaultKind::NullDeref));

    let ext_src = r#"
void ext_unknown(int *p) {
    if (opaque_external_check(p)) return;
    *p = 1;
}
"#;
    let mods = lower_c(ext_src);
    let out = verify_candidate(
        &mods,
        &CandidateFinding {
            file_id: 0,
            rule_id: RULE_NULL_DEREF,
            span: span_of(ext_src, "*p = 1"),
            message: "null deref".to_string(),
        },
    );
    assert_eq!(
        out.verdict,
        WitnessVerdict::Inconclusive,
        "unmodeled external call must stay Inconclusive, got {out:?}"
    );
}

#[test]
fn privilege_drop_and_unsupported_rule_stay_inconclusive() {
    let priv_src = r#"
void drop_priv(void) {
    setuid(1000);
}
"#;
    let mods = lower_c(priv_src);
    let out = verify_candidate(
        &mods,
        &CandidateFinding {
            file_id: 0,
            rule_id: RULE_WRONG_RETURN_CHECK,
            span: span_of(priv_src, "setuid(1000)"),
            message: "unchecked setuid".to_string(),
        },
    );
    assert_eq!(out.verdict, WitnessVerdict::Inconclusive);

    // Unsupported rule (SQLi = 1) returns Inconclusive immediately in O(1).
    let out_sqli = verify_candidate(
        &mods,
        &CandidateFinding {
            file_id: 0,
            rule_id: 1,
            span: span_of(priv_src, "setuid(1000)"),
            message: "sqli".to_string(),
        },
    );
    assert_eq!(out_sqli.verdict, WitnessVerdict::Inconclusive);
}

#[test]
fn unsigned_upper_guard_refuted_and_direct_callee_executed() {
    let unsigned_src = r#"
unsigned int add_u_safe(unsigned int a, unsigned int b) {
    if (a < 100 && b < 100) {
        return a + b;
    }
    return 0;
}
"#;
    let mods = lower_c(unsigned_src);
    let out = verify_candidate(
        &mods,
        &CandidateFinding {
            file_id: 0,
            rule_id: RULE_INT_OVERFLOW,
            span: span_of(unsigned_src, "a + b"),
            message: "int overflow".to_string(),
        },
    );
    assert_eq!(
        out.verdict,
        WitnessVerdict::Inconclusive,
        "parameterized guarded unsigned add must stay Inconclusive, got {out:?}"
    );

    let callee_src = r#"
int is_zero(int x) { return x == 0; }
int caller(int *p) {
    if (is_zero(1)) return 0;
    return *p;
}
"#;
    let mods = lower_c(callee_src);
    let out = verify_candidate(
        &mods,
        &CandidateFinding {
            file_id: 0,
            rule_id: RULE_NULL_DEREF,
            span: span_of(callee_src, "*p"),
            message: "null deref".to_string(),
        },
    );
    assert!(
        matches!(out.verdict, WitnessVerdict::Proven { .. }),
        "expected Proven through direct workspace callee, got {out:?}"
    );
}

#[test]
fn uaf_double_free_invalid_free_and_div_by_zero() {
    use crate::{
        RULE_DIV_BY_ZERO, RULE_DOUBLE_FREE, RULE_INVALID_FREE_OFFSET, RULE_USE_AFTER_FREE,
    };

    let df_src = "void f(void) { int *p = malloc(4); free(p); free(p); }";
    let out = verify_candidate(
        &lower_c(df_src),
        &CandidateFinding {
            file_id: 0,
            rule_id: RULE_DOUBLE_FREE,
            span: (
                df_src.rfind("free(p)").unwrap() as u32,
                df_src.len() as u32 - 2,
            ),
            message: "double free".to_string(),
        },
    );
    assert!(
        matches!(out.verdict, WitnessVerdict::Proven { .. }),
        "{out:?}"
    );

    let uaf_src = "int f(void) { int *p = malloc(4); free(p); return *p; }";
    let out = verify_candidate(
        &lower_c(uaf_src),
        &CandidateFinding {
            file_id: 0,
            rule_id: RULE_USE_AFTER_FREE,
            span: span_of(uaf_src, "*p; }"),
            message: "uaf".to_string(),
        },
    );
    assert!(
        matches!(out.verdict, WitnessVerdict::Proven { .. }),
        "{out:?}"
    );

    let inv_src = "void f(void) { int *p = malloc(16); p = p + 1; free(p); }";
    let out = verify_candidate(
        &lower_c(inv_src),
        &CandidateFinding {
            file_id: 0,
            rule_id: RULE_INVALID_FREE_OFFSET,
            span: span_of(inv_src, "free(p)"),
            message: "invalid free".to_string(),
        },
    );
    assert!(
        matches!(out.verdict, WitnessVerdict::Proven { .. }),
        "{out:?}"
    );

    let div_bad = "int f(int a, int b) { return a / b; }";
    let out = verify_candidate(
        &lower_c(div_bad),
        &CandidateFinding {
            file_id: 0,
            rule_id: RULE_DIV_BY_ZERO,
            span: span_of(div_bad, "a / b"),
            message: "div by zero".to_string(),
        },
    );
    assert!(
        matches!(out.verdict, WitnessVerdict::Proven { .. }),
        "{out:?}"
    );

    let div_safe = "int f(int a, int b) { if (b != 0) return a / b; return 0; }";
    let out = verify_candidate(
        &lower_c(div_safe),
        &CandidateFinding {
            file_id: 0,
            rule_id: RULE_DIV_BY_ZERO,
            span: span_of(div_safe, "a / b"),
            message: "div by zero".to_string(),
        },
    );
    assert_eq!(
        out.verdict,
        WitnessVerdict::Inconclusive,
        "parameterized guarded division must stay Inconclusive, got {out:?}"
    );
}

#[test]
fn param_dst_strncpy_and_loop_limit_inconclusive() {
    let param_safe = r#"
void copy_param(char *dst, const char *src) {
    strncpy(dst, src, 15);
    dst[15] = '\0';
}
"#;
    let out = verify_candidate(
        &lower_c(param_safe),
        &CandidateFinding {
            file_id: 0,
            rule_id: RULE_BUFFER_OVERFLOW,
            span: span_of(param_safe, "strncpy(dst, src, 15)"),
            message: "buffer overflow".to_string(),
        },
    );
    assert_eq!(
        out.verdict,
        WitnessVerdict::Inconclusive,
        "parameterized strncpy into dst param must stay Inconclusive, got {out:?}"
    );

    let loop_src = r#"
void spin(int *p) {
    int i = 0;
    while (i < 1000) {
        i = i + 1;
    }
    *p = 1;
}
"#;
    let out = verify_candidate(
        &lower_c(loop_src),
        &CandidateFinding {
            file_id: 0,
            rule_id: RULE_NULL_DEREF,
            span: span_of(loop_src, "*p = 1"),
            message: "null deref".to_string(),
        },
    );
    assert_eq!(
        out.verdict,
        WitnessVerdict::Inconclusive,
        "loop hitting MAX_LOOP_ITERS must stay Inconclusive, got {out:?}"
    );
}

#[test]
fn zero_param_with_external_input_stays_inconclusive() {
    let src = r#"
void alloc_with_input(void) {
    char buf[16] = {0};
    fgets(buf, 16, stdin);
    int *p = malloc(sizeof(int));
    if (!p) return;
    *p = 42;
}
"#;
    let out = verify_candidate(
        &lower_c(src),
        &CandidateFinding {
            file_id: 0,
            rule_id: RULE_NULL_DEREF,
            span: span_of(src, "*p = 42"),
            message: "null deref".to_string(),
        },
    );
    assert_eq!(
        out.verdict,
        WitnessVerdict::Inconclusive,
        "0-param function calling external input must stay Inconclusive, got {out:?}"
    );
}

#[test]
fn discarded_output_calls_refuted_despite_unknown_and_loop_limit() {
    let src = r#"
void noisy_outputs(int argc, FILE *fp, const char *s) {
    char buf[32];
    int i = 0;
    while (i < 1000) { i = i + 1; }
    if (opaque_gate(argc)) {
        fgetc(fp);
    }
    snprintf(buf, 32, "%s", s);
    putchar('x');
    fprintf(fp, "hi");
    write(1, buf, 4);
}
"#;
    let mods = lower_c(src);
    for call in [
        "snprintf(buf, 32, \"%s\", s)",
        "putchar('x')",
        "fprintf(fp, \"hi\")",
        "write(1, buf, 4)",
    ] {
        let out = verify_candidate(
            &mods,
            &CandidateFinding {
                file_id: 0,
                rule_id: RULE_WRONG_RETURN_CHECK,
                span: span_of(src, call),
                message: format!("Unchecked fallible return from `{call}`."),
            },
        );
        assert!(
            matches!(out.verdict, WitnessVerdict::Refuted { .. }),
            "expected Refuted for discarded {call}, got {out:?}"
        );
    }
}

#[test]
fn preinit_readers_refuted_despite_unknown_and_loop_limit() {
    let src = r#"
void preinit_reads(int argc, FILE *fp) {
    char buf[64] = {0};
    int x = 0;
    int i = 0;
    while (i < 1000) { i = i + 1; }
    if (opaque_gate(argc)) {
        fgets(buf, 64, fp);
        scanf("%d", &x);
    }
    puts(buf);
}
"#;
    let mods = lower_c(src);
    for call in ["fgets(buf, 64, fp)", "scanf(\"%d\", &x)"] {
        let out = verify_candidate(
            &mods,
            &CandidateFinding {
                file_id: 0,
                rule_id: RULE_WRONG_RETURN_CHECK,
                span: span_of(src, call),
                message: "Unchecked fallible return.".to_string(),
            },
        );
        assert!(
            matches!(out.verdict, WitnessVerdict::Refuted { .. }),
            "expected Refuted for pre-initialized {call}, got {out:?}"
        );
    }

    let reached_scanf = r#"
void reached_preinit_scanf(void) {
    char buf[64] = {0};
    int x = 0;
    scanf("%d", &x);
    scanf("%63s", buf);
    puts(buf);
}
"#;
    let mods = lower_c(reached_scanf);
    for call in ["scanf(\"%d\", &x)", "scanf(\"%63s\", buf)"] {
        let out = verify_candidate(
            &mods,
            &CandidateFinding {
                file_id: 0,
                rule_id: RULE_WRONG_RETURN_CHECK,
                span: span_of(reached_scanf, call),
                message: "Unchecked fallible return.".to_string(),
            },
        );
        assert!(
            matches!(out.verdict, WitnessVerdict::Refuted { .. }),
            "expected Refuted for reached pre-initialized {call}, got {out:?}"
        );
    }
}

#[test]
fn uninit_mixed_param_and_used_return_readers_never_refuted() {
    let cases = [
        (
            "void u1(FILE *fp) { char buf[64]; fgets(buf, 64, fp); }",
            "fgets(buf, 64, fp)",
            false,
        ),
        (
            "void u2(void) { int x; scanf(\"%d\", &x); }",
            "scanf(\"%d\", &x)",
            false,
        ),
        (
            "void u3(void) { int x = 0; int y; scanf(\"%d %d\", &x, &y); }",
            "scanf(\"%d %d\", &x, &y)",
            false,
        ),
        (
            "void u4(char *buf, FILE *fp) { fgets(buf, 64, fp); }",
            "fgets(buf, 64, fp)",
            false,
        ),
        (
            "void u5(FILE *fp) { char buf[64]; buf[0] = 'a'; fgets(buf, 64, fp); }",
            "fgets(buf, 64, fp)",
            false,
        ),
        (
            "void u6(FILE *fp) { char buf[64] = {0}; char *p = fgets(buf, 64, fp); *p = 'x'; }",
            "fgets(buf, 64, fp)",
            true,
        ),
    ];
    for (src, call, expect_proven) in cases {
        let out = verify_candidate(
            &lower_c(src),
            &CandidateFinding {
                file_id: 0,
                rule_id: RULE_WRONG_RETURN_CHECK,
                span: span_of(src, call),
                message: "Unchecked fallible return.".to_string(),
            },
        );
        if expect_proven {
            assert!(
                matches!(out.verdict, WitnessVerdict::Proven { .. }),
                "expected Proven for {src}, got {out:?}"
            );
        } else {
            assert!(
                !matches!(out.verdict, WitnessVerdict::Refuted { .. }),
                "must never refute {src}, got {out:?}"
            );
        }
    }
}

#[test]
fn wrong_sentinel_msg_and_differential_preexisting_fault() {
    let sentinel_src = r#"
void open_masked(int argc, const char *p) {
    if (opaque_gate(argc)) return;
    FILE *f = fopen(p, "r");
    if (f == (FILE *)-1) return;
    fgetc(f);
}
"#;
    let out = verify_candidate(
        &lower_c(sentinel_src),
        &CandidateFinding {
            file_id: 0,
            rule_id: RULE_WRONG_RETURN_CHECK,
            span: span_of(sentinel_src, "fopen(p, \"r\")"),
            message: "Incorrect return check for `fopen`: pointer compared to -1/EOF.".to_string(),
        },
    );
    assert_eq!(out.verdict, WitnessVerdict::Inconclusive);

    let priv_src = r#"
void priv_calls(void) {
    chmod("/tmp/x", 0600);
    chown("/tmp/x", 0, 0);
    chroot("/tmp");
}
"#;
    let mods = lower_c(priv_src);
    for call in [
        "chmod(\"/tmp/x\", 0600)",
        "chown(\"/tmp/x\", 0, 0)",
        "chroot(\"/tmp\")",
    ] {
        let out = verify_candidate(
            &mods,
            &CandidateFinding {
                file_id: 0,
                rule_id: RULE_WRONG_RETURN_CHECK,
                span: span_of(priv_src, call),
                message: "Unchecked fallible return.".to_string(),
            },
        );
        assert_eq!(out.verdict, WitnessVerdict::Inconclusive, "call={call}");
    }

    let preexisting_src = r#"
void preexisting_fault(FILE *fp) {
    int *q = NULL;
    *q = 1;
    char buf[64];
    fgets(buf, 64, fp);
}
"#;
    let out = verify_candidate(
        &lower_c(preexisting_src),
        &CandidateFinding {
            file_id: 0,
            rule_id: RULE_WRONG_RETURN_CHECK,
            span: span_of(preexisting_src, "fgets(buf, 64, fp)"),
            message: "Unchecked fallible return.".to_string(),
        },
    );
    assert_eq!(
        out.verdict,
        WitnessVerdict::Inconclusive,
        "pre-existing fault before fgets must not falsely prove or refute fgets, got {out:?}"
    );
}

#[test]
fn memcmp_strncmp_strchr_family_and_strtol_models() {
    use crate::{RULE_INVALID_FREE_OFFSET, RULE_OOB_READ, RULE_UNINIT_VAR};

    // memcmp OOB read caught concretely.
    let memcmp_oob = r#"
int cmp_oob(void) {
    char a[4] = "abc";
    char b[4] = "abc";
    return memcmp(a, b, 8);
}
"#;
    let out = verify_candidate(
        &lower_c(memcmp_oob),
        &CandidateFinding {
            file_id: 0,
            rule_id: RULE_OOB_READ,
            span: span_of(memcmp_oob, "memcmp(a, b, 8)"),
            message: "oob read".to_string(),
        },
    );
    assert!(
        matches!(out.verdict, WitnessVerdict::Proven { .. }),
        "expected Proven for memcmp OOB read, got {out:?}"
    );

    // strncmp zero length and matching prefix execute cleanly without unknown.
    let strncmp_src = r#"
int cmp_ok(void) {
    char a[4] = "abc";
    char b[4] = "abd";
    if (strncmp(a, b, 2) != 0) return 1;
    if (memcmp(a, b, 2) != 0) return 2;
    if (strncmp(a, b, 0) != 0) return 3;
    return 0;
}
"#;
    let mods = lower_c(strncmp_src);
    let mut vm = crate::MirVm::new(&mods, crate::FailureInjection::default(), None);
    let report = vm.run_fn(&mods[0].functions[0], Vec::new());
    assert!(!report.saw_unknown, "saw_unknown in cmp_ok: {report:?}");
    assert!(report.observed.is_empty(), "unexpected faults: {report:?}");
    assert_eq!(report.return_val.and_then(|v| v.as_int()), Some(0));

    // strchr returns offset pointer so freeing it is caught as InvalidFree.
    let strchr_free = r#"
void bad_free_chr(void) {
    char *s = strdup("a/b/c");
    char *p = strrchr(s, '/');
    free(p);
}
"#;
    let out = verify_candidate(
        &lower_c(strchr_free),
        &CandidateFinding {
            file_id: 0,
            rule_id: RULE_INVALID_FREE_OFFSET,
            span: span_of(strchr_free, "free(p)"),
            message: "invalid free".to_string(),
        },
    );
    assert!(
        matches!(out.verdict, WitnessVerdict::Proven { .. }),
        "expected Proven for free(strrchr(...)), got {out:?}"
    );

    // strchr unchecked NULL return dereference is proven under failure injection.
    let strchr_null = r#"
void bad_strchr(const char *s) {
    char *p = strchr(s, ':');
    *p = '\0';
}
"#;
    let out = verify_candidate(
        &lower_c(strchr_null),
        &CandidateFinding {
            file_id: 0,
            rule_id: RULE_WRONG_RETURN_CHECK,
            span: span_of(strchr_null, "strchr(s, ':')"),
            message: "unchecked strchr".to_string(),
        },
    );
    assert!(
        matches!(out.verdict, WitnessVerdict::Proven { .. }),
        "expected Proven for unchecked strchr deref, got {out:?}"
    );

    // strtol parses hex/octal/base-16 and updates endptr.
    let strtol_src = r#"
int parse_vals(void) {
    char *s = "0x10z";
    char *end = NULL;
    long v = strtol(s, &end, 0);
    int a = atoi("  -42x");
    if (v != 16) return 1;
    if (a != -42) return 2;
    if (*end != 122) return 3;
    return 0;
}
"#;
    let mods = lower_c(strtol_src);
    let mut vm = crate::MirVm::new(&mods, crate::FailureInjection::default(), None);
    let report = vm.run_fn(&mods[0].functions[0], Vec::new());
    assert!(!report.saw_unknown, "saw_unknown in parse_vals: {report:?}");
    assert!(report.observed.is_empty(), "unexpected faults: {report:?}");
    assert_eq!(report.return_val.and_then(|v| v.as_int()), Some(0));

    // calloc 64-bit multiplication overflow is caught.
    let calloc_ovf = r#"
void ovf(void) {
    void *p = calloc(4294967296ULL, 4294967296ULL);
    (void)p;
}
"#;
    let out = verify_candidate(
        &lower_c(calloc_ovf),
        &CandidateFinding {
            file_id: 0,
            rule_id: RULE_INT_OVERFLOW,
            span: span_of(calloc_ovf, "calloc(4294967296ULL, 4294967296ULL)"),
            message: "calloc overflow".to_string(),
        },
    );
    assert!(
        matches!(out.verdict, WitnessVerdict::Proven { .. }),
        "expected Proven for calloc 64-bit overflow, got {out:?}"
    );

    // realloc growth after calloc leaves newly grown tail uninitialized.
    let realloc_uninit = r#"
int grow_uninit(void) {
    char *p = calloc(4, 1);
    p = realloc(p, 8);
    return p[6];
}
"#;
    let out = verify_candidate(
        &lower_c(realloc_uninit),
        &CandidateFinding {
            file_id: 0,
            rule_id: RULE_UNINIT_VAR,
            span: span_of(realloc_uninit, "p[6]"),
            message: "uninit read".to_string(),
        },
    );
    assert!(
        matches!(out.verdict, WitnessVerdict::Proven { .. }),
        "expected Proven for uninitialized realloc tail read, got {out:?}"
    );
}

#[test]
fn fopen_fclose_freopen_handles_and_discarded_alloc_noninterf() {
    use crate::{RULE_DOUBLE_FREE, RULE_USE_AFTER_FREE};

    let double_fclose = r#"
void bad_close(void) {
    FILE *f = fopen("a.txt", "r");
    fclose(f);
    fclose(f);
}
"#;
    let out = verify_candidate(
        &lower_c(double_fclose),
        &CandidateFinding {
            file_id: 0,
            rule_id: RULE_DOUBLE_FREE,
            span: (
                double_fclose.rfind("fclose(f)").unwrap() as u32,
                double_fclose.rfind("fclose(f)").unwrap() as u32 + "fclose(f)".len() as u32,
            ),
            message: "double close".to_string(),
        },
    );
    assert!(
        matches!(out.verdict, WitnessVerdict::Proven { .. }),
        "expected Proven for double fclose, got {out:?}"
    );

    let freopen_uaf = r#"
void bad_freopen(void) {
    FILE *f = fopen("a.txt", "r");
    FILE *g = freopen("b.txt", "r", f);
    (void)g;
    fgetc(f);
}
"#;
    let out = verify_candidate(
        &lower_c(freopen_uaf),
        &CandidateFinding {
            file_id: 0,
            rule_id: RULE_USE_AFTER_FREE,
            span: span_of(freopen_uaf, "fgetc(f)"),
            message: "uaf after freopen".to_string(),
        },
    );
    assert!(
        matches!(out.verdict, WitnessVerdict::Proven { .. }),
        "expected Proven for fgetc on freopen-closed handle, got {out:?}"
    );

    let discarded_calls = r#"
void safe_discards(int argc, FILE *fp) {
    char buf[32];
    int i = 0;
    while (i < 1000) { i = i + 1; }
    if (opaque_gate(argc)) { fgetc(fp); }
    fclose(fp);
    snprintf(buf, 32, "ok");
    malloc(16);
}
"#;
    let mods = lower_c(discarded_calls);
    for call in ["fclose(fp)", "snprintf(buf, 32, \"ok\")", "malloc(16)"] {
        let out = verify_candidate(
            &mods,
            &CandidateFinding {
                file_id: 0,
                rule_id: RULE_WRONG_RETURN_CHECK,
                span: span_of(discarded_calls, call),
                message: "Unchecked fallible return.".to_string(),
            },
        );
        match &out.verdict {
            WitnessVerdict::Refuted { reason } => {
                assert!(
                    reason.contains("[Maple-VM non-interfering]"),
                    "missing non-interfering tag in {reason}"
                );
            }
            other => panic!("expected Refuted for discarded {call}, got {other:?}"),
        }
    }

    // Discarded realloc must NOT be blindly refuted (it can strand/invalidate `p`).
    let discarded_realloc = r#"
void bad_realloc(int argc, char *p) {
    if (opaque_gate(argc)) {
        realloc(p, 64);
    }
}
"#;
    let out = verify_candidate(
        &lower_c(discarded_realloc),
        &CandidateFinding {
            file_id: 0,
            rule_id: RULE_WRONG_RETURN_CHECK,
            span: span_of(discarded_realloc, "realloc(p, 64)"),
            message: "Unchecked fallible return.".to_string(),
        },
    );
    assert_eq!(out.verdict, WitnessVerdict::Inconclusive);
}

#[test]
fn noninterf_preserves_param_gated_vulns_and_refutes_checked_paths() {
    // Alt scalar probe (flag=1) catches and PROVES the param-gated unchecked malloc deref.
    let param_gate_bad = r#"
void bad_param_gate(int flag) {
    int *p = malloc(16);
    if (flag) {
        *p = 1;
    }
}
"#;
    let out = verify_candidate(
        &lower_c(param_gate_bad),
        &CandidateFinding {
            file_id: 0,
            rule_id: RULE_WRONG_RETURN_CHECK,
            span: span_of(param_gate_bad, "malloc(16)"),
            message: "Unchecked malloc.".to_string(),
        },
    );
    assert!(
        matches!(out.verdict, WitnessVerdict::Proven { .. }),
        "expected Proven for flag-gated unchecked malloc, got {out:?}"
    );

    // Unprobed magic parameter branch must stay Inconclusive, NEVER falsely refuted!
    let magic_gate_bad = r#"
void bad_magic_gate(int flag) {
    int *p = malloc(16);
    if (flag == 42) {
        *p = 1;
    }
}
"#;
    let out = verify_candidate(
        &lower_c(magic_gate_bad),
        &CandidateFinding {
            file_id: 0,
            rule_id: RULE_WRONG_RETURN_CHECK,
            span: span_of(magic_gate_bad, "malloc(16)"),
            message: "Unchecked malloc.".to_string(),
        },
    );
    assert_eq!(
        out.verdict,
        WitnessVerdict::Inconclusive,
        "magic-value param-gated malloc must NEVER be refuted, got {out:?}"
    );

    // Properly null-checked malloc with parameterized downstream code IS soundly refuted.
    let checked_with_models = r#"
void safe_checked(const char *s, int flag) {
    int *p = malloc(16);
    if (!p) return;
    if (strncmp(s, "he", 2) == 0 && memcmp(s, "he", 2) == 0 && strchr(s, 'e') != NULL && flag) {
        *p = 1;
    }
    free(p);
}
"#;
    let out = verify_candidate(
        &lower_c(checked_with_models),
        &CandidateFinding {
            file_id: 0,
            rule_id: RULE_WRONG_RETURN_CHECK,
            span: span_of(checked_with_models, "malloc(16)"),
            message: "Unchecked malloc.".to_string(),
        },
    );
    match &out.verdict {
        WitnessVerdict::Refuted { reason } => {
            assert!(
                reason.contains("[Maple-VM non-interfering]"),
                "missing non-interfering tag in {reason}"
            );
        }
        other => panic!("expected Refuted for safe_checked, got {other:?}"),
    }
}
