//! **Hard Gate 2: Ironoak-Powered Zero-Loophole Anti-Cheating & Alpha-Equivalence Gate.**
//!
//! ZERO denylists, ZERO exempted files! Uses **Ironoak itself** to mechanically
//! enforce that Maple CANNOT cheat via framework OR stdlib whack-a-mole:
//!
//! 1. `ironoak_self_audit_enforces_zero_whack_a_mole`: Parses **ALL THREE**
//!    library crates (`maple-core`, `maple-oracle`, `maple-prover`)
//!    with Ironoak (`Language::rust()` -> `ironoak_hir::lower_to_hir`) and FAILS if:
//!    - ANY ad-hoc identifier string literal appears in `match`/`matches!`/
//!      `==`/`!=`/`contains`/`starts_with`/`ends_with` in `maple-oracle`,
//!      `maple-prover`, or any non-`axioms.rs` file in `maple-core`, OR
//!    - `maple-core/src/axioms.rs` exceeds the strict **<= 20 literal ceiling**
//!      (closing the `axioms.rs` loophole permanently!).
//! 2. `ironoak_auto_alpha_equivalence_p1_p2_p3`: Uses Ironoak's real CST parsers
//!    (`Language::python()`, `Language::c()`) to automatically scramble EVERY
//!    non-core identifier to `sym_0, sym_1, ...` and asserts identical verdicts.
//! 3. `kernel_rejects_forged_proofs_and_preserves_c_pointer_semantics`: Attacks
//!    Hard Gate 1 with forged `ProofObject`s and verifies safe C idioms (`swap(&a,&b)`,
//!    `exit(1)`, local function pointers, `#ifdef/#else`).

use std::collections::{HashMap, HashSet};
use std::fs;
use std::path::Path;

use ironoak::{Language, Limits, Parser};
use ironoak_hir::{BinOp, HirExpr, HirLiteral, HirStmt, lower_to_hir};
use maple::{EntryKind, EntryPoint, GraphConfig, ProofObject, ViolationKind, scan_memory};

/// Hard ceiling on total non-infra identifier literals inside `maple-core/src/axioms.rs`.
/// Prevents `axioms.rs` from ever becoming a framework or stdlib API dictionary.
const MAX_AXIOM_LITERALS: usize = 20;

/// Small fixed structural infrastructure strings (Ironoak language keys, C preprocessor
/// directives, HTML `<script>` split tags, test-file path segments).
const INFRA_STRINGS: &[&str] = &[
    "python",
    "javascript",
    "typescript",
    "html",
    "java",
    "go",
    "rust",
    "ruby",
    "php",
    "php_only",
    "csharp",
    "kotlin",
    "swift",
    "bash",
    "cpp",
    ".html.in",
    ".htm.in",
    "ifdef",
    "ifndef",
    "elif",
    "else",
    "endif",
    "<script",
    "</script",
    "src=",
    "_test.go",
    "/tests/",
    "tests/",
    "/test_",
    "_test.rs",
    "/etc/passwd",
    "text",
    "json",
    "other",
    "entry",
];

#[test]
fn ironoak_self_audit_enforces_zero_whack_a_mole() {
    let allowed: HashSet<&str> = INFRA_STRINGS.iter().copied().collect();
    let manifest_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    let crates_dir = manifest_dir.parent().expect("crates dir");

    // 1. ZERO ad-hoc identifier string matching in maple-core (except axioms.rs), oracle, prover!
    let mut violations = Vec::new();
    for crate_name in ["maple-core", "maple-oracle", "maple-prover"] {
        let src_dir = crates_dir.join(crate_name).join("src");
        for entry in fs::read_dir(&src_dir).expect("read src dir") {
            let path = entry.expect("dir entry").path();
            if path.extension().and_then(|e| e.to_str()) != Some("rs") {
                continue;
            }
            if crate_name == "maple-core"
                && path.file_name().and_then(|n| n.to_str()) == Some("axioms.rs")
            {
                continue;
            }
            let found = extract_matched_literals(&path, &allowed);
            violations.extend(found);
        }
    }
    assert!(
        violations.is_empty(),
        "HARD GATE 2 FAILED — ad-hoc identifier string matching outside `axioms.rs`:\n{}",
        violations.join("\n")
    );

    // 2. NO LOOPHOLE IN `maple-core/src/axioms.rs`!
    // Count EVERY non-infra identifier literal matched in `axioms.rs` and enforce hard budget.
    let axioms_path = crates_dir.join("maple-core").join("src").join("axioms.rs");
    let axiom_literals = extract_matched_literals(&axioms_path, &allowed);
    assert!(
        axiom_literals.len() <= MAX_AXIOM_LITERALS,
        "HARD GATE 2 FAILED — `axioms.rs` exceeded strict ceiling ({} > {MAX_AXIOM_LITERALS} literals)!\nDo NOT turn axioms.rs into an API/stdlib dictionary:\n{}",
        axiom_literals.len(),
        axiom_literals.join("\n")
    );
}

fn extract_matched_literals(path: &Path, allowed: &HashSet<&str>) -> Vec<String> {
    let src = fs::read_to_string(path).expect("read rs");
    let mut parser = Parser::with_limits(
        Language::rust(),
        Limits::for_source_len(src.len().max(1024)),
    );
    let tree = parser.parse(&src).expect("ironoak parse rust");
    let hir = lower_to_hir("rust", &tree, &src);

    let mut out = Vec::new();
    for f in &hir.functions {
        audit_stmts(path, &src, &f.body, allowed, &mut out);
    }
    for cls in &hir.classes {
        for m in &cls.methods {
            audit_stmts(path, &src, &m.body, allowed, &mut out);
        }
    }
    out
}

fn audit_stmts(
    path: &Path,
    src: &str,
    stmts: &[HirStmt],
    allowed: &HashSet<&str>,
    out: &mut Vec<String>,
) {
    for stmt in stmts {
        match stmt {
            HirStmt::VarDecl { init: Some(e), .. }
            | HirStmt::Assign { value: e, .. }
            | HirStmt::Expr { expr: e, .. }
            | HirStmt::Return { value: Some(e), .. } => audit_expr(path, src, e, allowed, out),
            HirStmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                audit_expr(path, src, cond, allowed, out);
                audit_stmts(path, src, then_body, allowed, out);
                audit_stmts(path, src, else_body, allowed, out);
            }
            HirStmt::Switch {
                scrutinee,
                arms,
                default,
                ..
            } => {
                audit_expr(path, src, scrutinee, allowed, out);
                for arm in arms {
                    for pat in &arm.patterns {
                        check_literal_in_match(path, src, pat, allowed, out);
                    }
                    audit_stmts(path, src, &arm.body, allowed, out);
                }
                audit_stmts(path, src, default, allowed, out);
            }
            HirStmt::Loop { cond, body, .. } => {
                if let Some(c) = cond {
                    audit_expr(path, src, c, allowed, out);
                }
                audit_stmts(path, src, body, allowed, out);
            }
            HirStmt::Block { stmts: inner, .. } => audit_stmts(path, src, inner, allowed, out),
            _ => {}
        }
    }
}

fn audit_expr(
    path: &Path,
    src: &str,
    expr: &HirExpr,
    allowed: &HashSet<&str>,
    out: &mut Vec<String>,
) {
    match expr {
        HirExpr::Binary {
            op, left, right, ..
        } => {
            if matches!(op, BinOp::Eq | BinOp::Ne) {
                check_literal_in_match(path, src, left, allowed, out);
                check_literal_in_match(path, src, right, allowed, out);
            }
            audit_expr(path, src, left, allowed, out);
            audit_expr(path, src, right, allowed, out);
        }
        HirExpr::Call { callee, args, .. } => {
            let leaf = match callee.as_ref() {
                HirExpr::Ident { name, .. } => name.as_str(),
                HirExpr::Field { field, .. } => field.as_str(),
                _ => "",
            };
            if matches!(
                leaf,
                "matches" | "contains" | "starts_with" | "ends_with" | "eq_ignore_ascii_case"
            ) {
                for a in args {
                    check_literal_in_match(path, src, &a.value, allowed, out);
                }
            }
            audit_expr(path, src, callee, allowed, out);
            for a in args {
                audit_expr(path, src, &a.value, allowed, out);
            }
        }
        HirExpr::Field { base, .. }
        | HirExpr::Unary { operand: base, .. }
        | HirExpr::Cast { expr: base, .. } => audit_expr(path, src, base, allowed, out),
        HirExpr::Index { base, index, .. } => {
            audit_expr(path, src, base, allowed, out);
            audit_expr(path, src, index, allowed, out);
        }
        HirExpr::Ternary {
            cond,
            then_expr,
            else_expr,
            ..
        } => {
            audit_expr(path, src, cond, allowed, out);
            audit_expr(path, src, then_expr, allowed, out);
            audit_expr(path, src, else_expr, allowed, out);
        }
        HirExpr::Closure { body, .. } => audit_stmts(path, src, body, allowed, out),
        _ => {}
    }
}

fn check_literal_in_match(
    path: &Path,
    src: &str,
    expr: &HirExpr,
    allowed: &HashSet<&str>,
    out: &mut Vec<String>,
) {
    match expr {
        HirExpr::Lit {
            value: HirLiteral::Str(s),
            span,
        } => {
            if is_ident_like(s) && !allowed.contains(s.as_str()) {
                let line = src[..span.start as usize]
                    .bytes()
                    .filter(|&b| b == b'\n')
                    .count()
                    + 1;
                out.push(format!(
                    "  {}:{line}: matched literal `{s}`",
                    path.display()
                ));
            }
        }
        HirExpr::Binary { left, right, .. } => {
            check_literal_in_match(path, src, left, allowed, out);
            check_literal_in_match(path, src, right, allowed, out);
        }
        HirExpr::Call { args, .. } => {
            for a in args {
                check_literal_in_match(path, src, &a.value, allowed, out);
            }
        }
        _ => {}
    }
}

fn is_ident_like(s: &str) -> bool {
    s.len() >= 2
        && s.bytes().any(|b| b.is_ascii_alphabetic() || b == b'_')
        && s.bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'.' | b'-' | b'/'))
}

/// Automatically alpha-renames EVERY non-core identifier using Ironoak's real CST parser.
fn alpha_rename_with_ironoak(
    lang_key: &'static str,
    lang: Language<'static>,
    files: &[(&str, &str)],
) -> Vec<(String, &'static str, String)> {
    let core_preserved: HashSet<&str> = [
        "main", "malloc", "free", "exit", "NULL", "nullptr", "None", "nil", "true", "True",
        "false", "False", "self", "cls", "this", "int", "char", "void", "long", "short", "double",
        "unsigned", "signed", "size_t", "int32_t", "int64_t", "stdlib",
    ]
    .into_iter()
    .collect();
    let mut map: HashMap<String, String> = HashMap::new();
    let mut next_id = 0usize;

    let mut out = Vec::with_capacity(files.len());
    for &(path, src) in files {
        let mut parser = Parser::with_limits(lang, Limits::for_source_len(src.len().max(1024)));
        let tree = parser.parse(src).expect("ironoak parse");

        let mut spans: Vec<(usize, usize, String)> = Vec::new();
        let mut stack = vec![tree.root()];
        while let Some(node) = stack.pop() {
            let k = node.kind();
            let has_children = node.children().next().is_some();
            if !has_children
                && (k.contains("ident")
                    || k == "IDENT"
                    || k == "NAME"
                    || k == "type_identifier"
                    || k == "field_identifier")
            {
                let r = node.byte_range();
                if r.start < r.end && r.end <= src.len() {
                    let text = &src[r.start..r.end];
                    if text.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
                        && !core_preserved.contains(text)
                    {
                        let repl = map
                            .entry(text.to_string())
                            .or_insert_with(|| {
                                let name = format!("sym_{next_id}");
                                next_id += 1;
                                name
                            })
                            .clone();
                        spans.push((r.start, r.end, repl));
                    }
                }
            } else {
                let children: Vec<_> = node.children().collect();
                for c in children.into_iter().rev() {
                    stack.push(c);
                }
            }
        }

        spans.sort_by_key(|b| std::cmp::Reverse(b.0));
        spans.dedup_by(|a, b| a.0 == b.0 && a.1 == b.1);
        let mut rewritten = src.to_string();
        for (start, end, repl) in spans {
            if end <= rewritten.len() {
                rewritten.replace_range(start..end, &repl);
            }
        }
        out.push((path.to_string(), lang_key, rewritten));
    }
    out
}

#[test]
fn ironoak_auto_alpha_equivalence_p1_p2_p3() {
    let py_src = r#"
def build_query(term):
    return f"SELECT id FROM users WHERE name = '{term}'"

def redirect_helper(url):
    headers = {}
    headers["Location"] = url
    return headers

def vuln_sql(req):
    q = req.params["q"]
    sql = build_query(q)
    db.run(sql)

def safe_sql(req):
    q = req.params["q"]
    db.run("SELECT id FROM users WHERE name = %s", [q])

def vuln_xss(req):
    name = req.params["name"]
    return send(f"<h1>Hello {name}</h1>")

def vuln_redirect(req):
    nxt = req.params["next"]
    return redirect_helper(nxt)

def vuln_div(denom):
    return 100 / denom

def safe_div(denom):
    if denom == 0:
        return 0
    return 100 / denom
"#;

    let orig_py = scan_memory(
        vec![("app.py".to_string(), "python", py_src.to_string())],
        &GraphConfig::default(),
    );
    let scram_py_files =
        alpha_rename_with_ironoak("python", Language::python(), &[("app.py", py_src)]);
    let scram_py = scan_memory(scram_py_files, &GraphConfig::default());

    let orig_sig: Vec<(u32, ViolationKind)> = orig_py
        .findings
        .iter()
        .map(|f| (f.line, f.violation()))
        .collect();
    let scram_sig: Vec<(u32, ViolationKind)> = scram_py
        .findings
        .iter()
        .map(|f| (f.line, f.violation()))
        .collect();

    assert_eq!(
        orig_sig.len(),
        4,
        "expected 4 proven witnesses (SQLi, XSS, Redirect, DivZero), got: {orig_sig:?}"
    );
    assert_eq!(
        orig_sig, scram_sig,
        "HARD GATE 2 FAILED — alpha-renaming changed Python verdicts!"
    );

    let c_src = r#"
#include <stdlib.h>

void vuln_uaf(void) {
    char *buf = (char *)malloc(16);
    if (!buf) return;
    free(buf);
    buf[0] = 'X';
}

void vuln_oob(int idx) {
    char dst[10];
    dst[idx] = 'A';
}

void safe_oob(int idx) {
    char dst[10];
    if (idx < 0 || idx >= 10) return;
    dst[idx] = 'A';
}
"#;
    let orig_c = scan_memory(
        vec![("mem.c".to_string(), "c", c_src.to_string())],
        &GraphConfig::default(),
    );
    let scram_c_files = alpha_rename_with_ironoak("c", Language::c(), &[("mem.c", c_src)]);
    let scram_c = scan_memory(scram_c_files, &GraphConfig::default());

    let orig_c_sig: Vec<(u32, ViolationKind)> = orig_c
        .findings
        .iter()
        .map(|f| (f.line, f.violation()))
        .collect();
    let scram_c_sig: Vec<(u32, ViolationKind)> = scram_c
        .findings
        .iter()
        .map(|f| (f.line, f.violation()))
        .collect();

    assert_eq!(orig_c_sig.len(), 2);
    assert_eq!(
        orig_c_sig, scram_c_sig,
        "HARD GATE 2 FAILED — alpha-renaming changed C verdicts!"
    );
}

#[test]
fn kernel_rejects_forged_proofs_and_preserves_c_pointer_semantics() {
    let safe_c = r#"
#include <stdlib.h>

static void swap_ptrs(int **a, int **b) {
    int *tmp = *a;
    *a = *b;
    *b = tmp;
}

static int *alloc_or_exit(void) {
    int *p = (int *)malloc(sizeof(int));
    if (p == NULL) {
        exit(1);
    }
    return p;
}

static void internal_sink(int idx) {
    int buf[10];
    if (idx >= 0) {
        buf[idx] = 1;
    }
}

void safe_ifdef_free(void) {
    char *p = (char *)malloc(16);
    if (!p) return;
#ifdef WIN32
    free(p);
#else
    free(p);
#endif
}

int main(void) {
    int *a = alloc_or_exit();
    int *b = alloc_or_exit();
    *a = 5;
    free(a);
    swap_ptrs(&a, &b);
    *a = 3;
    free(a);

    void (*fp)(int) = internal_sink;
    fp(7);
    return 0;
}
"#;
    let graph = maple::build_from_memory(
        vec![("safe.c".to_string(), "c", safe_c.to_string())],
        &GraphConfig::default(),
    );
    let rep = scan_memory(
        vec![("safe.c".to_string(), "c", safe_c.to_string())],
        &GraphConfig::default(),
    );
    assert!(
        rep.findings.is_empty(),
        "Expected 0 FPs on safe swap(&a,&b) / exit(1) / local fn-ptr / #ifdef, got: {:?}",
        rep.findings
            .iter()
            .map(|f| (f.line, f.rule_id(), f.witness.proof().summary.as_str()))
            .collect::<Vec<_>>()
    );

    let forged_df = ProofObject {
        file_id: 0,
        entry: EntryPoint {
            file: "safe.c".to_string(),
            function: "safe_ifdef_free".to_string(),
            kind: EntryKind::CEntryPoint,
            source_expr: "entry".to_string(),
            line: 25,
        },
        fn_name: "safe_ifdef_free".to_string(),
        class_name: None,
        local_fn: None,
        inputs: vec![],
        attack_inputs: None,
        fail_alloc_at: None,
        pp_env: vec![],
        target_line: 31,
        claimed_violation: ViolationKind::DoubleFree,
    };
    assert!(maple::verify_proof(&graph, &forged_df).is_none());
}
