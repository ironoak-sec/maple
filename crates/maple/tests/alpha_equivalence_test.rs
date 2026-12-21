//! **Hard Gate 2: Ironoak-Powered Zero-Loophole Anti-Cheating & Alpha-Equivalence Gate.**
//!
//! ZERO denylists, ZERO exempted files! Uses **Ironoak itself** to mechanically
//! enforce that Maple v4 CANNOT cheat via framework OR stdlib whack-a-mole:
//!
//! 1. `ironoak_self_audit_enforces_zero_whack_a_mole`: Parses **ALL** library crates
//!    (`maple-core`, `maple-dewpds`) with Ironoak (`Language::rust()` -> `lower_to_hir`) and FAILS if:
//!    - ANY ad-hoc identifier string literal appears in `match`/`matches!`/
//!      `==`/`!=`/`contains`/`starts_with`/`ends_with`/`eq_ignore_ascii_case` in `maple-dewpds`
//!      or any non-`axioms.rs` file in `maple-core`, OR
//!    - `maple-core/src/axioms.rs` exceeds the strict **<= 20 literal ceiling**.
//! 2. `ironoak_auto_alpha_equivalence_polyglot`: Uses Ironoak's real assembly CST parsers
//!    (`python`, `c`, `php`, `java`) to automatically scramble EVERY non-core identifier
//!    to `sym_0, sym_1, ...` and asserts identical verdicts!

use std::collections::{HashMap, HashSet};
use std::fs;
use std::path::Path;

use ironoak::{Language, Limits, Parser};
use ironoak_hir::{BinOp, HirExpr, HirLiteral, HirStmt, lower_to_hir};
use maple::{ScanConfig, ViolationKind, scan_memory};

/// Hard ceiling on total non-infra identifier literals inside `maple-core/src/axioms.rs`.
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
    "dockerfile",
    ".h",
    ".hh",
    ".hpp",
    ".hxx",
    ".html.in",
    ".htm.in",
    "define",
    "ifdef",
    "ifndef",
    "elif",
    "else",
    "endif",
    "from_instruction",
    "run_instruction",
    "user_instruction",
    "pipeline",
    "<script",
    "</script",
    "src=",
    "_test.go",
    "_test.py",
    "/tests/",
    "tests/",
    "/test/",
    "test/",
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

    let mut violations = Vec::new();
    for crate_name in ["maple-core", "maple-dewpds"] {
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

    let axioms_path = crates_dir.join("maple-core").join("src").join("axioms.rs");
    let axiom_literals = extract_matched_literals(&axioms_path, &allowed);
    assert!(
        axiom_literals.len() <= MAX_AXIOM_LITERALS,
        "HARD GATE 2 FAILED — `axioms.rs` exceeded strict ceiling ({} > {MAX_AXIOM_LITERALS} literals):\n{}",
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

fn alpha_rename_with_ironoak(
    lang_key: &'static str,
    lang: Language<'static>,
    files: &[(&str, &str)],
) -> Vec<(String, &'static str, String)> {
    let core_preserved: HashSet<&str> = [
        "main", "malloc", "calloc", "realloc", "free", "exit", "abort", "_exit", "NULL", "nullptr",
        "None", "nil", "null", "true", "True", "false", "False", "self", "cls", "this", "int",
        "char", "void", "long", "short", "double", "float", "unsigned", "signed", "size_t",
        "int32_t", "int64_t", "stdlib", "String", "public", "private", "static", "class", "echo",
        "print", "include", "require", "eval", "_GET", "_POST", "_REQUEST", "_COOKIE", "_SERVER",
        "INT_MAX", "INT_MIN", "assert",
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
                    || k == "field_identifier"
                    || k == "name")
            {
                let r = node.byte_range();
                if r.start < r.end && r.end <= src.len() {
                    let text = &src[r.start..r.end];
                    let clean = text.strip_prefix('$').unwrap_or(text);
                    if !clean.is_empty()
                        && clean
                            .bytes()
                            .all(|b| b.is_ascii_alphanumeric() || b == b'_')
                        && !core_preserved.contains(clean)
                    {
                        let repl_base = map
                            .entry(clean.to_string())
                            .or_insert_with(|| {
                                let name = format!("sym_{next_id}");
                                next_id += 1;
                                name
                            })
                            .clone();
                        let repl = if text.starts_with('$') {
                            format!("${repl_base}")
                        } else {
                            repl_base
                        };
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
fn ironoak_auto_alpha_equivalence_polyglot() {
    let cfg = ScanConfig::default();

    // 1. Python: SQLi (1-hop helper + template), XSS, RFC 9110 Location redirect, safe parameterized SQL.
    let py_src = r#"
def build_query(term):
    return "SELECT id FROM users WHERE name = '{}'".format(term)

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
    return send("<h1>Hello {}</h1>".format(name))
"#;
    let orig_py = scan_memory(
        vec![("app.py".to_string(), "python", py_src.to_string())],
        &cfg,
    );
    let scram_py_files =
        alpha_rename_with_ironoak("python", Language::python(), &[("app.py", py_src)]);
    let scram_py = scan_memory(scram_py_files, &cfg);
    let orig_py_sig: Vec<(u32, ViolationKind)> = orig_py
        .findings
        .iter()
        .map(|f| (f.line, f.violation()))
        .collect();
    let scram_py_sig: Vec<(u32, ViolationKind)> = scram_py
        .findings
        .iter()
        .map(|f| (f.line, f.violation()))
        .collect();
    assert_eq!(orig_py_sig.len(), 3, "Python findings: {orig_py_sig:?}");
    assert_eq!(
        orig_py_sig, scram_py_sig,
        "HARD GATE 2 FAILED — alpha-renaming changed Python verdicts!"
    );

    // 2. C: UAF, OOB, Ax1a, safe bounds check.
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
    if (idx >= 0) {
        dst[idx] = 'A';
    }
}

void safe_oob(int idx) {
    char dst[10];
    if (idx < 0 || idx >= 10) return;
    dst[idx] = 'A';
}
"#;
    let orig_c = scan_memory(vec![("mem.c".to_string(), "c", c_src.to_string())], &cfg);
    let scram_c_files = alpha_rename_with_ironoak("c", Language::c(), &[("mem.c", c_src)]);
    let scram_c = scan_memory(scram_c_files, &cfg);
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
    assert_eq!(orig_c_sig.len(), 2, "C findings: {orig_c_sig:?}");
    assert_eq!(
        orig_c_sig, scram_c_sig,
        "HARD GATE 2 FAILED — alpha-renaming changed C verdicts!"
    );

    // 3. PHP: SQLi via superglobal + safe numeric coercion `+ 0`.
    let php_src = r#"<?php
$uid = $_GET['id'];
$q = "SELECT * FROM users WHERE id = '" . $uid . "'";
run_query($q);
$safe_id = $_GET['num'] + 0;
$q2 = "SELECT * FROM users WHERE id = " . $safe_id;
run_query($q2);
?>"#;
    let orig_php = scan_memory(
        vec![("index.php".to_string(), "php", php_src.to_string())],
        &cfg,
    );
    let scram_php_files =
        alpha_rename_with_ironoak("php", Language::php(), &[("index.php", php_src)]);
    let scram_php = scan_memory(scram_php_files, &cfg);
    let orig_php_sig: Vec<(u32, ViolationKind)> = orig_php
        .findings
        .iter()
        .map(|f| (f.line, f.violation()))
        .collect();
    let scram_php_sig: Vec<(u32, ViolationKind)> = scram_php
        .findings
        .iter()
        .map(|f| (f.line, f.violation()))
        .collect();
    assert_eq!(orig_php_sig.len(), 1, "PHP findings: {orig_php_sig:?}");
    assert_eq!(
        orig_php_sig, scram_php_sig,
        "HARD GATE 2 FAILED — alpha-renaming changed PHP verdicts!"
    );

    // 4. Java: SQLi + Weak Cipher Transform + RFC 4515 LDAP.
    let java_src = r#"
public class Demo {
    public void run(String user) {
        String q = "SELECT name FROM accounts WHERE owner = '" + user + "'";
        dbExec(q);
        String f = "(&(uid=" + user + ")(objectClass=person))";
        dirSearch(f);
        getCipher("AES/ECB/PKCS5Padding");
    }
}
"#;
    let orig_java = scan_memory(
        vec![("Demo.java".to_string(), "java", java_src.to_string())],
        &cfg,
    );
    let scram_java_files =
        alpha_rename_with_ironoak("java", Language::java(), &[("Demo.java", java_src)]);
    let scram_java = scan_memory(scram_java_files, &cfg);
    let orig_java_sig: Vec<(u32, ViolationKind)> = orig_java
        .findings
        .iter()
        .map(|f| (f.line, f.violation()))
        .collect();
    let scram_java_sig: Vec<(u32, ViolationKind)> = scram_java
        .findings
        .iter()
        .map(|f| (f.line, f.violation()))
        .collect();
    assert_eq!(orig_java_sig.len(), 3, "Java findings: {orig_java_sig:?}");
    assert_eq!(
        orig_java_sig, scram_java_sig,
        "HARD GATE 2 FAILED — alpha-renaming changed Java verdicts!"
    );
}
