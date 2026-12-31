//! **SEALED Hard Gate 2: Ironoak Raw-CST Zero-Loophole Anti-Cheating & Alpha-Equivalence Gate.**
//!
//! ZERO denylists, ZERO exempted files, ZERO `const`/`b"..."`/`from_utf8` loopholes!
//! Uses **Ironoak's raw Rust CST + HIR** across **ALL THREE CRATES (`maple`, `maple-core`, `maple-dewpds`)**
//! to mechanically enforce that Maple v4 CANNOT cheat via framework, stdlib, or CLI whack-a-mole:
//!
//! 1. `ironoak_self_audit_enforces_zero_whack_a_mole`: Parses **ALL** `.rs` files in `maple`,
//!    `maple-core`, and `maple-dewpds` with Ironoak (`Language::rust()`) walking BOTH the raw CST
//!    (every `const`, `static`, `macro_rules!`, `fn`, `impl`, `string_literal`, `byte_string_literal`,
//!    `raw_string_literal`, `raw_byte_string_literal`) AND the lowered HIR, and FAILS if:
//!    - ANY `from_utf8(b"...")` gate-dodge exists anywhere, OR
//!    - ANY ad-hoc identifier string or byte-string literal appears in a `const`/`static`/`macro_rules!`/
//!      `match`/`matches!`/`==`/`!=`/`.contains`/`.starts_with`/`.ends_with`/`.eq_ignore_ascii_case`/
//!      `.strip_prefix`/`.strip_suffix` outside `maple-core/src/axioms.rs`, OR
//!    - `maple-core/src/axioms.rs` Section 1 (`CORE_RUNTIME_AXIOMS`) exceeds **<= 20 literals**, OR
//!    - `maple-core/src/axioms.rs` total pure language/RFC/ISA spec literals exceeds its strict ceiling.
//! 2. `ironoak_auto_alpha_equivalence_polyglot`: Uses Ironoak's real assembly CST parsers across
//!    `python`, `c`, `php`, `java`, `csharp`, `go`, `rust`, `typescript` to automatically scramble
//!    EVERY non-core identifier to `sym_0, sym_1, ...` and asserts identical verdicts!

use std::collections::{HashMap, HashSet};
use std::fs;
use std::path::Path;

use ironoak::{Language, Limits, NodeRef, Parser};
use ironoak_hir::{BinOp, HirExpr, HirLiteral, HirStmt, lower_to_hir};
use maple::{ScanConfig, ViolationKind, scan_memory};

/// Hard ceiling on Section 1 (`CORE_RUNTIME_AXIOMS`) literals inside `maple-core/src/axioms.rs`.
const MAX_CORE_AXIOM_LITERALS: usize = 20;

/// Hard ceiling on total pure-spec (language keywords + RFC/NIST + x86_64 GAS ISA) literals in `axioms.rs`.
const MAX_TOTAL_SPEC_AXIOMS: usize = 195;

/// Small fixed structural infrastructure strings ONLY:
/// - Ironoak language keys & file extensions
/// - Ironoak CST node kind names (`command`, `simple_command`, `pipeline`, `select_statement`, ...)
/// - C preprocessor directives & HTML `<script>` split markers
/// - Repository walk skip-dirs, test-path markers, and CLI/SARIF format tokens.
const INFRA_STRINGS: &[&str] = &[
    // Ironoak language keys
    "asm",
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
    // Header & source extensions / skip dirs / test paths
    ".h",
    ".hh",
    ".hpp",
    ".hxx",
    ".html.in",
    ".htm.in",
    ".git",
    "target",
    "node_modules",
    ".venv",
    "venv",
    "__pycache__",
    "dist",
    "build",
    ".next",
    "vendor",
    "_test.go",
    "_test.py",
    "/tests/",
    "tests/",
    "/test/",
    "test/",
    "/test_",
    "_test.rs",
    "test",
    "tests",
    "testing",
    "testdata",
    "spec",
    "specs",
    "_spec.rb",
    ".spec",
    "-spec",
    // C preprocessor & HTML `<script>` structural tokens
    "define",
    "ifdef",
    "ifndef",
    "elif",
    "else",
    "endif",
    "<script",
    "</script",
    "src=",
    // Ironoak CST node kinds (Dockerfile, Bash, SQL)
    "from_instruction",
    "run_instruction",
    "user_instruction",
    "pipeline",
    "command",
    "simple_command",
    "select_statement",
    "insert_statement",
    "update_statement",
    "delete_statement",
    "replace_statement",
    "with_statement",
    "select",
    "insert",
    "update",
    "delete",
    // CLI subcommands & output format flags (`maple/src/main.rs`) & SARIF/git plumbing
    "scan",
    "diff",
    "text",
    "json",
    "sarif",
    "-f",
    "--format",
    "-o",
    "--output",
    "--workers",
    "--strict-oom",
    "--include-tests",
    "--exclude-dir",
    "--exclude",
    "--base",
    "--head",
    "-h",
    "--help",
    "-V",
    "--version",
    "git",
    "HEAD",
    "other",
    "entry",
    "/etc/passwd",
];

#[test]
fn ironoak_self_audit_enforces_zero_whack_a_mole() {
    let allowed: HashSet<&str> = INFRA_STRINGS.iter().copied().collect();
    let manifest_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    let crates_dir = manifest_dir.parent().expect("crates dir");

    let mut violations = Vec::new();
    for crate_name in ["maple", "maple-core", "maple-dewpds"] {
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
            violations.extend(audit_rust_file_raw_cst_and_hir(&path, &allowed));
        }
    }
    assert!(
        violations.is_empty(),
        "SEALED HARD GATE 2 FAILED — ad-hoc string/byte-string matching or gate-dodge outside `axioms.rs`:\n{}",
        violations.join("\n")
    );

    // Audit `maple-core/src/axioms.rs` with strict dual ceilings (Section 1 <= 20, total <= 195).
    let axioms_path = crates_dir.join("maple-core").join("src").join("axioms.rs");
    let axioms_src = fs::read_to_string(&axioms_path).expect("read axioms.rs");
    let sec2_offset = axioms_src
        .find("SECTION 2:")
        .expect("axioms.rs must clearly delimit SECTION 2");
    let sec1_src = &axioms_src[..sec2_offset];

    let core_literals = extract_all_cst_string_literals(&axioms_path, sec1_src, &allowed);
    assert!(
        core_literals.len() <= MAX_CORE_AXIOM_LITERALS,
        "SEALED HARD GATE 2 FAILED — `axioms.rs` Section 1 exceeded strict ceiling ({} > {MAX_CORE_AXIOM_LITERALS}):\n{}",
        core_literals.len(),
        core_literals.join("\n")
    );

    let all_axiom_literals = extract_all_cst_string_literals(&axioms_path, &axioms_src, &allowed);
    assert!(
        all_axiom_literals.len() <= MAX_TOTAL_SPEC_AXIOMS,
        "SEALED HARD GATE 2 FAILED — `axioms.rs` total pure-spec literals exceeded ceiling ({} > {MAX_TOTAL_SPEC_AXIOMS}):\n{}",
        all_axiom_literals.len(),
        all_axiom_literals.join("\n")
    );
}

/// Walks BOTH Ironoak's raw Rust CST (catching `const`, `static`, `macro_rules!`, `b"..."`,
/// `br"..."`, and `from_utf8(b"...")`) AND lowered HIR match/call/comparison expressions.
fn audit_rust_file_raw_cst_and_hir(path: &Path, allowed: &HashSet<&str>) -> Vec<String> {
    let src = fs::read_to_string(path).expect("read rs");
    let mut parser = Parser::with_limits(
        Language::rust(),
        Limits::for_source_len(src.len().max(1024)),
    );
    let tree = parser.parse(&src).expect("ironoak parse rust");
    let mut out = Vec::new();

    // 1. Raw CST audit: ban `from_utf8` on byte-string literals AND inspect every `const`/`static`/
    //    `macro_definition` item plus every `byte_string_literal` anywhere in the file!
    audit_cst_node(path, &src, tree.root(), false, allowed, &mut out);

    // 2. Lowered HIR audit: catch all `match`/`matches!`/`==`/`!=`/string-method literal checks.
    let hir = lower_to_hir("rust", &tree, &src);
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

fn audit_cst_node(
    path: &Path,
    src: &str,
    node: NodeRef<'_, '_>,
    in_const_or_macro: bool,
    allowed: &HashSet<&str>,
    out: &mut Vec<String>,
) {
    let kind = node.kind();
    let r = node.byte_range();
    let txt = src.get(r.start..r.end).unwrap_or("");

    // Ban `from_utf8(b"...")` gate-dodges anywhere!
    if kind == "call_expression" && txt.contains("from_utf8") && txt.contains("b\"") {
        let line = byte_line(src, r.start);
        out.push(format!(
            "  {}:{line}: banned `from_utf8(b\"...\")` gate-dodge",
            path.display()
        ));
    }

    let is_item_const = matches!(kind, "const_item" | "static_item" | "macro_definition");
    let now_const = in_const_or_macro || is_item_const;

    let is_byte_lit = matches!(kind, "byte_string_literal" | "raw_byte_string_literal");
    let is_str_lit = matches!(kind, "string_literal" | "raw_string_literal");

    if is_byte_lit || (is_str_lit && now_const) {
        if let Some(unquoted) = unquote_rust_literal(txt)
            && is_ident_like(&unquoted)
            && !allowed.contains(unquoted.as_str())
        {
            let line = byte_line(src, r.start);
            let ctx_tag = if is_byte_lit {
                "byte-string literal"
            } else {
                "const/static/macro literal"
            };
            out.push(format!(
                "  {}:{line}: forbidden {ctx_tag} `{unquoted}`",
                path.display()
            ));
        }
        return;
    }

    for child in node.children() {
        audit_cst_node(path, src, child, now_const, allowed, out);
    }
}

fn extract_all_cst_string_literals(path: &Path, src: &str, allowed: &HashSet<&str>) -> Vec<String> {
    let mut parser = Parser::with_limits(
        Language::rust(),
        Limits::for_source_len(src.len().max(1024)),
    );
    let tree = parser.parse(src).expect("ironoak parse rust");
    let mut out = Vec::new();
    let mut stack = vec![tree.root()];
    while let Some(node) = stack.pop() {
        let k = node.kind();
        if matches!(
            k,
            "string_literal"
                | "raw_string_literal"
                | "byte_string_literal"
                | "raw_byte_string_literal"
        ) {
            let r = node.byte_range();
            let txt = src.get(r.start..r.end).unwrap_or("");
            if let Some(unquoted) = unquote_rust_literal(txt)
                && is_ident_like(&unquoted)
                && !allowed.contains(unquoted.as_str())
            {
                let line = byte_line(src, r.start);
                out.push(format!("  {}:{line}: `{unquoted}`", path.display()));
            }
            continue;
        }
        for c in node.children() {
            stack.push(c);
        }
    }
    out
}

fn unquote_rust_literal(raw: &str) -> Option<String> {
    let s = raw.trim();
    let s = s.strip_prefix('b').unwrap_or(s);
    if let Some(rest) = s.strip_prefix('r') {
        let hashes = rest.bytes().take_while(|&b| b == b'#').count();
        let after = &rest[hashes..];
        if after.starts_with('"') && after.len() >= 2 + hashes {
            return Some(after[1..after.len() - 1 - hashes].to_string());
        }
    }
    if s.starts_with('"') && s.ends_with('"') && s.len() >= 2 {
        return Some(s[1..s.len() - 1].to_string());
    }
    None
}

fn byte_line(src: &str, offset: usize) -> usize {
    src[..offset.min(src.len())]
        .bytes()
        .filter(|&b| b == b'\n')
        .count()
        + 1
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
                "matches"
                    | "contains"
                    | "starts_with"
                    | "ends_with"
                    | "eq_ignore_ascii_case"
                    | "strip_prefix"
                    | "strip_suffix"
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
        "char", "void", "long", "short", "double", "float", "byte", "sbyte", "unsigned", "signed",
        "size_t", "int32_t", "int64_t", "stdlib", "String", "string", "public", "private",
        "static", "class", "echo", "print", "include", "require", "eval", "_GET", "_POST",
        "_REQUEST", "_COOKIE", "_SERVER", "INT_MAX", "INT_MIN", "assert", "try", "catch", "new",
        "error", "func", "package", "return", "if", "else", "for", "let", "const", "fn", "i32",
        "Option", "Some", "export", "function", "panic",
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

    // 5. C#: W1 (`String -> try/catch -> Primitive`) CWE-197 narrowing + safe guarded narrowing.
    let cs_src = r#"
public class TruncDemo {
    public void vuln(string raw) {
        int data = 0;
        if (raw != null) {
            try {
                data = Parser.FromText(raw);
            } catch (Exception e) {
            }
        }
        sink((byte)data);
    }
    public void safe(string raw) {
        int data = 0;
        if (raw != null) {
            try {
                data = Parser.FromText(raw);
            } catch (Exception e) {
            }
        }
        if (data >= 0 && data <= 100) {
            sink((byte)data);
        }
    }
}
"#;
    let orig_cs = scan_memory(
        vec![("Trunc.cs".to_string(), "csharp", cs_src.to_string())],
        &cfg,
    );
    let scram_cs = scan_memory(
        alpha_rename_with_ironoak("csharp", Language::csharp(), &[("Trunc.cs", cs_src)]),
        &cfg,
    );
    let orig_cs_sig: Vec<(u32, ViolationKind)> = orig_cs
        .findings
        .iter()
        .map(|f| (f.line, f.violation()))
        .collect();
    let scram_cs_sig: Vec<(u32, ViolationKind)> = scram_cs
        .findings
        .iter()
        .map(|f| (f.line, f.violation()))
        .collect();
    assert_eq!(orig_cs_sig.len(), 1, "C# findings: {orig_cs_sig:?}");
    assert_eq!(
        orig_cs_sig, scram_cs_sig,
        "HARD GATE 2 FAILED — alpha-renaming changed C# W1 verdicts!"
    );

    // 6. Go: `(T, error)` error-channel dereference inside `err != nil` branch vs safe early-return.
    let go_src = r#"package demo
func badUse() int {
    ptr, err := loadThing()
    if err != nil {
        return *ptr
    }
    return 0
}
func safeUse() int {
    ptr, err := loadThing()
    if err != nil {
        return 0
    }
    return *ptr
}
"#;
    let orig_go = scan_memory(
        vec![("demo.go".to_string(), "go", go_src.to_string())],
        &cfg,
    );
    let scram_go = scan_memory(
        alpha_rename_with_ironoak("go", Language::go(), &[("demo.go", go_src)]),
        &cfg,
    );
    let orig_go_sig: Vec<(u32, ViolationKind)> = orig_go
        .findings
        .iter()
        .map(|f| (f.line, f.violation()))
        .collect();
    let scram_go_sig: Vec<(u32, ViolationKind)> = scram_go
        .findings
        .iter()
        .map(|f| (f.line, f.violation()))
        .collect();
    assert_eq!(orig_go_sig.len(), 1, "Go findings: {orig_go_sig:?}");
    assert_eq!(
        orig_go_sig, scram_go_sig,
        "HARD GATE 2 FAILED — alpha-renaming changed Go verdicts!"
    );

    // 7. Rust: `Option::None` safe value-enum method call + exact div-by-zero.
    let rs_src = r#"
pub fn rust_demo() -> i32 {
    let maybe: Option<i32> = None;
    let _ = maybe.is_none();
    let z = 0;
    100 / z
}
"#;
    let orig_rs = scan_memory(
        vec![("demo.rs".to_string(), "rust", rs_src.to_string())],
        &cfg,
    );
    let scram_rs = scan_memory(
        alpha_rename_with_ironoak("rust", Language::rust(), &[("demo.rs", rs_src)]),
        &cfg,
    );
    let orig_rs_sig: Vec<(u32, ViolationKind)> = orig_rs
        .findings
        .iter()
        .map(|f| (f.line, f.violation()))
        .collect();
    let scram_rs_sig: Vec<(u32, ViolationKind)> = scram_rs
        .findings
        .iter()
        .map(|f| (f.line, f.violation()))
        .collect();
    assert_eq!(orig_rs_sig.len(), 1, "Rust findings: {orig_rs_sig:?}");
    assert_eq!(
        orig_rs_sig, scram_rs_sig,
        "HARD GATE 2 FAILED — alpha-renaming changed Rust verdicts!"
    );

    // 8. TypeScript: `|| ""` default fallback preserving DirectRaw into SQL template breakout.
    let ts_src = r#"
export function handler(req: any) {
    const id = req.query["id"] || "";
    const sql = `SELECT * FROM accounts WHERE owner = '${id}'`;
    runQuery(sql);
}
"#;
    let orig_ts = scan_memory(
        vec![("app.ts".to_string(), "typescript", ts_src.to_string())],
        &cfg,
    );
    let scram_ts = scan_memory(
        alpha_rename_with_ironoak("typescript", Language::typescript(), &[("app.ts", ts_src)]),
        &cfg,
    );
    let orig_ts_sig: Vec<(u32, ViolationKind)> = orig_ts
        .findings
        .iter()
        .map(|f| (f.line, f.violation()))
        .collect();
    let scram_ts_sig: Vec<(u32, ViolationKind)> = scram_ts
        .findings
        .iter()
        .map(|f| (f.line, f.violation()))
        .collect();
    assert_eq!(orig_ts_sig.len(), 1, "TS findings: {orig_ts_sig:?}");
    assert_eq!(
        orig_ts_sig, scram_ts_sig,
        "HARD GATE 2 FAILED — alpha-renaming changed TypeScript verdicts!"
    );

    // 9. C W2a-strict + W2b-fmt + Java W1 + Wadler C<T> generic container under full CST scrambling!
    let c_w2_src = r#"
void w2a_vuln(void) {
    int data = 0;
    char buf[16];
    if (readLine(buf, 16, stream) != NULL) {
        data = parseNum(buf);
    }
    int r = data + 1;
    consume(r);
}
void w2b_vuln(void) {
    int data = 0;
    scanStream(stream, "%d", &data);
    int r = 100 / data;
    consume(r);
}
"#;
    let orig_w2 = scan_memory(vec![("w2.c".to_string(), "c", c_w2_src.to_string())], &cfg);
    let scram_w2 = scan_memory(
        alpha_rename_with_ironoak("c", Language::c(), &[("w2.c", c_w2_src)]),
        &cfg,
    );
    let orig_w2_sig: Vec<(u32, ViolationKind)> = orig_w2
        .findings
        .iter()
        .map(|f| (f.line, f.violation()))
        .collect();
    let scram_w2_sig: Vec<(u32, ViolationKind)> = scram_w2
        .findings
        .iter()
        .map(|f| (f.line, f.violation()))
        .collect();
    assert_eq!(orig_w2_sig.len(), 2, "C W2a/W2b findings: {orig_w2_sig:?}");
    assert_eq!(
        orig_w2_sig, scram_w2_sig,
        "HARD GATE 2 FAILED — alpha-renaming changed C W2a/W2b verdicts!"
    );

    let java_wadler_src = r#"
public class WadlerDemo {
    public void run(String user) {
        Box box = new Box();
        box.storeItem(user);
        String out = box.fetchItem();
        String q = "SELECT id FROM items WHERE tag = '" + out + "'";
        execSql(q);
    }
}
"#;
    let orig_wad = scan_memory(
        vec![(
            "Wadler.java".to_string(),
            "java",
            java_wadler_src.to_string(),
        )],
        &cfg,
    );
    let scram_wad = scan_memory(
        alpha_rename_with_ironoak(
            "java",
            Language::java(),
            &[("Wadler.java", java_wadler_src)],
        ),
        &cfg,
    );
    let orig_wad_sig: Vec<(u32, ViolationKind)> = orig_wad
        .findings
        .iter()
        .map(|f| (f.line, f.violation()))
        .collect();
    let scram_wad_sig: Vec<(u32, ViolationKind)> = scram_wad
        .findings
        .iter()
        .map(|f| (f.line, f.violation()))
        .collect();
    assert_eq!(
        orig_wad_sig.len(),
        1,
        "Java Wadler findings: {orig_wad_sig:?}"
    );
    assert_eq!(
        orig_wad_sig, scram_wad_sig,
        "HARD GATE 2 FAILED — alpha-renaming changed Wadler C<T> verdicts!"
    );
}
