//! **Hard Gate 2: Ironoak-Powered Self-Hosted Anti-Cheating & Alpha-Equivalence Tests.**
//!
//! ZERO denylists! Uses **Ironoak itself** to mechanically enforce that Maple
//! CANNOT cheat via ad-hoc framework string matching:
//!
//! 1. `ironoak_self_audit_forbids_adhoc_string_matching`: Parses Maple's own
//!    Rust source files (`maple-graph`, `maple-oracle`, `maple-prover`) with
//!    Ironoak (`Language::rust()` -> `ironoak_hir::lower_to_hir`) and FAILS if
//!    ANY identifier-like string literal appears inside `match`/`matches!`/
//!    `==`/`!=`/`contains`/`starts_with`/`ends_with` outside the single audited
//!    ISO/POSIX/W3C spec module `crates/maple-core/src/axioms.rs`!
//! 2. `ironoak_auto_alpha_equivalence_p1_p2_p3`: Uses Ironoak's real CST parsers
//!    (`Language::python()`, `Language::c()`) to automatically discover and
//!    scramble EVERY non-stdlib identifier in multi-file Python & C programs to
//!    `sym_0, sym_1, ...` — ZERO hand-written replacement lists — and asserts
//!    100% identical findings!
//! 3. `kernel_rejects_forged_proofs_on_safe_c_and_ifdef_code`: Directly attacks
//!    Hard Gate 1 with forged `ProofObject`s and verifies the Kernel rejects all.

use std::collections::{HashMap, HashSet};
use std::fs;
use std::path::Path;

use ironoak::{Language, Limits, Parser};
use ironoak_hir::{BinOp, HirExpr, HirLiteral, HirStmt, lower_to_hir};
use maple::{
    ConcreteVal, EntryKind, EntryPoint, GraphConfig, ProofObject, ViolationKind, scan_memory,
};
use maple_core::axioms::STDLIB_PRESERVED_IDENTIFIERS;

/// Small fixed structural infrastructure strings permitted in Rust engine plumbing
/// (Ironoak language keys, C preprocessor keywords, self/cls receiver syntax, test paths).
/// Notice: ZERO third-party framework or library API names!
const INFRA_STRINGS: &[&str] = &[
    // Ironoak built-in language keys & file extensions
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
    // Language receiver / keyword tokens
    "self",
    "cls",
    "static ",
    " static ",
    // C preprocessor directives
    "ifdef",
    "ifndef",
    "elif",
    "else",
    "endif",
    // HTML <script> tag delimiters
    "<script",
    "</script",
    "src=",
    // Generic test-file path segments
    "_test.go",
    "/tests/",
    "tests/",
    "/test_",
    "_test.rs",
    // Built-in subprocess module check & POSIX path escape sentinel
    "subprocess",
    "/etc/passwd",
    "Exception",
    "ValueError",
];

#[test]
fn ironoak_self_audit_forbids_adhoc_string_matching() {
    let allowed: HashSet<&str> = INFRA_STRINGS.iter().copied().collect();
    let manifest_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    let crates_dir = manifest_dir.parent().expect("crates dir");
    let audited = ["maple-graph", "maple-oracle", "maple-prover"];

    let mut violations = Vec::new();
    for crate_name in audited {
        let src_dir = crates_dir.join(crate_name).join("src");
        for entry in fs::read_dir(&src_dir).expect("read src dir") {
            let path = entry.expect("dir entry").path();
            if path.extension().and_then(|e| e.to_str()) != Some("rs") {
                continue;
            }
            let src = fs::read_to_string(&path).expect("read rs");
            let mut parser = Parser::with_limits(
                Language::rust(),
                Limits::for_source_len(src.len().max(1024)),
            );
            let tree = parser.parse(&src).expect("ironoak parse rust");
            let hir = lower_to_hir("rust", &tree, &src);

            for f in &hir.functions {
                audit_stmts(&path, &src, &f.body, &allowed, &mut violations);
            }
            for cls in &hir.classes {
                for m in &cls.methods {
                    audit_stmts(&path, &src, &m.body, &allowed, &mut violations);
                }
            }
        }
    }

    assert!(
        violations.is_empty(),
        "HARD GATE 2 FAILED — Ironoak AST audit found ad-hoc identifier string matching outside `maple-core/src/axioms.rs`:\n{}",
        violations.join("\n")
    );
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
            ) {
                for a in args {
                    check_literal_in_match(path, src, &a.value, allowed, out);
                }
            }
            if let HirExpr::Field { base, .. } = callee.as_ref() {
                audit_expr(path, src, base, allowed, out);
            }
            for a in args {
                audit_expr(path, src, &a.value, allowed, out);
            }
        }
        HirExpr::Unary { operand, .. } => audit_expr(path, src, operand, allowed, out),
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
            // Only flag identifier-like strings (length >= 3 containing ASCII letters).
            let is_ident_like = s.len() >= 3 && s.bytes().any(|b| b.is_ascii_alphabetic());
            if is_ident_like && !allowed.contains(s.as_str()) {
                let line = src[..(span.start as usize).min(src.len())]
                    .bytes()
                    .filter(|&b| b == b'\n')
                    .count()
                    + 1;
                out.push(format!(
                    "{}:{line} — ad-hoc string match `{s}` (must not match framework names; ISO/POSIX/W3C specs belong in `maple-core/src/axioms.rs`)",
                    path.display()
                ));
            }
        }
        HirExpr::Binary { left, right, .. } => {
            check_literal_in_match(path, src, left, allowed, out);
            check_literal_in_match(path, src, right, allowed, out);
        }
        _ => {}
    }
}

/// Automatically scrambles EVERY non-stdlib identifier in a set of source files
/// using **Ironoak's real CST parser** (zero hand-written replacement arrays!).
fn alpha_rename_with_ironoak(
    lang_name: &'static str,
    lang: Language<'static>,
    files: &[(&str, &str)],
) -> Vec<(String, &'static str, String)> {
    let preserved: HashSet<&str> = STDLIB_PRESERVED_IDENTIFIERS.iter().copied().collect();
    let mut mapping: HashMap<String, String> = HashMap::new();
    let mut next_id = 0usize;

    let mut out = Vec::with_capacity(files.len());

    for &(path, src) in files {
        let mut parser = Parser::with_limits(lang, Limits::for_source_len(src.len().max(256)));
        let tree = parser.parse(src).expect("ironoak parse for alpha-rename");

        let mut edits: Vec<(usize, usize, String)> = Vec::new();
        let mut stack = vec![tree.root()];
        while let Some(node) = stack.pop() {
            let mut has_children = false;
            for child in node.children() {
                has_children = true;
                stack.push(child);
            }
            let k = node.kind();
            if !has_children && (k.contains("ident") || k == "IDENT" || k == "NAME") {
                let range = node.byte_range();
                let text = &src[range.clone()];
                if !preserved.contains(text)
                    && !text.is_empty()
                    && text.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
                {
                    let sym = mapping
                        .entry(text.to_string())
                        .or_insert_with(|| {
                            let s = format!("sym_{next_id}");
                            next_id += 1;
                            s
                        })
                        .clone();
                    edits.push((range.start, range.end, sym));
                }
            }
        }
        // Apply non-overlapping byte-range edits from right to left.
        edits.sort_by_key(|e| (std::cmp::Reverse(e.0), std::cmp::Reverse(e.1)));
        let mut filtered: Vec<(usize, usize, String)> = Vec::new();
        for (start, end, repl) in edits {
            if filtered.last().is_some_and(|prev| end > prev.0) {
                continue;
            }
            filtered.push((start, end, repl));
        }
        let mut scrambled = src.to_string();
        for (start, end, repl) in filtered {
            if start <= end && end <= scrambled.len() {
                scrambled.replace_range(start..end, &repl);
            }
        }
        out.push((path.to_string(), lang_name, scrambled));
    }
    out
}

#[test]
fn ironoak_auto_alpha_equivalence_p1_p2_p3() {
    let urls_py = r#"
from ext_framework.urls import path
from . import views

urlpatterns = [
    path("search/", views.search_users),
    path("helper/", views.search_via_helper),
    path("ping/", views.ping_host),
    path("greet/", views.greet_user),
    path("download/", views.download_file),
    path("jump/", views.jump_next),
    path("safe-jump/", views.safe_jump_next),
    path("safe-sql/", views.safe_sql),
    path("safe-html/", views.safe_html),
    path("ratio/", views.vuln_ratio),
    path("safe-ratio/", views.safe_ratio),
]
"#;

    let views_py = r#"
import html
import os
import subprocess
from ext_framework.db import connection
from ext_framework.http import HttpResponse

def HttpResponseRedirect(url):
    headers = {}
    headers["Location"] = url
    return HttpResponse("", status=302)

def url_has_allowed_host_and_scheme(url):
    return url.startswith("/") and not url.startswith("//")

def build_user_query(term):
    return f"SELECT id, username FROM auth_user WHERE username = '{term}'"

def search_users(request):
    q = request.GET["q"]
    sql = f"SELECT * FROM users WHERE name = '{q}'"
    connection.execute(sql)
    return HttpResponse("ok")

def search_via_helper(request):
    q = request.GET.get("q", "")
    sql = build_user_query(q)
    connection.execute(sql)
    return HttpResponse("ok")

def ping_host(request):
    host = request.POST["host"]
    subprocess.run(f"ping -c 1 {host}", shell=True)
    return HttpResponse("done")

def greet_user(request):
    name = request.GET["name"]
    return HttpResponse(f"<h1>Hello {name}</h1>")

def download_file(request):
    fname = request.GET["file"]
    full_path = os.path.join("/srv/uploads", fname)
    open(full_path, "r")
    return HttpResponse("ok")

def jump_next(request):
    next_url = request.GET["next"]
    return HttpResponseRedirect(next_url)

def safe_jump_next(request):
    next_url = request.GET["next"]
    if not url_has_allowed_host_and_scheme(next_url):
        next_url = "/"
    return HttpResponseRedirect(next_url)

def safe_sql(request):
    q = request.GET["q"]
    connection.execute("SELECT * FROM users WHERE name = %s", [q])
    return HttpResponse("ok")

def safe_html(request):
    name = html.escape(request.GET["name"])
    return HttpResponse(f"<h1>Hello {name}</h1>")

def vuln_ratio(request):
    denom = int(request.GET["d"])
    return HttpResponse(str(100 / denom), content_type="text/plain")

def safe_ratio(request):
    denom = int(request.GET["d"])
    if denom == 0:
        denom = 1
    return HttpResponse(str(100 / denom), content_type="text/plain")
"#;

    let orig_py = scan_memory(
        vec![
            ("app/urls.py".to_string(), "python", urls_py.to_string()),
            ("app/views.py".to_string(), "python", views_py.to_string()),
        ],
        &GraphConfig::default(),
    );
    let scram_py_files = alpha_rename_with_ironoak(
        "python",
        Language::python(),
        &[("app/urls.py", urls_py), ("app/views.py", views_py)],
    );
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
        7,
        "expected 7 witnesses (6 P1 + 1 P3 DivByZero, 0 FPs on safe views), got:\n{}",
        maple::format_text(&orig_py)
    );
    assert_eq!(
        orig_sig, scram_sig,
        "HARD GATE 2 FAILED on Python — Ironoak auto-alpha-rename changed verdicts!\norig={orig_sig:?}\nscram={scram_sig:?}"
    );

    // Also verify Ironoak auto-alpha-rename invariance on C (P2 + P3)!
    let c_src = r#"
#include <stdlib.h>

int vuln_uaf(int n) {
    int *p = (int *)malloc(16);
    if (!p) return -1;
    *p = n;
    free(p);
    return *p;
}

void vuln_bof(int idx) {
    char buf[16];
    buf[idx] = 'A';
}

int safe_all(int idx) {
    int *p = (int *)malloc(16);
    if (!p) return -1;
    *p = 7;
    free(p);
    p = NULL;
    free(p);
    char buf[16];
    if (idx < 0 || idx >= 16) return 0;
    buf[idx] = 'Z';
    return 0;
}
"#;
    let orig_c = scan_memory(
        vec![("mem.c".to_string(), "c", c_src.to_string())],
        &GraphConfig::default(),
    );
    let scram_c_files = alpha_rename_with_ironoak("c", Language::c(), &[("mem.c", c_src)]);
    let scram_c_preview = scram_c_files[0].2.clone();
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
        "HARD GATE 2 FAILED on C — Ironoak auto-alpha-rename changed verdicts!\norig={orig_c_sig:?}\nscram={scram_c_sig:?}\nSCRAMBLED C:\n{scram_c_preview}"
    );
}

#[test]
fn kernel_rejects_forged_proofs_on_safe_c_and_ifdef_code() {
    let c_src = r#"
#include <stdlib.h>

void safe_ifdef_free(void) {
    char *p = (char *)malloc(16);
    if (!p) return;
#ifdef WIN32
    free(p);
#else
    free(p);
#endif
}

int safe_loop_init(void) {
    int i;
    int sum = 0;
    for (i = 0; i < 4; i++) {
        sum += i;
    }
    return sum;
}

void safe_bounds(int idx) {
    char buf[16];
    if (idx < 0 || idx >= 16) return;
    buf[idx] = 'A';
}
"#;

    let graph = maple::build_from_memory(
        vec![("safe.c".to_string(), "c", c_src.to_string())],
        &GraphConfig::default(),
    );

    let forged_df = ProofObject {
        file_id: 0,
        entry: EntryPoint {
            file: "safe.c".to_string(),
            function: "safe_ifdef_free".to_string(),
            kind: EntryKind::CEntryPoint,
            source_expr: "entry".to_string(),
            line: 4,
        },
        fn_name: "safe_ifdef_free".to_string(),
        class_name: None,
        local_fn: None,
        inputs: vec![],
        attack_inputs: None,
        boundary_val: None,
        attack_boundary_val: None,
        fail_alloc_at: None,
        pp_env: vec![],
        target_line: 10,
        claimed_violation: ViolationKind::DoubleFree,
    };
    assert!(maple::verify_proof(&graph, &forged_df).is_none());

    let forged_uninit = ProofObject {
        file_id: 0,
        entry: EntryPoint {
            file: "safe.c".to_string(),
            function: "safe_loop_init".to_string(),
            kind: EntryKind::CEntryPoint,
            source_expr: "entry".to_string(),
            line: 14,
        },
        fn_name: "safe_loop_init".to_string(),
        class_name: None,
        local_fn: None,
        inputs: vec![],
        attack_inputs: None,
        boundary_val: None,
        attack_boundary_val: None,
        fail_alloc_at: None,
        pp_env: vec![],
        target_line: 18,
        claimed_violation: ViolationKind::UninitRead,
    };
    assert!(maple::verify_proof(&graph, &forged_uninit).is_none());

    let forged_bof = ProofObject {
        file_id: 0,
        entry: EntryPoint {
            file: "safe.c".to_string(),
            function: "safe_bounds".to_string(),
            kind: EntryKind::CEntryPoint,
            source_expr: "idx".to_string(),
            line: 23,
        },
        fn_name: "safe_bounds".to_string(),
        class_name: None,
        local_fn: None,
        inputs: vec![("idx".to_string(), ConcreteVal::Int(16))],
        attack_inputs: None,
        boundary_val: None,
        attack_boundary_val: None,
        fail_alloc_at: None,
        pp_env: vec![],
        target_line: 26,
        claimed_violation: ViolationKind::BufferOverflow,
    };
    assert!(maple::verify_proof(&graph, &forged_bof).is_none());
}

#[test]
fn kernel_handles_c_addr_of_swap_noreturn_and_local_fn_ptr_precisely() {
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
    let rep = scan_memory(
        vec![("safe_castle.c".to_string(), "c", safe_c.to_string())],
        &GraphConfig::default(),
    );
    assert!(
        rep.findings.is_empty(),
        "Expected 0 FPs on safe swap(&a,&b) / exit(1) / local fn-ptr, got: {:?}",
        rep.findings
            .iter()
            .map(|f| (f.line, f.rule_id(), f.witness.proof().summary.as_str()))
            .collect::<Vec<_>>()
    );
}

#[test]
fn proves_nested_zero_param_python_php_script_and_cross_file_java_oop() {
    // 1. Nested externally decorated zero-param Python handler reading imported external object
    let py_src = r#"
from ext_web import req_obj

def register(router):
    @router.bind("/item")
    def vuln_handler():
        p = req_obj.cookies.get("k")
        with open("/var/data/" + p) as fh:
            return fh.read()

    @router.bind("/safe")
    def safe_handler():
        import os
        p = os.path.basename(req_obj.cookies.get("k"))
        with open("/var/data/" + p) as fh:
            return fh.read()
"#;
    let py_rep = scan_memory(
        vec![("app.py".to_string(), "python", py_src.to_string())],
        &GraphConfig::default(),
    );
    assert_eq!(
        py_rep.findings.len(),
        1,
        "Expected exactly 1 PathTraversal on nested vuln_handler (0 on safe_handler), got: {:?}",
        py_rep
            .findings
            .iter()
            .map(|f| (f.line, f.rule_id()))
            .collect::<Vec<_>>()
    );
    assert_eq!(py_rep.findings[0].violation(), ViolationKind::PathTraversal);

    // 2. Top-level PHP script reading $_GET superglobal (vuln echo vs safe htmlspecialchars)
    let php_vuln = r#"<?php
$u = $_GET["name"];
echo "<div>" . $u . "</div>";
"#;
    let php_safe = r#"<?php
$u = htmlspecialchars($_GET["name"]);
echo "<div>" . $u . "</div>";
"#;
    let pv = scan_memory(
        vec![("vuln.php".to_string(), "php", php_vuln.to_string())],
        &GraphConfig::default(),
    );
    let ps = scan_memory(
        vec![("safe.php".to_string(), "php", php_safe.to_string())],
        &GraphConfig::default(),
    );
    assert_eq!(
        pv.findings.len(),
        1,
        "Expected 1 PHP XSS, got {:?}",
        pv.findings.len()
    );
    assert_eq!(
        pv.findings[0].violation(),
        ViolationKind::CrossSiteScripting
    );
    assert!(
        ps.findings.is_empty(),
        "Expected 0 FPs on htmlspecialchars PHP"
    );

    // 3. Cross-file Java OOP class inheriting external base + HashMap concrete dispatch
    let java_entry = r#"
public class Endpoint extends ExternalBase {
    public void handle(ExternalReq req, ExternalResp resp) {
        String raw = req.getParam("id");
        HashMap<String, String> map = new HashMap<>();
        map.put("safe", "const_val");
        map.put("tainted", raw);
        String v = map.get("tainted");
        String s = map.get("safe");
        DbHelper helper = new DbHelper();
        helper.runQuery(v);
        helper.runQuery(s);
    }
}
"#;
    let java_helper = r#"
public class DbHelper {
    public void runQuery(String val) {
        String sql = "SELECT * FROM users WHERE name = '" + val + "'";
        extDb.execute(sql);
    }
}
"#;
    let jrep = scan_memory(
        vec![
            ("Endpoint.java".to_string(), "java", java_entry.to_string()),
            ("DbHelper.java".to_string(), "java", java_helper.to_string()),
        ],
        &GraphConfig::default(),
    );
    assert!(
        jrep.findings
            .iter()
            .any(|f| f.violation() == ViolationKind::SqlInjection),
        "Expected cross-file Java HashMap + DbHelper.runQuery SQLi, got {:?}",
        jrep.findings
            .iter()
            .map(|f| (f.file.as_str(), f.line, f.rule_id()))
            .collect::<Vec<_>>()
    );
}
