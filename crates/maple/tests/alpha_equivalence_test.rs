//! **Hard Gate 2: Anti-Cheating Alpha-Equivalence & Zero-Framework-Name Audit Tests.**
//!
//! Mechanically guarantees Maple CANNOT regress into framework whack-a-mole:
//! 1. `zero_framework_names_in_analyzer_source` scans every `.rs` source file in
//!    `maple-core`, `maple-graph`, `maple-oracle`, and `maple-prover` and fails
//!    if ANY third-party framework identifier sneaks in.
//! 2. `alpha_equivalence_*` scrambles EVERY non-stdlib identifier in test programs
//!    (`HttpResponse`, `url_has_allowed_host_and_scheme`, `cursor`, `execute`,
//!    `request`, `GET`, `path`, function/param/helper names -> `sym_0`, `sym_1`, ...)
//!    and asserts Maple produces the EXACT SAME proven violations and lines!
//! 3. `kernel_rejects_forged_proofs` directly attacks Hard Gate 1 with forged
//!    `ProofObject`s against guarded/safe code (`#ifdef/#else`, `for (int i = 0)`,
//!    bounds guards, repo-defined URL validators) and proves the Kernel rejects all.

use std::fs;
use std::path::Path;

use maple::{
    ConcreteVal, EntryKind, EntryPoint, GraphConfig, ProofObject, ViolationKind, scan_memory,
};

#[test]
fn zero_framework_names_in_analyzer_source() {
    let forbidden = [
        "django",
        "flask",
        "fastapi",
        "gin.Context",
        "DefaultQuery",
        "PostForm",
        "axum",
        "ZEND_ASSERT",
        "BaseCommand",
        "url_has_allowed_host_and_scheme",
        "HttpResponse",
        "HttpResponseRedirect",
        "mark_safe",
        "format_html",
        "CursorWrapper",
        "responseText",
        "express",
        "GetMapping",
        "PostMapping",
        "api_view",
        "re_path",
        "HandleFunc",
        "request.GET",
        "request.POST",
    ];

    let manifest_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    let crates_dir = manifest_dir.parent().expect("crates dir");
    let audited = ["maple-core", "maple-graph", "maple-oracle", "maple-prover"];

    let mut hits = Vec::new();
    for crate_name in audited {
        let src_dir = crates_dir.join(crate_name).join("src");
        for entry in fs::read_dir(&src_dir).expect("read src dir") {
            let path = entry.expect("dir entry").path();
            if path.extension().and_then(|e| e.to_str()) != Some("rs") {
                continue;
            }
            let content = fs::read_to_string(&path).expect("read rs");
            // Strip doc/line comments before checking executable code!
            let code_only: String = content
                .lines()
                .map(|l| l.split("//").next().unwrap_or(""))
                .collect::<Vec<_>>()
                .join("\n");
            for needle in forbidden {
                if code_only.contains(needle) {
                    hits.push(format!(
                        "{} contains forbidden framework identifier `{needle}`",
                        path.display()
                    ));
                }
            }
        }
    }

    assert!(
        hits.is_empty(),
        "HARD GATE 2 FAILED — whack-a-mole framework identifier found:\n{}",
        hits.join("\n")
    );
}

#[test]
fn alpha_equivalence_p1_web_and_repo_validator() {
    let original_urls = r#"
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
]
"#;

    let original_views = r#"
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
"#;

    // Scramble EVERY non-stdlib identifier into opaque symbols `sym_0..sym_N`!
    let replacements = [
        ("ext_framework", "sym_pkg0"),
        ("urlpatterns", "sym_tbl1"),
        ("url_has_allowed_host_and_scheme", "sym_chk2"),
        ("HttpResponseRedirect", "sym_redir3"),
        ("HttpResponse", "sym_resp4"),
        ("build_user_query", "sym_hlp5"),
        ("search_via_helper", "sym_fn6"),
        ("search_users", "sym_fn7"),
        ("ping_host", "sym_fn8"),
        ("greet_user", "sym_fn9"),
        ("download_file", "sym_fn10"),
        ("safe_jump_next", "sym_fn11"),
        ("jump_next", "sym_fn12"),
        ("safe_sql", "sym_fn13"),
        ("safe_html", "sym_fn14"),
        ("connection", "sym_db15"),
        ("execute", "sym_ex16"),
        ("request", "sym_req17"),
        ("views", "sym_mod18"),
        ("path", "sym_reg19"),
        ("GET", "sym_g20"),
        ("POST", "sym_p21"),
    ];

    let mut scrambled_urls = original_urls.to_string();
    let mut scrambled_views = original_views.to_string();
    for (from, to) in replacements {
        scrambled_urls = scrambled_urls.replace(from, to);
        // Preserve `os.path.join` stdlib call while renaming route `path` in urls.py!
        if from != "path" {
            scrambled_views = scrambled_views.replace(from, to);
        }
    }

    let orig_report = scan_memory(
        vec![
            (
                "app/urls.py".to_string(),
                "python",
                original_urls.to_string(),
            ),
            (
                "app/views.py".to_string(),
                "python",
                original_views.to_string(),
            ),
        ],
        &GraphConfig::default(),
    );
    let scram_report = scan_memory(
        vec![
            ("app/urls.py".to_string(), "python", scrambled_urls),
            ("app/views.py".to_string(), "python", scrambled_views),
        ],
        &GraphConfig::default(),
    );

    let orig_sig: Vec<(u32, ViolationKind)> = orig_report
        .findings
        .iter()
        .map(|f| (f.line, f.violation()))
        .collect();
    let scram_sig: Vec<(u32, ViolationKind)> = scram_report
        .findings
        .iter()
        .map(|f| (f.line, f.violation()))
        .collect();

    assert_eq!(
        orig_sig.len(),
        6,
        "expected exactly 6 P1 witnesses (0 FPs on safe_jump_next / safe_sql / safe_html), got:\n{}",
        maple::format_text(&orig_report)
    );
    assert_eq!(
        orig_sig, scram_sig,
        "HARD GATE 2 FAILED — alpha-renaming framework identifiers changed Maple's verdicts!\norig={orig_sig:?}\nscram={scram_sig:?}"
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

    // 1. Forge a DoubleFree proof across `#ifdef WIN32 / #else` -> Kernel MUST reject!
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
        inputs: vec![],
        attack_inputs: None,
        fail_alloc_at: None,
        pp_env: vec![],
        target_line: 10,
        claimed_violation: ViolationKind::DoubleFree,
    };
    assert!(
        maple::verify_proof(&graph, &forged_df).is_none(),
        "Kernel MUST reject forged #ifdef/#else double-free!"
    );

    // 2. Forge an UninitRead proof on `for (i = 0; ...)` -> Kernel MUST reject!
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
        inputs: vec![],
        attack_inputs: None,
        fail_alloc_at: None,
        pp_env: vec![],
        target_line: 18,
        claimed_violation: ViolationKind::UninitRead,
    };
    assert!(
        maple::verify_proof(&graph, &forged_uninit).is_none(),
        "Kernel MUST reject forged loop-initialized uninit read!"
    );

    // 3. Forge a BufferOverflow proof with `idx = 16` against guarded `safe_bounds` -> Kernel MUST reject!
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
        inputs: vec![("idx".to_string(), ConcreteVal::Int(16))],
        attack_inputs: None,
        fail_alloc_at: None,
        pp_env: vec![],
        target_line: 26,
        claimed_violation: ViolationKind::BufferOverflow,
    };
    assert!(
        maple::verify_proof(&graph, &forged_bof).is_none(),
        "Kernel MUST reject forged BufferOverflow when bounds guard executes!"
    );
}
