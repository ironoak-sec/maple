//! End-to-end Constructive Witness `(E, pi, x)` integration tests for Django + C.
//!
//! Proves BOTH:
//! 1. True positives across P1 (SQLi, CMDi, XSS, Path Traversal, Open Redirect),
//!    P2 (UAF, Double-Free, Null-Deref), and P3 (Buffer Overflow, int32 Overflow,
//!    Python HTTP Division-by-Zero) — every finding carrying a real `VerifiedWitness`.
//! 2. Zero false positives on safe Django views, real Django framework internals
//!    (`manage.py shell`, `CursorWrapper.execute`, `seq[-1]`, Python bigints,
//!    parameterized SQL, `subprocess.run([...])`, guarded redirects/divisions),
//!    and guarded C code.

use maple::{GraphConfig, Primitive, ViolationKind, WitnessInput, scan_memory};

#[test]
fn django_p1_vulnerable_views_produce_machine_checked_witnesses() {
    let urls_py = r#"
from django.urls import path
from . import views

urlpatterns = [
    path("search/", views.search_users),
    path("ping/", views.ping_host),
    path("greet/", views.greet_user),
    path("download/", views.download_file),
    path("jump/", views.jump_next),
    path("helper-search/", views.search_via_helper),
]
"#;

    let views_py = r#"
import os
import subprocess
from django.db import connection
from django.http import HttpResponse

def HttpResponseRedirect(url):
    headers = {}
    headers["Location"] = url
    return HttpResponse("", status=302)

def build_user_query(term):
    return f"SELECT id, username FROM auth_user WHERE username = '{term}'"

def search_users(request):
    q = request.GET["q"]
    sql = f"SELECT * FROM users WHERE name = '{q}'"
    with connection.cursor() as cursor:
        cursor.execute(sql)
    return HttpResponse("ok")

def search_via_helper(request):
    q = request.GET.get("q", "")
    sql = build_user_query(q)
    with connection.cursor() as cursor:
        cursor.execute(sql)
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
    with open(full_path, "r") as fh:
        return HttpResponse(fh.read(), content_type="text/plain")

def jump_next(request):
    next_url = request.GET["next"]
    return HttpResponseRedirect(next_url)
"#;

    let report = scan_memory(
        vec![
            ("app/urls.py".to_string(), "python", urls_py.to_string()),
            ("app/views.py".to_string(), "python", views_py.to_string()),
        ],
        &GraphConfig::default(),
    );

    let violations: Vec<ViolationKind> = report.findings.iter().map(|f| f.violation()).collect();
    assert!(
        violations
            .iter()
            .filter(|&&v| v == ViolationKind::SqlInjection)
            .count()
            == 2,
        "expected 2 SQLi witnesses (direct + 1-hop helper), got: {violations:?}"
    );
    assert!(violations.contains(&ViolationKind::CommandInjection));
    assert!(violations.contains(&ViolationKind::CrossSiteScripting));
    assert!(violations.contains(&ViolationKind::PathTraversal));
    assert!(violations.contains(&ViolationKind::OpenRedirect));
    assert_eq!(report.findings.len(), 6);

    for f in &report.findings {
        assert_eq!(f.primitive(), Primitive::P1DataflowGrammar);
        assert!(
            matches!(f.witness.input(), WitnessInput::Differential { .. }),
            "P1 finding must carry a differential witness input"
        );
        assert!(f.witness.proof().benign_eval.is_some());
        assert!(f.witness.proof().attack_eval.is_some());
    }
}

#[test]
fn django_safe_views_and_real_framework_idioms_produce_zero_false_positives() {
    let safe_django_py = r#"
import html
import os
import subprocess
import sys
from django.db import connection
from django.http import HttpResponse, HttpResponseRedirect
from django.utils.html import format_html
from django.utils.http import url_has_allowed_host_and_scheme

PASSWORD_FIELD = "password"

class Command(BaseCommand):
    def handle(self, **options):
        # Local manage.py shell CLI tool — NOT an HTTP endpoint!
        exec(sys.stdin.read(), globals())

class CursorWrapper:
    def execute(self, sql, params=None):
        # Internal DB driver plumbing — NOT an external HTTP entry point!
        return self.cursor.execute(sql, params)

def safe_parameterized_sql(request):
    q = request.GET["q"]
    with connection.cursor() as cursor:
        cursor.execute("SELECT * FROM users WHERE name = %s", [q])
    return HttpResponse("ok")

def safe_numeric_cast_sql(request):
    uid = int(request.GET["id"])
    with connection.cursor() as cursor:
        cursor.execute(f"SELECT * FROM users WHERE id = {uid}")
    return HttpResponse("ok")

def safe_subprocess_argv(request):
    host = request.GET["host"]
    subprocess.run(["ping", "-c", "1", host])
    return HttpResponse("ok")

def safe_escaped_html_and_json(request):
    name = request.GET["name"]
    safe_name = html.escape(name)
    _ = format_html("<b>{}</b>", name)
    _ = HttpResponse(f"<h1>{safe_name}</h1>")
    return HttpResponse(f'{{"name": "{name}"}}', content_type="application/json")

def safe_basename_file(request):
    fname = os.path.basename(request.GET["file"])
    full_path = os.path.join("/srv/uploads", fname)
    with open(full_path, "r") as fh:
        return HttpResponse(fh.read(), content_type="text/plain")

def safe_guarded_redirect(request):
    next_url = request.GET["next"]
    if not url_has_allowed_host_and_scheme(next_url, allowed_hosts={"example.com"}):
        return HttpResponseRedirect("/")
    return HttpResponseRedirect(next_url)

def safe_guarded_redirect_fallback(request):
    next_url = request.POST.get("next", request.GET.get("next"))
    if next_url and not url_has_allowed_host_and_scheme(
        url=next_url, allowed_hosts={request.get_host()}
    ):
        next_url = "/"
    return HttpResponseRedirect(next_url)

def safe_python_bigint_and_negative_index(request):
    n = int(request.GET["n"])
    # Python arbitrary-precision int NEVER overflows!
    huge = n + 2147483647
    items = [10, 20, 30]
    # Python negative index resolves len + (-1) == 2 (valid!)
    last = items[-1]
    return HttpResponse(str(huge + last), content_type="text/plain")
"#;

    let report = scan_memory(
        vec![(
            "app/safe_views.py".to_string(),
            "python",
            safe_django_py.to_string(),
        )],
        &GraphConfig::default(),
    );

    assert!(
        report.findings.is_empty(),
        "expected ZERO false positives on safe Django views & idioms, got:\n{}",
        maple::format_text(&report)
    );
}

#[test]
fn django_p3_division_by_zero_proven_vs_guarded() {
    let py_src = r#"
from django.http import HttpResponse

def vuln_ratio(request):
    denom = int(request.GET["d"])
    res = 100 / denom
    return HttpResponse(str(res), content_type="text/plain")

def safe_ratio_guard(request):
    denom = int(request.GET["d"])
    if denom == 0:
        return HttpResponse("zero", status=400)
    res = 100 / denom
    return HttpResponse(str(res), content_type="text/plain")

def safe_ratio_fallback(request):
    denom = int(request.GET["d"])
    if denom == 0:
        denom = 1
    res = 100 / denom
    return HttpResponse(str(res), content_type="text/plain")

def safe_ratio_try(request):
    denom = int(request.GET["d"])
    try:
        res = 100 / denom
    except ZeroDivisionError:
        res = 0
    return HttpResponse(str(res), content_type="text/plain")
"#;

    let report = scan_memory(
        vec![(
            "app/math_views.py".to_string(),
            "python",
            py_src.to_string(),
        )],
        &GraphConfig::default(),
    );

    assert_eq!(
        report.findings.len(),
        1,
        "expected exactly 1 P3 DivisionByZero witness, got:\n{}",
        maple::format_text(&report)
    );
    assert_eq!(
        report.findings[0].violation(),
        ViolationKind::DivisionByZero
    );
    assert_eq!(report.findings[0].primitive(), Primitive::P3ValueBounds);
    assert_eq!(report.findings[0].witness.entry().function, "vuln_ratio");
}

#[test]
fn c_p2_typestate_and_p3_bounds_proven_vs_guarded() {
    let c_src = r#"
#include <stdlib.h>
#include <string.h>

int vuln_uaf(int n) {
    int *p = (int *)malloc(16);
    if (!p) return -1;
    *p = n;
    free(p);
    return *p;
}

void vuln_double_free(void) {
    char *buf = (char *)malloc(32);
    if (!buf) return;
    free(buf);
    free(buf);
}

int vuln_null_deref(void) {
    int *p = (int *)malloc(16);
    *p = 42;
    return *p;
}

void vuln_buffer_overflow(int idx) {
    char buf[16];
    buf[idx] = 'A';
}

int vuln_int_overflow(int n) {
    return n + 1;
}

int safe_c_all(int idx) {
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

    let report = scan_memory(
        vec![("native/mem.c".to_string(), "c", c_src.to_string())],
        &GraphConfig::default(),
    );

    let violations: Vec<(String, ViolationKind)> = report
        .findings
        .iter()
        .map(|f| (f.witness.entry().function.clone(), f.violation()))
        .collect();

    assert!(
        violations.contains(&("vuln_uaf".to_string(), ViolationKind::UseAfterFree)),
        "missing UAF witness: {violations:?}"
    );
    assert!(
        violations.contains(&("vuln_double_free".to_string(), ViolationKind::DoubleFree)),
        "missing DoubleFree witness: {violations:?}"
    );
    assert!(
        violations.contains(&("vuln_null_deref".to_string(), ViolationKind::NullDeref)),
        "missing NullDeref witness: {violations:?}"
    );
    assert!(
        violations.contains(&(
            "vuln_buffer_overflow".to_string(),
            ViolationKind::BufferOverflow
        )),
        "missing BufferOverflow witness: {violations:?}"
    );
    assert!(
        violations.contains(&(
            "vuln_int_overflow".to_string(),
            ViolationKind::SignedIntOverflow
        )),
        "missing SignedIntOverflow witness: {violations:?}"
    );
    assert!(
        !violations
            .iter()
            .any(|(fn_name, _)| fn_name == "safe_c_all"),
        "safe_c_all must produce ZERO findings, got: {violations:?}"
    );
}
