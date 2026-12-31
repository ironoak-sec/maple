//! Integration & Adversarial Red-Team Tests for Path 2 (`MAPC1` Offline Contract Compiler).
//!
//! Verifies 100% mechanical extraction, exact `CSMI` metacharacter survival masks (`keep_mask`),
//! transitive multi-hop RFC 9110 `Location` sink propagation, CHA subclass constructor inheritance,
//! Python `__init__.py` re-exports, binary round-trip determinism, and strict qualification
//! invariants (zero bare-name collisions, in-repo shadowing, and exact baseline parity without `.mapc`).

#![forbid(unsafe_code)]

use std::sync::Arc;

use maple::contracts::FLAG_BACKSLASH_ESCAPES_QUOTES;
use maple::{
    CONTRACT_KIND_CLASS_CTOR, CONTRACT_KIND_MODULE_FN, CONTRACT_KIND_TYPE_METHOD, ContractArchive,
    ContractKey, ContractValue, FLAG_PROVEN_PASSTHROUGH, FLAG_PROVEN_SANITIZER, FLAG_PROVEN_SINK,
    FLAG_RETURNS_ERR_TUPLE, FLAG_STRIP_SLASH, SINK_CRLF, SINK_INSECURE_COOKIE, SINK_OPEN_REDIRECT,
    SINK_PATH_TRAVERSAL, SINK_SSRF, SINK_XSS_HTML, ScanConfig, ViolationKind, build_from_memory,
    default_embedded_contracts, scan_memory,
};
use maple_dewpds::contracts::{compile_directories, compile_graph};

#[test]
fn mapc1_binary_roundtrip_determinism_and_zero_qualifier_rejection() {
    // Reject empty qualifier at construction time.
    assert!(ContractKey::new(1, CONTRACT_KIND_MODULE_FN, "", "fn_a", 1, 1).is_none());
    assert!(ContractKey::new(1, CONTRACT_KIND_MODULE_FN, "mod_a", "", 1, 1).is_none());

    let k1 = ContractKey::new(1, CONTRACT_KIND_MODULE_FN, "pkg.alpha", "decode_a", 1, 2).unwrap();
    let k2 = ContractKey::new(2, CONTRACT_KIND_MODULE_FN, "pkg/beta", "clean_b", 1, 1).unwrap();
    let v1 = ContractValue {
        ret_param_mask: 0x01,
        keep_mask: 0xFFFF,
        flags: FLAG_PROVEN_PASSTHROUGH,
        ..ContractValue::default()
    };
    let v2 = ContractValue {
        ret_param_mask: 0x01,
        keep_mask: 0xFF93,
        flags: FLAG_PROVEN_SANITIZER,
        ..ContractValue::default()
    };

    // Deterministic regardless of input insertion order.
    let arch_a = ContractArchive::build(1, 2, vec![(k1, v1, None), (k2, v2, None)]);
    let arch_b = ContractArchive::build(1, 2, vec![(k2, v2, None), (k1, v1, None)]);
    let bytes_a = arch_a.to_bytes(false);
    let bytes_b = arch_b.to_bytes(false);
    assert_eq!(
        bytes_a, bytes_b,
        "MAPC1 serialization must be deterministic"
    );

    let decoded = ContractArchive::from_bytes(&bytes_a).expect("valid MAPC1 bytes");
    assert_eq!(decoded, arch_a);
    assert!(
        decoded
            .lookup("python", CONTRACT_KIND_MODULE_FN, "", "decode_a", 1)
            .is_none()
    );
    assert_eq!(
        decoded
            .lookup(
                "python",
                CONTRACT_KIND_MODULE_FN,
                "pkg.alpha",
                "decode_a",
                1
            )
            .copied(),
        Some(v1)
    );
    // Out-of-range arity must not match.
    assert!(
        decoded
            .lookup(
                "python",
                CONTRACT_KIND_MODULE_FN,
                "pkg.alpha",
                "decode_a",
                3
            )
            .is_none()
    );
}

#[test]
fn mechanical_go_replacer_decoder_and_cross_repo_redirect_sink() {
    let base_cfg = ScanConfig::default();

    // 1. Compile a synthetic Go standard library (pair-replacer escaper, fast-path decoder, RFC 9110 redirect).
    let stdlib_graph = build_from_memory(
        vec![
            (
                "markup/esc.go".to_string(),
                "go",
                r#"package markup
import "strings"
var tagReplacer = strings.NewReplacer(
    "&", "&amp;",
    "'", "&#39;",
    "<", "&lt;",
    ">", "&gt;",
    "\"", "&#34;",
)
func CleanMarkup(s string) string {
    return tagReplacer.Replace(s)
}
"#
                .to_string(),
            ),
            (
                "codec/urlc.go".to_string(),
                "go",
                r#"package codec
func DecodeQuery(s string) (string, error) {
    return decodeImpl(s)
}
func decodeImpl(s string) (string, error) {
    n := 0
    for i := 0; i < len(s); i++ {
        switch s[i] {
        case '%':
            n++
        case '+':
            n++
        }
    }
    if n == 0 {
        return s, nil
    }
    return s, nil
}
"#
                .to_string(),
            ),
            (
                "web/resp.go".to_string(),
                "go",
                r#"package web
func SendRedirect(w any, r any, target string, code int) {
    h := w.Header()
    h.Set("Location", target)
}
"#
                .to_string(),
            ),
        ],
        &base_cfg,
    );
    let stdlib_arch = compile_graph(&stdlib_graph, None, None, None, "stdlib");

    // Verify exact mechanically compiled contracts.
    let clean_v = stdlib_arch
        .lookup("go", CONTRACT_KIND_MODULE_FN, "markup", "CleanMarkup", 1)
        .expect("CleanMarkup compiled");
    assert_ne!(clean_v.flags & FLAG_PROVEN_SANITIZER, 0);
    // Strips `< > ' "` (`0x006C`), preserves `; | ( ) /`.
    assert_eq!(clean_v.keep_may_bits() & (1 << 5), 0, "LT must be cleared");
    assert_eq!(clean_v.keep_may_bits() & (1 << 6), 0, "GT must be cleared");
    assert_ne!(clean_v.keep_may_bits() & (1 << 8), 0, "SEMI must survive");

    let dec_v = stdlib_arch
        .lookup("go", CONTRACT_KIND_MODULE_FN, "codec", "DecodeQuery", 1)
        .expect("DecodeQuery compiled");
    assert_ne!(dec_v.flags & FLAG_PROVEN_PASSTHROUGH, 0);
    assert_eq!(dec_v.keep_may_bits(), 0xFFFF);

    let redir_v = stdlib_arch
        .lookup("go", CONTRACT_KIND_MODULE_FN, "web", "SendRedirect", 4)
        .expect("SendRedirect compiled");
    assert_ne!(redir_v.sink_effects & SINK_OPEN_REDIRECT, 0);
    assert_eq!(redir_v.sink_param_mask, 1 << 2);

    // 2. Compile a separate Go web framework that wraps `web.SendRedirect` through a struct + Render method.
    let fw_graph = build_from_memory(
        vec![
            (
                "render/redir.go".to_string(),
                "go",
                r#"package render
import "web"
type Redir struct {
    Code int
    Dest string
}
func (r Redir) Render(w any) error {
    web.SendRedirect(w, nil, r.Dest, r.Code)
    return nil
}
"#
                .to_string(),
            ),
            (
                "ctx.go".to_string(),
                "go",
                r#"package miniweb
import "example.org/miniweb/render"
type Ctx struct {}
func (c *Ctx) GoTo(code int, dest string) {
    c.Render(code, render.Redir{Code: code, Dest: dest})
}
"#
                .to_string(),
            ),
        ],
        &base_cfg,
    );
    let mut combined = stdlib_arch;
    let fw_arch = compile_graph(
        &fw_graph,
        Some(&combined),
        Some("example.org/miniweb"),
        None,
        "miniweb",
    );
    combined.merge(&fw_arch);

    let goto_v = combined
        .lookup(
            "go",
            CONTRACT_KIND_TYPE_METHOD,
            "example.org/miniweb.Ctx",
            "GoTo",
            2,
        )
        .expect("transitive GoTo compiled across repos");
    assert_ne!(goto_v.sink_effects & SINK_OPEN_REDIRECT, 0);
    assert_eq!(goto_v.sink_param_mask, 1 << 1);
    assert!(goto_v.provenance_hops >= 2);

    // 3. Scan a Go application using those libraries with the compiled `.mapc` archive!
    let app_src = r#"package app
import (
    "fmt"
    "codec"
    "markup"
    "os/exec"
    "example.org/miniweb"
)

func VulnDecodedXss(c *miniweb.Ctx) {
    raw := c.Query("q")
    dec, _ := codec.DecodeQuery(raw)
    fmt.Fprintf(c.Writer, "<p>%s</p>", dec)
}

func SafeEscapedXss(c *miniweb.Ctx) {
    raw := c.Query("q")
    safe := markup.CleanMarkup(raw)
    fmt.Fprintf(c.Writer, "<p>%s</p>", safe)
}

func VulnMismatchedSanitizerCmd(c *miniweb.Ctx) {
    raw := c.Query("q")
    htmlOnly := markup.CleanMarkup(raw)
    exec.Command("sh", "-c", "echo " + htmlOnly)
}

func VulnRedirect(c *miniweb.Ctx) {
    dest := c.Query("next")
    c.GoTo(302, dest)
}

// Strict qualification negative control: unrelated type with same method name MUST NOT fire!
type LocalRouter struct{}
func SafeUnrelatedReceiver(r *LocalRouter, x string) {
    r.GoTo(302, x)
}
"#;

    let cfg_with = ScanConfig {
        contracts: Some(Arc::new(combined)),
        ..ScanConfig::default()
    };

    let rep_base = scan_memory(
        vec![("app.go".to_string(), "go", app_src.to_string())],
        &base_cfg,
    );
    let rep_mapc = scan_memory(
        vec![("app.go".to_string(), "go", app_src.to_string())],
        &cfg_with,
    );

    // Without `.mapc`, PostExt blocks decoded XSS & mismatched sanitizer & framework redirect.
    assert!(
        rep_base.findings.is_empty(),
        "baseline without .mapc should be unchanged: {:?}",
        rep_base.findings
    );

    // With `.mapc`:
    // - VulnDecodedXss -> XSS
    // - SafeEscapedXss -> 0 findings!
    // - VulnMismatchedSanitizerCmd -> CMDi (proves HTML escaper preserves shell metachars!)
    // - VulnRedirect -> OpenRedirect
    // - SafeUnrelatedReceiver -> 0 findings!
    let mut kinds: Vec<ViolationKind> = rep_mapc.findings.iter().map(|f| f.violation()).collect();
    kinds.sort();
    assert_eq!(
        kinds,
        vec![
            ViolationKind::CommandInjection,
            ViolationKind::CrossSiteScripting,
            ViolationKind::OpenRedirect,
        ],
        "unexpected findings with .mapc: {:?}",
        rep_mapc.findings
    );
}

#[test]
fn mechanical_python_chained_replace_basename_cha_reexport_and_strict_qualification() {
    let base_cfg = ScanConfig::default();

    let lib_graph = build_from_memory(
        vec![
            (
                "mylib/esc.py".to_string(),
                "python",
                r#"
def clean_html(s, quote=True):
    s = s.replace("&", "&amp;")
    s = s.replace("<", "&lt;")
    s = s.replace(">", "&gt;")
    if quote:
        s = s.replace('"', "&quot;")
        s = s.replace("'", "&#x27;")
    return s

def decode_pct(s):
    if '%' not in s:
        return s
    return s

def tail_name(p):
    sep = '/'
    i = p.rfind(sep) + 1
    return p[i:]

# Negative control: quote-doubling escaper MUST NOT become a passthrough!
def shell_quote_like(s):
    return "'" + s.replace("'", "'\"'\"'") + "'"
"#
                .to_string(),
            ),
            (
                "mylib/http/resp.py".to_string(),
                "python",
                r#"
class BaseRedir:
    def __init__(self, target, status=302, *args, **kwargs):
        self["Location"] = target

class TempRedir(BaseRedir):
    code = 302
"#
                .to_string(),
            ),
            (
                "mylib/http/__init__.py".to_string(),
                "python",
                "from .resp import TempRedir\n".to_string(),
            ),
        ],
        &base_cfg,
    );
    let arch = compile_graph(&lib_graph, None, None, None, "mylib");

    // 1. Arity-specialized `clean_html(s)` vs `clean_html(s, quote=False)`.
    let esc1 = arch
        .lookup(
            "python",
            CONTRACT_KIND_MODULE_FN,
            "mylib.esc",
            "clean_html",
            1,
        )
        .expect("clean_html/1");
    assert_eq!(
        esc1.keep_may_bits() & (1 << 2),
        0,
        "SINGLE_QUOTE stripped at arity 1"
    );
    assert_eq!(esc1.keep_may_bits() & (1 << 5), 0, "LT stripped at arity 1");
    let esc2 = arch
        .lookup(
            "python",
            CONTRACT_KIND_MODULE_FN,
            "mylib.esc",
            "clean_html",
            2,
        )
        .expect("clean_html/2");
    assert_ne!(
        esc2.keep_may_bits() & (1 << 2),
        0,
        "SINGLE_QUOTE kept when quote unknown"
    );
    assert_eq!(esc2.keep_may_bits() & (1 << 5), 0, "LT stripped at arity 2");

    // 2. `tail_name` strips SLASH.
    let bn = arch
        .lookup(
            "python",
            CONTRACT_KIND_MODULE_FN,
            "mylib.esc",
            "tail_name",
            1,
        )
        .expect("tail_name");
    assert_ne!(bn.flags & FLAG_STRIP_SLASH, 0);
    assert_eq!(bn.keep_may_bits() & (1 << 14), 0);

    // 3. `shell_quote_like` MUST NOT be classified as a passthrough!
    assert!(
        arch.lookup(
            "python",
            CONTRACT_KIND_MODULE_FN,
            "mylib.esc",
            "shell_quote_like",
            1
        )
        .is_none(),
        "contextual quote escaper must not become a passthrough"
    );

    // 4. CHA subclass + `__init__.py` re-export of `TempRedir`!
    let redir = arch
        .lookup(
            "python",
            CONTRACT_KIND_CLASS_CTOR,
            "mylib.http",
            "TempRedir",
            1,
        )
        .expect("re-exported CHA TempRedir");
    assert_ne!(redir.flags & FLAG_PROVEN_SINK, 0);
    assert_ne!(redir.sink_effects & SINK_OPEN_REDIRECT, 0);

    // 5. Strict qualification & in-repo shadowing test!
    let app_src = r#"
from mylib.http import TempRedir
from mylib.esc import decode_pct, tail_name

def vuln_imported_redir(req):
    u = req.params["next"]
    return TempRedir(u)

def vuln_decoded_sql(req):
    q = decode_pct(req.params["q"])
    db.run("SELECT * FROM t WHERE a = '" + q + "'")

def safe_basename_path(req):
    f = tail_name(req.params["f"])
    open("/var/data/" + f)
"#;
    let bare_unimported_src = r#"
def safe_bare_no_import(req):
    u = req.params["next"]
    return TempRedir(u)
"#;

    let cfg_with = ScanConfig {
        contracts: Some(Arc::new(arch)),
        ..ScanConfig::default()
    };

    let rep_app = scan_memory(
        vec![("views.py".to_string(), "python", app_src.to_string())],
        &cfg_with,
    );
    let mut kinds: Vec<ViolationKind> = rep_app.findings.iter().map(|f| f.violation()).collect();
    kinds.sort();
    assert_eq!(
        kinds,
        vec![ViolationKind::SqlInjection, ViolationKind::OpenRedirect],
        "expected SQLi + OpenRedirect (and 0 PathTraversal after tail_name): {:?}",
        rep_app.findings
    );

    // Bare unimported `TempRedir(u)` MUST NOT fire!
    let rep_bare = scan_memory(
        vec![(
            "bare.py".to_string(),
            "python",
            bare_unimported_src.to_string(),
        )],
        &cfg_with,
    );
    assert!(
        rep_bare.findings.is_empty(),
        "bare unimported call must NEVER match .mapc: {:?}",
        rep_bare.findings
    );
}

#[test]
fn subdirectory_self_shadowing_and_redirect_precision_controls() {
    let base_cfg = ScanConfig::default();

    // Compile `myfw.http::RedirResp` (Location sink).
    let fw_graph = build_from_memory(
        vec![
            (
                "myfw/http/resp.py".to_string(),
                "python",
                r#"
class RedirResp:
    def __init__(self, target, *args, **kwargs):
        self["Location"] = target
"#
                .to_string(),
            ),
            (
                "myfw/http/__init__.py".to_string(),
                "python",
                "from .resp import RedirResp\n".to_string(),
            ),
        ],
        &base_cfg,
    );
    let arch = Arc::new(compile_graph(&fw_graph, None, None, None, "myfw"));
    let cfg_with = ScanConfig {
        contracts: Some(arch),
        ..ScanConfig::default()
    };

    // 1. Subdirectory scan of `myfw/myfw/` itself: paths are `http/resp.py` + `views/edit.py`
    //    (missing outer `myfw/` prefix), yet `from myfw.http import RedirResp` MUST be recognized
    //    as an in-repo self-import so `.mapc` never fires inside the framework's own internals!
    let inner_scan = scan_memory(
        vec![
            (
                "http/resp.py".to_string(),
                "python",
                "class RedirResp:\n    def __init__(self, target):\n        pass\n".to_string(),
            ),
            (
                "http/__init__.py".to_string(),
                "python",
                "from .resp import RedirResp\n".to_string(),
            ),
            (
                "views/edit.py".to_string(),
                "python",
                r#"
from myfw.http import RedirResp
def internal_redirect(self, url):
    return RedirResp(url)
"#
                .to_string(),
            ),
        ],
        &cfg_with,
    );
    assert!(
        inner_scan.findings.is_empty(),
        "subdirectory self-import must shadow .mapc: {:?}",
        inner_scan.findings
    );

    // 2. External user app using `myfw.http::RedirResp`:
    //    - 0-arg getter (`request.get_full_path()`) -> SAFE (0 alerts)
    //    - negated predicate fallback (`if next_url and not check_host(url=next_url): next_url = "/"`) -> SAFE (0 alerts)
    //    - direct raw `request.GET.get("next")` -> VULNERABLE (`OpenRedirect` on line 18 only!)
    let ext_app = r#"
from myfw.http import RedirResp

def safe_zero_arg(request):
    return RedirResp(request.get_full_path())

def safe_fallback(request):
    next_url = request.GET.get("next")
    if next_url and not check_host(url=next_url, allowed={request.get_host()}):
        next_url = "/"
    return RedirResp(next_url)

def vuln_direct(request):
    next_url = request.GET.get("next")
    return RedirResp(next_url)
"#;
    let rep = scan_memory(
        vec![("app_views.py".to_string(), "python", ext_app.to_string())],
        &cfg_with,
    );
    assert_eq!(
        rep.findings.len(),
        1,
        "expected exactly 1 finding (vuln_direct only), got: {:?}",
        rep.findings
    );
    assert_eq!(rep.findings[0].violation(), ViolationKind::OpenRedirect);
    assert_eq!(rep.findings[0].line, 15);
}

#[test]
fn wave2_bitpack_decoders_cookie_secure_html_mime_cross_repo_cha_and_embedded() {
    let base_cfg = ScanConfig::default();

    // 1. Go bit-packing Base64/Hex decoders + exported singleton var alias + RFC 6265 SetCookie.
    let go_std = build_from_memory(
        vec![
            (
                "encoding/myb64/b64.go".to_string(),
                "go",
                r#"package myb64
type Codec struct { decMap [256]byte }
func NewCodec(alpha string) *Codec { return &Codec{} }
var StdCodec = NewCodec("ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/")
func (c *Codec) decodeQuantum(dst, src []byte, si int) (int, int, error) {
    var dbuf [4]byte
    dbuf[0] = c.decMap[src[si]]
    val := uint(dbuf[0])<<18 | uint(dbuf[1])<<12 | uint(dbuf[2])<<6 | uint(dbuf[3])
    dst[0] = byte(val >> 16)
    return si + 4, 3, nil
}
func (c *Codec) Decode(dst, src []byte) (int, error) {
    n, _, err := c.decodeQuantum(dst, src, 0)
    return n, err
}
func (c *Codec) DecodeString(s string) ([]byte, error) {
    buf := make([]byte, len(s))
    n, err := c.Decode(buf, []byte(s))
    return buf[:n], err
}
"#
                .to_string(),
            ),
            (
                "encoding/myhex/hex.go".to_string(),
                "go",
                r#"package myhex
var rev [256]byte
func Decode(dst, src []byte) (int, error) {
    i := 0
    for j := 0; j < len(src)-1; j += 2 {
        a := rev[src[j]]
        b := rev[src[j+1]]
        dst[i] = (a << 4) | b
        i++
    }
    return i, nil
}
func DecodeString(s string) ([]byte, error) {
    src := []byte(s)
    n, err := Decode(src, src)
    return src[:n], err
}
"#
                .to_string(),
            ),
            (
                "net/myhttp/cookie.go".to_string(),
                "go",
                r#"package myhttp
type Cookie struct { Name string; Value string; Secure bool }
func (c *Cookie) String() string {
    var b Builder
    if c.Secure {
        b.WriteString("; Secure")
    }
    return b.String()
}
func SetCookie(w ResponseWriter, cookie *Cookie) {
    if v := cookie.String(); v != "" {
        w.Header().Add("Set-Cookie", v)
    }
}
"#
                .to_string(),
            ),
        ],
        &base_cfg,
    );
    let mut combined = compile_graph(&go_std, None, None, None, "gostd");

    // Verify Go bit-packing decoders + singleton var alias + SetCookie.
    let b64_v = combined
        .lookup(
            "go",
            CONTRACT_KIND_TYPE_METHOD,
            "encoding/myb64.StdCodec",
            "DecodeString",
            1,
        )
        .expect("StdCodec.DecodeString compiled");
    assert_ne!(b64_v.flags & FLAG_PROVEN_PASSTHROUGH, 0);
    assert_ne!(b64_v.flags & FLAG_RETURNS_ERR_TUPLE, 0);
    assert_eq!(b64_v.keep_may_bits(), 0xFFFF);

    let hex_v = combined
        .lookup(
            "go",
            CONTRACT_KIND_MODULE_FN,
            "encoding/myhex",
            "DecodeString",
            1,
        )
        .expect("myhex.DecodeString compiled");
    assert_ne!(hex_v.flags & FLAG_PROVEN_PASSTHROUGH, 0);
    assert_eq!(hex_v.keep_may_bits(), 0xFFFF);

    // 2. Downstream Go framework wrapping `myhttp.SetCookie` -> positional `secure: bool` param 5!
    let go_fw = build_from_memory(
        vec![(
            "ctx.go".to_string(),
            "go",
            r#"package webx
import "net/myhttp"
type Context struct { Writer any }
func (c *Context) SetCookie(name, val string, maxAge int, path, domain string, secure, httpOnly bool) {
    myhttp.SetCookie(c.Writer, &myhttp.Cookie{
        Name: name, Value: val, Secure: secure,
    })
}
"#
            .to_string(),
        )],
        &base_cfg,
    );
    let go_fw_arch = compile_graph(
        &go_fw,
        Some(&combined),
        Some("example.org/webx"),
        None,
        "webx",
    );
    combined.merge(&go_fw_arch);

    let sc_v = combined
        .lookup(
            "go",
            CONTRACT_KIND_TYPE_METHOD,
            "example.org/webx.Context",
            "SetCookie",
            7,
        )
        .expect("webx.Context::SetCookie compiled");
    assert_ne!(sc_v.sink_effects & SINK_INSECURE_COOKIE, 0);
    assert_eq!(sc_v.sink_param_mask, 1 << 5);

    // 3. Python HTML-MIME Response vs PlainTextResponse (strict `is_rfc9110_text_html_mime`).
    let py_fw = build_from_memory(
        vec![(
            "miniweb/responses.py".to_string(),
            "python",
            r#"
class Response:
    media_type = None
    def __init__(self, content=None, status_code=200):
        self.body = content

class HtmlResp(Response):
    media_type = "text/html"

class TextResp(Response):
    media_type = "text/plain"
"#
            .to_string(),
        )],
        &base_cfg,
    );
    let py_arch = compile_graph(&py_fw, None, None, None, "miniweb");
    let html_v = py_arch
        .lookup(
            "python",
            CONTRACT_KIND_CLASS_CTOR,
            "miniweb.responses",
            "HtmlResp",
            1,
        )
        .expect("HtmlResp compiled");
    assert_ne!(html_v.sink_effects & SINK_XSS_HTML, 0);
    assert!(
        py_arch
            .lookup(
                "python",
                CONTRACT_KIND_CLASS_CTOR,
                "miniweb.responses",
                "TextResp",
                1
            )
            .is_none(),
        "PlainTextResponse must NOT get SINK_XSS_HTML"
    );
    combined.merge(&py_arch);

    // 4. End-to-end scan checks: Go Base64 + Hex SQLi, positional SetCookie false vs true/var, Python HtmlResp vs content_type="text/plain".
    let cfg_with = ScanConfig {
        contracts: Some(Arc::new(combined)),
        ..ScanConfig::default()
    };

    let go_app = r#"package app
import (
    "encoding/myb64"
    "encoding/myhex"
    "fmt"
    "example.org/webx"
)
func VulnB64Sql(c *webx.Context) {
    raw := c.Query("id")
    dec, _ := myb64.StdCodec.DecodeString(raw)
    DB.Query(fmt.Sprintf("SELECT * FROM u WHERE id = '%s'", string(dec)))
}
func VulnHexSql(c *webx.Context) {
    raw := c.Query("k")
    dec, _ := myhex.DecodeString(raw)
    DB.Query(fmt.Sprintf("SELECT * FROM u WHERE k = '%s'", string(dec)))
}
func VulnCookieFalse(c *webx.Context) {
    c.SetCookie("sid", "v", 3600, "/", "", false, true)
}
func SafeCookieTrueAndVar(c *webx.Context, isSec bool) {
    c.SetCookie("sid", "v", 3600, "/", "", true, true)
    c.SetCookie("sid", "v", 3600, "/", "", isSec, true)
}
"#;
    let rep_go = scan_memory(
        vec![("app.go".to_string(), "go", go_app.to_string())],
        &cfg_with,
    );
    let mut go_kinds: Vec<ViolationKind> = rep_go.findings.iter().map(|f| f.violation()).collect();
    go_kinds.sort();
    assert_eq!(
        go_kinds,
        vec![
            ViolationKind::SqlInjection,
            ViolationKind::SqlInjection,
            ViolationKind::InsecureCookie,
        ],
        "expected 2 SQLi (b64+hex) + 1 InsecureCookie (false only), got: {:?}",
        rep_go.findings
    );

    let py_app = r#"
from miniweb.responses import HtmlResp, TextResp

def vuln_html(req):
    q = req.params["q"]
    return HtmlResp("Hello " + q)

def safe_override_mime(req):
    q = req.params["q"]
    return HtmlResp("Hello " + q, content_type="text/plain")

def safe_plain(req):
    q = req.params["q"]
    return TextResp("Hello " + q)
"#;
    let rep_py = scan_memory(
        vec![("views.py".to_string(), "python", py_app.to_string())],
        &cfg_with,
    );
    assert_eq!(
        rep_py.findings.len(),
        1,
        "expected exactly 1 XSS (vuln_html only), got: {:?}",
        rep_py.findings
    );
    assert_eq!(
        rep_py.findings[0].violation(),
        ViolationKind::CrossSiteScripting
    );

    // 5. Verify the single-binary embedded `stdlib_frameworks.mapc` archive loads cleanly & covers key contracts!
    let embedded = default_embedded_contracts();
    assert!(
        embedded.records.len() >= 100,
        "embedded archive should have >= 100 compiled contracts, got {}",
        embedded.records.len()
    );
    assert!(
        embedded
            .lookup(
                "go",
                CONTRACT_KIND_TYPE_METHOD,
                "encoding/base64.StdEncoding",
                "DecodeString",
                1
            )
            .is_some(),
        "embedded archive must contain Go base64.StdEncoding.DecodeString"
    );
    assert!(
        embedded
            .lookup(
                "go",
                CONTRACT_KIND_MODULE_FN,
                "encoding/hex",
                "DecodeString",
                1
            )
            .is_some(),
        "embedded archive must contain Go hex.DecodeString"
    );
    assert!(
        embedded
            .lookup(
                "java",
                CONTRACT_KIND_TYPE_METHOD,
                "java.util.Base64.getDecoder()",
                "decode",
                1
            )
            .is_some(),
        "embedded archive must contain Java Base64.getDecoder().decode"
    );
    assert!(
        embedded
            .lookup(
                "go",
                CONTRACT_KIND_TYPE_METHOD,
                "github.com/gin-gonic/gin.Context",
                "SetCookie",
                7
            )
            .is_some(),
        "embedded archive must contain gin.Context.SetCookie"
    );
    assert!(
        embedded
            .lookup(
                "python",
                CONTRACT_KIND_CLASS_CTOR,
                "starlette.responses",
                "HTMLResponse",
                1
            )
            .is_some(),
        "embedded archive must contain starlette.responses.HTMLResponse"
    );
    assert!(
        embedded
            .lookup(
                "php",
                CONTRACT_KIND_TYPE_METHOD,
                "Illuminate\\Routing\\Redirector",
                "away",
                1
            )
            .is_some(),
        "embedded archive must contain Laravel Redirector::away"
    );

    // Exponential constant-doubling DoS bomb (`issue78346`-style) must compile in milliseconds
    // with bounded memory (no OOM in `eval_const_str_concat` or `concat_flow`).
    let go_bomb = r#"
package bomb
const (
    a = "x"
    b = a + a
    c = b + b
    d = c + c
    e = d + d
    f = e + e
    g = f + f
    h = g + g
    i = h + h
    j = i + i
    k = j + j
    l = k + k
    m = l + l
    n = m + m
    o = n + n
    p = o + o
    q = p + p
    r = q + q
    s = r + r
    t = s + s
    u = t + t
    v = u + u
    w = v + v
    x = w + w
    y = x + x
    z = y + y
    A = z + z
    B = A + A
    C = B + B
    D = C + C
    E = D + D
)
func Exported() string {
    s0 := "y"
    s1 := s0 + s0
    s2 := s1 + s1
    s3 := s2 + s2
    s4 := s3 + s3
    s5 := s4 + s4
    s6 := s5 + s5
    s7 := s6 + s6
    s8 := s7 + s7
    s9 := s8 + s8
    s10 := s9 + s9
    s11 := s10 + s10
    s12 := s11 + s11
    s13 := s12 + s12
    s14 := s13 + s13
    s15 := s14 + s14
    return E + s15
}
"#;
    let bomb_graph = build_from_memory(
        vec![("bomb/bomb.go".to_string(), "go", go_bomb.to_string())],
        &ScanConfig::default(),
    );
    let bomb_arc = compile_graph(&bomb_graph, None, Some("example/bomb"), None, "bomb");
    assert!(bomb_arc.records.is_empty());

    // Loop 33 embedded archive assertions: Python `codecs::open` (`SINK_PATH_TRAVERSAL`) and
    // Go `net/http::{Get,Post,PostForm,Head}` (`SINK_SSRF`) + positive & negative controls.
    let codecs_v = embedded
        .lookup("python", CONTRACT_KIND_MODULE_FN, "codecs", "open", 3)
        .expect("embedded archive must contain codecs.open");
    assert_ne!(codecs_v.sink_effects & SINK_PATH_TRAVERSAL, 0);
    assert_eq!(codecs_v.sink_param_mask, 1);

    for fn_name in ["Get", "Head"] {
        let v = embedded
            .lookup("go", CONTRACT_KIND_MODULE_FN, "net/http", fn_name, 1)
            .expect("embedded archive must contain net/http SSRF contract");
        assert_ne!(v.sink_effects & SINK_SSRF, 0);
        assert_eq!(v.sink_param_mask, 1);
    }

    let ssrf_go = r#"package demo
import "net/http"
func BadSsrf(r *http.Request) {
    u := r.URL.Query().Get("target")
    _, _ = http.Get(u)
}
func GoodFixedHost(r *http.Request) {
    id := r.URL.Query().Get("id")
    _, _ = http.Get("https://api.example.com/items/" + id)
}
"#;
    let ssrf_cfg = ScanConfig {
        contracts: Some(embedded),
        ..ScanConfig::default()
    };
    let ssrf_rep = scan_memory(
        vec![("ssrf_demo.go".to_string(), "go", ssrf_go.to_string())],
        &ssrf_cfg,
    );
    assert_eq!(
        ssrf_rep
            .findings
            .iter()
            .filter(|f| f.violation() == ViolationKind::ServerSideRequestForgery)
            .count(),
        1,
        "Expected exact 1 Go net/http SSRF finding (0 FP on fixed-host URL); got: {:?}",
        ssrf_rep.findings
    );
}

#[test]
fn loop34_c_extension_compiler_and_python_redirect_opener_ssrf() {
    let base_cfg = ScanConfig::default();

    // 1. Synthetic PHP C extension exercising Rules C1 (switch), C3 (allowlist + anchored PCRE),
    //    C4 (percent-encoding), quote-wrapping exclusion, flag-dependent exclusion, and 3-tuple
    //    dispatch tables — using synthetic C function names (zero hardcoded stdlib names!).
    let c_ext_graph = build_from_memory(
        vec![
            (
                "ext/demo/escapers.c".to_string(),
                "c",
                r#"
static char *demo_slash_impl(const char *s, int len) {
    char *out = 0;
    int i;
    for (i = 0; i < len; i++) {
        switch (s[i]) {
            case '\'':
            case '\"':
            case '\\':
            case '\0':
                out[i] = '\\';
                break;
        }
    }
    return out;
}

static char *demo_wrap_single_quote(const char *s, int len) {
    char *out = 0;
    int i = 0;
    out[i++] = '\'';
    while (i < len) {
        switch (s[i]) {
            case '\'':
            case '\"':
            case '\\':
                out[i++] = '\\';
                break;
        }
    }
    out[i++] = '\'';
    return out;
}

static void demo_allow_email_chars(char *val) {
    const unsigned char allowed[] = "abcdefghijklmnopqrstuvwxyz0123456789'!#$%&*+=@.-";
    (void)allowed;
}

static void demo_validate_email_pcre(char *val, int flags) {
    const char re0[] = "/^(?!.*foo)(?:[\\x21\\x23-\\x27a-z0-9]+|(?:\\x22(?:\\x5C[\\x00-\\x7F])*\\x22))@[a-z0-9.]+$/iDu";
    const char re1[] = "/^(?!.*foo)(?:[\\x21\\x23-\\x27a-z0-9]+|(?:\\x22(?:\\x5C[\\x00-\\x7F])*\\x22))@[a-z0-9.]+$/iD";
    const char *re = (flags & 1) ? re0 : re1;
    (void)re;
}

static void demo_flag_dependent_table(char *val, int flags) {
    unsigned char enc[256] = {0};
    enc['<'] = enc['>'] = enc['&'] = enc['\''] = enc['"'] = 1;
    if (flags & FLAG_NO_QUOTES) {
        enc['\''] = enc['"'] = 0;
    }
}

typedef struct { const char *name; int id; void (*fn)(char *, int); } demo_entry;
static const demo_entry demo_tbl[] = {
    { "email", DEMO_CLEAN_EMAIL, demo_allow_email_chars },
    { "vemail", DEMO_CHECK_EMAIL, demo_validate_email_pcre },
    { "spec", DEMO_FLAG_SPEC, demo_flag_dependent_table },
};

static void demo_dispatch_helper(char *val, int id) {
    (void)demo_tbl;
    (void)val;
    (void)id;
}

PHP_FUNCTION(demo_slashes) {
    char *r = demo_slash_impl(s, n);
    RETURN_STR(r);
}

PHP_FUNCTION(demo_shell_wrap) {
    char *r = demo_wrap_single_quote(s, n);
    RETURN_STR(r);
}

PHP_FUNCTION(demo_filter) {
    demo_dispatch_helper(val, id);
}
"#
                .to_string(),
            ),
            (
                "pylib/fetcher.py".to_string(),
                "python",
                r#"
class RedirFollow:
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return newurl

    def http_error_302(self, req, fp, code, msg, headers):
        if "location" in headers:
            newurl = headers["location"]
        return self.redirect_request(req, fp, code, msg, headers, newurl)

class NetDirector:
    def add_handler(self, handler):
        self.handlers.append(handler)
    def open(self, fullurl, data=None):
        return self._open(fullurl)

def make_director():
    opener = NetDirector()
    for klass in [RedirFollow]:
        opener.add_handler(klass())
    return opener

def fetch_url(url, data=None):
    opener = make_director()
    return opener.open(url, data)
"#
                .to_string(),
            ),
        ],
        &base_cfg,
    );
    let arch = compile_graph(&c_ext_graph, None, None, None, "demo");

    // Rule C1: `php::demo_slashes` prepends `\` before `'`, `"`, `\`, clearing
    // `SINGLE_QUOTE`/`DOUBLE_QUOTE` (Loop 35 0-FP parity) while setting `FLAG_BACKSLASH_ESCAPES_QUOTES`.
    let sl = arch
        .lookup("php", CONTRACT_KIND_MODULE_FN, "php", "demo_slashes", 1)
        .expect("demo_slashes compiled from C switch loop");
    assert_ne!(sl.flags & FLAG_PROVEN_SANITIZER, 0);
    assert_ne!(
        sl.flags & FLAG_BACKSLASH_ESCAPES_QUOTES,
        0,
        "backslash-quote escaper must set FLAG_BACKSLASH_ESCAPES_QUOTES"
    );
    assert_eq!(
        sl.keep_may_bits() & (1 << 2),
        0,
        "SINGLE_QUOTE cleared by backslash escaper"
    );
    assert_eq!(
        sl.keep_may_bits() & (1 << 3),
        0,
        "DOUBLE_QUOTE cleared by backslash escaper"
    );
    assert_ne!(sl.keep_may_bits() & (1 << 5), 0, "LT survives");

    // Quote-wrapping escaper MUST be excluded (no false positive on single-quoted shell wrapper).
    assert!(
        arch.lookup("php", CONTRACT_KIND_MODULE_FN, "php", "demo_shell_wrap", 1)
            .is_none(),
        "quote-wrapping C escaper must not emit raw char mask"
    );

    // Rule C3 dispatch table: allowlist & PCRE validator emitted, flag-dependent table excluded!
    let em = arch
        .lookup(
            "php",
            CONTRACT_KIND_MODULE_FN,
            "DEMO_CLEAN_EMAIL",
            "demo_filter",
            2,
        )
        .expect("DEMO_CLEAN_EMAIL dispatch entry compiled");
    assert_ne!(em.keep_may_bits() & (1 << 2), 0, "email keeps SINGLE_QUOTE");
    assert_eq!(
        em.keep_may_bits() & (1 << 3),
        0,
        "email strips DOUBLE_QUOTE"
    );
    assert_eq!(em.keep_may_bits() & (1 << 5), 0, "email strips LT");

    let vem = arch
        .lookup(
            "php",
            CONTRACT_KIND_MODULE_FN,
            "DEMO_CHECK_EMAIL",
            "demo_filter",
            2,
        )
        .expect("DEMO_CHECK_EMAIL PCRE validator compiled");
    assert_ne!(vem.flags & FLAG_PROVEN_PASSTHROUGH, 0);
    assert_eq!(vem.keep_may_bits(), 0xFFFF);

    // Arity-2 default-flag specialization (`flags == 0`): `DEMO_FLAG_SPEC::demo_filter/2`
    // strips `<`, `>`, `&`, `'`, `"` (without dynamic `FLAG_NO_QUOTES`), while `/3` remains excluded.
    let spec2 = arch
        .lookup(
            "php",
            CONTRACT_KIND_MODULE_FN,
            "DEMO_FLAG_SPEC",
            "demo_filter",
            2,
        )
        .expect("DEMO_FLAG_SPEC/2 specialized at default flags == 0");
    assert_ne!(spec2.flags & FLAG_PROVEN_SANITIZER, 0);
    assert_eq!(spec2.keep_may_bits() & (1 << 5), 0, "LT escaped at arity 2");
    assert_eq!(
        spec2.keep_may_bits() & (1 << 2),
        0,
        "SINGLE_QUOTE escaped at arity 2 (flags == 0)"
    );
    assert!(
        arch.lookup(
            "php",
            CONTRACT_KIND_MODULE_FN,
            "DEMO_FLAG_SPEC",
            "demo_filter",
            3
        )
        .is_none(),
        "flag-dependent C 256-table handler at dynamic arity 3 must be excluded"
    );

    // Mechanical Python RFC 9110 RedirectHandler -> OpenerFactory -> fetch_url SSRF.
    let f_ssrf = arch
        .lookup(
            "python",
            CONTRACT_KIND_MODULE_FN,
            "pylib.fetcher",
            "fetch_url",
            1,
        )
        .expect("fetch_url SSRF compiled mechanically from RFC 9110 location redirect handler");
    assert_ne!(f_ssrf.sink_effects & SINK_SSRF, 0);
    assert_eq!(f_ssrf.sink_param_mask, 1);

    // 2. Embedded `stdlib_frameworks.mapc` Loop 34 assertions.
    let embedded = default_embedded_contracts();
    for (qual, name, arity) in [
        ("php", "addslashes", 1),
        ("php", "htmlspecialchars", 1),
        ("php", "htmlentities", 1),
        ("php", "urlencode", 1),
        ("php", "escapeshellcmd", 1),
        ("FILTER_SANITIZE_EMAIL", "filter_var", 2),
        ("FILTER_SANITIZE_NUMBER_INT", "filter_var", 2),
        ("FILTER_SANITIZE_NUMBER_FLOAT", "filter_var", 2),
        ("FILTER_VALIDATE_EMAIL", "filter_var", 2),
    ] {
        assert!(
            embedded
                .lookup("php", CONTRACT_KIND_MODULE_FN, qual, name, arity)
                .is_some(),
            "embedded archive must contain PHP {qual}::{name}/{arity}"
        );
    }
    assert!(
        embedded
            .lookup("php", CONTRACT_KIND_MODULE_FN, "php", "escapeshellarg", 1)
            .is_none(),
        "embedded archive must exclude quote-wrapping escapeshellarg"
    );
    let py_urlopen = embedded
        .lookup(
            "python",
            CONTRACT_KIND_MODULE_FN,
            "urllib.request",
            "urlopen",
            1,
        )
        .expect("embedded archive must contain urllib.request.urlopen");
    assert_ne!(py_urlopen.sink_effects & SINK_SSRF, 0);
}

#[test]
fn loop35_java_interface_cha_cookie_crlf_and_python_requests_ssrf() {
    let base_cfg = ScanConfig::default();

    // 1. Synthetic Java servlet interface + concrete implementation + value-carrier Cookie class,
    //    plus synthetic Python RedirectMixin subclass + `with` context-manager `api.get(url)` wrapper.
    let lib_graph = build_from_memory(
        vec![
            (
                "org/example/web/HttpResp.java".to_string(),
                "java",
                r#"package org.example.web;
public interface HttpResp {
    void addCookie(DemoCookie c);
    void sendRedirect(String location, int status);
    default void sendRedirect(String location) {
        sendRedirect(location, 302);
    }
}
"#
                .to_string(),
            ),
            (
                "org/example/web/DemoCookie.java".to_string(),
                "java",
                r#"package org.example.web;
public class DemoCookie {
    private String name;
    private String value;
    public DemoCookie(String name, String value) {
        validate(name);
        this.name = name;
        this.value = value;
    }
    public String getValue() {
        return value;
    }
}
"#
                .to_string(),
            ),
            (
                "org/example/impl/RespImpl.java".to_string(),
                "java",
                r#"package org.example.impl;
import org.example.web.HttpResp;
import org.example.web.DemoCookie;
public class RespImpl implements HttpResp {
    public void addCookie(DemoCookie cookie) {
        String header = formatCookie(cookie);
        addHeader("Set-Cookie", header);
    }
    public void sendRedirect(String location, int status) {
        setHeader("Location", location);
    }
}
"#
                .to_string(),
            ),
            (
                "netpkg/sessions.py".to_string(),
                "python",
                r#"
class RedirectMixin:
    def get_redirect_target(self, resp):
        return resp.headers["location"]

class ClientSession(RedirectMixin):
    def request(self, method, url, **kwargs):
        req = OutReq(method=method.upper(), url=url)
        prep = self.prepare(req)
        return self.send(prep)
    def get(self, url, **kwargs):
        return self.request("GET", url, **kwargs)
"#
                .to_string(),
            ),
            (
                "netpkg/api.py".to_string(),
                "python",
                r#"
from . import sessions

def request(method, url, **kwargs):
    with sessions.ClientSession() as s:
        return s.request(method=method, url=url, **kwargs)

def get(url, **kwargs):
    return request("get", url, **kwargs)
"#
                .to_string(),
            ),
            (
                "netpkg/__init__.py".to_string(),
                "python",
                "from .api import get, request\n".to_string(),
            ),
        ],
        &base_cfg,
    );
    let arch = compile_graph(&lib_graph, None, None, None, "demo35");

    // Java interface methods compiled mechanically from RespImpl + default overload.
    let redir1 = arch
        .lookup(
            "java",
            CONTRACT_KIND_TYPE_METHOD,
            "org.example.web.HttpResp",
            "sendRedirect",
            1,
        )
        .expect("HttpResp::sendRedirect/1 compiled from default delegation");
    assert_ne!(redir1.sink_effects & SINK_OPEN_REDIRECT, 0);
    let cookie_sink = arch
        .lookup(
            "java",
            CONTRACT_KIND_TYPE_METHOD,
            "org.example.web.HttpResp",
            "addCookie",
            1,
        )
        .expect("HttpResp::addCookie/1 compiled from RFC 6265 Set-Cookie");
    assert_ne!(cookie_sink.sink_effects & SINK_CRLF, 0);
    let cookie_ctor = arch
        .lookup(
            "java",
            CONTRACT_KIND_CLASS_CTOR,
            "org.example.web",
            "DemoCookie",
            2,
        )
        .expect("DemoCookie/2 compiled as unvalidated value carrier");
    assert_eq!(
        cookie_ctor.ret_param_mask, 0x02,
        "only unvalidated param 1 (value) must be carried"
    );

    // Python `netpkg::get` compiled mechanically from RedirectMixin + `with` ScopedResource.
    let py_get = arch
        .lookup("python", CONTRACT_KIND_MODULE_FN, "netpkg", "get", 1)
        .expect("netpkg::get compiled mechanically as SINK_SSRF");
    assert_ne!(py_get.sink_effects & SINK_SSRF, 0);
    assert_eq!(py_get.sink_param_mask, 1);

    // 2. Embedded `stdlib_frameworks.mapc` Loop 35 assertions.
    let embedded = default_embedded_contracts();
    for pkg in ["javax.servlet.http", "jakarta.servlet.http"] {
        let iface = format!("{pkg}.HttpServletResponse");
        assert!(
            embedded
                .lookup("java", CONTRACT_KIND_TYPE_METHOD, &iface, "sendRedirect", 1)
                .is_some_and(|v| (v.sink_effects & SINK_OPEN_REDIRECT) != 0),
            "embedded archive must contain {iface}::sendRedirect/1"
        );
        assert!(
            embedded
                .lookup("java", CONTRACT_KIND_TYPE_METHOD, &iface, "addCookie", 1)
                .is_some_and(|v| (v.sink_effects & SINK_CRLF) != 0),
            "embedded archive must contain {iface}::addCookie/1"
        );
        assert!(
            embedded
                .lookup("java", CONTRACT_KIND_CLASS_CTOR, pkg, "Cookie", 2)
                .is_some_and(|v| v.ret_param_mask == 0x02),
            "embedded archive must contain {pkg}::Cookie/2 carrying param 1"
        );
    }
    for fn_name in ["get", "post", "put", "delete", "head", "patch"] {
        assert!(
            embedded
                .lookup("python", CONTRACT_KIND_MODULE_FN, "requests", fn_name, 1)
                .is_some_and(|v| (v.sink_effects & SINK_SSRF) != 0 && v.sink_param_mask == 1),
            "embedded archive must contain requests::{fn_name} SINK_SSRF"
        );
    }
    // Sound CharSet::SLASH preservation on backslash-only escapers (`addslashes` preserves `/`).
    let addslashes_v = embedded
        .lookup("php", CONTRACT_KIND_MODULE_FN, "php", "addslashes", 1)
        .expect("embedded archive must contain php::addslashes");
    assert_ne!(
        addslashes_v.keep_may_bits() & (1 << 14),
        0,
        "addslashes escapes backslash only and MUST preserve CharSet::SLASH"
    );
}

#[test]
fn m1_contract_value_layout_and_backslash_flag_join() {
    assert_eq!(std::mem::size_of::<ContractValue>(), 16);
    assert_eq!(FLAG_BACKSLASH_ESCAPES_QUOTES, 0x0080);

    let bs_esc = ContractValue {
        ret_param_mask: 0x01,
        keep_mask: 0xFFFF,
        flags: FLAG_PROVEN_SANITIZER | FLAG_BACKSLASH_ESCAPES_QUOTES,
        provenance_hops: 1,
        ..ContractValue::default()
    };
    let noop = ContractValue {
        ret_param_mask: 0x01,
        keep_mask: 0xFFFF,
        flags: FLAG_PROVEN_PASSTHROUGH,
        provenance_hops: 0,
        ..ContractValue::default()
    };
    // Sound join with an unescaped branch drops FLAG_BACKSLASH_ESCAPES_QUOTES -> passthrough.
    let joined_unescaped = bs_esc.join(noop);
    assert_eq!(joined_unescaped.flags & FLAG_BACKSLASH_ESCAPES_QUOTES, 0);
    assert_ne!(joined_unescaped.flags & FLAG_PROVEN_PASSTHROUGH, 0);

    // Sound join of two backslash-quote escapers (or with quote-stripping) preserves the bit.
    let joined_self = bs_esc.join(bs_esc);
    assert_ne!(joined_self.flags & FLAG_BACKSLASH_ESCAPES_QUOTES, 0);
    assert_ne!(joined_self.flags & FLAG_PROVEN_SANITIZER, 0);
    assert_eq!(joined_self.flags & FLAG_PROVEN_PASSTHROUGH, 0);

    let strip_quotes = ContractValue {
        ret_param_mask: 0x01,
        keep_mask: (0xFFFFu32) & !((1 << 2) | (1 << 3)),
        flags: FLAG_PROVEN_SANITIZER,
        provenance_hops: 1,
        ..ContractValue::default()
    };
    let joined_with_strip = bs_esc.join(strip_quotes);
    assert_ne!(joined_with_strip.flags & FLAG_BACKSLASH_ESCAPES_QUOTES, 0);
    assert_ne!(joined_with_strip.flags & FLAG_PROVEN_SANITIZER, 0);
    assert_eq!(joined_with_strip.flags & FLAG_PROVEN_PASSTHROUGH, 0);
}

#[test]
fn m1_re2c_structural_passthrough_and_negative_crypto_scalar() {
    let dir = std::env::temp_dir().join(format!("maple_m1_re2c_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();

    std::fs::write(
        dir.join("decode_helper.re"),
        r#"
#define YYCURSOR cursor
#define YYLIMIT limit
#define UNSER_PARAMS zval *rval, const unsigned char **p, const unsigned char *max, void *var_hash
#define UNSER_PASSTHRU rval, p, max, var_hash

static int helper_decode_internal(UNSER_PARAMS) {
    const unsigned char *cursor, *limit, *start;
    limit = max;
    cursor = *p;
    start = cursor;
/*!re2c
"s:" uiv ":" ["] {
    size_t len = 4;
    char *str = (char*)YYCURSOR;
    YYCURSOR += len;
    *p = YYCURSOR;
    zend_string *zstr = zend_string_finit_fast(str, len, true);
    ZVAL_STR(rval, zstr);
    return 1;
}
*/
    return 0;
}

PHPAPI int helper_decode_entry(UNSER_PARAMS) {
    return helper_decode_internal(UNSER_PASSTHRU);
}
"#,
    )
    .unwrap();

    std::fs::write(
        dir.join("var_demo.c"),
        r#"
static void helper_decode_with_opts(zval *return_value, const char *buf, const size_t buf_len) {
    const unsigned char *p = (const unsigned char*)buf;
    void *var_hash = NULL;
    if (!helper_decode_entry(return_value, &p, p + buf_len, &var_hash)) {
        RETVAL_FALSE;
    }
}

PHP_FUNCTION(demo_unserialize) {
    char *buf = NULL;
    size_t buf_len;
    void *options = NULL;
    ZEND_PARSE_PARAMETERS_START(1, 2)
        Z_PARAM_STRING(buf, buf_len)
        Z_PARAM_OPTIONAL
        Z_PARAM_ARRAY_HT(options)
    ZEND_PARSE_PARAMETERS_END();
    helper_decode_with_opts(return_value, buf, buf_len, options);
}

PHP_FUNCTION(demo_bin2hex) {
    char *str = NULL;
    size_t len;
    static char hex[] = "0123456789abcdef";
    ZEND_PARSE_PARAMETERS_START(1, 1)
        Z_PARAM_STRING(str, len)
    ZEND_PARSE_PARAMETERS_END();
    zend_string *res = zend_string_safe_alloc(2, len, 0, 0);
    for (size_t i = 0; i < len; i++) {
        ZSTR_VAL(res)[2 * i] = hex[((unsigned char)str[i]) >> 4];
    }
    RETURN_STR(res);
}

PHP_FUNCTION(demo_md5) {
    char *arg = NULL;
    size_t arg_len;
    unsigned char digest[16];
    ZEND_PARSE_PARAMETERS_START(1, 1)
        Z_PARAM_STRING(arg, arg_len)
    ZEND_PARSE_PARAMETERS_END();
    PHP_MD5_CTX ctx;
    PHP_MD5Init(&ctx);
    PHP_MD5Update(&ctx, arg, arg_len);
    PHP_MD5Final(digest, &ctx);
    RETURN_STRINGL((char*)digest, 16);
}

PHP_FUNCTION(demo_heap_hash) {
    char *arg = NULL;
    size_t arg_len;
    unsigned char *out = emalloc(64);
    ZEND_PARSE_PARAMETERS_START(1, 1)
        Z_PARAM_STRING(arg, arg_len)
    ZEND_PARSE_PARAMETERS_END();
    PHP_HASH_CTX ctx;
    HashInit(&ctx);
    HashUpdate(&ctx, arg, arg_len);
    HashFinal(out, &ctx);
    RETURN_STRINGL((char*)out, 64);
}

PHP_FUNCTION(demo_crc32) {
    char *p = NULL;
    size_t nr;
    uint32_t crc = 0;
    ZEND_PARSE_PARAMETERS_START(1, 1)
        Z_PARAM_STRING(p, nr)
    ZEND_PARSE_PARAMETERS_END();
    crc = helper_crc_update(crc, p, nr);
    RETURN_LONG(crc);
}

PHP_FUNCTION(demo_stream_get_contents) {
    php_stream *stream;
    zend_long maxlen = -1;
    zend_string *contents;
    ZEND_PARSE_PARAMETERS_START(1, 2)
        PHP_Z_PARAM_STREAM(stream)
        Z_PARAM_OPTIONAL
        Z_PARAM_LONG(maxlen)
    ZEND_PARSE_PARAMETERS_END();
    if ((contents = php_stream_copy_to_mem(stream, maxlen, 0))) {
        RETURN_STR(contents);
    }
    RETURN_EMPTY_STRING();
}

PHP_FUNCTION(demo_stream_select) {
    zval *r_array, *w_array, *e_array;
    zend_long sec = 0;
    ZEND_PARSE_PARAMETERS_START(4, 4)
        Z_PARAM_ARRAY_EX2(r_array, 1, 1, 0)
        Z_PARAM_ARRAY_EX2(w_array, 1, 1, 0)
        Z_PARAM_ARRAY_EX2(e_array, 1, 1, 0)
        Z_PARAM_LONG(sec)
    ZEND_PARSE_PARAMETERS_END();
    zend_string *res = helper_stream_select(r_array, w_array, e_array, sec);
    RETURN_STR(res);
}

PHP_FUNCTION(demo_stream_bucket_new) {
    zval zbucket;
    php_stream *stream;
    char *buffer;
    char *pbuffer;
    size_t buffer_len;
    ZEND_PARSE_PARAMETERS_START(2, 2)
        PHP_Z_PARAM_STREAM(stream)
        Z_PARAM_STRING(buffer, buffer_len)
    ZEND_PARSE_PARAMETERS_END();
    pbuffer = pemalloc(buffer_len, 0);
    memcpy(pbuffer, buffer, buffer_len);
    ZVAL_RES(&zbucket, zend_register_resource(pbuffer, 1));
    object_init_ex(return_value, stream_bucket_class_entry);
    zend_update_property_stringl(return_value, "data", 4, pbuffer, buffer_len);
}
"#,
    )
    .unwrap();

    let arch =
        compile_directories(std::slice::from_ref(&dir), 1).expect("compile synthetic re2c+c");
    let _ = std::fs::remove_dir_all(&dir);

    let unser = arch
        .lookup("php", CONTRACT_KIND_MODULE_FN, "php", "demo_unserialize", 1)
        .expect("demo_unserialize must emit FLAG_PROVEN_PASSTHROUGH via .re helper");
    assert_ne!(unser.flags & FLAG_PROVEN_PASSTHROUGH, 0);
    assert_eq!(unser.ret_param_mask, 0x01);
    assert_eq!(unser.keep_mask, 0xFFFF);

    for (rejected, arity) in [
        ("demo_bin2hex", 1usize),
        ("demo_md5", 1usize),
        ("demo_heap_hash", 1usize),
        ("demo_crc32", 1usize),
        ("demo_stream_get_contents", 1usize),
        ("demo_stream_select", 4usize),
        ("demo_stream_bucket_new", 2usize),
    ] {
        assert!(
            arch.lookup("php", CONTRACT_KIND_MODULE_FN, "php", rejected, arity)
                .is_none(),
            "{rejected}/{arity} must NOT emit false passthrough"
        );
    }
}

#[test]
fn m1_cross_ext_struct_table_and_arity2_flag_specialization() {
    let base = std::env::temp_dir().join(format!("maple_m1_c_ext_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    let lib_dir = base.join("lib_cset");
    let api_dir = base.join("api_wrap");
    let flt_dir = base.join("flt");
    std::fs::create_dir_all(&lib_dir).unwrap();
    std::fs::create_dir_all(&api_dir).unwrap();
    std::fs::create_dir_all(&flt_dir).unwrap();

    // Non-exporting C library (0 `PHP_FUNCTION` exports) exporting helper + static struct table.
    std::fs::write(
        lib_dir.join("lib_cset.h"),
        r#"
#define DEMO_METHODS_START(cls) struct st_##cls##_methods demo_##cls##_methods = {
#define DEMO_METHODS_END }
#define demo_real_escape(c, dst, src, len) ((c)->m->esc_fn((c), (dst), (src), (len)))
struct st_demo_conn_methods {
    int (*init_fn)(void *c);
    unsigned long (*esc_fn)(void *c, char *dst, const char *src, size_t len);
};
"#,
    )
    .unwrap();
    std::fs::write(
        lib_dir.join("lib_cset.c"),
        r#"
static unsigned long cset_escape_slashes(char *newstr, const char *escapestr, size_t len) {
    const char *end = escapestr + len;
    for (; escapestr < end; escapestr++) {
        char esc = '\0';
        switch (*escapestr) {
            case 0: esc = '0'; break;
            case '\n': esc = 'n'; break;
            case '\\':
            case '\'':
            case '"': esc = *escapestr; break;
        }
        if (esc) {
            *newstr++ = '\\';
            *newstr++ = esc;
        } else {
            *newstr++ = *escapestr;
        }
    }
    return 0;
}

static unsigned long demo_conn_esc_impl(void *conn, char *newstr, const char *escapestr, size_t len) {
    unsigned long ret = cset_escape_slashes(newstr, escapestr, len);
    return ret;
}

DEMO_METHODS_START(demo_conn)
    NULL,
    demo_conn_esc_impl
DEMO_METHODS_END;
"#,
    )
    .unwrap();

    // Downstream wrapper taking `(conn, str)` (`"Os"`) with ret_param_mask == 0x02.
    std::fs::write(
        api_dir.join("api_wrap.c"),
        r#"
PHP_FUNCTION(demo_conn_escape) {
    void *conn = NULL;
    char *escapestr = NULL;
    size_t escapestr_len = 0;
    zend_string *newstr = NULL;
    if (zend_parse_method_parameters(ZEND_NUM_ARGS(), getThis(), "Os", &conn, demo_cls, &escapestr, &escapestr_len) == FAILURE) {
        RETURN_THROWS();
    }
    newstr = zend_string_safe_alloc(2, escapestr_len, 0, 0);
    ZSTR_LEN(newstr) = demo_real_escape(conn, ZSTR_VAL(newstr), escapestr, escapestr_len);
    newstr = zend_string_truncate(newstr, ZSTR_LEN(newstr), 0);
    RETURN_NEW_STR(newstr);
}
"#,
    )
    .unwrap();

    // Arity-2 default-flag specialization (`flags == 0`).
    std::fs::write(
        flt_dir.join("flt.c"),
        r#"
static void flt_raw(zval *value, long flags) {
    if (flags & DEMO_FLAG_ENCODE_LOW) {
        for (size_t i = 0; i < 4; i++) {
            switch (value[i]) {
                case '<': out[i] = 'x'; break;
                case '>': out[i] = 'y'; break;
                case '\'': out[i] = 'z'; break;
            }
        }
    }
}

static void flt_full_html(zval *value, long flags) {
    int quotes = ENT_QUOTES;
    if (flags & DEMO_FLAG_NO_ENCODE_QUOTES) {
        quotes = ENT_NOQUOTES;
    }
    demo_html_escape(value, quotes);
}

static void demo_html_escape(zval *v, int q) {
    for (size_t i = 0; i < 4; i++) {
        switch (v[i]) {
            case '<': out[i] = 'a'; break;
            case '>': out[i] = 'b'; break;
            case '\'': out[i] = 'c'; break;
            case '"': out[i] = 'd'; break;
        }
    }
}

static const struct demo_flt_entry demo_flt_list[] = {
    { "raw", DEMO_FILTER_UNSAFE_RAW, flt_raw },
    { "full", DEMO_FILTER_FULL_HTML, flt_full_html },
    { "spec", DEMO_FILTER_SPECIAL, flt_raw },
};

static void demo_flt_dispatch(zval *val, long flags) {
    (void)demo_flt_list;
    (void)val;
    (void)flags;
}

PHP_FUNCTION(demo_filter_var) {
    if (zend_parse_parameters(ZEND_NUM_ARGS(), "z|l", &val, &flags) == FAILURE) {
        RETURN_FALSE;
    }
    demo_flt_dispatch(val, flags);
    RETURN_TRUE;
}
"#,
    )
    .unwrap();

    let arch = compile_directories(&[lib_dir, api_dir, flt_dir], 1)
        .expect("compile cross-extension + arity2");
    let _ = std::fs::remove_dir_all(&base);

    let esc = arch
        .lookup("php", CONTRACT_KIND_MODULE_FN, "php", "demo_conn_escape", 2)
        .expect("demo_conn_escape resolved through lib_cset struct table");
    assert_eq!(esc.ret_param_mask, 0x02, "escapestr is param 1 (mask 0x02)");
    assert_ne!(esc.flags & FLAG_BACKSLASH_ESCAPES_QUOTES, 0);
    assert_ne!(esc.flags & FLAG_PROVEN_SANITIZER, 0);

    let raw2 = arch
        .lookup(
            "php",
            CONTRACT_KIND_MODULE_FN,
            "DEMO_FILTER_UNSAFE_RAW",
            "demo_filter_var",
            2,
        )
        .expect("arity-2 unsafe_raw specialized to passthrough");
    assert_ne!(raw2.flags & FLAG_PROVEN_PASSTHROUGH, 0);
    assert!(
        arch.lookup(
            "php",
            CONTRACT_KIND_MODULE_FN,
            "DEMO_FILTER_UNSAFE_RAW",
            "demo_filter_var",
            3,
        )
        .is_none(),
        "arity-3 unsafe_raw with dynamic flags must remain excluded"
    );

    let full2 = arch
        .lookup(
            "php",
            CONTRACT_KIND_MODULE_FN,
            "DEMO_FILTER_FULL_HTML",
            "demo_filter_var",
            2,
        )
        .expect("arity-2 full_html specialized when flags == 0");
    assert_ne!(full2.flags & FLAG_PROVEN_SANITIZER, 0);
    assert_eq!(full2.keep_may_bits() & (1 << 5), 0, "LT escaped");
}

#[test]
fn m1_embedded_stdlib_archive_php_c_ext_and_filter_contracts() {
    let embedded = default_embedded_contracts();

    // 1) `unserialize`: structural passthrough from `.re` + `.c` (`ret_param_mask == 0x01`).
    for arity in [1usize, 2usize] {
        let unser = embedded
            .lookup("php", CONTRACT_KIND_MODULE_FN, "php", "unserialize", arity)
            .expect("embedded archive must contain php::unserialize");
        assert_ne!(unser.flags & FLAG_PROVEN_PASSTHROUGH, 0);
        assert_eq!(unser.ret_param_mask, 0x01);
        assert_eq!(unser.keep_mask, 0xFFFF);
    }

    // 2) Non-passthrough negative invariants: crypto digests, encodings, scalar int returners, quote-wrappers,
    //    and stream/resource/array handle functions (`stream_get_contents`, `stream_select`, `stream_bucket_new`, `vfprintf`).
    for (fn_name, arity) in [
        ("md5", 1usize),
        ("sha1", 1usize),
        ("bin2hex", 1usize),
        ("crc32", 1usize),
        ("crypt", 2usize),
        ("escapeshellarg", 1usize),
        ("stream_get_contents", 1usize),
        ("stream_select", 4usize),
        ("stream_bucket_new", 2usize),
        ("vfprintf", 3usize),
    ] {
        assert!(
            embedded
                .lookup("php", CONTRACT_KIND_MODULE_FN, "php", fn_name, arity)
                .is_none(),
            "embedded archive must NOT emit {fn_name}/{arity}"
        );
    }

    // 3) Backslash-quote escapers (`addslashes`, `mysqli_real_escape_string`, `FILTER_SANITIZE_ADD_SLASHES`).
    let addslashes_v = embedded
        .lookup("php", CONTRACT_KIND_MODULE_FN, "php", "addslashes", 1)
        .expect("embedded archive must contain php::addslashes");
    assert_ne!(addslashes_v.flags & FLAG_BACKSLASH_ESCAPES_QUOTES, 0);
    assert_ne!(addslashes_v.flags & FLAG_PROVEN_SANITIZER, 0);
    assert_eq!(
        addslashes_v.keep_may_bits() & (1 << 2),
        0,
        "SINGLE_QUOTE cleared by backslash escaper"
    );
    assert_eq!(
        addslashes_v.keep_may_bits() & (1 << 3),
        0,
        "DOUBLE_QUOTE cleared by backslash escaper"
    );

    let mysqli_esc = embedded
        .lookup(
            "php",
            CONTRACT_KIND_MODULE_FN,
            "php",
            "mysqli_real_escape_string",
            2,
        )
        .expect("embedded archive must contain php::mysqli_real_escape_string/2");
    assert_eq!(mysqli_esc.ret_param_mask, 0x02);
    assert_ne!(mysqli_esc.flags & FLAG_BACKSLASH_ESCAPES_QUOTES, 0);
    assert_ne!(mysqli_esc.flags & FLAG_PROVEN_SANITIZER, 0);
    assert_eq!(
        mysqli_esc.keep_may_bits() & (1 << 2),
        0,
        "SINGLE_QUOTE cleared by backslash escaper"
    );
    assert_eq!(
        mysqli_esc.keep_may_bits() & (1 << 3),
        0,
        "DOUBLE_QUOTE cleared by backslash escaper"
    );
    for bit in [4u32, 5, 6, 7, 8, 9, 11, 12, 14] {
        assert_ne!(
            mysqli_esc.keep_may_bits() & (1 << bit),
            0,
            "mysqli_real_escape_string must retain unquoted sink metachar bit {bit}"
        );
    }

    let add_slashes_f = embedded
        .lookup(
            "php",
            CONTRACT_KIND_MODULE_FN,
            "FILTER_SANITIZE_ADD_SLASHES",
            "filter_var",
            2,
        )
        .expect("embedded archive must contain FILTER_SANITIZE_ADD_SLASHES::filter_var");
    assert_ne!(add_slashes_f.flags & FLAG_BACKSLASH_ESCAPES_QUOTES, 0);
    assert_eq!(
        add_slashes_f.keep_may_bits() & (1 << 2),
        0,
        "SINGLE_QUOTE cleared by FILTER_SANITIZE_ADD_SLASHES"
    );
    assert_eq!(
        add_slashes_f.keep_may_bits() & (1 << 3),
        0,
        "DOUBLE_QUOTE cleared by FILTER_SANITIZE_ADD_SLASHES"
    );

    // 4) Arity-2 default-flag specialization (`flags == 0` -> exact min_arity=2, max_arity=2).
    for c_id in [
        "FILTER_SANITIZE_FULL_SPECIAL_CHARS",
        "FILTER_SANITIZE_SPECIAL_CHARS",
        "FILTER_UNSAFE_RAW",
    ] {
        assert!(
            embedded
                .lookup("php", CONTRACT_KIND_MODULE_FN, c_id, "filter_var", 2)
                .is_some(),
            "embedded archive must contain {c_id}::filter_var/2"
        );
        assert!(
            embedded
                .lookup("php", CONTRACT_KIND_MODULE_FN, c_id, "filter_var", 3)
                .is_none(),
            "embedded archive must keep {c_id}::filter_var/3 dynamic-flag excluded"
        );
    }
    let full_sc = embedded
        .lookup(
            "php",
            CONTRACT_KIND_MODULE_FN,
            "FILTER_SANITIZE_FULL_SPECIAL_CHARS",
            "filter_var",
            2,
        )
        .unwrap();
    assert_eq!(full_sc.keep_may_bits() & (1 << 5), 0, "LT escaped");
    assert_eq!(
        full_sc.keep_may_bits() & (1 << 2),
        0,
        "SINGLE_QUOTE escaped at default flags"
    );

    let unsafe_raw = embedded
        .lookup(
            "php",
            CONTRACT_KIND_MODULE_FN,
            "FILTER_UNSAFE_RAW",
            "filter_var",
            2,
        )
        .unwrap();
    assert_ne!(unsafe_raw.flags & FLAG_PROVEN_PASSTHROUGH, 0);
    assert_eq!(unsafe_raw.keep_mask, 0xFFFF);

    // 5) PCRE / URL validators preserve quotes for XSS/SQLi detection.
    for c_id in ["FILTER_VALIDATE_EMAIL", "FILTER_VALIDATE_URL"] {
        let v = embedded
            .lookup("php", CONTRACT_KIND_MODULE_FN, c_id, "filter_var", 2)
            .unwrap_or_else(|| panic!("embedded archive must contain {c_id}::filter_var/2"));
        assert_ne!(v.keep_may_bits() & (1 << 2), 0, "{c_id} keeps SINGLE_QUOTE");
        assert_ne!(v.keep_may_bits() & (1 << 3), 0, "{c_id} keeps DOUBLE_QUOTE");
    }
}
