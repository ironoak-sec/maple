use ironoak::{Language, Parser};
use maple_lower::host_context::HtmlHostContextMap;

use super::*;

const RULE_SQLI: u32 = 1;
const RULE_PATH: u32 = 4;

fn analyze_single(lang_name: &'static str, source: &str) -> MirAnalysisResult {
    let lang = Language::by_name(lang_name).expect("valid ironoak language");
    let mut parser = Parser::new(lang);
    let tree = parser.parse(source).expect("parse succeeds");
    let module = lower_file_to_mir(0, lang_name, "test_file", &tree, source);
    let host = if matches!(lang_name, "php" | "php_only") {
        HtmlHostContextMap::parse_php(source)
    } else {
        None
    };
    analyze_workspace_mir(&[module], &[host], 1)
}

fn analyze_multi(files: &[(&'static str, &str, &str)]) -> MirAnalysisResult {
    let mut modules = Vec::with_capacity(files.len());
    let mut hosts = Vec::with_capacity(files.len());
    for (i, &(lang_name, path, source)) in files.iter().enumerate() {
        let lang = Language::by_name(lang_name).expect("valid ironoak language");
        let mut parser = Parser::new(lang);
        let tree = parser.parse(source).expect("parse succeeds");
        modules.push(lower_file_to_mir(i as u32, lang_name, path, &tree, source));
        let host = if matches!(lang_name, "php" | "php_only") {
            HtmlHostContextMap::parse_php(source)
        } else {
            None
        };
        hosts.push(host);
    }
    analyze_workspace_mir(&modules, &hosts, 1)
}

fn has_rule(res: &MirAnalysisResult, rule_id: u32) -> bool {
    res.findings.iter().any(|f| f.rule_id == rule_id)
}

// 1. C union offset-0 aliasing
#[test]
fn theorem_01_c_union_offset0_taint_transfer() {
    let src = r#"
typedef union {
char *unionFirst;
char *unionSecond;
} myUnionType;

void union_flow(void) {
char *data = getenv("CMD");
myUnionType u;
u.unionFirst = data;
char *out = u.unionSecond;
system(out);
}
"#;
    let res = analyze_single("c", src);
    assert!(
        has_rule(&res, RULE_CMDI),
        "expected CMDi through C union alias; got {:?}",
        res.findings
    );
}

// 2. C++ local reference & reference out-parameter
#[test]
fn theorem_02_cpp_local_ref_and_ref_out_param() {
    let src = r#"
void fetchRef(char * &data) {
data = getenv("INPUT");
}

void test_ref_param(void) {
char *data = 0;
fetchRef(data);
system(data);
}

void test_local_ref(void) {
char *data = 0;
char * &dataRef = data;
dataRef = getenv("INPUT2");
system(data);
}
"#;
    let res = analyze_single("cpp", src);
    let cmdi_count = res
        .findings
        .iter()
        .filter(|f| f.rule_id == RULE_CMDI)
        .count();
    assert!(
        cmdi_count >= 2,
        "expected CMDi for both ref out-param and local ref; got {:?}",
        res.findings
    );
}

// 3. C static global, helper return, and function pointer (single-file!)
#[test]
fn theorem_03_c_static_global_helper_return_and_fn_ptr() {
    let src = r#"
typedef void (*sink_fp_t)(char *);

static char *globalData;

static void globalSink(void) {
system(globalData);
}

static char *helperSource(void) {
return getenv("HELPER_CMD");
}

static void targetSink(char *cmd) {
system(cmd);
}

void test_all_three(void) {
globalData = getenv("GLOBAL_CMD");
globalSink();

char *fromHelper = helperSource();
system(fromHelper);

char *fpData = getenv("FP_CMD");
sink_fp_t funcPtr = targetSink;
funcPtr(fpData);
}
"#;
    let res = analyze_single("c", src);
    let cmdi_count = res
        .findings
        .iter()
        .filter(|f| f.rule_id == RULE_CMDI)
        .count();
    assert!(
        cmdi_count >= 3,
        "expected CMDi via static global, helper return, and fn ptr; got {:?}",
        res.findings
    );
}

// 4. C# private class field & helper return
#[test]
fn theorem_04_csharp_class_field_and_helper_return() {
    let src = r#"
class Controller {
private string savedData;

private string ReadInput() {
    return Console.ReadLine();
}

private void RunQuery() {
    var cmd = new SqlCommand("SELECT * FROM users WHERE name = '" + savedData + "'", conn);
}

public void Handle() {
    savedData = ReadInput();
    RunQuery();
}
}
"#;
    let res = analyze_single("csharp", src);
    assert!(
        has_rule(&res, RULE_SQLI),
        "expected SQLi via C# helper return + private class field; got {:?}",
        res.findings
    );
}

// 5. PHP OOP `new Input(); $temp->getInput()` & `$this->input[1]`
#[test]
fn theorem_05_php_oop_ctor_indexed_field_and_getter() {
    let src = r#"<?php
class Input {
private $input;
public function __construct() {
    $this->input[0] = "safe";
    $this->input[1] = $_GET['q'];
}
public function getInput() {
    return $this->input[1];
}
}
$temp = new Input();
$x = $temp->getInput();
echo "<div>" . $x . "</div>";
?>"#;
    let res = analyze_single("php", src);
    assert!(
        has_rule(&res, RULE_XSS),
        "expected XSS through PHP Input::__construct -> $this->input[1] -> getInput(); got {:?}",
        res.findings
    );
}

// 6. C unevaluated `sizeof(*goodInt)` with `goodInt = NULL` -> ZERO null-deref FP
#[test]
fn theorem_06_c_sizeof_null_pointer_zero_fp() {
    let src = r#"
void safe_sizeof(void) {
int *goodInt = NULL;
size_t sz = sizeof(*goodInt);
if (sz > 0) {
    int ok = 1;
}
}
"#;
    let res = analyze_single("c", src);
    assert!(
        !has_rule(&res, RULE_NULL_DEREF),
        "sizeof(*goodInt) MUST NOT produce null-deref FP; got {:?}",
        res.findings
    );
}

// 7. C `recv(..., 100 - dataLen - 1, 0)` + `data[dataLen + recvResult] = '\0'` -> ZERO BOF FP
#[test]
fn theorem_07_c_recv_bounded_nul_termination_zero_bof_fp() {
    let src = r#"
void safe_recv(int sock) {
char data[100] = "";
size_t dataLen = strlen(data);
int recvResult = recv(sock, data + dataLen, 100 - dataLen - 1, 0);
if (recvResult > 0) {
    data[dataLen + recvResult] = '\0';
}
}
"#;
    let res = analyze_single("c", src);
    assert!(
        !has_rule(&res, RULE_BUFFER_OVERFLOW),
        "SMT-proven bounded recv NUL-termination MUST NOT FP; got {:?}",
        res.findings
    );
}

// 8. C `wchar_t source[11] = L"AAAAAAAAAA"; wcslen` copy loop -> ZERO BOF FP
#[test]
fn theorem_08_c_wcslen_copy_loop_zero_bof_fp() {
    let src = r#"
void safe_wchar_copy(void) {
wchar_t data[11];
wchar_t source[11] = L"AAAAAAAAAA";
size_t sourceLen = wcslen(source);
size_t i;
for (i = 0; i < sourceLen + 1; i++) {
    data[i] = source[i];
}
}
"#;
    let res = analyze_single("c", src);
    assert!(
        !has_rule(&res, RULE_BUFFER_OVERFLOW),
        "exact wcslen copy loop into capacity-11 buffer MUST NOT FP; got {:?}",
        res.findings
    );
}

// 9. Guarded loop bound -> ZERO resource-exhaustion FP; unguarded -> CAUGHT
#[test]
fn theorem_09_loop_bound_guarded_safe_vs_unguarded_caught() {
    let safe_src = r#"
void bounded_loop(void) {
int n = atoi(getenv("COUNT"));
if (n >= 0 && n <= 5) {
    for (int i = 0; i < n; i++) {
        int x = i;
    }
}
}
"#;
    let safe_res = analyze_single("c", safe_src);
    assert!(
        !has_rule(&safe_res, RULE_RESOURCE_EXHAUSTION),
        "guarded loop `if (n >= 0 && n <= 5)` MUST NOT fire resource-exhaustion; got {:?}",
        safe_res.findings
    );

    let vuln_src = r#"
void unbounded_loop(void) {
int n = atoi(getenv("COUNT"));
for (int i = 0; i < n; i++) {
    int x = i;
}
}
"#;
    let vuln_res = analyze_single("c", vuln_src);
    assert!(
        has_rule(&vuln_res, RULE_RESOURCE_EXHAUSTION),
        "unguarded external loop MUST fire resource-exhaustion; got {:?}",
        vuln_res.findings
    );
}

// 10. C whitelist fallback `strcmp` -> ZERO CMDi FP
#[test]
fn theorem_10_c_strcmp_whitelist_fallback_zero_cmdi_fp() {
    let src = r#"
void whitelist_cmd(void) {
char *data = getenv("CMD");
char *arg = data;
if (strcmp(data, "/bin/echo") != 0 && strcmp(data, "/bin/cat") != 0) {
    arg = "/bin/echo";
}
popen(arg, "r");
}
"#;
    let res = analyze_single("c", src);
    assert!(
        !has_rule(&res, RULE_CMDI),
        "strcmp whitelist fallback MUST NOT FP CMDi; got {:?}",
        res.findings
    );
}

// 11. C regex fallback `regcomp` + `regexec` -> ZERO path-traversal FP
#[test]
fn theorem_11_c_regex_fallback_zero_path_fp() {
    let src = r#"
void regex_path(void) {
char *data = getenv("SORT");
char *arg = data;
regex_t re;
regcomp(&re, "^(asc|desc)$", 1);
if (regexec(&re, data, 0, NULL, 0) != 0) {
    arg = "asc";
}
fopen(arg, "r");
}
"#;
    let res = analyze_single("c", src);
    assert!(
        !has_rule(&res, RULE_PATH),
        "regcomp/regexec anchored whitelist fallback MUST NOT FP path-traversal; got {:?}",
        res.findings
    );
}

// 12. Python `if '..' in bar: return; open(f"/data/{bar}")` -> ZERO path-traversal FP
#[test]
fn theorem_12_python_excluded_substring_zero_path_fp() {
    let src = r#"
def serve(request):
bar = request.args.get("file")
if ".." in bar:
    return
open(f"/data/{bar}")
"#;
    let res = analyze_single("python", src);
    assert!(
        !has_rule(&res, RULE_PATH),
        "Python `if '..' in bar: return` MUST NOT FP path-traversal; got {:?}",
        res.findings
    );
}

// 13. PHP `settype($t, "float")` and `$t += 0` -> ZERO CMDi FP
#[test]
fn theorem_13_php_settype_and_numeric_arith_zero_cmdi_fp() {
    let src = r#"<?php
$t = $_GET['n'];
if (settype($t, "float")) {
system("find '$t'");
} else {
$t = 0.0;
system("find '$t'");
}
$u = $_GET['m'];
$u += 0;
system("find '$u'");
?>"#;
    let res = analyze_single("php", src);
    assert!(
        !has_rule(&res, RULE_CMDI),
        "PHP settype(float) and `$u += 0` MUST NOT FP CMDi; got {:?}",
        res.findings
    );
}

// 14. Java `System.out.format("%s%n", data)` -> ZERO XSS FP
#[test]
fn theorem_14_java_system_out_format_zero_xss_fp() {
    let src = r#"
class Printer {
public void doGet(HttpServletRequest req, HttpServletResponse resp) {
    String data = req.getParameter("name");
    System.out.format("%s%n", data);
}
}
"#;
    let res = analyze_single("java", src);
    assert!(
        !has_rule(&res, RULE_XSS),
        "System.out.format MUST NOT FP XSS; got {:?}",
        res.findings
    );
}

// 15. PHP `header("Location: " . $_GET['u'])` -> fires BOTH Open-Redirect (11) AND Header-Injection (12)
#[test]
fn theorem_15_php_location_header_fires_both_redirect_and_header() {
    let src = r#"<?php
$u = $_GET['u'];
header("Location: " . $u);
?>"#;
    let res = analyze_single("php", src);
    assert!(
        has_rule(&res, RULE_REDIRECT),
        "expected maple/open-redirect (11); got {:?}",
        res.findings
    );
    assert!(
        has_rule(&res, RULE_HEADER),
        "expected maple/header-injection (12); got {:?}",
        res.findings
    );
}

// 16. Cross-file 2-file taint & UAF/double-free with multi-hop MirTraceSteps
#[test]
fn theorem_16_cross_file_taint_and_double_free_multihop_trace() {
    let sink_c = r#"
void exec_cmd(char *cmd) {
system(cmd);
}

void release_buf(char *p) {
free(p);
}
"#;
    let caller_c = r#"
#include "sink.c"

void entry_point(void) {
char *u = getenv("USER_CMD");
exec_cmd(u);

char *buf = malloc(32);
release_buf(buf);
release_buf(buf);
}
"#;
    let res = analyze_multi(&[("c", "caller.c", caller_c), ("c", "sink.c", sink_c)]);
    let cmdi = res
        .findings
        .iter()
        .find(|f| f.rule_id == RULE_CMDI)
        .expect("expected cross-file CMDi");
    assert!(
        cmdi.trace.iter().any(|s| s.file_id == 0) && cmdi.trace.iter().any(|s| s.file_id == 1),
        "expected multi-file trace steps across file 0 and file 1; got {:?}",
        cmdi.trace
    );

    let df = res
        .findings
        .iter()
        .find(|f| f.rule_id == RULE_DOUBLE_FREE)
        .expect("expected cross-file double-free");
    assert!(
        df.trace.len() >= 2,
        "expected multi-hop double-free trace; got {:?}",
        df.trace
    );
}

// 17. Correlated branch UAF: `if (flag) free(p); if (flag) *p = 1;` CAUGHT vs `!flag` ZERO FP
#[test]
fn theorem_17_correlated_branch_uaf_precision() {
    let vuln_src = r#"
void bad_branch(int flag) {
int *p = malloc(sizeof(int));
if (flag) {
    free(p);
}
if (flag) {
    *p = 1;
}
}
"#;
    let vuln_res = analyze_single("c", vuln_src);
    assert!(
        has_rule(&vuln_res, RULE_UAF),
        "correlated `if (flag) free(p); if (flag) *p = 1;` MUST catch UAF; got {:?}",
        vuln_res.findings
    );

    let safe_src = r#"
void good_branch(int flag) {
int *p = malloc(sizeof(int));
if (flag) {
    free(p);
}
if (!flag) {
    *p = 1;
    free(p);
}
}
"#;
    let safe_res = analyze_single("c", safe_src);
    assert!(
        !has_rule(&safe_res, RULE_UAF),
        "disjoint `if (flag) free(p); if (!flag) *p = 1;` MUST NOT FP UAF; got {:?}",
        safe_res.findings
    );
}

// 18. Differential noninterference across SQLi, HTML5/JS XSS, and POSIX CmdI
#[test]
fn theorem_18_differential_noninterference_sql_html_shell() {
    // 18a. SQLi: quoted escape SAFE vs unquoted escape BYPASS CAUGHT vs raw CAUGHT
    let php_sql_safe = r#"<?php
$u = mysqli_real_escape_string($conn, $_GET['u']);
mysqli_query($conn, "SELECT * FROM users WHERE name = '" . $u . "'");
?>"#;
    let res_sql_safe = analyze_single("php", php_sql_safe);
    assert!(
        !has_rule(&res_sql_safe, RULE_SQLI),
        "single-quoted mysqli_real_escape_string MUST be proven safe; got {:?}",
        res_sql_safe.findings
    );

    let php_sql_bypass = r#"<?php
$u = mysqli_real_escape_string($conn, $_GET['u']);
mysqli_query($conn, "SELECT * FROM users WHERE id = " . $u);
?>"#;
    let res_sql_bypass = analyze_single("php", php_sql_bypass);
    assert!(
        has_rule(&res_sql_bypass, RULE_SQLI),
        "unquoted mysqli_real_escape_string bypass MUST be caught; got {:?}",
        res_sql_bypass.findings
    );
    assert!(
        res_sql_bypass
            .findings
            .iter()
            .any(|f| f.rule_id == RULE_SQLI && f.verified)
    );

    // 18b. HTML5/JS XSS: ENT_QUOTES in <div> SAFE vs ENT_QUOTES in <script> BYPASS CAUGHT vs ENT_COMPAT in '...' BYPASS CAUGHT
    let php_html_safe = r#"<!DOCTYPE html><html><body><div><?php echo htmlspecialchars($_GET['x'], ENT_QUOTES); ?></div></body></html>"#;
    let res_html_safe = analyze_single("php", php_html_safe);
    assert!(
        !has_rule(&res_html_safe, RULE_XSS),
        "ENT_QUOTES in HTML body text MUST be proven safe; got {:?}",
        res_html_safe.findings
    );

    let php_script_bypass = r#"<!DOCTYPE html><html><head><script><?php echo htmlspecialchars($_GET['x'], ENT_QUOTES); ?></script></head></html>"#;
    let res_script_bypass = analyze_single("php", php_script_bypass);
    assert!(
        has_rule(&res_script_bypass, RULE_XSS),
        "htmlspecialchars inside <script> MUST be caught as XSS bypass; got {:?}",
        res_script_bypass.findings
    );

    let php_sq_attr_bypass = r#"<!DOCTYPE html><html><body><div title='<?php echo htmlspecialchars($_GET['x'], ENT_COMPAT); ?>'></div></body></html>"#;
    let res_sq_bypass = analyze_single("php", php_sq_attr_bypass);
    assert!(
        has_rule(&res_sq_bypass, RULE_XSS),
        "ENT_COMPAT inside single-quoted HTML attribute MUST be caught as XSS bypass; got {:?}",
        res_sq_bypass.findings
    );

    // 18c. POSIX CmdI: raw CAUGHT vs escapeshellarg SAFE
    let php_cmd_vuln = r#"<?php system("ls " . $_GET['d']); ?>"#;
    let res_cmd_vuln = analyze_single("php", php_cmd_vuln);
    assert!(
        has_rule(&res_cmd_vuln, RULE_CMDI),
        "raw shell concatenation MUST be caught as CMDi; got {:?}",
        res_cmd_vuln.findings
    );

    let php_cmd_safe = r#"<?php system("ls " . escapeshellarg($_GET['d'])); ?>"#;
    let res_cmd_safe = analyze_single("php", php_cmd_safe);
    assert!(
        !has_rule(&res_cmd_safe, RULE_CMDI),
        "escapeshellarg MUST clear CMDi; got {:?}",
        res_cmd_safe.findings
    );
}

// 19. Bonus: PHP `unserialize` emits BOTH unsafe-deserialization AND propagates taint to downstream XSS!
#[test]
fn theorem_19_php_unserialize_dual_deser_and_downstream_xss() {
    let src = r#"<?php
$obj = unserialize($_GET['payload']);
echo "<div>" . $obj . "</div>";
?>"#;
    let res = analyze_single("php", src);
    assert!(
        has_rule(&res, RULE_DESER),
        "expected unsafe-deserialization (6); got {:?}",
        res.findings
    );
    assert!(
        has_rule(&res, RULE_XSS),
        "expected downstream XSS (3) from unserialize return value; got {:?}",
        res.findings
    );
}

// 20. Bonus: Guarded vs unguarded division-by-zero & narrowing truncation
#[test]
fn theorem_20_div_by_zero_guarded_safe_vs_unguarded_caught() {
    let safe_src = r#"
int safe_div(void) {
int d = atoi(getenv("DIV"));
if (d != 0) {
    return 100 / d;
}
return 0;
}
"#;
    let safe_res = analyze_single("c", safe_src);
    assert!(
        !has_rule(&safe_res, RULE_DIV_BY_ZERO),
        "guarded `if (d != 0)` division MUST NOT fire div-by-zero; got {:?}",
        safe_res.findings
    );

    let vuln_src = r#"
int bad_div(void) {
int d = atoi(getenv("DIV"));
return 100 / d;
}
"#;
    let vuln_res = analyze_single("c", vuln_src);
    assert!(
        has_rule(&vuln_res, RULE_DIV_BY_ZERO),
        "unguarded external division MUST fire div-by-zero; got {:?}",
        vuln_res.findings
    );
}

// 21. C pointer-to-buffer taint via offset write (`fgets(data + len, ...)`) -> CMDi caught
//     AND `data[dataLen + recvResult / sizeof(char)] = '\0'` -> ZERO buffer-overflow FP!
#[test]
fn theorem_21_c_ptr_buffer_region_taint_and_unit_div_smt_bounds() {
    let cmdi_src = r#"
void ptr_buf_cmdi(void) {
char buf[100] = "";
char *data = buf;
size_t len = strlen(data);
fgets(data + len, 100 - len, stdin);
execl("/bin/sh", "sh", "-c", data, NULL);
}
"#;
    let cmdi_res = analyze_single("c", cmdi_src);
    assert!(
        has_rule(&cmdi_res, RULE_CMDI),
        "pointer-to-buffer taint via `fgets(data + len, ...)` into `execl` MUST fire maple/cmdi; got {:?}",
        cmdi_res.findings
    );

    let recv_unit_div_src = r#"
void safe_recv_unit_div(int sock) {
char data[100] = "";
size_t dataLen = strlen(data);
int recvResult = recv(sock, data + dataLen, (100 - dataLen - 1) * sizeof(char), 0);
if (recvResult > 0) {
    data[dataLen + recvResult / sizeof(char)] = '\0';
}
}
"#;
    let recv_res = analyze_single("c", recv_unit_div_src);
    assert!(
        !has_rule(&recv_res, RULE_BUFFER_OVERFLOW),
        "SMT linear unit-division `data[dataLen + recvResult / sizeof(char)] = '\\0'` MUST NOT FP buffer-overflow; got {:?}",
        recv_res.findings
    );
}

// 22. Java `array.length` symbolic bounds check -> ZERO oob-read FP (unguarded STILL caught!)
#[test]
fn theorem_22_java_array_length_bounds_zero_oob_fp_and_unguarded_caught() {
    let safe_src = r#"
class ArrayBoundsSafe {
public int readSafe(int data) {
    int array[] = {0, 1, 2, 3, 4};
    if (data >= 0 && data < array.length) {
        int x = array[data];
        return x;
    }
    return -1;
}
}
"#;
    let safe_res = analyze_single("java", safe_src);
    assert!(
        !has_rule(&safe_res, RULE_OOB_READ),
        "guarded `if (data >= 0 && data < array.length)` MUST NOT FP oob-read; got {:?}",
        safe_res.findings
    );

    let vuln_src = r#"
class ArrayBoundsVuln {
public int readUnsafe(int data) {
    int array[] = {0, 1, 2, 3, 4};
    int x = array[data];
    return x;
}
}
"#;
    let vuln_res = analyze_single("java", vuln_src);
    assert!(
        has_rule(&vuln_res, RULE_OOB_READ),
        "unguarded external `array[data]` MUST fire oob-read; got {:?}",
        vuln_res.findings
    );
}

// 23. C `va_list` + `va_start` AND `struct sockaddr_in` + `memset(&s, ...)` -> ZERO uninit FP
//     (genuine scalar uninitialized read STILL caught!)
#[test]
fn theorem_23_c_va_start_and_addr_taken_struct_zero_uninit_fp() {
    let safe_src = r#"
void variadic_and_struct_init(const char *data, ...) {
va_list args;
va_start(args, data);
vfprintf(stdout, "%s", args);
va_end(args);

struct sockaddr_in s;
memset(&s, 0, sizeof(s));
connect(0, &s, sizeof(s));
}
"#;
    let safe_res = analyze_single("c", safe_src);
    assert!(
        !has_rule(&safe_res, RULE_UNINIT_VAR),
        "va_start(args, ...) and memset(&s, ...) MUST NOT FP uninitialized-var; got {:?}",
        safe_res.findings
    );

    let vuln_src = r#"
int genuine_uninit_scalar(void) {
int x;
int y = x + 1;
return y;
}
"#;
    let vuln_res = analyze_single("c", vuln_src);
    assert!(
        has_rule(&vuln_res, RULE_UNINIT_VAR),
        "genuine scalar uninitialized read MUST fire uninitialized-var; got {:?}",
        vuln_res.findings
    );
}

// 24. Java/C# `Math.abs` / `Math.sqrt` / `Byte.MAX_VALUE` numeric guards + narrowing cast overflow
#[test]
fn theorem_24_numeric_abs_sqrt_guards_and_narrowing_cast_overflow() {
    let java_abs_div_safe = r#"
class FloatAbsGuard {
public double safeDiv(double data) {
    if (Math.abs(data) > 0.000001) {
        double r = 100.0 / data;
        return r;
    }
    return 0.0;
}
}
"#;
    let div_res = analyze_single("java", java_abs_div_safe);
    assert!(
        !has_rule(&div_res, RULE_DIV_BY_ZERO),
        "Math.abs(data) > 0.000001 MUST clear float may_be_zero; got {:?}",
        div_res.findings
    );

    let java_byte_and_sqrt_safe = r#"
class NumericGuardsSafe {
public byte safeByteInc(byte data) {
    if (data < Byte.MAX_VALUE) {
        byte r = (byte)(data + 1);
        return r;
    }
    return data;
}

public int safeSquare(int data) {
    if (Math.abs((long)data) <= (long)Math.sqrt(Integer.MAX_VALUE)) {
        int r = data * data;
        return r;
    }
    return 0;
}
}
"#;
    let guard_res = analyze_single("java", java_byte_and_sqrt_safe);
    assert!(
        !has_rule(&guard_res, RULE_INT_OVERFLOW),
        "Byte.MAX_VALUE and Math.abs/Math.sqrt guards MUST suppress int-overflow FPs; got {:?}",
        guard_res.findings
    );

    let csharp_narrow_vuln = r#"
class NarrowingTruncVuln {
public byte ConvertEnv() {
    string env = Environment.GetEnvironmentVariable("VAL");
    double data = double.Parse(env);
    return (byte)data;
}
}
"#;
    let narrow_res = analyze_single("csharp", csharp_narrow_vuln);
    assert!(
        has_rule(&narrow_res, RULE_INT_OVERFLOW),
        "C# double.Parse(env) cast to (byte) MUST fire maple/int-overflow; got {:?}",
        narrow_res.findings
    );
}

// 25. Java `new java.util.Random().nextFloat()` -> weak-prng;
//     `headers.nextElement()` -> `response.getWriter().format(Locale.US, param, obj)` -> XSS!
#[test]
fn theorem_25_java_random_chain_and_writer_format_xss() {
    const RULE_WEAK_PRNG: u32 = 18;
    let src = r#"
import java.util.*;
import javax.servlet.http.*;
class JavaChains {
public void doGet(HttpServletRequest request, HttpServletResponse response) throws Exception {
    float r = new java.util.Random().nextFloat();
    Enumeration<String> headers = request.getHeaders("Referer");
    String param = headers.nextElement();
    Object obj = "hello";
    response.getWriter().format(Locale.US, param, obj);
}
}
"#;
    let res = analyze_single("java", src);
    assert!(
        has_rule(&res, RULE_WEAK_PRNG),
        "new java.util.Random().nextFloat() MUST fire maple/weak-prng; got {:?}",
        res.findings
    );
    assert!(
        has_rule(&res, RULE_XSS),
        "headers.nextElement() -> response.getWriter().format(Locale.US, param, obj) MUST fire maple/xss; got {:?}",
        res.findings
    );
}

// 26. PHP `preg_match($re, $tainted) == 1` with PCRE delimiters -> ZERO ldapi FP!
#[test]
fn theorem_26_php_preg_match_eq_one_zero_ldapi_fp() {
    const RULE_LDAPI: u32 = 8;
    let safe_src = r#"<?php
$tainted = $_GET['user'];
$re = "/^[a-zA-Z]*$/";
if (preg_match($re, $tainted) == 1) {
$tainted = $tainted;
} else {
$tainted = "";
}
ldap_search($ds, "dc=example,dc=com", "name='$tainted'");
?>"#;
    let safe_res = analyze_single("php", safe_src);
    assert!(
        !has_rule(&safe_res, RULE_LDAPI),
        "PHP preg_match('/^[a-zA-Z]*$/', $tainted) == 1 MUST prove LDAPi safe; got {:?}",
        safe_res.findings
    );
}

// 27. Java collection initial-capacity `new ArrayList(n)`: unbounded -> CAUGHT (CWE-789), bounded -> ZERO FP
#[test]
fn theorem_27_java_collection_initial_capacity_resource_exhaustion() {
    let vuln_src = r#"
import java.util.*;
class CollectionAllocVuln {
public void build(int n) {
    ArrayList<String> list = new ArrayList<String>(n);
}
}
"#;
    let vuln_res = analyze_single("java", vuln_src);
    assert!(
        has_rule(&vuln_res, RULE_UNCONTROLLED_ALLOC),
        "unbounded external `new ArrayList(n)` MUST fire maple/uncontrolled-allocation (40); got {:?}",
        vuln_res.findings
    );

    let safe_src = r#"
import java.util.*;
class CollectionAllocSafe {
public void build(int n) {
    if (n >= 0 && n <= 100) {
        ArrayList<String> list = new ArrayList<String>(n);
    }
}
}
"#;
    let safe_res = analyze_single("java", safe_src);
    assert!(
        !has_rule(&safe_res, RULE_UNCONTROLLED_ALLOC),
        "bounded `if (n >= 0 && n <= 100) new ArrayList(n)` MUST NOT FP uncontrolled-allocation; got {:?}",
        safe_res.findings
    );
}

// 28. Pure Grammar-Driven Boundary Inference across arbitrary unseen external APIs & field stores
//     + strict Anti-FP invariant on logging/formatting/container/regex/assertion calls!
#[test]
fn theorem_28_pure_grammar_driven_boundary_inference_and_anti_fp() {
    const RULE_SSRF: u32 = 5;
    const RULE_LDAPI: u32 = 8;
    const RULE_XPATHI: u32 = 9;
    const RULE_TRUST_BOUNDARY: u32 = 15;

    // TP: Completely unseen external APIs inferred purely from embedded grammar + verified by parsers
    let py_unseen = r#"
def handle(request, my_db, my_xpath, my_ldap, my_http, my_view, session):
    u = request.args["u"]
    my_db.arbitrary_sql_wire("SELECT * FROM accounts WHERE user = '" + u + "'")
    my_view.render_widget("<div class='card'>" + u + "</div>")
    my_xpath.run_expr("//account[@name='" + u + "']")
    my_ldap.find_entries("(&(uid=" + u + ")(objectClass=person))")
    my_http.dispatch("https://" + u + "/v1/data")
    session.put("user_key", u)
"#;
    let r_py = analyze_single("python", py_unseen);
    assert!(
        has_rule(&r_py, RULE_SQLI),
        "unseen SQL call must be inferred via SQL grammar: {:?}",
        r_py.findings
    );
    assert!(
        has_rule(&r_py, RULE_XSS),
        "unseen HTML call must be inferred via HTML grammar: {:?}",
        r_py.findings
    );
    assert!(
        has_rule(&r_py, RULE_XPATHI),
        "unseen XPath call must be inferred via XPath grammar: {:?}",
        r_py.findings
    );
    assert!(
        has_rule(&r_py, RULE_LDAPI),
        "unseen LDAP call must be inferred via LDAP grammar: {:?}",
        r_py.findings
    );
    assert!(
        has_rule(&r_py, RULE_SSRF),
        "unseen HTTP URL call must be inferred via URL grammar: {:?}",
        r_py.findings
    );
    assert!(
        has_rule(&r_py, RULE_TRUST_BOUNDARY),
        "session.put(k, v) must fire trust-boundary: {:?}",
        r_py.findings
    );

    // TP: External object field stores (`cmd.CommandText = sql`, `el.innerHTML = html`)
    let cs_field = r#"
public class Dal {
    public void Run(object cmd, string uid) {
        cmd.CommandText = "SELECT * FROM items WHERE id = '" + uid + "'";
    }
}
"#;
    assert!(
        has_rule(&analyze_single("csharp", cs_field), RULE_SQLI),
        "external object field store `cmd.CommandText = sql` must infer SQLi via grammar"
    );

    let js_dom = r#"
function render(req, el) {
    const name = req.query.name;
    el.innerHTML = "<span>" + name + "</span>";
}
"#;
    assert!(
        has_rule(&analyze_single("javascript", js_dom), RULE_XSS),
        "external DOM store `el.innerHTML = html` must infer XSS via grammar"
    );

    // TN (Anti-FP Invariant): logging, stdout, formatting, containers, assertions, regex search MUST NOT fire!
    let py_antifp = r#"
import re
def benign(request, logger, store):
    u = request.args["u"]
    logger.info("SELECT * FROM users WHERE id = '" + u + "'")
    print("<div>" + u + "</div>")
    re.search("(uid=" + u + ")", "target")
    d = {}
    d["q"] = "SELECT * FROM users WHERE id = '" + u + "'"
    assert("<div>" + u + "</div>")
"#;
    let r_antifp = analyze_single("python", py_antifp);
    assert!(
        r_antifp.findings.is_empty(),
        "anti-FP invariant violated on logging/stdout/regex/local-dict/assert: {:?}",
        r_antifp.findings
    );

    let js_antifp = r#"
function benign(req) {
    const u = req.query.u;
    console.log("SELECT * FROM users WHERE id = '" + u + "'");
    console.error("<h1>" + u + "</h1>");
}
"#;
    let r_js_antifp = analyze_single("javascript", js_antifp);
    assert!(
        r_js_antifp.findings.is_empty(),
        "console.log/error must NOT trigger Grammar-Driven Boundary Inference: {:?}",
        r_js_antifp.findings
    );
}

#[test]
fn cpp_placement_new_invalid_free_verification() {
    let pnew_bad = "void f(){char buf[10];char* d=new (buf) char;delete d;}";
    let pnew_bad2 = "void f(){char buf[16];int* d=new(buf) int(5);delete d;}";
    let pnew_safe = "void f(){char buf[10];char* d=new (buf) char;*d='A';}";
    let nothrow_ok = "void f(){int* p=new (std::nothrow) int;if(p!=nullptr){delete p;}}";
    assert!(has_rule(
        &analyze_single("cpp", pnew_bad),
        RULE_INVALID_FREE_OFFSET
    ));
    assert!(has_rule(
        &analyze_single("cpp", pnew_bad2),
        RULE_INVALID_FREE_OFFSET
    ));
    assert!(!has_rule(
        &analyze_single("cpp", pnew_safe),
        RULE_INVALID_FREE_OFFSET
    ));
    assert!(!has_rule(
        &analyze_single("cpp", nothrow_ok),
        RULE_INVALID_FREE_OFFSET
    ));
}
