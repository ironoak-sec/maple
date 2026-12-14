//! End-to-end upstream-shape regression tests exercising the full pipeline
//! (`ironoak::Parser -> lower_file_to_mir -> analyze_workspace_mir`) across C++, Java, C, C#, and PHP.

use ironoak::{Language, Parser};
use maple_lower::host_context::HtmlHostContextMap;

use super::*;

const RULE_PATH: u32 = 4;
const RULE_TRUST_BOUNDARY: u32 = 15;

fn analyze_single(lang_name: &'static str, source: &str) -> MirAnalysisResult {
    let lang = Language::by_name(lang_name).expect("valid language");
    let mut parser = Parser::new(lang);
    let tree = parser.parse(source).expect("parse ok");
    let module = lower_file_to_mir(0, lang_name, &format!("test.{lang_name}"), &tree, source);
    let host_ctx = if matches!(lang_name, "php" | "php_only") {
        HtmlHostContextMap::parse_php(source)
    } else {
        None
    };
    analyze_workspace_mir(&[module], &[host_ctx], 1)
}

#[test]
fn shape_01_cpp_namespace_macro_fopen_path_traversal() {
    let bad_src = r#"
#include <stdio.h>
#include <string.h>
#include <sys/socket.h>
#define FOPEN fopen
#define BASEPATH "/tmp/"

namespace FileOps {
void open_from_socket(int sock) {
    char * data;
    char dataBuffer[FILENAME_MAX] = BASEPATH;
    data = dataBuffer;
    size_t dataLen = strlen(data);
    recv(sock, (char *)(data + dataLen), FILENAME_MAX - dataLen - 1, 0);
    FILE * f = FOPEN(data, "wb+");
    if (f != NULL) {
        fclose(f);
    }
}
}
"#;
    let res = analyze_single("cpp", bad_src);
    assert!(
        res.findings.iter().any(|f| f.rule_id == RULE_PATH),
        "C++ namespace + macro FOPEN/BASEPATH + recv offset MUST fire maple/path-traversal; got {:?}",
        res.findings
    );

    let safe_src = r#"
#include <stdio.h>
#define FOPEN fopen
#define BASEPATH "/tmp/"

namespace FileOps {
void open_fixed() {
    char dataBuffer[FILENAME_MAX] = BASEPATH;
    FILE * f = FOPEN(dataBuffer, "wb+");
    if (f != NULL) {
        fclose(f);
    }
}
}
"#;
    let safe_res = analyze_single("cpp", safe_src);
    assert!(
        !safe_res.findings.iter().any(|f| f.rule_id == RULE_PATH),
        "Constant BASEPATH passed to FOPEN must NOT fire maple/path-traversal; got {:?}",
        safe_res.findings
    );
}

#[test]
fn shape_02_java_foreach_cookie_loop_trust_boundary() {
    let src = r#"
import javax.servlet.http.Cookie;
import javax.servlet.http.HttpServletRequest;
import java.net.URLDecoder;

public class SessionController {
    public void handle(HttpServletRequest request) throws Exception {
        String param = "";
        Cookie[] cs = request.getCookies();
        if (cs != null) {
            for (Cookie c : cs) {
                param = URLDecoder.decode(c.getValue(), "UTF-8");
            }
        }
        request.getSession().setAttribute(param, "1");
    }
}
"#;
    let res = analyze_single("java", src);
    assert!(
        res.findings
            .iter()
            .any(|f| f.rule_id == RULE_TRUST_BOUNDARY),
        "Java foreach Cookie loop -> URLDecoder.decode -> setAttribute MUST fire maple/trust-boundary; got {:?}",
        res.findings
    );
}

#[test]
fn shape_03_java_constant_boundary_overflow_and_postinc() {
    let add_cast_src = r#"
public class ByteOverflow {
    public void addOne() {
        byte d = Byte.MAX_VALUE;
        byte r = (byte)(d + 1);
    }
}
"#;
    let add_res = analyze_single("java", add_cast_src);
    assert!(
        add_res
            .findings
            .iter()
            .any(|f| f.rule_id == RULE_INT_OVERFLOW),
        "Java `byte d = Byte.MAX_VALUE; byte r = (byte)(d + 1);` MUST fire maple/int-overflow; got {:?}",
        add_res.findings
    );

    let postinc_src = r#"
public class BytePostInc {
    public void incBoundary() {
        byte d = Byte.MAX_VALUE;
        d++;
    }
}
"#;
    let inc_res = analyze_single("java", postinc_src);
    assert!(
        inc_res
            .findings
            .iter()
            .any(|f| f.rule_id == RULE_INT_OVERFLOW),
        "Java `byte d = Byte.MAX_VALUE; d++;` MUST fire maple/int-overflow; got {:?}",
        inc_res.findings
    );

    let safe_src = r#"
public class ByteSafe {
    public void safeAdd() {
        byte d = 10;
        byte r = (byte)(d + 1);
    }
}
"#;
    let safe_res = analyze_single("java", safe_src);
    assert!(
        !safe_res
            .findings
            .iter()
            .any(|f| f.rule_id == RULE_INT_OVERFLOW),
        "Safe `byte d = 10; byte r = (byte)(d + 1);` must NOT fire maple/int-overflow; got {:?}",
        safe_res.findings
    );
}

#[test]
fn shape_04_mutable_global_flag_caller_sensitive() {
    let bad_src = r#"
#include <stdlib.h>

static int activeFlag = 0;

static void guarded_sink(char * d) {
    if (activeFlag) {
        system(d);
    }
}

void run_enabled(void) {
    char * tainted = getenv("USER_CMD");
    activeFlag = 1;
    guarded_sink(tainted);
}
"#;
    let bad_res = analyze_single("c", bad_src);
    assert!(
        bad_res.findings.iter().any(|f| f.rule_id == RULE_CMDI),
        "Caller setting `activeFlag = 1` before calling `guarded_sink(tainted)` MUST fire maple/cmdi; got {:?}",
        bad_res.findings
    );

    let good_src = r#"
#include <stdlib.h>

static int activeFlag = 0;

static void guarded_sink(char * d) {
    if (activeFlag) {
        system(d);
    }
}

void run_disabled(void) {
    char * tainted = getenv("USER_CMD");
    activeFlag = 0;
    guarded_sink(tainted);
}
"#;
    let good_res = analyze_single("c", good_src);
    assert!(
        !good_res.findings.iter().any(|f| f.rule_id == RULE_CMDI),
        "Caller setting `activeFlag = 0` before calling `guarded_sink(tainted)` must produce ZERO FP; got {:?}",
        good_res.findings
    );
}

#[test]
fn shape_05_interprocedural_num_range_helper_return_and_class_field() {
    let java_src = r#"
public class InterprocNum {
    private byte readByte() {
        return Byte.MAX_VALUE;
    }

    public void compute() {
        byte d = readByte();
        byte r = (byte)(d + 1);
    }
}
"#;
    let java_res = analyze_single("java", java_src);
    assert!(
        java_res
            .findings
            .iter()
            .any(|f| f.rule_id == RULE_INT_OVERFLOW),
        "Java helper returning Byte.MAX_VALUE -> `(byte)(d + 1)` MUST fire maple/int-overflow; got {:?}",
        java_res.findings
    );

    let java_safe_src = r#"
public class InterprocSafe {
    private byte readSafeByte() {
        return 10;
    }

    public void compute() {
        byte d = readSafeByte();
        byte r = (byte)(d + 1);
    }
}
"#;
    let java_safe_res = analyze_single("java", java_safe_src);
    assert!(
        !java_safe_res
            .findings
            .iter()
            .any(|f| f.rule_id == RULE_INT_OVERFLOW),
        "Java helper returning 10 -> `(byte)(d + 1)` must NOT fire maple/int-overflow; got {:?}",
        java_safe_res.findings
    );

    let cs_src = r#"
using System;

public class FieldNarrowing {
    private double dataVal;

    private void narrowSink() {
        byte b = (byte)dataVal;
    }

    public void run() {
        string env = Environment.GetEnvironmentVariable("NUM_IN");
        this.dataVal = double.Parse(env);
        narrowSink();
    }
}
"#;
    let cs_res = analyze_single("csharp", cs_src);
    assert!(
        cs_res
            .findings
            .iter()
            .any(|f| f.rule_id == RULE_INT_OVERFLOW),
        "C# `this.dataVal = double.Parse(env); narrowSink();` (`(byte)dataVal`) MUST fire maple/int-overflow; got {:?}",
        cs_res.findings
    );
}

#[test]
fn shape_06_php_backtick_html_comment_css_and_quoted_location() {
    let script_src = r#"<script>
<?php
$t = `cat /tmp/t.txt`;
echo "var x = '" . $t . "';";
?>
</script>"#;
    let script_res = analyze_single("php", script_src);
    assert!(
        script_res.findings.iter().any(|f| f.rule_id == RULE_XSS),
        "PHP backtick stdout echoed inside `<script>` MUST fire maple/xss; got {:?}",
        script_res.findings
    );

    let comment_src = r#"<!--
<?php
$t = `cat /tmp/t.txt`;
echo $t;
?>
-->"#;
    let comment_res = analyze_single("php", comment_src);
    assert!(
        comment_res.findings.iter().any(|f| f.rule_id == RULE_XSS),
        "PHP backtick stdout echoed inside HTML5 `<!-- ... -->` comment MUST fire maple/xss; got {:?}",
        comment_res.findings
    );

    let comment_safe_src = r#"<!--
<?php
$t = `cat /tmp/t.txt`;
echo htmlspecialchars($t, ENT_QUOTES, 'UTF-8');
?>
-->"#;
    let comment_safe_res = analyze_single("php", comment_safe_src);
    assert!(
        !comment_safe_res
            .findings
            .iter()
            .any(|f| f.rule_id == RULE_XSS),
        "Escaped PHP output inside HTML5 `<!-- ... -->` comment must NOT fire maple/xss; got {:?}",
        comment_safe_res.findings
    );

    let css_src = r#"<?php
$c = `cat /tmp/t.txt`;
echo '<span style="color:' . $c . '">Hey</span>';
?>"#;
    let css_res = analyze_single("php", css_src);
    assert!(
        css_res.findings.iter().any(|f| f.rule_id == RULE_XSS),
        "PHP backtick stdout echoed into inline CSS `style=\"color:...\"` MUST fire maple/xss; got {:?}",
        css_res.findings
    );

    let loc_src = r#"<?php
$u = $_GET['u'];
header("'Location: " . $u . "'");
?>"#;
    let loc_res = analyze_single("php", loc_src);
    assert!(
        loc_res.findings.iter().any(|f| f.rule_id == RULE_REDIRECT),
        "Quoted `header(\"'Location: \" . $u . \"'\")` MUST fire maple/open-redirect (11); got {:?}",
        loc_res.findings
    );
    assert!(
        loc_res.findings.iter().any(|f| f.rule_id == RULE_HEADER),
        "Quoted `header(\"'Location: \" . $u . \"'\")` MUST fire maple/header-injection (12); got {:?}",
        loc_res.findings
    );
}

#[test]
fn shape_07_context_sensitive_inlining_callee_guard_and_trace() {
    let safe_src = r#"
public class InlineSafe {
    private void goodSink(int d) {
        if (d < 10) {
            int r = d * d;
        }
    }

    public void run(int data) {
        if (data >= 0) {
            goodSink(data);
        }
    }
}
"#;
    let safe_res = analyze_single("java", safe_src);
    assert!(
        !safe_res
            .findings
            .iter()
            .any(|f| f.rule_id == RULE_INT_OVERFLOW),
        "Context-sensitive inlining combining caller `data >= 0` + callee `d < 10` MUST emit ZERO int-overflow FP; got {:?}",
        safe_res.findings
    );

    let vuln_src = r#"
public class InlineVuln {
    private void badSink(int d) {
        int r = d * d;
    }

    public void run(int data) {
        badSink(data);
    }
}
"#;
    let vuln_res = analyze_single("java", vuln_src);
    let overflow = vuln_res
        .findings
        .iter()
        .find(|f| f.rule_id == RULE_INT_OVERFLOW)
        .unwrap_or_else(|| {
            panic!(
                "Unguarded `badSink(data)` MUST fire maple/int-overflow; got {:?}",
                vuln_res.findings
            )
        });
    assert!(
        overflow.trace.len() >= 2 && overflow.trace[0].label.contains("badSink"),
        "Inlined callee fault MUST carry >= 2-step caller->callee trace; got {:?}",
        overflow.trace
    );
}

#[test]
fn shape_08_small_loop_unrolling_recv_cmdi_and_zero_bof_fp() {
    let src = r#"
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>

void recv_and_exec(int sock) {
    char dataBuffer[100] = "";
    char * data = dataBuffer;
    int i;
    for (i = 0; i < 1; i++) {
        size_t dataLen = strlen(data);
        int recvResult = recv(sock, (char *)(data + dataLen), sizeof(char) * (100 - dataLen - 1), 0);
        if (recvResult == -1 || recvResult == 0) {
            break;
        }
        data[dataLen + recvResult] = '\0';
    }
    system(data);
}
"#;
    let res = analyze_single("c", src);
    assert!(
        res.findings.iter().any(|f| f.rule_id == RULE_CMDI),
        "Small 1-iteration loop `recv` -> `system(data)` MUST fire maple/cmdi; got {:?}",
        res.findings
    );
    assert!(
        !res.findings
            .iter()
            .any(|f| f.rule_id == RULE_BUFFER_OVERFLOW),
        "Small 1-iteration loop `data[dataLen + recvResult] = '\\0'` MUST emit ZERO buffer-overflow FP; got {:?}",
        res.findings
    );
}

#[test]
fn shape_09_managed_non_null_new_array_zero_null_deref_fp() {
    let src = r#"
public class ManagedAlloc {
    public void init(int size) {
        if (size > 0 && size <= 10) {
            int[] arr = new int[size];
            arr[0] = 1;
        }
    }
}
"#;
    let res = analyze_single("java", src);
    assert!(
        !res.findings.iter().any(|f| f.rule_id == RULE_NULL_DEREF),
        "Managed Java `new int[size]; arr[0] = 1;` MUST emit ZERO null-deref FP; got {:?}",
        res.findings
    );
    assert!(
        !res.findings
            .iter()
            .any(|f| f.rule_id == RULE_UNCONTROLLED_ALLOC),
        "Guarded `size <= 10` `new int[size]` MUST emit ZERO uncontrolled-allocation FP; got {:?}",
        res.findings
    );
}

#[test]
fn shape_10_cwe789_uncontrolled_alloc_vs_cwe400_loop_exhaustion() {
    let alloc_vuln_src = r#"
import java.util.*;

public class AllocVuln {
    public void build(int externalSize) {
        ArrayList<String> list = new ArrayList<String>(externalSize);
    }
}
"#;
    let alloc_vuln = analyze_single("java", alloc_vuln_src);
    assert!(
        alloc_vuln
            .findings
            .iter()
            .any(|f| f.rule_id == RULE_UNCONTROLLED_ALLOC),
        "Unbounded `new ArrayList(externalSize)` MUST fire maple/uncontrolled-allocation (40); got {:?}",
        alloc_vuln.findings
    );
    assert!(
        !alloc_vuln
            .findings
            .iter()
            .any(|f| f.rule_id == RULE_RESOURCE_EXHAUSTION),
        "Unbounded `new ArrayList(externalSize)` must emit rule 40, not rule 39; got {:?}",
        alloc_vuln.findings
    );

    let alloc_safe_src = r#"
import java.util.*;

public class AllocSafe {
    public void build(int externalSize) {
        if (externalSize >= 0 && externalSize <= 100) {
            ArrayList<String> list = new ArrayList<String>(externalSize);
        }
    }
}
"#;
    let alloc_safe = analyze_single("java", alloc_safe_src);
    assert!(
        !alloc_safe
            .findings
            .iter()
            .any(|f| f.rule_id == RULE_UNCONTROLLED_ALLOC || f.rule_id == RULE_RESOURCE_EXHAUSTION),
        "Guarded `externalSize <= 100` `new ArrayList(externalSize)` MUST emit ZERO FP; got {:?}",
        alloc_safe.findings
    );

    let cpp_arr_vuln_src = r#"
void alloc_arr(int externalSize) {
    int *buf = new int[externalSize];
    delete[] buf;
}
"#;
    let cpp_arr_vuln = analyze_single("cpp", cpp_arr_vuln_src);
    assert!(
        cpp_arr_vuln
            .findings
            .iter()
            .any(|f| f.rule_id == RULE_UNCONTROLLED_ALLOC),
        "Unbounded `new int[externalSize]` MUST fire maple/uncontrolled-allocation (40); got {:?}",
        cpp_arr_vuln.findings
    );

    let cpp_arr_safe_src = r#"
void alloc_arr_safe(int externalSize) {
    if (externalSize > 0 && externalSize <= 100) {
        int *buf = new int[externalSize];
        delete[] buf;
    }
}
"#;
    let cpp_arr_safe = analyze_single("cpp", cpp_arr_safe_src);
    assert!(
        !cpp_arr_safe
            .findings
            .iter()
            .any(|f| f.rule_id == RULE_UNCONTROLLED_ALLOC || f.rule_id == RULE_RESOURCE_EXHAUSTION),
        "Guarded `externalSize <= 100` `new int[externalSize]` MUST emit ZERO FP; got {:?}",
        cpp_arr_safe.findings
    );

    let loop_vuln_src = r#"
public class LoopVuln {
    public int spin(int externalSize) {
        int sum = 0;
        for (int i = 0; i < externalSize; i++) {
            sum += 1;
        }
        return sum;
    }
}
"#;
    let loop_vuln = analyze_single("java", loop_vuln_src);
    assert!(
        loop_vuln
            .findings
            .iter()
            .any(|f| f.rule_id == RULE_RESOURCE_EXHAUSTION),
        "Unbounded `for (int i = 0; i < externalSize; i++)` MUST fire maple/resource-exhaustion (39); got {:?}",
        loop_vuln.findings
    );
    assert!(
        !loop_vuln
            .findings
            .iter()
            .any(|f| f.rule_id == RULE_UNCONTROLLED_ALLOC),
        "Unbounded loop must emit rule 39, not rule 40; got {:?}",
        loop_vuln.findings
    );
}

#[test]
fn pointer_to_pointer_alias_cycles_terminate_cleanly() {
    // Classic pointer-to-pointer linked-list traversal (`p = &(*p)->next`), straight-line
    // self-rebind, mutual `&*` cycles, and struct-field-stored pointer cycles must all
    // terminate cleanly in both summary extraction and path-sensitive MIR execution.
    let src = r#"
#include <stddef.h>
struct ListNode {
    struct ListNode *next;
    int value;
};
struct CursorHolder {
    struct ListNode **cursor;
};

void append_tail(struct ListNode **head, struct ListNode *item) {
    struct ListNode **p = head;
    while (*p != NULL) {
        p = &(*p)->next;
    }
    *p = item;
    item->next = NULL;
}

struct ListNode *advance_once(struct ListNode *head) {
    struct ListNode **p = &head;
    p = &(*p)->next;
    return *p;
}

int mutual_deref_cycle(int *x, int *y) {
    int **a = &x;
    int **b = &y;
    a = &*b;
    b = &*a;
    *a = x;
    return **b;
}

void field_cursor_cycle(struct CursorHolder *ctx, struct ListNode *item) {
    while (*ctx->cursor != NULL) {
        ctx->cursor = &(*ctx->cursor)->next;
    }
    *ctx->cursor = item;
}
"#;
    let res = analyze_single("c", src);
    assert!(
        res.functions_analyzed >= 4,
        "all four cyclic pointer-alias functions must complete analysis without stack overflow; analyzed {}",
        res.functions_analyzed
    );
}
