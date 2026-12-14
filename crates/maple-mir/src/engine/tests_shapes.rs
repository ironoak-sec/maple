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
