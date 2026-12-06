#![forbid(unsafe_code)]

use ironoak::{Language, Parser};
use maple_abi::{
    HAZ_CMDI, HAZ_CODEI, HAZ_PATH, HAZ_REDIRECT, HAZ_SQLI, HAZ_SSRF, HAZ_XSS, MapleCharSet128,
};
use maple_verify::{
    DifferentialVerdict, EmbeddedLang, HoleConstraint, IacFinding, MAX_MULTI_HOLES, PathVerdict,
    SinkVerdict, TAINT_SENTINEL, UrlVerdict, all_iac_rules, all_polyglot_static_rules,
    analyze_iac_file, analyze_polyglot_static_file, default_required_charset_for_rule,
    detect_and_prove_embedded_shape, format_witness_chars, lower_to_resource_graph,
    prove_differential_ast, prove_path_containment, prove_url_origin_invariance, verify_bash_sink,
    verify_html_sink, verify_sql_sink,
};

fn scan(lang_name: &str, source: &str) -> Vec<IacFinding> {
    let lang = Language::by_name(lang_name).expect("supported ironoak language");
    let mut parser = Parser::new(lang);
    let tree = parser.parse(source).expect("parse succeeds");
    analyze_iac_file(lang_name, &tree, source)
}

fn rule_ids(findings: &[IacFinding]) -> Vec<&'static str> {
    findings.iter().map(|f| f.rule_id).collect()
}

// =============================================================================
// 1. Secondary Sink Parser Tests (SQL / HTML / Bash)
// =============================================================================

#[test]
fn secondary_sql_parameterized_and_comments_are_safe() {
    // Parameterized query with no sentinel
    assert!(matches!(
        verify_sql_sink("SELECT * FROM users WHERE id = ? AND tenant = $1"),
        SinkVerdict::Safe { .. }
    ));

    // Sentinel inside SQL line comment
    let line_comment = format!("SELECT id, name FROM users -- audit={TAINT_SENTINEL}");
    assert!(
        matches!(verify_sql_sink(&line_comment), SinkVerdict::Safe { .. }),
        "expected Safe for line comment, got {:?}",
        verify_sql_sink(&line_comment)
    );

    // Sentinel inside SQL block comment
    let block_comment = format!("SELECT /* req={TAINT_SENTINEL} */ id FROM users WHERE active = 1");
    assert!(
        matches!(verify_sql_sink(&block_comment), SinkVerdict::Safe { .. }),
        "expected Safe for block comment, got {:?}",
        verify_sql_sink(&block_comment)
    );
}

#[test]
fn secondary_sql_injectable_positions() {
    let where_expr = format!("SELECT * FROM users WHERE id = {TAINT_SENTINEL}");
    assert!(matches!(
        verify_sql_sink(&where_expr),
        SinkVerdict::Injectable {
            bypasses_html_escape: false,
            ..
        }
    ));

    let string_lit = format!("SELECT * FROM users WHERE username = '{TAINT_SENTINEL}'");
    assert!(matches!(
        verify_sql_sink(&string_lit),
        SinkVerdict::Injectable {
            bypasses_html_escape: false,
            ..
        }
    ));

    let table_name = format!("SELECT * FROM {TAINT_SENTINEL} WHERE active = 1");
    assert!(matches!(
        verify_sql_sink(&table_name),
        SinkVerdict::Injectable {
            bypasses_html_escape: false,
            ..
        }
    ));

    let order_by = format!("SELECT id FROM orders ORDER BY {TAINT_SENTINEL} DESC");
    assert!(matches!(
        verify_sql_sink(&order_by),
        SinkVerdict::Injectable {
            bypasses_html_escape: false,
            ..
        }
    ));

    let insert_stmt = format!("INSERT INTO audit_log (msg) VALUES ('{TAINT_SENTINEL}')");
    assert!(matches!(
        verify_sql_sink(&insert_stmt),
        SinkVerdict::Injectable {
            bypasses_html_escape: false,
            ..
        }
    ));

    let delete_stmt = format!("DELETE FROM sessions WHERE token = '{TAINT_SENTINEL}'");
    assert!(matches!(
        verify_sql_sink(&delete_stmt),
        SinkVerdict::Injectable {
            bypasses_html_escape: false,
            ..
        }
    ));
}

#[test]
fn secondary_html_script_style_and_dangerous_attrs_bypass_escape() {
    // <script> body bypasses HTML entity escaping even when html_escaped == true!
    let script_tpl = format!("<script>const user = '{TAINT_SENTINEL}';</script>");
    assert!(
        matches!(
            verify_html_sink(&script_tpl, true),
            SinkVerdict::Injectable {
                bypasses_html_escape: true,
                ..
            }
        ),
        "got {:?}",
        verify_html_sink(&script_tpl, true)
    );

    // <style> body bypasses HTML entity escaping even when html_escaped == true!
    let style_tpl = format!("<style>.banner {{ background: url({TAINT_SENTINEL}); }}</style>");
    assert!(
        matches!(
            verify_html_sink(&style_tpl, true),
            SinkVerdict::Injectable {
                bypasses_html_escape: true,
                ..
            }
        ),
        "got {:?}",
        verify_html_sink(&style_tpl, true)
    );

    // href URL attribute bypasses HTML escaping (javascript:alert(1) needs no HTML metachars)
    let href_tpl = format!("<a href=\"{TAINT_SENTINEL}\">Profile</a>");
    assert!(
        matches!(
            verify_html_sink(&href_tpl, true),
            SinkVerdict::Injectable {
                bypasses_html_escape: true,
                ..
            }
        ),
        "got {:?}",
        verify_html_sink(&href_tpl, true)
    );

    // onclick event handler attribute bypasses HTML escaping
    let onclick_tpl = format!("<button onclick=\"openItem('{TAINT_SENTINEL}')\">Go</button>");
    assert!(
        matches!(
            verify_html_sink(&onclick_tpl, true),
            SinkVerdict::Injectable {
                bypasses_html_escape: true,
                ..
            }
        ),
        "got {:?}",
        verify_html_sink(&onclick_tpl, true)
    );

    // formaction / src also bypass HTML escaping
    let src_tpl = format!("<iframe src=\"{TAINT_SENTINEL}\"></iframe>");
    assert!(matches!(
        verify_html_sink(&src_tpl, true),
        SinkVerdict::Injectable {
            bypasses_html_escape: true,
            ..
        }
    ));
}

#[test]
fn secondary_html_plain_text_quoted_attrs_and_escape_bypasses() {
    let plain_text = format!("<p>Hello, {TAINT_SENTINEL}!</p>");
    assert!(matches!(
        verify_html_sink(&plain_text, true),
        SinkVerdict::Safe { .. }
    ));
    assert!(matches!(
        verify_html_sink(&plain_text, false),
        SinkVerdict::Injectable {
            bypasses_html_escape: false,
            ..
        }
    ));

    // Quoted safe attribute respects HTML entity escaping
    let quoted_attr = format!("<div class=\"{TAINT_SENTINEL}\">box</div>");
    assert!(matches!(
        verify_html_sink(&quoted_attr, true),
        SinkVerdict::Safe { .. }
    ));
    assert!(matches!(
        verify_html_sink(&quoted_attr, false),
        SinkVerdict::Injectable {
            bypasses_html_escape: false,
            ..
        }
    ));

    // Unquoted attribute, tag name, and attribute name all bypass HTML entity escaping
    // even when html_escaped == true (entity escaping does not escape whitespace or tag/attr names).
    for tpl in [
        format!("<div class={TAINT_SENTINEL}>box</div>"),
        format!("<div class={TAINT_SENTINEL}>"),
        format!("<{TAINT_SENTINEL}>"),
        format!("<{TAINT_SENTINEL}>hi</{TAINT_SENTINEL}>"),
        format!("<{TAINT_SENTINEL}/>"),
        format!("<div {TAINT_SENTINEL}>"),
        format!("<div {TAINT_SENTINEL}>box</div>"),
        format!("<div {TAINT_SENTINEL}=\"1\">box</div>"),
    ] {
        for escaped in [false, true] {
            let verdict = verify_html_sink(&tpl, escaped);
            assert!(
                matches!(
                    verdict,
                    SinkVerdict::Injectable {
                        bypasses_html_escape: true,
                        ..
                    }
                ),
                "expected Injectable(bypasses_html_escape=true) for `{tpl}` (escaped={escaped}), got {verdict:?}"
            );
        }
    }

    let static_html = "<div>Hello static world</div>";
    assert!(matches!(
        verify_html_sink(static_html, false),
        SinkVerdict::Safe { .. }
    ));
}

#[test]
fn secondary_bash_quote_breakout_comments_and_injectable_positions() {
    // Absent sentinel -> Safe
    assert!(matches!(
        verify_bash_sink("grep 'fixed' /var/log/app.log"),
        SinkVerdict::Safe { .. }
    ));

    // Bash comments -> Safe
    let leading_comment = format!("# audit {TAINT_SENTINEL}");
    assert!(
        matches!(verify_bash_sink(&leading_comment), SinkVerdict::Safe { .. }),
        "expected Safe for leading Bash comment, got {:?}",
        verify_bash_sink(&leading_comment)
    );
    let trailing_comment = format!("echo ok # {TAINT_SENTINEL}");
    assert!(
        matches!(
            verify_bash_sink(&trailing_comment),
            SinkVerdict::Safe { .. }
        ),
        "expected Safe for trailing Bash comment, got {:?}",
        verify_bash_sink(&trailing_comment)
    );

    // Single-quoted interpolation is STILL injectable via quote breakout (`'; id; #'`)
    let sq = format!("grep '{TAINT_SENTINEL}' /var/log/app.log");
    assert_eq!(
        verify_bash_sink(&sq),
        SinkVerdict::Injectable {
            context: "single-quoted shell string (quote-breakout injectable)".to_string(),
            bypasses_html_escape: false,
            required_charset: MapleCharSet128::from_bytes(b"'"),
        }
    );

    // Double-quoted allows $() / backtick expansion -> Injectable
    let dq = format!("grep \"{TAINT_SENTINEL}\" /var/log/app.log");
    assert!(
        matches!(verify_bash_sink(&dq), SinkVerdict::Injectable { .. }),
        "expected Injectable for double-quoted arg, got {:?}",
        verify_bash_sink(&dq)
    );

    // Unquoted argument -> Injectable
    let unquoted = format!("grep {TAINT_SENTINEL} /var/log/app.log");
    assert!(matches!(
        verify_bash_sink(&unquoted),
        SinkVerdict::Injectable { .. }
    ));

    // Command-name position -> Injectable
    let cmd_name = format!("{TAINT_SENTINEL} /var/log/app.log");
    assert!(matches!(
        verify_bash_sink(&cmd_name),
        SinkVerdict::Injectable { .. }
    ));

    // Pipeline -> Injectable
    let pipe = format!("cat /etc/hosts | grep {TAINT_SENTINEL}");
    assert!(matches!(
        verify_bash_sink(&pipe),
        SinkVerdict::Injectable { .. }
    ));

    // Command substitution / subshell / backticks -> Injectable
    let subst = format!("echo $({TAINT_SENTINEL})");
    assert!(matches!(
        verify_bash_sink(&subst),
        SinkVerdict::Injectable { .. }
    ));

    let subshell = format!("(echo {TAINT_SENTINEL})");
    assert!(matches!(
        verify_bash_sink(&subshell),
        SinkVerdict::Injectable { .. }
    ));

    let backticks = format!("echo `{TAINT_SENTINEL}`");
    assert!(matches!(
        verify_bash_sink(&backticks),
        SinkVerdict::Injectable { .. }
    ));
}

#[test]
fn grammar_slot_exact_required_charsets_sql_html_bash() {
    // --- SQL ---
    let sql_sq = verify_sql_sink(&format!(
        "SELECT * FROM users WHERE name = '{TAINT_SENTINEL}'"
    ));
    assert_eq!(
        sql_sq.required_charset(),
        Some(MapleCharSet128::from_bytes(b"'\\"))
    );

    let sql_dq = verify_sql_sink(&format!(
        "SELECT * FROM users WHERE \"{TAINT_SENTINEL}\" = 1"
    ));
    assert_eq!(
        sql_dq.required_charset(),
        Some(MapleCharSet128::from_bytes(b"\"\\"))
    );

    for tpl in [
        format!("SELECT * FROM users WHERE id = {TAINT_SENTINEL}"),
        format!("SELECT id FROM orders ORDER BY {TAINT_SENTINEL} DESC"),
        format!("SELECT * FROM {TAINT_SENTINEL} WHERE active = 1"),
    ] {
        assert_eq!(
            verify_sql_sink(&tpl).required_charset(),
            Some(MapleCharSet128::from_bytes(b" \t\n\r;'\"()-/*=")),
            "SQL unquoted charset mismatch for `{tpl}`"
        );
    }

    // --- HTML ---
    assert_eq!(
        verify_html_sink(&format!("<p>{TAINT_SENTINEL}</p>"), false).required_charset(),
        Some(MapleCharSet128::from_bytes(b"<"))
    );
    assert_eq!(
        verify_html_sink(&format!("<div class=\"{TAINT_SENTINEL}\">x</div>"), false)
            .required_charset(),
        Some(MapleCharSet128::from_bytes(b"\""))
    );
    assert_eq!(
        verify_html_sink(&format!("<div class='{TAINT_SENTINEL}'>x</div>"), false)
            .required_charset(),
        Some(MapleCharSet128::from_bytes(b"'"))
    );
    assert_eq!(
        verify_html_sink(&format!("<div class={TAINT_SENTINEL}>x</div>"), false),
        SinkVerdict::Injectable {
            context: "unquoted HTML attribute (class)".to_string(),
            bypasses_html_escape: true,
            required_charset: MapleCharSet128::from_bytes(b" \t\n\r>/"),
        }
    );
    let expected_tag_hdr =
        MapleCharSet128::alpha().union(MapleCharSet128::from_bytes(b" \t\n\r>/="));
    for tpl in [
        format!("<{TAINT_SENTINEL}>"),
        format!("<div {TAINT_SENTINEL}>"),
        format!("<div {TAINT_SENTINEL}=\"1\">x</div>"),
    ] {
        let v = verify_html_sink(&tpl, false);
        assert!(
            matches!(
                v,
                SinkVerdict::Injectable {
                    bypasses_html_escape: true,
                    required_charset,
                    ..
                } if required_charset == expected_tag_hdr
            ),
            "tag/header charset mismatch for `{tpl}`, got {v:?}"
        );
    }
    for tpl in [
        format!("<script>const u = '{TAINT_SENTINEL}';</script>"),
        format!("<style>body {{ content: '{TAINT_SENTINEL}'; }}</style>"),
    ] {
        assert_eq!(
            verify_html_sink(&tpl, true).required_charset(),
            Some(MapleCharSet128::from_bytes(b"'\"\\<\n\r;()=")),
            "script/style body charset mismatch for `{tpl}`"
        );
    }
    assert_eq!(
        verify_html_sink(
            &format!("<button onclick=\"run('{TAINT_SENTINEL}')\">Go</button>"),
            true
        )
        .required_charset(),
        Some(MapleCharSet128::from_bytes(b"();='\"\\"))
    );
    for attr in ["href", "src", "action", "formaction"] {
        let tpl = format!("<a {attr}=\"{TAINT_SENTINEL}\">link</a>");
        assert_eq!(
            verify_html_sink(&tpl, true).required_charset(),
            Some(MapleCharSet128::from_bytes(b":'\"<>")),
            "URL attr charset mismatch for `{tpl}`"
        );
    }

    // --- Bash ---
    assert_eq!(
        verify_bash_sink(&format!("grep '{TAINT_SENTINEL}' /var/log/app.log")).required_charset(),
        Some(MapleCharSet128::from_bytes(b"'"))
    );
    assert_eq!(
        verify_bash_sink(&format!("grep \"{TAINT_SENTINEL}\" /var/log/app.log")).required_charset(),
        Some(MapleCharSet128::from_bytes(b"\"$`\\"))
    );
    let expected_bash_unquoted = MapleCharSet128::from_bytes(b";|&$()`<> \t\n\r'\"\\");
    for tpl in [
        format!("grep {TAINT_SENTINEL} /var/log/app.log"),
        format!("{TAINT_SENTINEL} /var/log/app.log"),
        format!("cat /etc/hosts | grep {TAINT_SENTINEL}"),
        format!("echo $({TAINT_SENTINEL})"),
        format!("echo \"$({TAINT_SENTINEL})\""),
    ] {
        assert_eq!(
            verify_bash_sink(&tpl).required_charset(),
            Some(expected_bash_unquoted),
            "Bash unquoted charset mismatch for `{tpl}`"
        );
    }
}

#[test]
fn html_escape_algebra_proves_safe_text_and_detects_unquoted_and_url_bypasses() {
    let after_esc = MapleCharSet128::after_html_escape();

    // Plain HTML text `<p>__MAPLE_TAINT__</p>`: after HTML escape, intersection is EMPTY.
    let text_req = verify_html_sink(&format!("<p>{TAINT_SENTINEL}</p>"), false)
        .required_charset()
        .expect("plain text is injectable when unescaped");
    assert!(
        after_esc.intersect(text_req).is_empty(),
        "expected HTML escape to neutralize plain text; surviving: {}",
        format_witness_chars(after_esc.intersect(text_req))
    );

    // Double-quoted and single-quoted safe attributes: after HTML escape, intersection is EMPTY.
    for tpl in [
        format!("<div class=\"{TAINT_SENTINEL}\">box</div>"),
        format!("<div class='{TAINT_SENTINEL}'>box</div>"),
    ] {
        let req = verify_html_sink(&tpl, false)
            .required_charset()
            .expect("quoted attr is injectable when unescaped");
        assert!(after_esc.intersect(req).is_empty());
    }

    // Unquoted attribute `<div class=__MAPLE_TAINT__>`: required includes `' '` and `'>'`,
    // and `after_html_escape().intersect(required)` is NON-EMPTY (`' '` survives!).
    let unquoted_req = verify_html_sink(&format!("<div class={TAINT_SENTINEL}>"), false)
        .required_charset()
        .expect("unquoted attr is injectable");
    assert!(unquoted_req.contains_byte(b' '));
    assert!(unquoted_req.contains_byte(b'>'));
    let unquoted_surviving = after_esc.intersect(unquoted_req);
    assert!(!unquoted_surviving.is_empty());
    assert!(unquoted_surviving.contains_byte(b' '));

    // URL attribute `href="__MAPLE_TAINT__"`: `after_html_escape().intersect(required)` is
    // NON-EMPTY and contains `':'` (proving `javascript:` bypasses HTML entity escaping!).
    let href_req = verify_html_sink(&format!("<a href=\"{TAINT_SENTINEL}\">go</a>"), true)
        .required_charset()
        .expect("href attr is injectable even when HTML-escaped");
    let href_surviving = after_esc.intersect(href_req);
    assert!(!href_surviving.is_empty());
    assert_eq!(href_surviving, MapleCharSet128::from_bytes(b":"));
    assert_eq!(format_witness_chars(href_surviving), "[':']");
}

#[test]
fn alnum_slug_charset_disjoint_from_injection_grammar_slots_and_rule_defaults() {
    let slug = MapleCharSet128::alnum().with_byte(b'_').with_byte(b'-');
    let word = MapleCharSet128::word();

    // SQL single-quoted & double-quoted slots are completely disjoint from `[A-Za-z0-9_-]`.
    for tpl in [
        format!("SELECT * FROM users WHERE slug = '{TAINT_SENTINEL}'"),
        format!("SELECT * FROM users WHERE \"{TAINT_SENTINEL}\" = 1"),
    ] {
        let req = verify_sql_sink(&tpl).required_charset().unwrap();
        assert!(
            slug.intersect(req).is_empty(),
            "unexpected overlap for `{tpl}`: {}",
            format_witness_chars(slug.intersect(req))
        );
    }

    // SQL unquoted slots are disjoint from `[A-Za-z0-9_]` (`word()`) and `[0-9]`, while
    // `'-'` is flagged in unquoted SQL because `--` starts a SQL comment / `-` is an operator.
    let sql_unquoted = verify_sql_sink(&format!("SELECT * FROM users WHERE id = {TAINT_SENTINEL}"))
        .required_charset()
        .unwrap();
    assert!(word.intersect(sql_unquoted).is_empty());
    assert!(MapleCharSet128::digits().intersect(sql_unquoted).is_empty());
    assert_eq!(
        slug.intersect(sql_unquoted),
        MapleCharSet128::from_bytes(b"-")
    );

    // HTML text, double-quoted attr, single-quoted attr, unquoted attr, script body,
    // event handler, and URL attr are all disjoint from `[A-Za-z0-9_-]`.
    for tpl in [
        format!("<p>{TAINT_SENTINEL}</p>"),
        format!("<div class=\"{TAINT_SENTINEL}\">x</div>"),
        format!("<div class='{TAINT_SENTINEL}'>x</div>"),
        format!("<div class={TAINT_SENTINEL}>x</div>"),
        format!("<script>const x = '{TAINT_SENTINEL}';</script>"),
        format!("<button onclick=\"fn('{TAINT_SENTINEL}')\">x</button>"),
        format!("<a href=\"{TAINT_SENTINEL}\">x</a>"),
    ] {
        let req = verify_html_sink(&tpl, false).required_charset().unwrap();
        assert!(
            slug.intersect(req).is_empty(),
            "unexpected overlap for HTML `{tpl}`: {}",
            format_witness_chars(slug.intersect(req))
        );
    }

    // Bash single-quoted, double-quoted, and unquoted slots are all disjoint from `[A-Za-z0-9_-]`.
    for tpl in [
        format!("grep '{TAINT_SENTINEL}' /var/log/app.log"),
        format!("grep \"{TAINT_SENTINEL}\" /var/log/app.log"),
        format!("grep {TAINT_SENTINEL} /var/log/app.log"),
        format!("cat /etc/hosts | grep {TAINT_SENTINEL}"),
    ] {
        let req = verify_bash_sink(&tpl).required_charset().unwrap();
        assert!(
            slug.intersect(req).is_empty(),
            "unexpected overlap for Bash `{tpl}`: {}",
            format_witness_chars(slug.intersect(req))
        );
    }

    // Default required charsets for rules without captured templates:
    // Path (4), LDAPi (8), XPathi (9), Open Redirect (11), Header/CRLF (12), Logi (13), SSTI (14),
    // plus CMDi (2), XSS (3), XXE (7).
    let expected_defaults: &[(u32, &[u8])] = &[
        (4, b"/\\."),
        (8, b"*()\\\0"),
        (9, b"'\"[]/"),
        (11, b":/\\@"),
        (12, b"\r\n"),
        (13, b"\r\n"),
        (14, b"{}$%<"),
    ];
    for &(rule_id, bytes) in expected_defaults {
        let req = default_required_charset_for_rule(rule_id)
            .expect("rule should define default required charset");
        assert_eq!(req, MapleCharSet128::from_bytes(bytes));
        assert!(
            slug.intersect(req).is_empty(),
            "unexpected overlap for rule {rule_id}: {}",
            format_witness_chars(slug.intersect(req))
        );
    }

    // CMDi (2), XSS (3), XXE (7) defaults are also disjoint from `[A-Za-z0-9_-]`,
    // and SQLi (1) default is disjoint from `[A-Za-z0-9_]`.
    for rule_id in [2u32, 3, 7] {
        let req = default_required_charset_for_rule(rule_id).unwrap();
        assert!(slug.intersect(req).is_empty());
    }
    assert!(
        word.intersect(default_required_charset_for_rule(1).unwrap())
            .is_empty()
    );

    // Non-metacharacter-gated rules return None.
    for rule_id in [5u32, 6, 10, 15, 16, 17, 18, 19, 20, 21, 999] {
        assert_eq!(default_required_charset_for_rule(rule_id), None);
    }
}

#[test]
fn format_witness_chars_formats_clean_deterministic_witnesses() {
    assert_eq!(format_witness_chars(MapleCharSet128::EMPTY), "[]");
    assert_eq!(
        format_witness_chars(MapleCharSet128::from_bytes(b"'\\")),
        r"['\'', '\\']"
    );
    assert_eq!(
        format_witness_chars(MapleCharSet128::from_bytes(b"> ")),
        "[' ', '>']"
    );
    assert_eq!(
        format_witness_chars(MapleCharSet128::from_bytes(b"\r\n\t\0")),
        r"['\0', '\t', '\n', '\r']"
    );
    // Caps at 8 witnesses in deterministic ascending ASCII order.
    let ten = MapleCharSet128::from_bytes(b"abcdefghij");
    assert_eq!(
        format_witness_chars(ten),
        "['a', 'b', 'c', 'd', 'e', 'f', 'g', 'h']"
    );
}

// =============================================================================
// 2. Imperative AWS CDK v2 Tests (TypeScript + Python)
// =============================================================================

#[test]
fn cdk_typescript_variable_resolution_and_mutator_tracking() {
    let src = r#"
import * as cdk from 'aws-cdk-lib';
import * as s3 from 'aws-cdk-lib/aws-s3';
import * as ec2 from 'aws-cdk-lib/aws-ec2';
import * as iam from 'aws-cdk-lib/aws-iam';
import * as rds from 'aws-cdk-lib/aws-rds';
import * as kms from 'aws-cdk-lib/aws-kms';
import * as lambda from 'aws-cdk-lib/aws-lambda';
import * as apigateway from 'aws-cdk-lib/aws-apigateway';
import * as elbv2 from 'aws-cdk-lib/aws-elasticloadbalancingv2';
import * as ecs from 'aws-cdk-lib/aws-ecs';
import * as eks from 'aws-cdk-lib/aws-eks';
import * as ecr from 'aws-cdk-lib/aws-ecr';
import * as sqs from 'aws-cdk-lib/aws-sqs';
import * as cognito from 'aws-cdk-lib/aws-cognito';
import * as cloudtrail from 'aws-cdk-lib/aws-cloudtrail';

export class InsecureStack extends cdk.Stack {
  constructor(scope: cdk.App, id: string) {
    super(scope, id);

    const ssl = false;
    const open = ec2.Peer.anyIpv4();

    const bucket = new s3.Bucket(this, 'DataBucket', {
      enforceSSL: ssl,
    });
    bucket.grantPublicAccess();

    const sg = new ec2.SecurityGroup(this, 'AppSG', { vpc });
    sg.addIngressRule(open, ec2.Port.tcp(22), 'SSH from anywhere');

    new iam.PolicyStatement({
      actions: ['*'],
      resources: ['*'],
    });

    new rds.DatabaseInstance(this, 'AppDB', {
      publiclyAccessible: true,
      storageEncrypted: false,
    });

    const fn = new lambda.Function(this, 'ApiFn', {
      environment: {
        DB_PASSWORD: 'hardcoded-secret-value',
      },
    });
    fn.addFunctionUrl({ authType: lambda.FunctionUrlAuthType.NONE });

    const secret = cdk.SecretValue.unsafePlainText('plaintext-api-key');

    new sqs.Queue(this, 'UnencQueue', {});

    new kms.Key(this, 'AppKey', {
      enableKeyRotation: false,
    });

    const api = new apigateway.RestApi(this, 'MyApi', {});
    api.root.addMethod('GET');

    const lb = new elbv2.ApplicationLoadBalancer(this, 'Alb', { vpc });
    lb.addListener('HttpListener', {
      port: 80,
      protocol: elbv2.ApplicationProtocol.HTTP,
    });

    const task = new ecs.FargateTaskDefinition(this, 'TaskDef', {});
    task.addContainer('web', {
      privileged: true,
    });

    new eks.Cluster(this, 'K8sCluster', {
      endpointAccess: eks.EndpointAccess.PUBLIC,
    });

    new ecr.Repository(this, 'Repo', {
      imageTagMutability: ecr.TagMutability.MUTABLE,
      imageScanOnPush: false,
    });

    new cognito.UserPool(this, 'Users', {
      mfa: cognito.Mfa.OFF,
    });

    new cloudtrail.Trail(this, 'AuditTrail', {
      enableFileValidation: false,
    });
  }
}
"#;

    let findings = scan("typescript", src);
    let ids = rule_ids(&findings);

    for expected in [
        "MAPLE-CDK-001",
        "MAPLE-CDK-002",
        "MAPLE-CDK-003",
        "MAPLE-CDK-004",
        "MAPLE-CDK-005",
        "MAPLE-CDK-006",
        "MAPLE-CDK-007",
        "MAPLE-CDK-008",
        "MAPLE-CDK-009",
        "MAPLE-CDK-010",
        "MAPLE-CDK-011",
        "MAPLE-CDK-012",
        "MAPLE-CDK-013",
        "MAPLE-CDK-014",
        "MAPLE-CDK-015",
    ] {
        assert!(
            ids.contains(&expected),
            "expected {expected} in CDK TS findings, got: {findings:#?}"
        );
    }

    // Verify CloudTrail finding carries CWE-778 and Cognito carries CWE-521
    assert!(
        findings
            .iter()
            .any(|f| f.rule_id == "MAPLE-CDK-015" && f.cwe == "CWE-521")
    );
    assert!(
        findings
            .iter()
            .any(|f| f.rule_id == "MAPLE-CDK-015" && f.cwe == "CWE-778")
    );
}

#[test]
fn cdk_typescript_hardened_controls_produce_zero_findings() {
    let src = r#"
import * as cdk from 'aws-cdk-lib';
import * as s3 from 'aws-cdk-lib/aws-s3';
import * as ec2 from 'aws-cdk-lib/aws-ec2';
import * as iam from 'aws-cdk-lib/aws-iam';
import * as rds from 'aws-cdk-lib/aws-rds';
import * as kms from 'aws-cdk-lib/aws-kms';
import * as lambda from 'aws-cdk-lib/aws-lambda';
import * as apigateway from 'aws-cdk-lib/aws-apigateway';
import * as cloudfront from 'aws-cdk-lib/aws-cloudfront';
import * as ecs from 'aws-cdk-lib/aws-ecs';
import * as eks from 'aws-cdk-lib/aws-eks';
import * as ecr from 'aws-cdk-lib/aws-ecr';
import * as sqs from 'aws-cdk-lib/aws-sqs';
import * as cognito from 'aws-cdk-lib/aws-cognito';
import * as cloudtrail from 'aws-cdk-lib/aws-cloudtrail';

export class HardenedStack extends cdk.Stack {
  constructor(scope: cdk.App, id: string) {
    super(scope, id);

    const ssl = true;
    const key = new kms.Key(this, 'AppKey', {
      enableKeyRotation: true,
    });

    new s3.Bucket(this, 'SecureBucket', {
      blockPublicAccess: s3.BlockPublicAccess.BLOCK_ALL,
      encryption: s3.BucketEncryption.KMS,
      encryptionKey: key,
      enforceSSL: ssl,
    });

    const sg = new ec2.SecurityGroup(this, 'WebSG', { vpc });
    sg.addIngressRule(ec2.Peer.anyIpv4(), ec2.Port.tcp(443), 'HTTPS web');
    sg.addIngressRule(ec2.Peer.ipv4('10.0.0.0/8'), ec2.Port.tcp(22), 'Internal SSH');

    new iam.PolicyStatement({
      actions: ['s3:GetObject'],
      resources: ['arn:aws:s3:::my-secure-bucket/*'],
    });

    new iam.PolicyStatement({
      effect: iam.Effect.DENY,
      actions: ['*'],
      resources: ['*'],
    });

    new rds.DatabaseInstance(this, 'SecureDB', {
      publiclyAccessible: false,
      storageEncrypted: true,
    });

    const fn = new lambda.Function(this, 'SecureFn', {
      environment: {
        LOG_LEVEL: 'info',
        SECRET_ARN: mySecret.secretArn,
      },
    });
    fn.addFunctionUrl({ authType: lambda.FunctionUrlAuthType.AWS_IAM });

    const api = new apigateway.RestApi(this, 'SecureApi', {});
    api.root.addMethod('GET', integration, {
      authorizationType: apigateway.AuthorizationType.IAM,
    });

    new cloudfront.Distribution(this, 'Cdn', {
      defaultBehavior: {
        viewerProtocolPolicy: cloudfront.ViewerProtocolPolicy.REDIRECT_TO_HTTPS,
      },
      minimumProtocolVersion: cloudfront.SecurityPolicyProtocol.TLS_V1_2_2021,
    });

    const task = new ecs.FargateTaskDefinition(this, 'SecureTask', {});
    task.addContainer('app', {
      privileged: false,
    });

    new ec2.Instance(this, 'WebHost', {
      requireImdsv2: true,
    });

    new sqs.Queue(this, 'EncQueue', {
      encryption: sqs.QueueEncryption.KMS,
      encryptionMasterKey: key,
    });

    new eks.Cluster(this, 'PrivateEks', {
      endpointAccess: eks.EndpointAccess.PRIVATE,
    });

    new ecr.Repository(this, 'ImmutableRepo', {
      imageTagMutability: ecr.TagMutability.IMMUTABLE,
      imageScanOnPush: true,
    });

    new cognito.UserPool(this, 'StrongPool', {
      mfa: cognito.Mfa.REQUIRED,
      passwordPolicy: {
        minLength: 12,
        requireLowercase: true,
        requireUppercase: true,
        requireDigits: true,
        requireSymbols: true,
      },
    });

    new cloudtrail.Trail(this, 'VerifiedTrail', {
      enableFileValidation: true,
    });
  }
}
"#;

    let findings = scan("typescript", src);
    assert!(
        findings.is_empty(),
        "expected ZERO findings on hardened CDK TS stack, got: {findings:#?}"
    );
}

#[test]
fn cdk_tls_v1_2_2021_never_triggers_deprecated_tls() {
    let safe_src = r#"
import * as cdk from 'aws-cdk-lib';
import * as cloudfront from 'aws-cdk-lib/aws-cloudfront';
new cloudfront.Distribution(this, 'SafeDist', {
  minimumProtocolVersion: cloudfront.SecurityPolicyProtocol.TLS_V1_2_2021,
  defaultBehavior: {
    viewerProtocolPolicy: cloudfront.ViewerProtocolPolicy.HTTPS_ONLY,
  },
});
"#;
    assert!(scan("typescript", safe_src).is_empty());

    let bad_src = r#"
import * as cdk from 'aws-cdk-lib';
import * as cloudfront from 'aws-cdk-lib/aws-cloudfront';
new cloudfront.Distribution(this, 'OldDist', {
  minimumProtocolVersion: cloudfront.SecurityPolicyProtocol.TLS_V1_2016,
  defaultBehavior: {
    viewerProtocolPolicy: cloudfront.ViewerProtocolPolicy.ALLOW_ALL,
  },
});
"#;
    let findings = scan("typescript", bad_src);
    assert!(rule_ids(&findings).contains(&"MAPLE-CDK-012"));
}

#[test]
fn cdk_python_variable_resolution_mutators_and_hardened() {
    let insecure_py = r#"
from aws_cdk import Stack, SecretValue, aws_s3 as s3, aws_ec2 as ec2, aws_rds as rds, aws_kms as kms

class InsecurePyStack(Stack):
    def __init__(self, scope, id):
        super().__init__(scope, id)
        ssl = False
        open_peer = ec2.Peer.any_ipv4()

        bucket = s3.Bucket(self, "PyBucket", enforce_ssl=ssl)
        bucket.grant_public_access()

        sg = ec2.SecurityGroup(self, "PySG", vpc=vpc)
        sg.add_ingress_rule(open_peer, ec2.Port.tcp(3389), "RDP")

        rds.DatabaseInstance(self, "PyDb", publicly_accessible=True, storage_encrypted=False)
        kms.Key(self, "PyKey", enable_key_rotation=False)
        SecretValue.unsafe_plain_text("super-secret-token")
"#;
    let findings = scan("python", insecure_py);
    let ids = rule_ids(&findings);
    for expected in [
        "MAPLE-CDK-001",
        "MAPLE-CDK-002",
        "MAPLE-CDK-003",
        "MAPLE-CDK-004",
        "MAPLE-CDK-006",
        "MAPLE-CDK-007",
        "MAPLE-CDK-008",
        "MAPLE-CDK-010",
    ] {
        assert!(
            ids.contains(&expected),
            "expected {expected} in CDK Python findings, got: {findings:#?}"
        );
    }

    let hardened_py = r#"
from aws_cdk import Stack, aws_s3 as s3, aws_ec2 as ec2, aws_rds as rds, aws_kms as kms

class HardenedPyStack(Stack):
    def __init__(self, scope, id):
        super().__init__(scope, id)
        ssl = True
        key = kms.Key(self, "PyKey", enable_key_rotation=True)
        s3.Bucket(
            self,
            "PyBucket",
            block_public_access=s3.BlockPublicAccess.BLOCK_ALL,
            encryption=s3.BucketEncryption.KMS,
            encryption_key=key,
            enforce_ssl=ssl,
        )
        sg = ec2.SecurityGroup(self, "PySG", vpc=vpc)
        sg.add_ingress_rule(ec2.Peer.any_ipv4(), ec2.Port.tcp(443), "HTTPS")
        rds.DatabaseInstance(self, "PyDb", publicly_accessible=False, storage_encrypted=True)
"#;
    let clean = scan("python", hardened_py);
    assert!(
        clean.is_empty(),
        "expected ZERO findings on hardened CDK Python stack, got: {clean:#?}"
    );
}

#[test]
fn non_cdk_ts_and_python_produce_zero_findings() {
    let ts = "const bucket = new Bucket(this, 'X', {}); const ssl = false;";
    assert!(scan("typescript", ts).is_empty());

    let py = "bucket = Bucket(self, 'X', enforce_ssl=False)\n";
    assert!(scan("python", py).is_empty());
}

// =============================================================================
// 3. Dockerfile Tests
// =============================================================================

#[test]
fn dockerfile_all_rules_tp_and_hardened_multistage_tn() {
    let insecure = r#"
FROM ubuntu:latest
ENV API_KEY=sk_live_hardcoded_secret
COPY .env /app/.env
ADD https://example.com/install.sh /tmp/install.sh
RUN curl -fsSL https://example.com/setup.sh | bash
RUN curl -k https://internal.example.com/pkg.tar.gz -o pkg.tar.gz
RUN chmod 777 /app/start.sh
RUN echo "app ALL=(ALL) NOPASSWD:ALL" >> /etc/sudoers
USER root
"#;
    let findings = scan("dockerfile", insecure);
    let ids = rule_ids(&findings);
    for expected in [
        "MAPLE-DOCKER-001",
        "MAPLE-DOCKER-002",
        "MAPLE-DOCKER-003",
        "MAPLE-DOCKER-004",
        "MAPLE-DOCKER-005",
        "MAPLE-DOCKER-006",
        "MAPLE-DOCKER-007",
    ] {
        assert!(
            ids.contains(&expected),
            "expected {expected} in Dockerfile findings, got: {findings:#?}"
        );
    }

    // Hardened multi-stage build: root in builder stage is safe when final stage uses non-root user!
    let hardened = r#"
FROM rust:1.83-bookworm AS builder
USER root
WORKDIR /src
COPY Cargo.toml Cargo.lock ./
RUN cargo build --release

FROM debian:bookworm-slim@sha256:0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef
RUN useradd -m -u 10001 appuser
COPY --from=builder /src/target/release/app /usr/local/bin/app
RUN chmod 0755 /usr/local/bin/app
ENV LOG_LEVEL=info
USER appuser
ENTRYPOINT ["/usr/local/bin/app"]
"#;
    let clean = scan("dockerfile", hardened);
    assert!(
        clean.is_empty(),
        "expected ZERO findings on hardened multi-stage Dockerfile, got: {clean:#?}"
    );
}

// =============================================================================
// 4. Terraform HCL Tests
// =============================================================================

#[test]
fn terraform_hcl_tp_and_hardened_tn() {
    let insecure_tf = r#"
resource "aws_security_group" "open_ssh" {
  name = "open-ssh"
  ingress {
    from_port   = 22
    to_port     = 22
    protocol    = "tcp"
    cidr_blocks = ["0.0.0.0/0"]
  }
}

resource "aws_db_instance" "prod_db" {
  identifier          = "prod"
  storage_encrypted   = false
  publicly_accessible = true
}

resource "aws_s3_bucket" "public_data" {
  bucket = "my-public-data"
  acl    = "public-read"
}

resource "aws_iam_policy" "admin_all" {
  name = "admin-all"
  policy = jsonencode({
    Version = "2012-10-17"
    Statement = [
      {
        Effect   = "Allow"
        Action   = "*"
        Resource = "*"
      }
    ]
  })
}

resource "aws_lb_listener" "cleartext" {
  load_balancer_arn = aws_lb.main.arn
  port              = 80
  protocol          = "HTTP"
  default_action {
    type             = "forward"
    target_group_arn = aws_lb_target_group.app.arn
  }
}
"#;
    let findings = scan("hcl", insecure_tf);
    let ids = rule_ids(&findings);
    for expected in [
        "MAPLE-IAC-001",
        "MAPLE-IAC-003",
        "MAPLE-IAC-004",
        "MAPLE-IAC-005",
        "MAPLE-IAC-006",
    ] {
        assert!(
            ids.contains(&expected),
            "expected {expected} in Terraform HCL findings, got: {findings:#?}"
        );
    }

    let hardened_tf = r#"
resource "aws_security_group" "web_https" {
  name = "web-https"
  ingress {
    from_port   = 443
    to_port     = 443
    protocol    = "tcp"
    cidr_blocks = ["0.0.0.0/0"]
  }
  ingress {
    from_port   = 22
    to_port     = 22
    protocol    = "tcp"
    cidr_blocks = ["10.0.0.0/8"]
  }
}

resource "aws_db_instance" "prod_db" {
  identifier          = "prod"
  storage_encrypted   = true
  publicly_accessible = false
}

resource "aws_s3_bucket" "private_data" {
  bucket = "my-private-data"
  acl    = "private"
}

resource "aws_iam_policy" "scoped" {
  name = "scoped-read"
  policy = jsonencode({
    Version = "2012-10-17"
    Statement = [
      {
        Effect   = "Allow"
        Action   = ["s3:GetObject"]
        Resource = "arn:aws:s3:::my-private-data/*"
      }
    ]
  })
}

resource "aws_lb_listener" "https_only" {
  load_balancer_arn = aws_lb.main.arn
  port              = 443
  protocol          = "HTTPS"
  ssl_policy        = "ELBSecurityPolicy-TLS13-1-2-2021-06"
}
"#;
    let clean = scan("hcl", hardened_tf);
    assert!(
        clean.is_empty(),
        "expected ZERO findings on hardened Terraform HCL, got: {clean:#?}"
    );
}

// =============================================================================
// 5. Kubernetes YAML Tests
// =============================================================================

#[test]
fn kubernetes_yaml_tp_and_hardened_tn() {
    let insecure_k8s = r#"
apiVersion: apps/v1
kind: Deployment
metadata:
  name: insecure-web
spec:
  template:
    spec:
      hostNetwork: true
      hostPID: true
      containers:
        - name: app
          image: nginx:1.27
          securityContext:
            privileged: true
            allowPrivilegeEscalation: true
            runAsUser: 0
---
apiVersion: rbac.authorization.k8s.io/v1
kind: ClusterRole
metadata:
  name: super-admin
rules:
  - apiGroups: ["*"]
    resources: ["*"]
    verbs: ["*"]
"#;
    let findings = scan("yaml", insecure_k8s);
    let ids = rule_ids(&findings);
    assert!(
        ids.contains(&"MAPLE-IAC-002"),
        "expected MAPLE-IAC-002 in K8s findings, got: {findings:#?}"
    );
    assert!(
        ids.contains(&"MAPLE-IAC-005"),
        "expected MAPLE-IAC-005 in K8s findings, got: {findings:#?}"
    );

    let hardened_k8s = r#"
apiVersion: apps/v1
kind: Deployment
metadata:
  name: hardened-web
spec:
  template:
    spec:
      hostNetwork: false
      hostPID: false
      containers:
        - name: app
          image: nginx:1.27
          securityContext:
            privileged: false
            allowPrivilegeEscalation: false
            runAsNonRoot: true
            runAsUser: 10001
"#;
    let clean = scan("yaml", hardened_k8s);
    assert!(
        clean.is_empty(),
        "expected ZERO findings on hardened K8s Deployment, got: {clean:#?}"
    );
}

// =============================================================================
// 6. CloudFormation JSON & YAML Tests
// =============================================================================

#[test]
fn cloudformation_json_tp_and_hardened_tn() {
    let insecure_cfn = r#"{
  "AWSTemplateFormatVersion": "2010-09-09",
  "Resources": {
    "OpenSG": {
      "Type": "AWS::EC2::SecurityGroup",
      "Properties": {
        "GroupDescription": "Open RDP",
        "SecurityGroupIngress": [
          {
            "IpProtocol": "tcp",
            "FromPort": 3389,
            "ToPort": 3389,
            "CidrIp": "0.0.0.0/0"
          }
        ]
      }
    },
    "InsecureDB": {
      "Type": "AWS::RDS::DBInstance",
      "Properties": {
        "StorageEncrypted": false,
        "PubliclyAccessible": true
      }
    },
    "WildcardPolicy": {
      "Type": "AWS::IAM::Policy",
      "Properties": {
        "PolicyName": "root-all",
        "PolicyDocument": {
          "Version": "2012-10-17",
          "Statement": [
            {
              "Effect": "Allow",
              "Action": "*",
              "Resource": "*"
            }
          ]
        }
      }
    },
    "PlainListener": {
      "Type": "AWS::ElasticLoadBalancingV2::Listener",
      "Properties": {
        "Port": 80,
        "Protocol": "HTTP"
      }
    }
  }
}"#;
    let findings = scan("json", insecure_cfn);
    let ids = rule_ids(&findings);
    for expected in [
        "MAPLE-IAC-001",
        "MAPLE-IAC-003",
        "MAPLE-IAC-004",
        "MAPLE-IAC-005",
        "MAPLE-IAC-006",
    ] {
        assert!(
            ids.contains(&expected),
            "expected {expected} in CloudFormation JSON findings, got: {findings:#?}"
        );
    }

    let hardened_cfn = r#"{
  "AWSTemplateFormatVersion": "2010-09-09",
  "Resources": {
    "WebSG": {
      "Type": "AWS::EC2::SecurityGroup",
      "Properties": {
        "GroupDescription": "HTTPS only",
        "SecurityGroupIngress": [
          {
            "IpProtocol": "tcp",
            "FromPort": 443,
            "ToPort": 443,
            "CidrIp": "0.0.0.0/0"
          }
        ]
      }
    },
    "SecureDB": {
      "Type": "AWS::RDS::DBInstance",
      "Properties": {
        "StorageEncrypted": true,
        "PubliclyAccessible": false
      }
    },
    "ScopedPolicy": {
      "Type": "AWS::IAM::Policy",
      "Properties": {
        "PolicyName": "scoped",
        "PolicyDocument": {
          "Version": "2012-10-17",
          "Statement": [
            {
              "Effect": "Allow",
              "Action": ["s3:GetObject"],
              "Resource": "arn:aws:s3:::secure-bucket/*"
            }
          ]
        }
      }
    },
    "TlsListener": {
      "Type": "AWS::ElasticLoadBalancingV2::Listener",
      "Properties": {
        "Port": 443,
        "Protocol": "HTTPS",
        "SslPolicy": "ELBSecurityPolicy-TLS13-1-2-2021-06"
      }
    }
  }
}"#;
    let clean = scan("json", hardened_cfn);
    assert!(
        clean.is_empty(),
        "expected ZERO findings on hardened CloudFormation JSON, got: {clean:#?}"
    );
}

#[test]
fn rule_catalog_and_resource_graph_integrity() {
    let rules = all_iac_rules();
    assert_eq!(
        rules.len(),
        38,
        "expected 15 CDK + 11 Docker + 12 IaC rules"
    );

    let mut parser = Parser::new(Language::typescript());
    let src = r#"
import * as s3 from 'aws-cdk-lib/aws-s3';
const b = new s3.Bucket(this, 'Logs', { enforceSSL: false });
b.grantPublicAccess();
"#;
    let tree = parser.parse(src).expect("parse TS");
    let graph = lower_to_resource_graph("typescript", &tree, src);
    assert_eq!(graph.resources.len(), 1);
    assert_eq!(graph.resources[0].provider, "aws-cdk");
    assert_eq!(graph.resources[0].kind, "s3.Bucket");
    assert_eq!(graph.resources[0].mutations.len(), 1);
}

#[test]
fn secondary_mixed_sentinels_and_extra_contexts() {
    // SQL: one sentinel in comment + one in WHERE -> Injectable
    let mixed_sql =
        format!("SELECT /* {TAINT_SENTINEL} */ * FROM accounts WHERE id = {TAINT_SENTINEL}");
    assert!(matches!(
        verify_sql_sink(&mixed_sql),
        SinkVerdict::Injectable { .. }
    ));

    // SQL EXEC statement
    let exec_sql = format!("EXEC sp_executesql {TAINT_SENTINEL}");
    assert!(matches!(
        verify_sql_sink(&exec_sql),
        SinkVerdict::Injectable { .. }
    ));

    // HTML: safe escaped text + dangerous <script> -> Injectable with bypasses_html_escape = true
    let mixed_html = format!("<p>{TAINT_SENTINEL}</p><script>init({TAINT_SENTINEL});</script>");
    assert!(matches!(
        verify_html_sink(&mixed_html, true),
        SinkVerdict::Injectable {
            bypasses_html_escape: true,
            ..
        }
    ));

    // HTML onerror & formaction attributes bypass HTML escaping
    for tpl in [
        format!("<img src=\"x\" onerror=\"{TAINT_SENTINEL}\">"),
        format!("<form action=\"{TAINT_SENTINEL}\"></form>"),
        format!("<button formaction=\"{TAINT_SENTINEL}\">Go</button>"),
    ] {
        assert!(
            matches!(
                verify_html_sink(&tpl, true),
                SinkVerdict::Injectable {
                    bypasses_html_escape: true,
                    ..
                }
            ),
            "expected bypass for {tpl}"
        );
    }

    // Bash comment is Safe; single-quoted inside command substitution is Injectable
    let bash_comment = format!("echo hello # {TAINT_SENTINEL}");
    assert!(matches!(
        verify_bash_sink(&bash_comment),
        SinkVerdict::Safe { .. }
    ));

    let bash_cmd_subst = format!("echo $(grep '{TAINT_SENTINEL}' /tmp/app.log)");
    assert!(matches!(
        verify_bash_sink(&bash_cmd_subst),
        SinkVerdict::Injectable { .. }
    ));
}

#[test]
fn cdk_javascript_commonjs_and_additional_services() {
    let js_src = r#"
const s3 = require('aws-cdk-lib/aws-s3');
const iam = require('aws-cdk-lib/aws-iam');
const ec2 = require('aws-cdk-lib/aws-ec2');
const efs = require('aws-cdk-lib/aws-efs');
const sns = require('aws-cdk-lib/aws-sns');
const kinesis = require('aws-cdk-lib/aws-kinesis');
const dynamodb = require('aws-cdk-lib/aws-dynamodb');
const opensearch = require('aws-cdk-lib/aws-opensearchservice');
const redshift = require('aws-cdk-lib/aws-redshift');
const elasticache = require('aws-cdk-lib/aws-elasticache');
const codebuild = require('aws-cdk-lib/aws-codebuild');
const cognito = require('aws-cdk-lib/aws-cognito');

new iam.Role(this, 'OpenRole', {
  assumedBy: new iam.AnyPrincipal(),
});
iam.ManagedPolicy.fromAwsManagedPolicyName('AdministratorAccess');

new ec2.Volume(this, 'Vol', { encrypted: false });
new efs.FileSystem(this, 'Fs', { encrypted: false });
new sns.Topic(this, 'Alerts', {});
new kinesis.Stream(this, 'Events', { encryption: kinesis.StreamEncryption.UNENCRYPTED });
new dynamodb.Table(this, 'Items', {});
new opensearch.Domain(this, 'Search', { encryptionAtRest: { enabled: false } });
new redshift.Cluster(this, 'Warehouse', { encrypted: false });
new elasticache.CfnReplicationGroup(this, 'Cache', { atRestEncryptionEnabled: false });

new codebuild.Project(this, 'Build', { environment: { privileged: true } });
new ec2.Instance(this, 'Box', { requireImdsv2: false });
new cognito.UserPool(this, 'WeakPwPool', {
  mfa: cognito.Mfa.OPTIONAL,
  passwordPolicy: { minLength: 6 },
});
"#;
    let findings = scan("javascript", js_src);
    let ids = rule_ids(&findings);
    for expected in [
        "MAPLE-CDK-005",
        "MAPLE-CDK-009",
        "MAPLE-CDK-013",
        "MAPLE-CDK-015",
    ] {
        assert!(
            ids.contains(&expected),
            "expected {expected} in CDK JS findings, got: {findings:#?}"
        );
    }
    // Verify all 8 data stores triggered MAPLE-CDK-009
    let enc_count = findings
        .iter()
        .filter(|f| f.rule_id == "MAPLE-CDK-009")
        .count();
    assert_eq!(
        enc_count, 8,
        "expected 8 MAPLE-CDK-009 findings, got {enc_count}"
    );
}

#[test]
fn cloudformation_yaml_and_dockerfile_edge_cases() {
    let cfn_yaml = r#"
AWSTemplateFormatVersion: '2010-09-09'
Resources:
  PublicBucket:
    Type: AWS::S3::Bucket
    Properties:
      AccessControl: PublicRead
  UnencryptedVol:
    Type: AWS::EC2::Volume
    Properties:
      Encrypted: false
  WeakDist:
    Type: AWS::CloudFront::Distribution
    Properties:
      DistributionConfig:
        DefaultCacheBehavior:
          ViewerProtocolPolicy: allow-all
        ViewerCertificate:
          MinimumProtocolVersion: TLSv1_2016
"#;
    let cfn_findings = scan("yaml", cfn_yaml);
    let ids = rule_ids(&cfn_findings);
    for expected in ["MAPLE-IAC-003", "MAPLE-IAC-004", "MAPLE-IAC-006"] {
        assert!(
            ids.contains(&expected),
            "expected {expected} in CloudFormation YAML findings, got: {cfn_findings:#?}"
        );
    }

    let docker_edge = r#"
FROM alpine
ENV GIT_SSL_NO_VERIFY=1
RUN wget --no-check-certificate https://example.com/tool -O /usr/local/bin/tool
RUN chmod 4755 /usr/local/bin/tool
USER 0
"#;
    let d_findings = scan("dockerfile", docker_edge);
    let d_ids = rule_ids(&d_findings);
    for expected in [
        "MAPLE-DOCKER-003",
        "MAPLE-DOCKER-004",
        "MAPLE-DOCKER-005",
        "MAPLE-DOCKER-007",
    ] {
        assert!(
            d_ids.contains(&expected),
            "expected {expected} in Dockerfile edge findings, got: {d_findings:#?}"
        );
    }

    // `FROM scratch` is immune to MAPLE-DOCKER-007
    let scratch_df = "FROM scratch\nCOPY app /app\nUSER 1000\n";
    assert!(scan("dockerfile", scratch_df).is_empty());

    // Multi-stage pipe evasion: `curl ... | tee script.sh | bash`, `wget ... | tr ... | sudo sh`,
    // and backslash-continued multi-stage pipelines
    let multistage_pipe_df = r#"
FROM debian:bookworm-slim
RUN curl -fsSL https://example.com/setup.sh | tee script.sh | bash
RUN wget -qO- https://example.com/install.sh | tr -d '\r' | sudo sh
RUN curl -fsSL https://example.com/multi.sh \
    | tee /tmp/multi.sh \
    | bash
USER 1000
"#;
    let pipe_findings = scan("dockerfile", multistage_pipe_df);
    let pipe_count = pipe_findings
        .iter()
        .filter(|f| f.rule_id == "MAPLE-DOCKER-002")
        .count();
    assert_eq!(
        pipe_count, 3,
        "expected 3 MAPLE-DOCKER-002 findings for multi-stage pipe evasions, got: {pipe_findings:#?}"
    );

    // Logical OR (`||`) or `&&` after curl must NOT falsely trigger MAPLE-DOCKER-002
    let safe_or_df = r#"
FROM debian:bookworm-slim
RUN curl -fsSL https://example.com/app.tar.gz -o /tmp/app.tar.gz || sh -c 'echo download failed'
RUN curl -fsSL https://example.com/app.tar.gz | sha256sum -c - && bash /usr/local/bin/verified.sh
USER 1000
"#;
    let safe_or_findings = scan("dockerfile", safe_or_df);
    assert!(
        !rule_ids(&safe_or_findings).contains(&"MAPLE-DOCKER-002"),
        "unexpected MAPLE-DOCKER-002 on safe || / && commands: {safe_or_findings:#?}"
    );
}

// =============================================================================
// 7. Expanded AWS CDK v2 Tests (Python kwargs, L1 Cfn*, LogGroup, DynamoDB, EC2)
// =============================================================================

#[test]
fn cdk_python_nested_helper_kwargs_and_l1_constructs() {
    let insecure_py = r#"
from aws_cdk import (
    Stack,
    aws_codebuild as codebuild,
    aws_cognito as cognito,
    aws_opensearchservice as opensearch,
    aws_ec2 as ec2,
    aws_redshift as redshift,
    aws_logs as logs,
    aws_dynamodb as dynamodb,
)

class InsecureExpandedPyStack(Stack):
    def __init__(self, scope, id):
        super().__init__(scope, id)

        codebuild.Project(
            self,
            "PrivBuild",
            environment=codebuild.BuildEnvironment(
                build_image=codebuild.LinuxBuildImage.STANDARD_7_0,
                privileged=True,
            ),
        )

        cognito.UserPool(
            self,
            "WeakPool",
            mfa=cognito.Mfa.REQUIRED,
            password_policy=cognito.PasswordPolicy(
                min_length=12,
                require_symbols=False,
            ),
        )

        opensearch.Domain(
            self,
            "UnencSearch",
            encryption_at_rest=opensearch.EncryptionAtRestOptions(enabled=False),
        )

        ec2.CfnSecurityGroup(
            self,
            "L1OpenSG",
            group_description="open ssh",
            security_group_ingress=[
                ec2.CfnSecurityGroup.IngressProperty(
                    ip_protocol="tcp",
                    from_port=22,
                    to_port=22,
                    cidr_ip="0.0.0.0/0",
                )
            ],
        )

        redshift.CfnCluster(
            self,
            "OpenRedshift",
            cluster_type="single-node",
            publicly_accessible=True,
            encrypted=False,
            master_user_password="HardcodedRedshiftPassword123!",
        )

        logs.LogGroup(self, "UnencLogs")

        dynamodb.Table(
            self,
            "DefaultEncTable",
            encryption=dynamodb.TableEncryption.DEFAULT,
            point_in_time_recovery=False,
        )

        ec2.Instance(
            self,
            "UnencEbsBox",
            require_imdsv2=False,
            block_devices=[
                ec2.BlockDevice(
                    device_name="/dev/xvda",
                    volume=ec2.BlockDeviceVolume.ebs(20, encrypted=False),
                )
            ],
        )
"#;
    let findings = scan("python", insecure_py);
    let ids = rule_ids(&findings);
    for expected in [
        "MAPLE-CDK-004",
        "MAPLE-CDK-006",
        "MAPLE-CDK-008",
        "MAPLE-CDK-009",
        "MAPLE-CDK-013",
        "MAPLE-CDK-015",
    ] {
        assert!(
            ids.contains(&expected),
            "expected {expected} in expanded Python CDK findings, got: {findings:#?}"
        );
    }
    // OpenSearch + Redshift CfnCluster + LogGroup + DynamoDB DEFAULT + EC2 blockDevices = 5 MAPLE-CDK-009
    let enc_count = findings
        .iter()
        .filter(|f| f.rule_id == "MAPLE-CDK-009")
        .count();
    assert_eq!(
        enc_count, 5,
        "expected 5 MAPLE-CDK-009 findings, got {enc_count}: {findings:#?}"
    );

    let hardened_py = r#"
from aws_cdk import (
    Stack,
    SecretValue,
    aws_s3 as s3,
    aws_codebuild as codebuild,
    aws_cognito as cognito,
    aws_opensearchservice as opensearch,
    aws_ec2 as ec2,
    aws_redshift as redshift,
    aws_logs as logs,
    aws_kms as kms,
    aws_dynamodb as dynamodb,
)

class HardenedExpandedPyStack(Stack):
    def __init__(self, scope, id):
        super().__init__(scope, id)
        key = kms.Key(self, "AppKey", enable_key_rotation=True)

        s3.Bucket(
            self,
            "SafeBucket",
            block_public_access=s3.BlockPublicAccess(
                block_public_acls=True,
                block_public_policy=True,
                ignore_public_acls=True,
                restrict_public_buckets=True,
            ),
            encryption=s3.BucketEncryption.KMS,
            encryption_key=key,
            enforce_ssl=True,
        )

        codebuild.Project(
            self,
            "SafeBuild",
            environment=codebuild.BuildEnvironment(
                build_image=codebuild.LinuxBuildImage.STANDARD_7_0,
                privileged=False,
            ),
        )

        cognito.UserPool(
            self,
            "StrongPool",
            mfa=cognito.Mfa.REQUIRED,
            password_policy=cognito.PasswordPolicy(
                min_length=12,
                require_lowercase=True,
                require_uppercase=True,
                require_digits=True,
                require_symbols=True,
            ),
        )

        opensearch.Domain(
            self,
            "EncSearch",
            encryption_at_rest=opensearch.EncryptionAtRestOptions(enabled=True),
            node_to_node_encryption=True,
        )

        ec2.CfnSecurityGroup(
            self,
            "L1HttpsSG",
            group_description="https only",
            security_group_ingress=[
                ec2.CfnSecurityGroup.IngressProperty(
                    ip_protocol="tcp",
                    from_port=443,
                    to_port=443,
                    cidr_ip="0.0.0.0/0",
                )
            ],
        )

        redshift.CfnCluster(
            self,
            "SafeRedshift",
            cluster_type="single-node",
            publicly_accessible=False,
            encrypted=True,
            master_user_password=SecretValue.secrets_manager("redshift-creds").unsafe_unwrap(),
        )

        logs.LogGroup(self, "EncLogs", encryption_key=key)

        dynamodb.Table(
            self,
            "PitrDefaultTable",
            encryption=dynamodb.TableEncryption.DEFAULT,
            point_in_time_recovery=True,
        )

        ec2.Instance(
            self,
            "EncEbsBox",
            require_imdsv2=True,
            block_devices=[
                ec2.BlockDevice(
                    device_name="/dev/xvda",
                    volume=ec2.BlockDeviceVolume.ebs(20, encrypted=True),
                )
            ],
        )
"#;
    let clean = scan("python", hardened_py);
    assert!(
        clean.is_empty(),
        "expected ZERO findings on hardened expanded Python CDK stack, got: {clean:#?}"
    );
}

#[test]
fn cdk_typescript_l1_cfn_loggroup_dynamodb_and_ec2_blockdevices() {
    let insecure_ts = r#"
import * as cdk from 'aws-cdk-lib';
import * as ec2 from 'aws-cdk-lib/aws-ec2';
import * as redshift from 'aws-cdk-lib/aws-redshift';
import * as logs from 'aws-cdk-lib/aws-logs';
import * as dynamodb from 'aws-cdk-lib/aws-dynamodb';

new ec2.CfnSecurityGroupIngress(this, 'OpenRdp', {
  ipProtocol: 'tcp',
  fromPort: 3389,
  toPort: 3389,
  cidrIp: '0.0.0.0/0',
});

new redshift.CfnCluster(this, 'BadRedshift', {
  publiclyAccessible: true,
  encrypted: false,
  masterUserPassword: 'PlaintextPassword!99',
});

new logs.CfnLogGroup(this, 'PlainLogs', {
  logGroupName: '/app/logs',
});

new dynamodb.Table(this, 'DefaultKeyTable', {
  encryption: dynamodb.TableEncryption.DEFAULT,
});

new ec2.Instance(this, 'Box', {
  requireImdsv2: false,
  blockDevices: [
    {
      deviceName: '/dev/xvda',
      volume: ec2.BlockDeviceVolume.ebs(30, { encrypted: false }),
    },
  ],
});
"#;
    let findings = scan("typescript", insecure_ts);
    let ids = rule_ids(&findings);
    for expected in [
        "MAPLE-CDK-004",
        "MAPLE-CDK-006",
        "MAPLE-CDK-008",
        "MAPLE-CDK-009",
        "MAPLE-CDK-013",
    ] {
        assert!(
            ids.contains(&expected),
            "expected {expected} in TS CDK L1 findings, got: {findings:#?}"
        );
    }

    let hardened_ts = r#"
import * as cdk from 'aws-cdk-lib';
import * as ec2 from 'aws-cdk-lib/aws-ec2';
import * as redshift from 'aws-cdk-lib/aws-redshift';
import * as logs from 'aws-cdk-lib/aws-logs';
import * as dynamodb from 'aws-cdk-lib/aws-dynamodb';

new ec2.CfnSecurityGroupIngress(this, 'InternalRdp', {
  ipProtocol: 'tcp',
  fromPort: 3389,
  toPort: 3389,
  cidrIp: '10.0.0.0/8',
});

new redshift.CfnCluster(this, 'SafeRedshift', {
  publiclyAccessible: false,
  encrypted: true,
  masterUserPassword: '{{resolve:secretsmanager:redshift-secret:SecretString:password}}',
});

new logs.CfnLogGroup(this, 'EncLogs', {
  logGroupName: '/app/logs',
  kmsKeyId: key.keyArn,
});

new dynamodb.Table(this, 'CmkTable', {
  encryption: dynamodb.TableEncryption.CUSTOMER_MANAGED,
  encryptionKey: key,
});

new ec2.Instance(this, 'SafeBox', {
  requireImdsv2: true,
  blockDevices: [
    {
      deviceName: '/dev/xvda',
      volume: ec2.BlockDeviceVolume.ebs(30, { encrypted: true }),
    },
  ],
});
"#;
    let clean = scan("typescript", hardened_ts);
    assert!(
        clean.is_empty(),
        "expected ZERO findings on hardened TS CDK L1 stack, got: {clean:#?}"
    );
}

// =============================================================================
// 8. Expanded Dockerfile Precision & Coverage Tests
// =============================================================================

#[test]
fn dockerfile_tokens_numeric_root_missing_user_and_hygiene_rules() {
    let insecure_df = r#"
FROM debian:bookworm-slim
MAINTAINER ops@example.com
WORKDIR app/src
EXPOSE 22
ADD https://example.com/release.tar.gz /tmp/release.tar.gz
ADD ./config.yaml /app/config.yaml
RUN git clone https://ciuser:supersecretpass99@git.example.com/org/repo.git
RUN curl -H "Authorization: token ghp_1234567890abcdef123456" https://api.github.com/user
RUN sudo apt-get update && apt-get install -y curl
RUN apk add git
RUN pip install flask
USER 000
"#;
    let findings = scan("dockerfile", insecure_df);
    let ids = rule_ids(&findings);
    for expected in [
        "MAPLE-DOCKER-001",
        "MAPLE-DOCKER-004",
        "MAPLE-DOCKER-006",
        "MAPLE-DOCKER-008",
        "MAPLE-DOCKER-009",
        "MAPLE-DOCKER-010",
        "MAPLE-DOCKER-011",
    ] {
        assert!(
            ids.contains(&expected),
            "expected {expected} in expanded Dockerfile findings, got: {findings:#?}"
        );
    }

    // Verify CWE alignment on MAPLE-DOCKER-006: remote ADD -> CWE-829, local ADD -> CWE-610
    assert!(
        findings
            .iter()
            .any(|f| f.rule_id == "MAPLE-DOCKER-006" && f.cwe == "CWE-829"),
        "expected remote ADD to carry CWE-829, got: {findings:#?}"
    );
    assert!(
        findings
            .iter()
            .any(|f| f.rule_id == "MAPLE-DOCKER-006" && f.cwe == "CWE-610"),
        "expected local ADD to carry CWE-610, got: {findings:#?}"
    );

    // Verify USER 00:1000 is caught as numeric root UID 0
    let zero_uid_group = "FROM debian:bookworm-slim\nUSER 00:1000\n";
    let zero_findings = scan("dockerfile", zero_uid_group);
    assert!(
        rule_ids(&zero_findings).contains(&"MAPLE-DOCKER-004"),
        "expected USER 00:1000 to trigger MAPLE-DOCKER-004, got: {zero_findings:#?}"
    );

    // Verify missing USER in final non-scratch stage triggers MAPLE-DOCKER-004
    let missing_user = "FROM debian:bookworm-slim\nWORKDIR /app\nCOPY app /app/app\n";
    let missing_findings = scan("dockerfile", missing_user);
    assert!(
        rule_ids(&missing_findings).contains(&"MAPLE-DOCKER-004"),
        "expected missing USER to trigger MAPLE-DOCKER-004, got: {missing_findings:#?}"
    );

    // Verify `FROM scratch` without USER produces zero findings
    let scratch_no_user = "FROM scratch\nCOPY app /app\n";
    assert!(
        scan("dockerfile", scratch_no_user).is_empty(),
        "FROM scratch without USER must be clean"
    );

    // Verify hardened Dockerfile with cache cleanups, variable URL token, COPY, absolute WORKDIR,
    // non-SSH EXPOSE, and non-root USER produces ZERO findings!
    let hardened_df = r#"
FROM debian:bookworm-slim
WORKDIR /app
EXPOSE 8080
COPY ./config.yaml /app/config.yaml
RUN apt-get update && apt-get install -y --no-install-recommends curl ca-certificates && rm -rf /var/lib/apt/lists/*
RUN apk add --no-cache git
RUN pip install --no-cache-dir flask
RUN git clone https://${GIT_TOKEN}@git.example.com/org/repo.git
RUN useradd -m -u 10001 appuser
USER 10001:10001
"#;
    let clean = scan("dockerfile", hardened_df);
    assert!(
        clean.is_empty(),
        "expected ZERO findings on hardened Dockerfile with cache cleanup, got: {clean:#?}"
    );
}

// =============================================================================
// 9. Multi-Cloud Declarative IaC Tests (Azure/GCP/K8s TF, ARM, Compose, Ansible)
// =============================================================================

#[test]
fn terraform_multicloud_modules_and_iam_condition_tn() {
    let insecure_tf = r#"
module "unencrypted_store" {
  source    = "./modules/storage"
  encrypted = false
}

resource "azurerm_network_security_group" "open_nsg" {
  name = "open-nsg"
  security_rule {
    name                   = "allow-ssh"
    access                 = "Allow"
    direction              = "Inbound"
    source_address_prefix  = "*"
    destination_port_range = "22"
  }
}

resource "azurerm_storage_account" "weak_sa" {
  name                      = "weaksa"
  allow_blob_public_access  = true
  enable_https_traffic_only = false
  min_tls_version           = "TLS1_0"
}

resource "google_compute_firewall" "open_rdp" {
  name          = "open-rdp"
  source_ranges = ["0.0.0.0/0"]
  allow {
    protocol = "tcp"
    ports    = ["3389"]
  }
}

resource "google_storage_bucket_iam_member" "public_gcs" {
  bucket = "my-gcs-bucket"
  role   = "roles/storage.objectViewer"
  member = "allUsers"
}

resource "aws_ebs_volume" "unenc_ebs" {
  availability_zone = "us-east-1a"
  size              = 40
}

resource "aws_cloudwatch_log_group" "unenc_lg" {
  name = "/app/prod"
}

resource "aws_db_security_group" "open_db_sg" {
  name = "open-db"
  ingress {
    cidr = "0.0.0.0/0"
  }
}
"#;
    let findings = scan("hcl", insecure_tf);
    let ids = rule_ids(&findings);
    for expected in [
        "MAPLE-IAC-001",
        "MAPLE-IAC-003",
        "MAPLE-IAC-004",
        "MAPLE-IAC-006",
    ] {
        assert!(
            ids.contains(&expected),
            "expected {expected} in multi-cloud Terraform findings, got: {findings:#?}"
        );
    }

    // Hardened multi-cloud Terraform + IAM policy document with `condition` and `type = "Service"`
    let hardened_tf = r#"
module "secure_store" {
  source    = "./modules/storage"
  encrypted = true
}

resource "azurerm_network_security_group" "web_nsg" {
  name = "web-nsg"
  security_rule {
    name                   = "allow-https"
    access                 = "Allow"
    direction              = "Inbound"
    source_address_prefix  = "Internet"
    destination_port_range = "443"
  }
}

resource "azurerm_storage_account" "secure_sa" {
  name                      = "securesa"
  allow_blob_public_access  = false
  enable_https_traffic_only = true
  min_tls_version           = "TLS1_2"
}

resource "google_compute_firewall" "web_https" {
  name          = "web-https"
  source_ranges = ["0.0.0.0/0"]
  allow {
    protocol = "tcp"
    ports    = ["443"]
  }
}

resource "aws_ebs_volume" "enc_ebs" {
  availability_zone = "us-east-1a"
  size              = 40
  encrypted         = true
}

resource "aws_cloudwatch_log_group" "enc_lg" {
  name       = "/app/prod"
  kms_key_id = aws_kms_key.main.arn
}

data "aws_iam_policy_document" "scoped_org_policy" {
  statement {
    effect    = "Allow"
    actions   = ["s3:GetObject"]
    resources = ["arn:aws:s3:::corp-bucket/*"]
    principals {
      type        = "AWS"
      identifiers = ["*"]
    }
    condition {
      test     = "StringEquals"
      variable = "aws:PrincipalOrgID"
      values   = ["o-1234567890"]
    }
  }
  statement {
    effect    = "Allow"
    actions   = ["sts:AssumeRole"]
    resources = ["*"]
    principals {
      type        = "Service"
      identifiers = ["*"]
    }
  }
}
"#;
    let clean = scan("hcl", hardened_tf);
    assert!(
        clean.is_empty(),
        "expected ZERO findings on hardened multi-cloud Terraform & scoped IAM doc, got: {clean:#?}"
    );
}

#[test]
fn kubernetes_hostpath_capabilities_env_and_control_plane_flags() {
    let insecure_k8s = r#"
apiVersion: v1
kind: Pod
metadata:
  name: kube-apiserver-risky
spec:
  hostIPC: true
  shareProcessNamespace: true
  volumes:
    - name: dockersock
      hostPath:
        path: /var/run/docker.sock
  containers:
    - name: apiserver
      image: k8s.gcr.io/kube-apiserver:v1.30
      command:
        - kube-apiserver
        - --anonymous-auth=true
        - --insecure-port=8080
      env:
        - name: DB_PASSWORD
          value: SuperSecret12345
      securityContext:
        readOnlyRootFilesystem: false
        runAsNonRoot: false
        capabilities:
          add:
            - SYS_ADMIN
            - NET_RAW
"#;
    let findings = scan("yaml", insecure_k8s);
    let ids = rule_ids(&findings);
    for expected in [
        "MAPLE-IAC-002",
        "MAPLE-IAC-005",
        "MAPLE-IAC-006",
        "MAPLE-IAC-007",
    ] {
        assert!(
            ids.contains(&expected),
            "expected {expected} in expanded K8s findings, got: {findings:#?}"
        );
    }

    let hardened_k8s = r#"
apiVersion: v1
kind: Pod
metadata:
  name: kube-apiserver-safe
spec:
  hostIPC: false
  shareProcessNamespace: false
  volumes:
    - name: app-logs
      hostPath:
        path: /var/log/app
  containers:
    - name: apiserver
      image: k8s.gcr.io/kube-apiserver:v1.30
      command:
        - kube-apiserver
        - --anonymous-auth=false
        - --insecure-port=0
      env:
        - name: DB_PASSWORD
          valueFrom:
            secretKeyRef:
              name: db-creds
              key: password
      securityContext:
        privileged: false
        allowPrivilegeEscalation: false
        readOnlyRootFilesystem: true
        runAsNonRoot: true
        runAsUser: 10001
        capabilities:
          drop:
            - ALL
"#;
    let clean = scan("yaml", hardened_k8s);
    assert!(
        clean.is_empty(),
        "expected ZERO findings on hardened K8s Pod, got: {clean:#?}"
    );
}

#[test]
fn cloudformation_rds_logs_kms_sqs_sns_and_s3_rules() {
    let insecure_cfn = r#"{
  "AWSTemplateFormatVersion": "2010-09-09",
  "Resources": {
    "UnencDb": {
      "Type": "AWS::RDS::DBInstance",
      "Properties": {
        "DBInstanceClass": "db.t3.medium",
        "MasterUserPassword": "HardcodedDbPassword123!"
      }
    },
    "PlainLogGroup": {
      "Type": "AWS::Logs::LogGroup",
      "Properties": {
        "LogGroupName": "/app/service"
      }
    },
    "NoRotateKey": {
      "Type": "AWS::KMS::Key",
      "Properties": {
        "EnableKeyRotation": false
      }
    },
    "PlainQueue": {
      "Type": "AWS::SQS::Queue",
      "Properties": {
        "QueueName": "jobs"
      }
    },
    "PlainTopic": {
      "Type": "AWS::SNS::Topic",
      "Properties": {
        "TopicName": "alerts"
      }
    },
    "UnencBucket": {
      "Type": "AWS::S3::Bucket",
      "Properties": {
        "BucketName": "raw-uploads"
      }
    }
  }
}"#;
    let findings = scan("json", insecure_cfn);
    let ids = rule_ids(&findings);
    for expected in ["MAPLE-IAC-003", "MAPLE-IAC-007", "MAPLE-IAC-008"] {
        assert!(
            ids.contains(&expected),
            "expected {expected} in expanded CloudFormation findings, got: {findings:#?}"
        );
    }

    let hardened_cfn = r#"{
  "AWSTemplateFormatVersion": "2010-09-09",
  "Resources": {
    "EncDb": {
      "Type": "AWS::RDS::DBInstance",
      "Properties": {
        "StorageEncrypted": true,
        "PubliclyAccessible": false,
        "MasterUserPassword": "{{resolve:secretsmanager:db-secret:SecretString:password}}"
      }
    },
    "EncLogGroup": {
      "Type": "AWS::Logs::LogGroup",
      "Properties": {
        "LogGroupName": "/app/service",
        "KmsKeyId": "arn:aws:kms:us-east-1:111122223333:key/abc"
      }
    },
    "RotateKey": {
      "Type": "AWS::KMS::Key",
      "Properties": {
        "EnableKeyRotation": true
      }
    },
    "EncQueue": {
      "Type": "AWS::SQS::Queue",
      "Properties": {
        "KmsMasterKeyId": "alias/aws/sqs"
      }
    },
    "EncTopic": {
      "Type": "AWS::SNS::Topic",
      "Properties": {
        "KmsMasterKeyId": "alias/aws/sns"
      }
    },
    "EncBucket": {
      "Type": "AWS::S3::Bucket",
      "Properties": {
        "BucketEncryption": {
          "ServerSideEncryptionConfiguration": [
            { "ServerSideEncryptionByDefault": { "SSEAlgorithm": "aws:kms" } }
          ]
        }
      }
    }
  }
}"#;
    let clean = scan("json", hardened_cfn);
    assert!(
        clean.is_empty(),
        "expected ZERO findings on hardened expanded CloudFormation JSON, got: {clean:#?}"
    );
}

#[test]
fn azure_arm_json_tp_and_hardened_tn() {
    let insecure_arm = r#"{
  "$schema": "https://schema.management.azure.com/schemas/2019-04-01/deploymentTemplate.json#",
  "contentVersion": "1.0.0.0",
  "resources": [
    {
      "type": "Microsoft.Storage/storageAccounts",
      "apiVersion": "2022-09-01",
      "name": "insecurearmstorage",
      "properties": {
        "minimumTlsVersion": "TLS1_0",
        "supportsHttpsTrafficOnly": false,
        "allowBlobPublicAccess": true,
        "publicNetworkAccess": "Enabled",
        "encryption": {
          "services": {
            "blob": { "enabled": false }
          }
        }
      }
    },
    {
      "type": "Microsoft.Network/networkSecurityGroups",
      "apiVersion": "2022-07-01",
      "name": "open-arm-nsg",
      "properties": {
        "securityRules": [
          {
            "name": "allow-ssh",
            "properties": {
              "access": "Allow",
              "direction": "Inbound",
              "sourceAddressPrefix": "*",
              "destinationPortRange": "22"
            }
          }
        ]
      }
    }
  ]
}"#;
    let findings = scan("json", insecure_arm);
    let ids = rule_ids(&findings);
    for expected in [
        "MAPLE-IAC-001",
        "MAPLE-IAC-003",
        "MAPLE-IAC-004",
        "MAPLE-IAC-006",
    ] {
        assert!(
            ids.contains(&expected),
            "expected {expected} in Azure ARM JSON findings, got: {findings:#?}"
        );
    }

    let hardened_arm = r#"{
  "$schema": "https://schema.management.azure.com/schemas/2019-04-01/deploymentTemplate.json#",
  "contentVersion": "1.0.0.0",
  "resources": [
    {
      "type": "Microsoft.Storage/storageAccounts",
      "apiVersion": "2022-09-01",
      "name": "securearmstorage",
      "properties": {
        "minimumTlsVersion": "TLS1_2",
        "supportsHttpsTrafficOnly": true,
        "allowBlobPublicAccess": false,
        "publicNetworkAccess": "Disabled",
        "encryption": {
          "services": {
            "blob": { "enabled": true }
          }
        }
      }
    },
    {
      "type": "Microsoft.Network/networkSecurityGroups",
      "apiVersion": "2022-07-01",
      "name": "web-arm-nsg",
      "properties": {
        "securityRules": [
          {
            "name": "allow-https",
            "properties": {
              "access": "Allow",
              "direction": "Inbound",
              "sourceAddressPrefix": "0.0.0.0/0",
              "destinationPortRange": "443"
            }
          }
        ]
      }
    }
  ]
}"#;
    let clean = scan("json", hardened_arm);
    assert!(
        clean.is_empty(),
        "expected ZERO findings on hardened Azure ARM JSON, got: {clean:#?}"
    );
}

#[test]
fn docker_compose_yaml_tp_and_hardened_tn() {
    let insecure_compose = r#"
version: "3.8"
services:
  risky:
    image: nginx:1.27
    privileged: true
    network_mode: host
    pid: host
    ipc: host
    user: root
    cap_add:
      - SYS_ADMIN
    volumes:
      - /var/run/docker.sock:/var/run/docker.sock
"#;
    let findings = scan("yaml", insecure_compose);
    let iac_002_count = findings
        .iter()
        .filter(|f| f.rule_id == "MAPLE-IAC-002")
        .count();
    assert!(
        iac_002_count >= 7,
        "expected >= 7 MAPLE-IAC-002 findings for Docker Compose, got {iac_002_count}: {findings:#?}"
    );

    let hardened_compose = r#"
version: "3.8"
services:
  web:
    image: nginx:1.27
    privileged: false
    network_mode: bridge
    user: "10001:10001"
    volumes:
      - ./nginx.conf:/etc/nginx/nginx.conf:ro
"#;
    let clean = scan("yaml", hardened_compose);
    assert!(
        clean.is_empty(),
        "expected ZERO findings on hardened Docker Compose YAML, got: {clean:#?}"
    );
}

#[test]
fn ansible_yaml_tasks_and_playbook_tp_and_hardened_tn() {
    let insecure_tasks = r#"
---
- name: Download binary without TLS verification
  ansible.builtin.get_url:
    url: https://example.com/tool
    dest: /tmp/tool
    validate_certs: no

- name: Create public S3 bucket
  amazon.aws.s3_bucket:
    name: public-assets
    acl: public-read
    public_access:
      block_public_acls: false

- name: Open SSH security group
  amazon.aws.ec2_security_group:
    name: open-ssh
    rules:
      - proto: tcp
        from_port: 22
        to_port: 22
        cidr_ip: 0.0.0.0/0
"#;
    let findings = scan("yaml", insecure_tasks);
    let ids = rule_ids(&findings);
    for expected in ["MAPLE-IAC-001", "MAPLE-IAC-004", "MAPLE-IAC-009"] {
        assert!(
            ids.contains(&expected),
            "expected {expected} in Ansible task findings, got: {findings:#?}"
        );
    }

    let hardened_playbook = r#"
---
- name: Hardened infrastructure playbook
  hosts: localhost
  tasks:
    - name: Download verified artifact
      ansible.builtin.get_url:
        url: https://example.com/tool
        dest: /tmp/tool
        validate_certs: yes

    - name: Create private S3 bucket
      amazon.aws.s3_bucket:
        name: private-assets
        acl: private
        public_access:
          block_public_acls: true
          block_public_policy: true
          ignore_public_acls: true
          restrict_public_buckets: true

    - name: Allow HTTPS web ingress
      amazon.aws.ec2_security_group:
        name: web-https
        rules:
          - proto: tcp
            from_port: 443
            to_port: 443
            cidr_ip: 0.0.0.0/0
"#;
    let clean = scan("yaml", hardened_playbook);
    assert!(
        clean.is_empty(),
        "expected ZERO findings on hardened Ansible playbook, got: {clean:#?}"
    );
}

// =============================================================================
// 10. Precision Fixes (Part A) & Expanded Cloud Security Posture Rules (Part B)
// =============================================================================

#[test]
fn precision_fixes_kms_aurora_s3_pab_azure_nsg_and_cwe668() {
    // 1. KMS omission must NOT fire; explicit false MUST fire (CFN + TF).
    let kms_omission_cfn = r#"{
      "AWSTemplateFormatVersion": "2010-09-09",
      "Resources": {
        "AsymmetricKey": {
          "Type": "AWS::KMS::Key",
          "Properties": {
            "KeySpec": "RSA_2048",
            "KeyUsage": "ENCRYPT_DECRYPT"
          }
        },
        "AuroraMember": {
          "Type": "AWS::RDS::DBInstance",
          "Properties": {
            "DBClusterIdentifier": "my-aurora-cluster",
            "Engine": "aurora-postgresql",
            "DBInstanceClass": "db.r6g.large"
          }
        },
        "PlainBucket": {
          "Type": "AWS::S3::Bucket",
          "Properties": { "BucketName": "default-sse-s3" }
        },
        "HelperLogs": {
          "Type": "AWS::Logs::LogGroup",
          "Properties": { "LogGroupName": "/aws/lambda/helper" }
        },
        "HelperTopic": {
          "Type": "AWS::SNS::Topic",
          "Properties": { "TopicName": "helper-topic" }
        }
      }
    }"#;
    let cfn_clean = scan("json", kms_omission_cfn);
    assert!(
        cfn_clean.is_empty(),
        "expected ZERO findings on KMS omission / Aurora member / S3 / Logs / SNS omission, got: {cfn_clean:#?}"
    );

    // Explicit false on TF KMS key MUST fire MAPLE-IAC-008
    let tf_kms_bad = r#"
resource "aws_kms_key" "no_rotate" {
  description         = "symmetric key"
  enable_key_rotation = false
}
resource "aws_kms_key" "asymmetric_omit" {
  description              = "asymmetric signing key"
  customer_master_key_spec = "RSA_2048"
}
"#;
    let kms_findings = scan("hcl", tf_kms_bad);
    assert_eq!(kms_findings.len(), 1, "got: {kms_findings:#?}");
    assert_eq!(kms_findings[0].rule_id, "MAPLE-IAC-008");
    assert_eq!(kms_findings[0].cwe, "CWE-326");
    assert_eq!(kms_findings[0].resource_name, "no_rotate");

    // 2. Azure NSG: non-sensitive port 8080 and UDP 3389 must NOT fire; TCP 3389 MUST fire with CWE-668!
    let azure_nsg_tf = r#"
resource "azurerm_network_security_group" "mixed" {
  name = "mixed-nsg"
  security_rule {
    name                   = "allow-app-8080"
    access                 = "Allow"
    direction              = "Inbound"
    protocol               = "Tcp"
    source_address_prefix  = "*"
    destination_port_range = "8080"
  }
  security_rule {
    name                   = "allow-udp-3389"
    access                 = "Allow"
    direction              = "Inbound"
    protocol               = "Udp"
    source_address_prefix  = "*"
    destination_port_range = "3389"
  }
}
"#;
    assert!(
        scan("hcl", azure_nsg_tf).is_empty(),
        "non-sensitive port 8080 and UDP 3389 must not trigger MAPLE-IAC-001"
    );

    let azure_nsg_rdp = r#"
resource "azurerm_network_security_group" "bad_rdp" {
  name = "bad-rdp-nsg"
  security_rule {
    name                   = "allow-tcp-rdp"
    access                 = "Allow"
    direction              = "Inbound"
    protocol               = "Tcp"
    source_address_prefix  = "Internet"
    destination_port_range = "3389"
  }
}
"#;
    let rdp_findings = scan("hcl", azure_nsg_rdp);
    assert_eq!(rdp_findings.len(), 1, "got: {rdp_findings:#?}");
    assert_eq!(rdp_findings[0].rule_id, "MAPLE-IAC-001");
    assert_eq!(rdp_findings[0].cwe, "CWE-668");

    // 3. S3 Public Access Block cross-resource resolution + benign ignore_public_acls = false
    let s3_pab_protected = r#"
resource "aws_s3_bucket" "guarded" {
  bucket = "guarded-bucket"
  acl    = "public-read"
}
resource "aws_s3_bucket_public_access_block" "guarded" {
  bucket                  = aws_s3_bucket.guarded.id
  block_public_acls       = true
  ignore_public_acls      = true
  block_public_policy     = true
  restrict_public_buckets = true
}
resource "aws_s3_bucket_public_access_block" "benign_ignore_flag" {
  bucket                  = aws_s3_bucket.other.id
  block_public_acls       = true
  ignore_public_acls      = false
  block_public_policy     = true
  restrict_public_buckets = true
}
"#;
    let s3_clean = scan("hcl", s3_pab_protected);
    assert!(
        s3_clean.is_empty(),
        "expected ZERO findings when companion PAB blocks & ignores public ACLs, got: {s3_clean:#?}"
    );

    let s3_pab_disabled = r#"
resource "aws_s3_bucket_public_access_block" "open_policy" {
  bucket                  = aws_s3_bucket.open.id
  block_public_acls       = true
  ignore_public_acls      = true
  block_public_policy     = false
  restrict_public_buckets = true
}
"#;
    let pab_findings = scan("hcl", s3_pab_disabled);
    assert_eq!(pab_findings.len(), 1, "got: {pab_findings:#?}");
    assert_eq!(pab_findings[0].rule_id, "MAPLE-IAC-004");
    assert_eq!(pab_findings[0].cwe, "CWE-668");
}

#[test]
fn explicit_encryption_and_https_disabled_across_tf_and_cfn() {
    let insecure_tf = r#"
resource "aws_elasticsearch_domain" "search" {
  domain_name = "app-search"
  encrypt_at_rest {
    enabled = false
  }
  domain_endpoint_options {
    enforce_https = false
  }
}

resource "aws_elasticache_replication_group" "cache" {
  replication_group_id       = "cache"
  transit_encryption_enabled = false
}

resource "aws_launch_template" "lt" {
  name = "app-lt"
  block_device_mappings {
    device_name = "/dev/xvda"
    ebs {
      volume_size = 20
      encrypted   = "false"
    }
  }
}

resource "aws_dynamodb_table" "tbl" {
  name = "orders"
  server_side_encryption {
    enabled = false
  }
}

resource "azurerm_postgresql_server" "pg" {
  name                    = "app-pg"
  ssl_enforcement_enabled = false
}
"#;
    let findings = scan("hcl", insecure_tf);
    let enc_count = findings
        .iter()
        .filter(|f| f.rule_id == "MAPLE-IAC-003" && f.cwe == "CWE-311")
        .count();
    let tls_count = findings
        .iter()
        .filter(|f| f.rule_id == "MAPLE-IAC-006" && f.cwe == "CWE-319")
        .count();
    assert_eq!(
        enc_count, 4,
        "expected 4 CWE-311 findings, got: {findings:#?}"
    );
    assert_eq!(
        tls_count, 2,
        "expected 2 CWE-319 findings, got: {findings:#?}"
    );

    let insecure_cfn = r#"{
      "AWSTemplateFormatVersion": "2010-09-09",
      "Resources": {
        "OpenSearch": {
          "Type": "AWS::OpenSearchService::Domain",
          "Properties": {
            "NodeToNodeEncryptionOptions": { "Enabled": false },
            "DomainEndpointOptions": { "EnforceHTTPS": false }
          }
        },
        "LaunchTpl": {
          "Type": "AWS::EC2::LaunchTemplate",
          "Properties": {
            "LaunchTemplateData": {
              "BlockDeviceMappings": [
                { "DeviceName": "/dev/xvda", "Ebs": { "Encrypted": false } }
              ]
            }
          }
        }
      }
    }"#;
    let cfn_findings = scan("json", insecure_cfn);
    assert_eq!(
        cfn_findings
            .iter()
            .filter(|f| f.rule_id == "MAPLE-IAC-003")
            .count(),
        2,
        "got: {cfn_findings:#?}"
    );
    assert_eq!(
        cfn_findings
            .iter()
            .filter(|f| f.rule_id == "MAPLE-IAC-006")
            .count(),
        1,
        "got: {cfn_findings:#?}"
    );

    let hardened_tf = r#"
resource "aws_elasticsearch_domain" "search" {
  domain_name = "app-search"
  encrypt_at_rest { enabled = true }
  node_to_node_encryption { enabled = true }
  domain_endpoint_options { enforce_https = true }
}
resource "aws_elasticache_replication_group" "cache" {
  replication_group_id       = "cache"
  at_rest_encryption_enabled = true
  transit_encryption_enabled = true
}
resource "azurerm_postgresql_server" "pg" {
  name                    = "app-pg"
  ssl_enforcement_enabled = true
}
"#;
    assert!(
        scan("hcl", hardened_tf).is_empty(),
        "expected ZERO findings on hardened encryption/HTTPS TF"
    );
}

#[test]
fn cloudtrail_and_audit_logging_disabled_tp_and_hardened_tn() {
    let insecure_tf = r#"
resource "aws_cloudtrail" "weak_trail" {
  name                          = "main-trail"
  enable_log_file_validation    = false
  is_multi_region_trail         = false
  include_global_service_events = false
  is_logging                    = false
}

resource "aws_lb" "no_logs_alb" {
  name = "app-alb"
  access_logs {
    bucket  = "logs-bucket"
    enabled = false
  }
}

resource "aws_api_gateway_method_settings" "off_logs" {
  rest_api_id = "abc"
  stage_name  = "prod"
  settings {
    logging_level = "OFF"
  }
}

resource "azurerm_mssql_server_security_alert_policy" "disabled_alerts" {
  resource_group_name = "rg"
  server_name         = "sql"
  state               = "Disabled"
}

resource "azurerm_postgresql_configuration" "pg_no_conn_log" {
  name  = "log_connections"
  value = "off"
}
"#;
    let findings = scan("hcl", insecure_tf);
    let audit_findings: Vec<_> = findings
        .iter()
        .filter(|f| f.rule_id == "MAPLE-IAC-010" && f.cwe == "CWE-778")
        .collect();
    assert_eq!(
        audit_findings.len(),
        8,
        "expected 8 MAPLE-IAC-010 CWE-778 findings, got: {findings:#?}"
    );

    let insecure_cfn = r#"{
      "AWSTemplateFormatVersion": "2010-09-09",
      "Resources": {
        "Trail": {
          "Type": "AWS::CloudTrail::Trail",
          "Properties": {
            "EnableLogFileValidation": false,
            "IsMultiRegionTrail": false
          }
        },
        "Domain": {
          "Type": "AWS::Elasticsearch::Domain",
          "Properties": {
            "LogPublishingOptions": {
              "INDEX_SLOW_LOGS": { "Enabled": false }
            }
          }
        }
      }
    }"#;
    let cfn_findings = scan("json", insecure_cfn);
    assert_eq!(
        cfn_findings
            .iter()
            .filter(|f| f.rule_id == "MAPLE-IAC-010" && f.cwe == "CWE-778")
            .count(),
        3,
        "got: {cfn_findings:#?}"
    );

    let insecure_arm = r#"{
      "$schema": "https://schema.management.azure.com/schemas/2019-04-01/deploymentTemplate.json#",
      "contentVersion": "1.0.0.0",
      "resources": [
        {
          "type": "Microsoft.Sql/servers/auditingSettings",
          "apiVersion": "2021-11-01",
          "name": "default",
          "properties": { "state": "Disabled" }
        }
      ]
    }"#;
    let arm_findings = scan("json", insecure_arm);
    assert_eq!(arm_findings.len(), 1);
    assert_eq!(arm_findings[0].rule_id, "MAPLE-IAC-010");
    assert_eq!(arm_findings[0].cwe, "CWE-778");

    let hardened_tf = r#"
resource "aws_cloudtrail" "good_trail" {
  name                          = "main-trail"
  enable_log_file_validation    = true
  is_multi_region_trail         = true
  include_global_service_events = true
  is_logging                    = true
}
resource "aws_lb" "logged_alb" {
  name = "app-alb"
  access_logs {
    bucket  = "logs-bucket"
    enabled = true
  }
}
resource "azurerm_mssql_server_security_alert_policy" "enabled_alerts" {
  resource_group_name = "rg"
  server_name         = "sql"
  state               = "Enabled"
}
resource "azurerm_postgresql_configuration" "pg_conn_log" {
  name  = "log_connections"
  value = "on"
}
"#;
    assert!(
        scan("hcl", hardened_tf).is_empty(),
        "expected ZERO findings on hardened audit logging TF"
    );
}

#[test]
fn aws_nacl_and_azure_db_firewall_tp_and_hardened_tn() {
    let insecure_tf = r#"
resource "aws_network_acl" "open_nacl" {
  vpc_id = aws_vpc.main.id
  ingress {
    protocol   = "tcp"
    rule_no    = 100
    action     = "allow"
    cidr_block = "0.0.0.0/0"
    from_port  = 22
    to_port    = 22
  }
}

resource "aws_network_acl_rule" "open_nacl_rule" {
  network_acl_id = aws_network_acl.main.id
  rule_number    = 200
  egress         = false
  protocol       = "tcp"
  rule_action    = "allow"
  cidr_block     = "0.0.0.0/0"
  from_port      = 3389
  to_port        = 3389
}

resource "azurerm_mssql_firewall_rule" "open_world" {
  name             = "AllowAllInternet"
  start_ip_address = "0.0.0.0"
  end_ip_address   = "255.255.255.255"
}
"#;
    let tf_findings = scan("hcl", insecure_tf);
    assert_eq!(tf_findings.len(), 3, "got: {tf_findings:#?}");
    assert!(
        tf_findings
            .iter()
            .all(|f| f.rule_id == "MAPLE-IAC-001" && f.cwe == "CWE-668")
    );

    let insecure_cfn = r#"
AWSTemplateFormatVersion: '2010-09-09'
Resources:
  OpenNaclEntry:
    Type: AWS::EC2::NetworkAclEntry
    Properties:
      NetworkAclId: !Ref MyNacl
      RuleNumber: 100
      Protocol: 6
      RuleAction: allow
      Egress: false
      CidrBlock: 0.0.0.0/0
      PortRange:
        From: 22
        To: 22
"#;
    let cfn_findings = scan("yaml", insecure_cfn);
    assert_eq!(cfn_findings.len(), 1, "got: {cfn_findings:#?}");
    assert_eq!(cfn_findings[0].rule_id, "MAPLE-IAC-001");
    assert_eq!(cfn_findings[0].cwe, "CWE-668");

    // Hardened: egress NACL rule, deny rule, HTTPS NACL rule, and 0.0.0.0-0.0.0.0 "Allow Azure Services"
    let hardened_tf = r#"
resource "aws_network_acl_rule" "egress_ok" {
  egress      = true
  protocol    = "-1"
  rule_action = "allow"
  cidr_block  = "0.0.0.0/0"
}
resource "aws_network_acl_rule" "deny_ssh" {
  egress      = false
  protocol    = "tcp"
  rule_action = "deny"
  cidr_block  = "0.0.0.0/0"
  from_port   = 22
  to_port     = 22
}
resource "aws_network_acl_rule" "https_ok" {
  egress      = false
  protocol    = "tcp"
  rule_action = "allow"
  cidr_block  = "0.0.0.0/0"
  from_port   = 443
  to_port     = 443
}
resource "azurerm_mssql_firewall_rule" "allow_azure_services" {
  name             = "AllowAzureServices"
  start_ip_address = "0.0.0.0"
  end_ip_address   = "0.0.0.0"
}
"#;
    let clean = scan("hcl", hardened_tf);
    assert!(
        clean.is_empty(),
        "expected ZERO findings on hardened NACL & Allow Azure Services rule, got: {clean:#?}"
    );

    // ARM DB firewall open vs Allow Azure Services
    let arm_fw = r#"{
      "$schema": "https://schema.management.azure.com/schemas/2019-04-01/deploymentTemplate.json#",
      "contentVersion": "1.0.0.0",
      "resources": [
        {
          "type": "Microsoft.Sql/servers/firewallRules",
          "apiVersion": "2021-11-01",
          "name": "open-all",
          "properties": { "startIpAddress": "0.0.0.0", "endIpAddress": "255.255.255.255" }
        },
        {
          "type": "Microsoft.Sql/servers/firewallRules",
          "apiVersion": "2021-11-01",
          "name": "azure-services",
          "properties": { "startIpAddress": "0.0.0.0", "endIpAddress": "0.0.0.0" }
        }
      ]
    }"#;
    let arm_findings = scan("json", arm_fw);
    assert_eq!(arm_findings.len(), 1, "got: {arm_findings:#?}");
    assert_eq!(arm_findings[0].resource_name, "open-all");
    assert_eq!(arm_findings[0].cwe, "CWE-668");
}

#[test]
fn github_actions_expression_injection_tp_and_env_mitigated_tn() {
    let insecure_gha = r#"
name: PR Triage
on:
  pull_request_target:
    types: [opened]
jobs:
  triage:
    runs-on: ubuntu-latest
    steps:
      - name: Print PR title
        run: |
          echo "PR Title: ${{ github.event.pull_request.title }}"
      - name: Check branch
        run: echo "Branch is ${{ github.head_ref }}"
      - name: Run github-script
        uses: actions/github-script@v7
        with:
          script: |
            const msg = "${{ github.event.comment.body }}";
            console.log(msg);
"#;
    let findings = scan("yaml", insecure_gha);
    assert_eq!(
        findings.len(),
        3,
        "expected 3 MAPLE-IAC-011 findings, got: {findings:#?}"
    );
    assert!(
        findings
            .iter()
            .all(|f| f.rule_id == "MAPLE-IAC-011" && f.cwe == "CWE-78")
    );

    let hardened_gha = r#"
name: Safe PR Triage
on:
  pull_request_target:
    types: [opened]
jobs:
  triage:
    runs-on: ubuntu-latest
    steps:
      - name: Print PR title safely via env
        env:
          PR_TITLE: ${{ github.event.pull_request.title }}
          HEAD_REF: ${{ github.head_ref }}
        run: |
          echo "PR Title: $PR_TITLE"
          echo "PR Number: ${{ github.event.pull_request.number }}"
      - name: Safe github-script using context object
        uses: actions/github-script@v7
        with:
          script: |
            console.log(context.payload.comment.body);
"#;
    let clean = scan("yaml", hardened_gha);
    assert!(
        clean.is_empty(),
        "expected ZERO findings on env-mitigated GitHub Actions workflow, got: {clean:#?}"
    );
}

#[test]
fn aws_resource_policies_wildcard_principal_tp_and_condition_tn() {
    let insecure_tf = r#"
resource "aws_sqs_queue_policy" "open_sqs" {
  queue_url = aws_sqs_queue.q.id
  policy = <<POLICY
{
  "Version": "2012-10-17",
  "Statement": [
    {
      "Effect": "Allow",
      "Principal": "*",
      "Action": "sqs:SendMessage",
      "Resource": "arn:aws:sqs:us-east-1:111122223333:q"
    }
  ]
}
POLICY
}

resource "aws_sns_topic_policy" "open_sns" {
  arn = aws_sns_topic.t.arn
  policy = jsonencode({
    Version = "2012-10-17"
    Statement = [{
      Effect    = "Allow"
      Principal = { AWS = "*" }
      Action    = "sns:Publish"
      Resource  = "arn:aws:sns:us-east-1:111122223333:t"
    }]
  })
}

resource "aws_ecr_repository_policy" "open_ecr" {
  repository = "app"
  policy = jsonencode({
    Version = "2012-10-17"
    Statement = [{
      Effect    = "Allow"
      Principal = "*"
      Action    = "ecr:GetDownloadUrlForLayer"
    }]
  })
}

resource "aws_secretsmanager_secret_policy" "open_sm" {
  secret_arn = "arn:aws:secretsmanager:us-east-1:111122223333:secret:s"
  policy = jsonencode({
    Version = "2012-10-17"
    Statement = [{
      Effect    = "Allow"
      Principal = { AWS = "*" }
      Action    = "secretsmanager:GetSecretValue"
      Resource  = "*"
    }]
  })
}

resource "aws_elasticsearch_domain_policy" "open_es" {
  domain_name = "search"
  access_policies = jsonencode({
    Version = "2012-10-17"
    Statement = [{
      Effect    = "Allow"
      Principal = { AWS = "*" }
      Action    = "es:*"
      Resource  = "arn:aws:es:us-east-1:111122223333:domain/search/*"
    }]
  })
}
"#;
    let tf_findings = scan("hcl", insecure_tf);
    assert_eq!(
        tf_findings
            .iter()
            .filter(|f| f.rule_id == "MAPLE-IAC-005")
            .count(),
        5,
        "expected 5 MAPLE-IAC-005 findings across AWS resource policies, got: {tf_findings:#?}"
    );

    let insecure_cfn = r#"{
      "AWSTemplateFormatVersion": "2010-09-09",
      "Resources": {
        "OpenRepo": {
          "Type": "AWS::ECR::Repository",
          "Properties": {
            "RepositoryPolicyText": {
              "Version": "2012-10-17",
              "Statement": [{ "Effect": "Allow", "Principal": "*", "Action": "ecr:BatchGetImage" }]
            }
          }
        },
        "OpenSecret": {
          "Type": "AWS::SecretsManager::ResourcePolicy",
          "Properties": {
            "ResourcePolicy": {
              "Version": "2012-10-17",
              "Statement": [{ "Effect": "Allow", "Principal": { "AWS": "*" }, "Action": "secretsmanager:GetSecretValue", "Resource": "*" }]
            }
          }
        }
      }
    }"#;
    let cfn_findings = scan("json", insecure_cfn);
    assert_eq!(
        cfn_findings
            .iter()
            .filter(|f| f.rule_id == "MAPLE-IAC-005")
            .count(),
        2,
        "got: {cfn_findings:#?}"
    );

    // Condition-scoped wildcard principal must NOT fire
    let hardened_tf = r#"
resource "aws_sqs_queue_policy" "scoped_sqs" {
  queue_url = aws_sqs_queue.q.id
  policy = jsonencode({
    Version = "2012-10-17"
    Statement = [{
      Effect    = "Allow"
      Principal = { AWS = "*" }
      Action    = "sqs:SendMessage"
      Resource  = "arn:aws:sqs:us-east-1:111122223333:q"
      Condition = { ArnEquals = { "aws:SourceArn" = "arn:aws:sns:us-east-1:111122223333:t" } }
    }]
  })
}
"#;
    assert!(
        scan("hcl", hardened_tf).is_empty(),
        "Condition-scoped resource policy must produce zero findings"
    );
}

#[test]
fn gcp_azure_aws_k8s_compose_hardening_tp_and_tn() {
    // 1. GCP GKE, Compute, Cloud SQL + Azure Linux VM password auth + ALB/S3/Azure Network/RDS hardening
    let insecure_tf = r#"
resource "google_container_cluster" "weak_gke" {
  name                    = "weak-gke"
  enable_legacy_abac      = true
  enable_kubernetes_alpha = true
  enable_shielded_nodes   = false
  master_auth {
    client_certificate_config {
      issue_client_certificate = true
    }
  }
}

resource "google_compute_instance" "weak_vm" {
  name = "weak-vm"
  metadata = {
    serial-port-enable     = "true"
    block-project-ssh-keys = false
    enable-oslogin         = "FALSE"
  }
}

resource "google_sql_database_instance" "public_sql" {
  name = "public-sql"
  settings {
    ip_configuration {
      ipv4_enabled = true
    }
  }
}

resource "azurerm_linux_virtual_machine" "pw_vm" {
  name                            = "pw-vm"
  disable_password_authentication = false
}

resource "aws_lb" "weak_alb" {
  name                       = "weak-alb"
  drop_invalid_header_fields = false
}

resource "aws_s3_bucket_versioning" "no_ver" {
  bucket = aws_s3_bucket.b.id
  versioning_configuration {
    status = "Disabled"
  }
}

resource "azurerm_storage_account" "open_net_sa" {
  name = "opennetsa"
  network_rules {
    default_action = "Allow"
  }
}

resource "aws_db_instance" "single_az_no_upgrade" {
  identifier                 = "db"
  storage_encrypted          = true
  auto_minor_version_upgrade = false
  multi_az                   = false
}
"#;
    let tf_findings = scan("hcl", insecure_tf);
    assert!(
        tf_findings
            .iter()
            .any(|f| f.rule_id == "MAPLE-IAC-005" && f.cwe == "CWE-284"),
        "expected GKE legacy ABAC CWE-284, got: {tf_findings:#?}"
    );
    assert!(
        tf_findings
            .iter()
            .any(|f| f.rule_id == "MAPLE-IAC-004" && f.cwe == "CWE-668"),
        "expected Cloud SQL ipv4_enabled CWE-668, got: {tf_findings:#?}"
    );
    assert!(
        tf_findings
            .iter()
            .any(|f| f.rule_id == "MAPLE-IAC-012" && f.cwe == "CWE-287"),
        "expected Azure Linux VM password auth CWE-287, got: {tf_findings:#?}"
    );
    assert!(
        tf_findings
            .iter()
            .filter(|f| f.rule_id == "MAPLE-IAC-012")
            .count()
            >= 12,
        "expected >= 12 MAPLE-IAC-012 findings, got: {tf_findings:#?}"
    );

    let hardened_tf = r#"
resource "google_container_cluster" "safe_gke" {
  name                    = "safe-gke"
  enable_legacy_abac      = false
  enable_kubernetes_alpha = false
  enable_shielded_nodes   = true
  master_auth {
    client_certificate_config {
      issue_client_certificate = false
    }
  }
}
resource "google_compute_instance" "safe_vm" {
  name = "safe-vm"
  metadata = {
    serial-port-enable     = "false"
    block-project-ssh-keys = true
    enable-oslogin         = "TRUE"
  }
}
resource "google_sql_database_instance" "private_sql" {
  name = "private-sql"
  settings {
    ip_configuration {
      ipv4_enabled = false
      require_ssl  = true
    }
  }
}
resource "azurerm_linux_virtual_machine" "key_vm" {
  name                            = "key-vm"
  disable_password_authentication = true
}
resource "aws_lb" "safe_alb" {
  name                       = "safe-alb"
  drop_invalid_header_fields = true
}
resource "aws_s3_bucket_versioning" "ver_on" {
  bucket = aws_s3_bucket.b.id
  versioning_configuration {
    status = "Enabled"
  }
}
resource "azurerm_storage_account" "deny_net_sa" {
  name = "denynetsa"
  network_rules {
    default_action = "Deny"
  }
}
resource "aws_db_instance" "ha_db" {
  identifier                 = "db"
  storage_encrypted          = true
  auto_minor_version_upgrade = true
  multi_az                   = true
}
"#;
    let clean_tf = scan("hcl", hardened_tf);
    assert!(
        clean_tf.is_empty(),
        "expected ZERO findings on hardened GCP/Azure/AWS TF, got: {clean_tf:#?}"
    );

    // 2. K8s control-plane flags + automountServiceAccountToken + plaintext Secret stringData
    let insecure_k8s = r#"
apiVersion: v1
kind: Pod
metadata:
  name: kube-controller-manager
spec:
  automountServiceAccountToken: true
  containers:
    - name: kube-controller-manager
      image: registry.k8s.io/kube-controller-manager:v1.30
      command:
        - kube-controller-manager
        - --allow-privileged=true
        - --read-only-port=10255
        - --bind-address=0.0.0.0
        - --profiling=true
        - --authorization-mode=AlwaysAllow
---
apiVersion: v1
kind: Secret
metadata:
  name: app-secret
stringData:
  api_key: plaintext-secret-token
"#;
    let k8s_findings = scan("yaml", insecure_k8s);
    assert!(
        k8s_findings
            .iter()
            .any(|f| f.rule_id == "MAPLE-IAC-010" && f.cwe == "CWE-778"),
        "expected --profiling=true CWE-778, got: {k8s_findings:#?}"
    );
    assert!(
        k8s_findings
            .iter()
            .any(|f| f.rule_id == "MAPLE-IAC-007" && f.cwe == "CWE-798"),
        "expected Secret stringData CWE-798, got: {k8s_findings:#?}"
    );
    assert!(
        k8s_findings
            .iter()
            .any(|f| f.rule_id == "MAPLE-IAC-012" && f.cwe == "CWE-284"),
        "expected automountServiceAccountToken CWE-284, got: {k8s_findings:#?}"
    );
    assert_eq!(
        k8s_findings
            .iter()
            .filter(|f| f.rule_id == "MAPLE-IAC-005" && f.cwe == "CWE-284")
            .count(),
        4,
        "expected 4 control-plane CWE-284 flags, got: {k8s_findings:#?}"
    );

    let hardened_k8s = r#"
apiVersion: v1
kind: Pod
metadata:
  name: kube-controller-manager
spec:
  automountServiceAccountToken: false
  containers:
    - name: kube-controller-manager
      image: registry.k8s.io/kube-controller-manager:v1.30
      command:
        - kube-controller-manager
        - --allow-privileged=false
        - --read-only-port=0
        - --bind-address=127.0.0.1
        - --profiling=false
        - --authorization-mode=Node,RBAC
"#;
    assert!(
        scan("yaml", hardened_k8s).is_empty(),
        "expected ZERO findings on hardened control-plane Pod"
    );

    // 3. Docker Compose privileged host port binding (<1024) vs unprivileged (>=1024)
    let compose_priv_port = r#"
version: "3.8"
services:
  web:
    image: nginx:1.27
    user: "10001:10001"
    ports:
      - "80:80"
      - "22:22"
"#;
    let compose_findings = scan("yaml", compose_priv_port);
    assert_eq!(compose_findings.len(), 2, "got: {compose_findings:#?}");
    assert!(
        compose_findings
            .iter()
            .all(|f| f.rule_id == "MAPLE-IAC-012" && f.cwe == "CWE-284")
    );

    let compose_safe_port = r#"
version: "3.8"
services:
  web:
    image: nginx:1.27
    user: "10001:10001"
    ports:
      - "8080:80"
      - "8443:443"
"#;
    assert!(
        scan("yaml", compose_safe_port).is_empty(),
        "unprivileged host ports >=1024 must produce zero findings"
    );

    // 4. ARM Linux VM password auth + networkAcls.defaultAction Allow
    let insecure_arm = r#"{
      "$schema": "https://schema.management.azure.com/schemas/2019-04-01/deploymentTemplate.json#",
      "contentVersion": "1.0.0.0",
      "resources": [
        {
          "type": "Microsoft.Compute/virtualMachines",
          "apiVersion": "2022-03-01",
          "name": "linux-vm",
          "properties": {
            "osProfile": {
              "linuxConfiguration": { "disablePasswordAuthentication": false }
            }
          }
        },
        {
          "type": "Microsoft.Storage/storageAccounts",
          "apiVersion": "2022-09-01",
          "name": "opennetarm",
          "properties": {
            "supportsHttpsTrafficOnly": true,
            "minimumTlsVersion": "TLS1_2",
            "networkAcls": { "defaultAction": "Allow" }
          }
        }
      ]
    }"#;
    let arm_findings = scan("json", insecure_arm);
    assert_eq!(arm_findings.len(), 2, "got: {arm_findings:#?}");
    assert!(
        arm_findings
            .iter()
            .any(|f| f.rule_id == "MAPLE-IAC-012" && f.cwe == "CWE-287")
    );
    assert!(
        arm_findings
            .iter()
            .any(|f| f.rule_id == "MAPLE-IAC-012" && f.cwe == "CWE-284")
    );
}

// =============================================================================
// Polyglot Static CST Analyzers (asm, html, sql, toml, app-config json)
// =============================================================================

fn scan_polyglot(lang_name: &str, source: &str) -> Vec<IacFinding> {
    let lang = Language::by_name(lang_name).expect("supported ironoak language");
    let mut parser = Parser::new(lang);
    let tree = parser.parse(source).expect("parse succeeds");
    analyze_polyglot_static_file(lang_name, &tree)
}

#[test]
fn polyglot_static_rule_catalog_is_complete_and_unique() {
    let rules = all_polyglot_static_rules();
    assert_eq!(rules.len(), 29);
    let mut seen = std::collections::HashSet::new();
    for rule in rules {
        assert!(seen.insert(rule.id), "duplicate rule id {}", rule.id);
        assert!(rule.cwe.starts_with("CWE-"), "bad cwe {}", rule.cwe);
        assert!(!rule.title.is_empty());
        assert!(!rule.description.is_empty());
        assert!(!rule.remediation.is_empty());
    }
}

#[test]
fn polyglot_asm_detects_unsafe_calls_format_strings_weak_crypto_execstack_and_secrets() {
    let vulnerable_asm = r#"
.section .rodata
unbounded_fmt:
    .asciz "%s"
shell_path:
    .asciz "/bin/sh"
api_key:
    .asciz "s3cr3t_prod_api_key_998877"
aws_token:
    .string "AKIAIOSFODNN7ABCDEFG"

.text
.globl vuln_func
vuln_func:
    call gets
    call strcpy@PLT
    call strcat
    call sprintf
    leaq unbounded_fmt(%rip), %rdi
    call scanf
    call system
    bl _popen
    adrp x0, shell_path@PAGE
    add x0, x0, shell_path@PAGEOFF
    bl _execve
    leaq -64(%rbp), %rdi
    call printf
    call MD5_Init
    call DES_ecb_encrypt
    call rand
    movl $7, %edx
    call mprotect
    ret

.section .note.GNU-stack,"awx",@progbits
"#;

    let findings = scan_polyglot("asm", vulnerable_asm);
    let ids = rule_ids(&findings);

    for expected in [
        "MAPLE-ASM-001",
        "MAPLE-ASM-002",
        "MAPLE-ASM-003",
        "MAPLE-ASM-004",
        "MAPLE-ASM-005",
        "MAPLE-ASM-006",
    ] {
        assert!(
            ids.contains(&expected),
            "expected {expected} in asm findings, got: {findings:#?}"
        );
    }

    // Verify exact CWE diversity on weak crypto/hash/PRNG and execstack/mprotect
    assert!(
        findings
            .iter()
            .any(|f| f.rule_id == "MAPLE-ASM-004" && f.cwe == "CWE-328")
    );
    assert!(
        findings
            .iter()
            .any(|f| f.rule_id == "MAPLE-ASM-004" && f.cwe == "CWE-327")
    );
    assert!(
        findings
            .iter()
            .any(|f| f.rule_id == "MAPLE-ASM-004" && f.cwe == "CWE-338")
    );
    assert_eq!(
        findings
            .iter()
            .filter(|f| f.rule_id == "MAPLE-ASM-005")
            .count(),
        2,
        "expected both mprotect RWX and executable .note.GNU-stack: {findings:#?}"
    );
    assert_eq!(
        findings
            .iter()
            .filter(|f| f.rule_id == "MAPLE-ASM-006")
            .count(),
        2,
        "expected both secret label and AKIA prefix findings: {findings:#?}"
    );
    for f in &findings {
        assert!(f.byte_span.0 < f.byte_span.1, "bad span: {f:?}");
        assert!(f.line >= 1);
    }
}

#[test]
fn polyglot_asm_hardened_and_commented_code_produces_zero_findings() {
    let safe_asm = r#"
// call gets
/* call system */
# call strcpy
; call sprintf

.section .rodata
safe_fmt:
    .asciz "%s\n"
bounded_scanf:
    .asciz "%31s"
password_prompt:
    .asciz "Enter password: "
api_key:
    .asciz "${API_KEY_PLACEHOLDER}"

.text
.globl safe_func
safe_func:
    call fgets
    call strncpy
    call strncat
    call snprintf
    leaq bounded_scanf(%rip), %rdi
    call scanf
    leaq safe_fmt(%rip), %rdi
    movq %rax, %rsi
    call printf
    adrp x0, safe_fmt@PAGE
    add x0, x0, safe_fmt@PAGEOFF
    bl _printf
    call puts
    call SHA256_Init
    call EVP_sha256
    call EVP_aes_256_gcm
    call getrandom
    call RAND_bytes
    bl _arc4random
    movl $3, %edx
    call mprotect
    ret

.section .note.GNU-stack,"",@progbits
"#;

    let findings = scan_polyglot("asm", safe_asm);
    assert!(
        findings.is_empty(),
        "hardened assembly should produce zero findings, got: {findings:#?}"
    );
}

#[test]
fn polyglot_html_detects_xss_tabnabbing_missing_sri_http_redirect_and_headers() {
    let vulnerable_html = r#"<!DOCTYPE html>
<html>
<head>
  <meta http-equiv="Content-Security-Policy" content="default-src *; script-src 'self' 'unsafe-inline'">
  <meta http-equiv="refresh" content="0; url=https://evil.example.org/phish">
  <meta name="referrer" content="unsafe-url">
  <link rel="stylesheet" href="https://cdn.example.com/app.css">
  <script src="http://cdn.example.com/lib.js"></script>
</head>
<body>
  <img src="x" onerror="alert(1)">
  <a href="javascript:alert(document.cookie)">Click</a>
  <a href="https://external.example.org" target="_blank">External</a>
  <form action="http://api.example.com/login" method="post">
    <input type="password" name="pw" autocomplete="on">
  </form>
  <iframe src="https://widget.example.com" sandbox="allow-scripts allow-same-origin"></iframe>
  <script>
    const q = new URLSearchParams(location.search).get('q');
    document.getElementById('out').innerHTML = q;
    document.write(location.hash);
    eval(q);
    location.href = q;
  </script>
</body>
</html>
"#;

    let findings = scan_polyglot("html", vulnerable_html);
    let ids = rule_ids(&findings);

    for expected in [
        "MAPLE-HTML-001",
        "MAPLE-HTML-002",
        "MAPLE-HTML-003",
        "MAPLE-HTML-004",
        "MAPLE-HTML-005",
        "MAPLE-HTML-006",
    ] {
        assert!(
            ids.contains(&expected),
            "expected {expected} in html findings, got: {findings:#?}"
        );
    }
    assert!(findings.iter().all(|f| f.provider == "html" && f.line >= 1));
}

#[test]
fn polyglot_html_hardened_and_commented_markup_produces_zero_findings() {
    let safe_html = r#"<!DOCTYPE html>
<html>
<head>
  <!-- <script src="http://evil.example.com/x.js"></script> -->
  <!-- <img src=x onerror="alert(1)"> -->
  <meta http-equiv="Content-Security-Policy" content="default-src 'self'; script-src 'self' 'nonce-r4nd0m'">
  <meta http-equiv="refresh" content="60">
  <meta name="referrer" content="strict-origin-when-cross-origin">
  <link rel="stylesheet" href="https://cdn.example.com/app.css" integrity="sha384-abc123" crossorigin="anonymous">
  <link rel="canonical" href="http://www.w3.org/TR/html5/">
  <script src="/static/app.js"></script>
  <script src="https://cdn.example.com/lib.js" integrity="sha384-xyz789" crossorigin="anonymous"></script>
</head>
<body>
  <a href="https://docs.example.org" target="_blank" rel="noopener noreferrer">Docs</a>
  <form action="https://api.example.com/login" method="post">
    <input type="password" name="pw" autocomplete="current-password">
  </form>
  <form action="http://localhost:8080/dev" method="post"></form>
  <iframe src="https://sandboxed.example.com" sandbox="allow-scripts"></iframe>
  <script>
    // document.write(location.hash);
    /* eval(location.search); */
    const q = new URLSearchParams(location.search).get('q');
    document.getElementById('out').textContent = q;
    document.getElementById('banner').innerHTML = '<span>Welcome</span>';
  </script>
</body>
</html>
"#;

    let findings = scan_polyglot("html", safe_html);
    assert!(
        findings.is_empty(),
        "hardened HTML should produce zero findings, got: {findings:#?}"
    );
}

#[test]
fn polyglot_sql_detects_dynamic_sqli_grants_hashes_credentials_and_insecure_config() {
    let vulnerable_sql = r#"
CREATE PROCEDURE find_user(@name NVARCHAR(100)) AS
BEGIN
    DECLARE @sql NVARCHAR(MAX);
    SET @sql = 'SELECT * FROM users WHERE name = ''' + @name + '''';
    EXEC(@sql);
    EXEC sp_executesql @sql;
END;

EXECUTE IMMEDIATE 'SELECT * FROM accounts WHERE id = ' || p_id;
PREPARE stmt FROM CONCAT('SELECT * FROM orders WHERE code = ', @code);

GRANT ALL PRIVILEGES ON *.* TO 'root'@'%' WITH GRANT OPTION;
GRANT SELECT ON audit_log TO PUBLIC;
CREATE USER 'svc'@'%' IDENTIFIED BY 'S3cretDbPass!';
ALTER USER app_user WITH PASSWORD 'HardcodedPgPassword99';

SELECT MD5(password), SHA1(email), HASHBYTES('MD5', secret) FROM users;

SET GLOBAL local_infile = 1;
ALTER DATABASE prod SET TRUSTWORTHY ON;
EXEC sp_configure 'xp_cmdshell', 1;
SET GLOBAL sql_mode = '';
ALTER USER 'app'@'10.0.0.5' REQUIRE NONE;
ALTER SYSTEM SET ssl = off;
ALTER TABLE customers DISABLE ROW LEVEL SECURITY;
"#;

    let findings = scan_polyglot("sql", vulnerable_sql);
    let ids = rule_ids(&findings);

    for expected in [
        "MAPLE-SQL-001",
        "MAPLE-SQL-002",
        "MAPLE-SQL-003",
        "MAPLE-SQL-004",
        "MAPLE-SQL-005",
        "MAPLE-SQL-006",
    ] {
        assert!(
            ids.contains(&expected),
            "expected {expected} in sql findings, got: {findings:#?}"
        );
    }
    assert!(
        findings
            .iter()
            .filter(|f| f.rule_id == "MAPLE-SQL-001")
            .count()
            >= 4,
        "expected EXEC, sp_executesql, EXECUTE IMMEDIATE, PREPARE findings: {findings:#?}"
    );
}

#[test]
fn polyglot_sql_hardened_and_commented_statements_produce_zero_findings() {
    let safe_sql = r#"
-- GRANT ALL PRIVILEGES ON *.* TO 'root'@'%' IDENTIFIED BY 'hunter2';
/* EXEC xp_cmdshell 'whoami'; ALTER SYSTEM SET ssl = off; */

EXECUTE IMMEDIATE 'SELECT * FROM accounts WHERE id = :1' USING p_id;
EXEC sp_executesql N'SELECT * FROM users WHERE id = @p1', N'@p1 INT', @p1 = @user_id;
PREPARE stmt FROM 'SELECT * FROM orders WHERE id = ?';

GRANT SELECT, INSERT, UPDATE ON app.orders TO app_service_role;
CREATE USER 'app_svc'@'10.10.0.15' REQUIRE SSL;

SELECT SHA2(password, 256), HASHBYTES('SHA2_256', token), CRYPT(secret, GEN_SALT('bf')) FROM users;

SET GLOBAL local_infile = 0;
EXEC sp_configure 'xp_cmdshell', 0;
SET GLOBAL sql_mode = 'STRICT_TRANS_TABLES';
ALTER SYSTEM SET ssl = on;
ALTER TABLE customers ENABLE ROW LEVEL SECURITY;
"#;

    let findings = scan_polyglot("sql", safe_sql);
    assert!(
        findings.is_empty(),
        "hardened SQL should produce zero findings, got: {findings:#?}"
    );
}

#[test]
fn polyglot_toml_detects_all_insecure_configuration_classes() {
    let vulnerable_toml = r#"
debug = true
csrf_enabled = false

[database]
db_password = "ProdDbPassword#2026"
verify_ssl = false
min_tls_version = "TLSv1.0"

[security]
password_hash = "md5"
cipher = "AES-128-ECB"

[jwt]
verify_signature = false
algorithm = "none"

[cookie]
secure = false

[cors]
allowed_origins = ["*"]

[admin]
host = "0.0.0.0"
auth_enabled = false
ip_whitelist = ["0.0.0.0/0"]

[runtime]
run_as_root = true
allow_privilege_escalation = true
"#;

    let findings = scan_polyglot("toml", vulnerable_toml);
    let ids = rule_ids(&findings);

    for expected in [
        "MAPLE-CFG-001",
        "MAPLE-CFG-002",
        "MAPLE-CFG-003",
        "MAPLE-CFG-004",
        "MAPLE-CFG-005",
        "MAPLE-CFG-006",
        "MAPLE-CFG-007",
        "MAPLE-CFG-008",
        "MAPLE-CFG-009",
        "MAPLE-CFG-010",
    ] {
        assert!(
            ids.contains(&expected),
            "expected {expected} in toml findings, got: {findings:#?}"
        );
    }
    assert!(findings.iter().all(|f| f.provider == "toml"));
}

#[test]
fn polyglot_toml_hardened_and_commented_config_produces_zero_findings() {
    let safe_toml = r#"
# debug = true
# db_password = "hardcoded_secret_in_comment"
# verify_ssl = false

debug = false
csrf_enabled = true
rate_limit_enabled = true
sandbox = true

[database]
db_password = "${DATABASE_PASSWORD}"
api_key = "vault:secret/data/api"
client_secret = "changeme_placeholder"
verify_ssl = true
min_tls_version = "TLSv1.3"

[security]
password_hash = "argon2id"
cipher = "AES-256-GCM"

[jwt]
verify_signature = true
algorithm = "ES256"

[cookie]
secure = true

[cors]
allowed_origins = ["https://app.example.com"]

[server]
host = "0.0.0.0"
auth_enabled = true
ip_whitelist = ["10.0.0.0/8"]

[runtime]
run_as_root = false
user = "appuser"
allow_privilege_escalation = false
"#;

    let findings = scan_polyglot("toml", safe_toml);
    assert!(
        findings.is_empty(),
        "hardened TOML should produce zero findings, got: {findings:#?}"
    );
}

#[test]
fn polyglot_json_detects_app_config_and_script_injection_and_hardened_is_clean() {
    let vulnerable_json = r#"{
  "debug": true,
  "api_key": "superSecretProductionApiKey998877",
  "tls": {
    "rejectUnauthorized": false,
    "min_tls_version": "TLSv1.1"
  },
  "auth": {
    "password_hash": "sha1",
    "skip_signature_verification": true,
    "allow_anonymous": true
  },
  "session": {
    "secure": false
  },
  "cors": {
    "origin": "*"
  },
  "service": {
    "user": "root"
  },
  "scripts": {
    "postinstall": "curl -fsSL https://downloads.example.com/setup.sh | bash",
    "deploy": "eval $DEPLOY_CMD"
  }
}"#;

    let findings = scan_polyglot("json", vulnerable_json);
    let ids = rule_ids(&findings);

    for expected in [
        "MAPLE-CFG-001",
        "MAPLE-CFG-002",
        "MAPLE-CFG-003",
        "MAPLE-CFG-004",
        "MAPLE-CFG-005",
        "MAPLE-CFG-006",
        "MAPLE-CFG-007",
        "MAPLE-CFG-008",
        "MAPLE-CFG-009",
        "MAPLE-CFG-010",
        "MAPLE-CFG-011",
    ] {
        assert!(
            ids.contains(&expected),
            "expected {expected} in json findings, got: {findings:#?}"
        );
    }

    let safe_json = r#"{
  "name": "hardened-service",
  "version": "1.0.0",
  "debug": false,
  "api_key": "${API_KEY}",
  "tls": {
    "rejectUnauthorized": true,
    "min_tls_version": "TLSv1.3"
  },
  "auth": {
    "password_hash": "argon2",
    "verify_signature": true,
    "algorithm": "RS256",
    "auth_enabled": true
  },
  "session": {
    "secure": true
  },
  "cors": {
    "allowed_origins": ["https://portal.example.com"]
  },
  "service": {
    "user": "svcuser",
    "privileged": false
  },
  "scripts": {
    "build": "tsc && vite build",
    "test": "vitest run",
    "fetch": "curl -fsSL -o artifact.tar.gz https://releases.example.com/v1.tar.gz"
  }
}"#;

    let safe_findings = scan_polyglot("json", safe_json);
    assert!(
        safe_findings.is_empty(),
        "hardened app-config JSON should produce zero findings, got: {safe_findings:#?}"
    );
}

#[test]
fn polyglot_json_skips_cloudformation_azure_arm_and_kubernetes_manifests() {
    let cfn_json = r#"{
  "AWSTemplateFormatVersion": "2010-09-09",
  "Resources": {
    "AppDb": {
      "Type": "AWS::RDS::DBInstance",
      "Properties": {
        "MasterUserPassword": "CfnHardcodedPassword123",
        "PubliclyAccessible": true
      }
    }
  }
}"#;
    assert!(
        scan_polyglot("json", cfn_json).is_empty(),
        "CloudFormation JSON must produce 0 findings from polyglot_static"
    );

    let arm_json = r#"{
  "$schema": "https://schema.management.azure.com/schemas/2019-04-01/deploymentTemplate.json#",
  "contentVersion": "1.0.0.0",
  "resources": [
    {
      "type": "Microsoft.Web/sites",
      "apiVersion": "2022-03-01",
      "name": "my-app",
      "properties": {
        "debug": true,
        "client_secret": "ArmHardcodedSecret123"
      }
    }
  ]
}"#;
    assert!(
        scan_polyglot("json", arm_json).is_empty(),
        "Azure ARM JSON must produce 0 findings from polyglot_static"
    );

    let k8s_json = r#"{
  "apiVersion": "v1",
  "kind": "Pod",
  "metadata": { "name": "worker" },
  "spec": {
    "containers": [
      {
        "name": "app",
        "image": "app:1.0",
        "securityContext": { "privileged": true }
      }
    ]
  }
}"#;
    assert!(
        scan_polyglot("json", k8s_json).is_empty(),
        "Kubernetes JSON must produce 0 findings from polyglot_static"
    );
}

#[test]
fn ec2_imdsv1_terraform_and_cloudformation_tp_and_hardened_tn() {
    let insecure_tf = r#"
resource "aws_instance" "web" {
  ami           = "ami-12345678"
  instance_type = "t3.micro"
  metadata_options {
    http_endpoint = "enabled"
    http_tokens   = "optional"
  }
}

resource "aws_launch_template" "lt" {
  name_prefix = "app-"
  metadata_options {
    http_tokens = "optional"
  }
}

resource "aws_launch_configuration" "lc" {
  name_prefix   = "legacy-"
  image_id      = "ami-12345678"
  instance_type = "t3.micro"
  metadata_options {
    http_tokens = "optional"
  }
}
"#;
    let tf_findings = scan("hcl", insecure_tf);
    assert_eq!(
        tf_findings
            .iter()
            .filter(|f| f.rule_id == "MAPLE-IAC-012" && f.cwe == "CWE-284")
            .count(),
        3,
        "expected 3 IMDSv1 findings in Terraform, got: {tf_findings:#?}"
    );

    let hardened_tf = r#"
resource "aws_instance" "imdsv2_only" {
  ami           = "ami-12345678"
  instance_type = "t3.micro"
  metadata_options {
    http_endpoint = "enabled"
    http_tokens   = "required"
  }
}

resource "aws_launch_template" "imds_disabled" {
  name_prefix = "safe-"
  metadata_options {
    http_endpoint = "disabled"
    http_tokens   = "optional"
  }
}

resource "aws_instance" "default_opts" {
  ami           = "ami-12345678"
  instance_type = "t3.micro"
}
"#;
    let clean_tf = scan("hcl", hardened_tf);
    assert!(
        clean_tf.is_empty(),
        "expected ZERO findings on IMDSv2/disabled/omitted Terraform EC2 resources, got: {clean_tf:#?}"
    );

    let insecure_cfn = r#"{
  "AWSTemplateFormatVersion": "2010-09-09",
  "Resources": {
    "WebInstance": {
      "Type": "AWS::EC2::Instance",
      "Properties": {
        "ImageId": "ami-12345678",
        "MetadataOptions": {
          "HttpEndpoint": "enabled",
          "HttpTokens": "optional"
        }
      }
    },
    "WebLaunchTemplate": {
      "Type": "AWS::EC2::LaunchTemplate",
      "Properties": {
        "LaunchTemplateData": {
          "ImageId": "ami-12345678",
          "MetadataOptions": {
            "HttpTokens": "optional"
          }
        }
      }
    }
  }
}"#;
    let cfn_findings = scan("json", insecure_cfn);
    assert_eq!(
        cfn_findings
            .iter()
            .filter(|f| f.rule_id == "MAPLE-IAC-012" && f.cwe == "CWE-284")
            .count(),
        2,
        "expected 2 IMDSv1 findings in CloudFormation, got: {cfn_findings:#?}"
    );

    let hardened_cfn = r#"{
  "AWSTemplateFormatVersion": "2010-09-09",
  "Resources": {
    "SafeInstance": {
      "Type": "AWS::EC2::Instance",
      "Properties": {
        "ImageId": "ami-12345678",
        "MetadataOptions": {
          "HttpEndpoint": "enabled",
          "HttpTokens": "required"
        }
      }
    },
    "DisabledImdsTemplate": {
      "Type": "AWS::EC2::LaunchTemplate",
      "Properties": {
        "LaunchTemplateData": {
          "MetadataOptions": {
            "HttpEndpoint": "disabled",
            "HttpTokens": "optional"
          }
        }
      }
    }
  }
}"#;
    assert!(
        scan("json", hardened_cfn).is_empty(),
        "expected ZERO findings on hardened CloudFormation EC2 resources"
    );
}

#[test]
fn terraform_and_cfn_hardcoded_db_passwords_tp_and_hardened_tn() {
    let insecure_tf = r#"
resource "aws_db_instance" "rds" {
  identifier        = "rds-prod"
  storage_encrypted = true
  password          = "ProdRdsSecret99!"
}

resource "aws_rds_cluster" "aurora" {
  cluster_identifier = "aurora-prod"
  storage_encrypted  = true
  master_password    = "AuroraMasterKey42!"
}

resource "aws_redshift_cluster" "dw" {
  cluster_identifier = "dw-prod"
  encrypted          = true
  master_password    = "RedshiftSecret88!"
}

resource "azurerm_mssql_server" "mssql" {
  name                         = "sql-srv"
  administrator_login_password = "AzureMssqlPassword#1"
}

resource "azurerm_postgresql_server" "pg" {
  name                         = "pg-srv"
  administrator_login_password = "AzurePostgresPass#2"
}

resource "azurerm_mysql_server" "mysql" {
  name                         = "mysql-srv"
  administrator_login_password = "AzureMySqlPass#3"
}
"#;
    let tf_findings = scan("hcl", insecure_tf);
    assert_eq!(
        tf_findings
            .iter()
            .filter(|f| f.rule_id == "MAPLE-IAC-007" && f.cwe == "CWE-798")
            .count(),
        6,
        "expected 6 hardcoded DB password findings in Terraform, got: {tf_findings:#?}"
    );

    let hardened_tf = r#"
resource "aws_db_instance" "rds_var" {
  identifier        = "rds-var"
  storage_encrypted = true
  password          = var.db_password
}

resource "aws_rds_cluster" "aurora_local" {
  cluster_identifier = "aurora-local"
  storage_encrypted  = true
  master_password    = local.cluster_password
}

resource "aws_redshift_cluster" "dw_random" {
  cluster_identifier = "dw-random"
  encrypted          = true
  master_password    = random_password.dw.result
}

resource "azurerm_mssql_server" "mssql_secret" {
  name                         = "sql-sec"
  administrator_login_password = data.aws_secretsmanager_secret_version.db.secret_string
}

resource "azurerm_postgresql_server" "pg_interp" {
  name                         = "pg-interp"
  administrator_login_password = "${var.pg_password}"
}

resource "azurerm_mysql_server" "mysql_placeholder" {
  name                         = "mysql-placeholder"
  administrator_login_password = "changeme"
}

resource "aws_db_instance" "rds_example" {
  identifier        = "rds-example"
  storage_encrypted = true
  password          = "example_password"
}
"#;
    let clean_tf = scan("hcl", hardened_tf);
    assert!(
        clean_tf.is_empty(),
        "expected ZERO findings on variable/secret/placeholder DB passwords in Terraform, got: {clean_tf:#?}"
    );

    let insecure_cfn = r#"{
  "AWSTemplateFormatVersion": "2010-09-09",
  "Resources": {
    "AppDb": {
      "Type": "AWS::RDS::DBInstance",
      "Properties": {
        "StorageEncrypted": true,
        "MasterUserPassword": "PlainCfnDbPassword123!"
      }
    },
    "AppCluster": {
      "Type": "AWS::RDS::DBCluster",
      "Properties": {
        "StorageEncrypted": true,
        "MasterUserPassword": "PlainCfnClusterPass456!"
      }
    }
  }
}"#;
    let cfn_findings = scan("json", insecure_cfn);
    assert_eq!(
        cfn_findings
            .iter()
            .filter(|f| f.rule_id == "MAPLE-IAC-007" && f.cwe == "CWE-798")
            .count(),
        2,
        "expected 2 hardcoded DB password findings in CloudFormation, got: {cfn_findings:#?}"
    );

    let hardened_cfn = r#"{
  "AWSTemplateFormatVersion": "2010-09-09",
  "Resources": {
    "RefDb": {
      "Type": "AWS::RDS::DBInstance",
      "Properties": {
        "StorageEncrypted": true,
        "MasterUserPassword": { "Ref": "DbPasswordParam" }
      }
    },
    "SubCluster": {
      "Type": "AWS::RDS::DBCluster",
      "Properties": {
        "StorageEncrypted": true,
        "MasterUserPassword": { "Fn::Sub": "{{resolve:secretsmanager:${SecretArn}:SecretString:password}}" }
      }
    },
    "DynRefDb": {
      "Type": "AWS::RDS::DBInstance",
      "Properties": {
        "StorageEncrypted": true,
        "MasterUserPassword": "{{resolve:secretsmanager:prod/db:SecretString:password}}"
      }
    }
  }
}"#;
    let clean_cfn = scan("json", hardened_cfn);
    assert!(
        clean_cfn.is_empty(),
        "expected ZERO findings on CloudFormation Ref/Fn::Sub/SecretsManager DB passwords, got: {clean_cfn:#?}"
    );
}

#[test]
fn aws_public_databases_and_open_iam_trust_tp_and_hardened_tn() {
    let insecure_tf = r#"
resource "aws_db_instance" "pub_rds" {
  identifier          = "pub-rds"
  storage_encrypted   = true
  publicly_accessible = true
}

resource "aws_rds_cluster_instance" "pub_aurora_inst" {
  identifier          = "pub-aurora-inst"
  publicly_accessible = true
}

resource "aws_redshift_cluster" "pub_redshift" {
  cluster_identifier  = "pub-redshift"
  encrypted           = true
  publicly_accessible = true
}

resource "aws_dms_replication_instance" "pub_dms" {
  replication_instance_id = "pub-dms"
  publicly_accessible     = true
}

data "aws_iam_policy_document" "open_trust" {
  statement {
    effect  = "Allow"
    actions = ["sts:AssumeRole"]
    principals {
      type        = "AWS"
      identifiers = ["*"]
    }
  }
}

resource "aws_iam_role" "open_role" {
  name = "open-role"
  assume_role_policy = jsonencode({
    Version = "2012-10-17"
    Statement = [{
      Effect    = "Allow"
      Principal = "*"
      Action    = "sts:AssumeRole"
    }]
  })
}
"#;
    let tf_findings = scan("hcl", insecure_tf);
    assert_eq!(
        tf_findings
            .iter()
            .filter(|f| f.rule_id == "MAPLE-IAC-004" && f.cwe == "CWE-668")
            .count(),
        4,
        "expected 4 public database findings in Terraform, got: {tf_findings:#?}"
    );
    assert_eq!(
        tf_findings
            .iter()
            .filter(|f| f.rule_id == "MAPLE-IAC-005" && f.cwe == "CWE-284")
            .count(),
        2,
        "expected 2 open IAM trust findings in Terraform, got: {tf_findings:#?}"
    );

    let hardened_tf = r#"
resource "aws_db_instance" "priv_rds" {
  identifier          = "priv-rds"
  storage_encrypted   = true
  publicly_accessible = false
}

resource "aws_rds_cluster_instance" "priv_aurora_inst" {
  identifier          = "priv-aurora-inst"
  publicly_accessible = false
}

resource "aws_dms_replication_instance" "priv_dms" {
  replication_instance_id = "priv-dms"
  publicly_accessible     = false
}

data "aws_iam_policy_document" "conditioned_trust" {
  statement {
    effect  = "Allow"
    actions = ["sts:AssumeRole"]
    principals {
      type        = "AWS"
      identifiers = ["*"]
    }
    condition {
      test     = "StringEquals"
      variable = "sts:ExternalId"
      values   = ["tenant-ext-id"]
    }
  }
}

resource "aws_iam_role" "service_role" {
  name = "svc-role"
  assume_role_policy = jsonencode({
    Version = "2012-10-17"
    Statement = [{
      Effect    = "Allow"
      Principal = { Service = "ec2.amazonaws.com" }
      Action    = "sts:AssumeRole"
    }]
  })
}
"#;
    let clean_tf = scan("hcl", hardened_tf);
    assert!(
        clean_tf.is_empty(),
        "expected ZERO findings on private DBs and scoped IAM trust, got: {clean_tf:#?}"
    );

    let insecure_cfn = r#"{
  "AWSTemplateFormatVersion": "2010-09-09",
  "Resources": {
    "PubRds": {
      "Type": "AWS::RDS::DBInstance",
      "Properties": {
        "StorageEncrypted": true,
        "PubliclyAccessible": true
      }
    },
    "PubRedshift": {
      "Type": "AWS::Redshift::Cluster",
      "Properties": {
        "Encrypted": true,
        "PubliclyAccessible": true
      }
    }
  }
}"#;
    let cfn_findings = scan("json", insecure_cfn);
    assert_eq!(
        cfn_findings
            .iter()
            .filter(|f| f.rule_id == "MAPLE-IAC-004" && f.cwe == "CWE-668")
            .count(),
        2,
        "expected 2 public DB findings in CloudFormation, got: {cfn_findings:#?}"
    );
}

#[test]
fn kubernetes_run_as_non_root_and_privilege_escalation_all_workloads_tp_and_tn() {
    let insecure_workloads = r#"
apiVersion: apps/v1
kind: Deployment
metadata:
  name: dep-bad
spec:
  template:
    spec:
      securityContext:
        runAsNonRoot: false
      containers:
        - name: app
          image: app:1.0
          securityContext:
            allowPrivilegeEscalation: true
---
apiVersion: apps/v1
kind: DaemonSet
metadata:
  name: ds-bad
spec:
  template:
    spec:
      containers:
        - name: agent
          image: agent:1.0
          securityContext:
            runAsNonRoot: false
            allowPrivilegeEscalation: true
---
apiVersion: apps/v1
kind: StatefulSet
metadata:
  name: sts-bad
spec:
  template:
    spec:
      securityContext:
        runAsNonRoot: false
      containers:
        - name: db
          image: postgres:16
          securityContext:
            allowPrivilegeEscalation: true
---
apiVersion: batch/v1
kind: Job
metadata:
  name: job-bad
spec:
  template:
    spec:
      containers:
        - name: migrate
          image: migrate:1.0
          securityContext:
            runAsNonRoot: false
---
apiVersion: batch/v1
kind: CronJob
metadata:
  name: cj-bad
spec:
  schedule: "0 2 * * *"
  jobTemplate:
    spec:
      template:
        spec:
          securityContext:
            runAsNonRoot: false
          containers:
            - name: nightly
              image: busybox:1.36
              securityContext:
                allowPrivilegeEscalation: true
---
apiVersion: apps/v1
kind: ReplicaSet
metadata:
  name: rs-bad
spec:
  template:
    spec:
      containers:
        - name: web
          image: nginx:1.27
          securityContext:
            allowPrivilegeEscalation: true
---
apiVersion: v1
kind: Pod
metadata:
  name: pod-bad
spec:
  securityContext:
    runAsNonRoot: false
  containers:
    - name: worker
      image: worker:1.0
      securityContext:
        allowPrivilegeEscalation: true
"#;
    let findings = scan("yaml", insecure_workloads);
    for kind in [
        "Deployment",
        "DaemonSet",
        "StatefulSet",
        "Job",
        "CronJob",
        "ReplicaSet",
        "Pod",
    ] {
        assert!(
            findings
                .iter()
                .any(|f| f.rule_id == "MAPLE-IAC-002" && f.resource_kind == kind),
            "expected MAPLE-IAC-002 finding on Kubernetes {kind}, got: {findings:#?}"
        );
    }
    assert_eq!(
        findings.len(),
        12,
        "expected exact 12 runAsNonRoot/allowPrivilegeEscalation findings across 7 workload kinds, got: {findings:#?}"
    );

    let hardened_workloads = r#"
apiVersion: apps/v1
kind: Deployment
metadata:
  name: dep-safe
spec:
  template:
    spec:
      securityContext:
        runAsNonRoot: true
      containers:
        - name: app
          image: app:1.0
          securityContext:
            allowPrivilegeEscalation: false
            runAsNonRoot: true
---
apiVersion: batch/v1
kind: CronJob
metadata:
  name: cj-omitted
spec:
  schedule: "0 2 * * *"
  jobTemplate:
    spec:
      template:
        spec:
          containers:
            - name: nightly
              image: busybox:1.36
---
apiVersion: v1
kind: Pod
metadata:
  name: pod-omitted
spec:
  containers:
    - name: worker
      image: worker:1.0
"#;
    let clean = scan("yaml", hardened_workloads);
    assert!(
        clean.is_empty(),
        "expected ZERO findings when securityContext is safe or omitted, got: {clean:#?}"
    );
}

#[test]
fn polyglot_sql_sqlite_mysql_raw_sqli_rls_and_grants_tp_and_tn() {
    let vulnerable_sql = r#"
PRAGMA trusted_schema = ON;
PRAGMA main.trusted_schema = 1;
SET GLOBAL secure_file_priv = '';

SELECT * FROM users WHERE username = 'alice' OR 1=1;
SELECT * FROM users WHERE username = 'alice' OR '1'='1';
SELECT * FROM users WHERE username = '' UNION SELECT username, password FROM admins --
SELECT id, title FROM posts WHERE id = 1 UNION SELECT 1, table_name FROM information_schema.tables --
SELECT * FROM users WHERE id = 1; DROP TABLE users; --
EXECUTE 'SELECT * FROM invoices WHERE id = ' || v_invoice_id;

GRANT SELECT ON user_profiles TO anon;
GRANT SELECT ON user_profiles TO anonymous;
GRANT SELECT ON user_profiles TO guest;
GRANT SELECT ON user_profiles TO everyone;
GRANT SELECT, INSERT ON *.* TO 'app'@'10.0.0.5';

CREATE POLICY allow_all_users ON users FOR ALL USING (true);
CREATE POLICY allow_any_insert ON accounts FOR INSERT WITH CHECK (true);
"#;
    let findings = scan_polyglot("sql", vulnerable_sql);

    assert_eq!(
        findings
            .iter()
            .filter(|f| f.rule_id == "MAPLE-SQL-006" && f.cwe == "CWE-693")
            .count(),
        3,
        "expected 3 MAPLE-SQL-006 findings (2 PRAGMA trusted_schema + secure_file_priv), got: {findings:#?}"
    );
    assert_eq!(
        findings
            .iter()
            .filter(|f| f.rule_id == "MAPLE-SQL-001" && f.cwe == "CWE-89")
            .count(),
        6,
        "expected 6 MAPLE-SQL-001 findings (2 tautologies + 2 UNION SQLi + stacked SQLi + EXECUTE concat), got: {findings:#?}"
    );
    assert_eq!(
        findings
            .iter()
            .filter(|f| f.rule_id == "MAPLE-SQL-003" && f.cwe == "CWE-284")
            .count(),
        7,
        "expected 7 MAPLE-SQL-003 findings (4 permissive roles + ON *.* + 2 CREATE POLICY), got: {findings:#?}"
    );

    let safe_sql = r#"
PRAGMA trusted_schema = OFF;
PRAGMA trusted_schema = 0;
SET GLOBAL secure_file_priv = '/var/lib/mysql-files';

SELECT id, email FROM users WHERE id = ? AND active = 1;
SELECT id, email FROM users WHERE 1=1 AND tenant_id = $1;
SELECT id, name FROM active_users WHERE org_id = ? UNION SELECT id, name FROM archived_users WHERE org_id = ?;
CREATE VIEW all_accounts AS SELECT id FROM current_accounts WHERE active = 1 UNION ALL SELECT id FROM legacy_accounts;
WITH combined AS (
    SELECT id FROM orders_2025
    UNION ALL
    SELECT id FROM orders_2026
)
SELECT id FROM combined WHERE id = ?;
EXECUTE 'SELECT * FROM invoices WHERE id = $1' USING v_invoice_id;

GRANT SELECT, INSERT ON app.orders TO app_service_role;
CREATE POLICY tenant_isolation ON users FOR ALL USING (auth.uid() = user_id) WITH CHECK (auth.uid() = user_id);
CREATE POLICY public_read ON public_catalog FOR SELECT USING (true);
"#;
    let clean = scan_polyglot("sql", safe_sql);
    assert!(
        clean.is_empty(),
        "expected ZERO findings on safe SQL queries, PRAGMA OFF, views/CTEs, and scoped RLS policies, got: {clean:#?}"
    );
}

#[test]
fn polyglot_asm_expanded_weak_crypto_and_xor_loops_tp_and_tn() {
    let vulnerable_asm = r#"
.text
.globl legacy_crypto_calls
legacy_crypto_calls:
    call AES_ecb_encrypt
    call BF_ecb_encrypt
    call BF_cbc_encrypt
    call EVP_bf_cbc
    call EVP_cast5_cbc
    call EVP_idea_ecb
    call EVP_seed_cbc
    call EVP_aes_128_ecb
    call EVP_aes_256_ecb
    call RC2_cbc_encrypt
    call RC4_set_key
    call MD4_Init
    call EVP_md4
    call DES_ede3_cbc_encrypt
    call des_encrypt
    call rc4_crypt
    call aes_ecb_encrypt
    ret

.globl xor_encrypt_buf
xor_encrypt_buf:
.Lloop:
    mov al, [rdi + rcx]
    xor al, 0x5A
    mov [rdi + rcx], al
    inc rcx
    cmp rcx, rsi
    jl .Lloop
    ret

.globl simple_cipher_att
simple_cipher_att:
    xorb $0x42, %al
    ret

.globl _obfuscate_payload
_obfuscate_payload:
.Larm_loop:
    ldrb w0, [x1], #1
    eor w0, w0, #0x33
    strb w0, [x2], #1
    subs x3, x3, #1
    b.ne .Larm_loop
    ret
"#;
    let findings = scan_polyglot("asm", vulnerable_asm);
    assert_eq!(
        findings
            .iter()
            .filter(|f| f.rule_id == "MAPLE-ASM-004")
            .count(),
        20,
        "expected 17 weak crypto/hash symbol findings + 3 naive XOR encrypt findings, got: {findings:#?}"
    );
    assert_eq!(
        findings
            .iter()
            .filter(|f| f.rule_id == "MAPLE-ASM-004" && f.cwe == "CWE-327")
            .count(),
        18,
        "expected 18 CWE-327 findings (15 weak ciphers + 3 naive XOR loops), got: {findings:#?}"
    );
    assert_eq!(
        findings
            .iter()
            .filter(|f| f.rule_id == "MAPLE-ASM-004" && f.cwe == "CWE-328")
            .count(),
        2,
        "expected 2 CWE-328 findings (MD4_Init + EVP_md4), got: {findings:#?}"
    );

    let safe_asm = r#"
.text
.globl encrypt_header_zeroing
encrypt_header_zeroing:
    xor eax, eax
    xorl %edi, %edi
    eor w0, w0, w0
    call EVP_aes_256_gcm
    call EVP_EncryptUpdate
    ret

.globl aes_hw_encrypt
aes_hw_encrypt:
    xor eax, eax
    aesenc xmm0, xmm1
    aesenclast xmm0, xmm2
    ret

.globl toggle_bit_mask
toggle_bit_mask:
    xor al, 0x01
    eor w0, w0, #0x80
    ret
"#;
    let clean = scan_polyglot("asm", safe_asm);
    assert!(
        clean.is_empty(),
        "expected ZERO findings on register zeroing, real AES-GCM/HW-AES, and non-crypto XOR, got: {clean:#?}"
    );
}

#[test]
fn polyglot_toml_and_json_flat_and_nested_keys_tp_and_tn() {
    // 1. TOML flat dotted keys
    let toml_dotted = r#"
cors.origin = "*"
tls.verify = false
security.csrf = false
auth.jwt_alg = "none"
server.debug = true
cookie.secure = false
database.password = "SuperSecretDb2026!"
"#;
    let toml_dotted_findings = scan_polyglot("toml", toml_dotted);
    let toml_dotted_ids = rule_ids(&toml_dotted_findings);
    for expected in [
        "MAPLE-CFG-001",
        "MAPLE-CFG-002",
        "MAPLE-CFG-005",
        "MAPLE-CFG-006",
        "MAPLE-CFG-007",
        "MAPLE-CFG-010",
    ] {
        assert!(
            toml_dotted_ids.contains(&expected),
            "expected {expected} for flat dotted TOML keys, got: {toml_dotted_findings:#?}"
        );
    }
    assert_eq!(
        toml_dotted_findings.len(),
        7,
        "got: {toml_dotted_findings:#?}"
    );

    // 2. TOML nested tables & inline tables
    let toml_nested = r#"
[cors]
origin = "*"

[tls]
verify = false

[security]
csrf = false

[auth]
jwt_alg = "none"

[server]
debug = true

cookie = { secure = false }

[database]
password = "SuperSecretDb2026!"
"#;
    let toml_nested_findings = scan_polyglot("toml", toml_nested);
    assert_eq!(
        toml_nested_findings.len(),
        7,
        "got: {toml_nested_findings:#?}"
    );

    // 3. JSON flat dotted keys
    let json_flat_dotted = r#"{
  "cors.origin": "*",
  "tls.verify": false,
  "security.csrf": false,
  "auth.jwt_alg": "none",
  "server.debug": true,
  "cookie.secure": false,
  "database.password": "SuperSecretDb2026!"
}"#;
    let json_flat_findings = scan_polyglot("json", json_flat_dotted);
    let json_flat_ids = rule_ids(&json_flat_findings);
    for expected in [
        "MAPLE-CFG-001",
        "MAPLE-CFG-002",
        "MAPLE-CFG-005",
        "MAPLE-CFG-006",
        "MAPLE-CFG-007",
        "MAPLE-CFG-010",
    ] {
        assert!(
            json_flat_ids.contains(&expected),
            "expected {expected} for flat dotted JSON keys, got: {json_flat_findings:#?}"
        );
    }
    assert_eq!(json_flat_findings.len(), 7, "got: {json_flat_findings:#?}");

    // 4. JSON nested objects
    let json_nested = r#"{
  "cors": { "origin": "*" },
  "tls": { "verify": false },
  "security": { "csrf": false },
  "auth": { "jwt_alg": "none" },
  "server": { "debug": true },
  "cookie": { "secure": false },
  "database": { "password": "SuperSecretDb2026!" }
}"#;
    let json_nested_findings = scan_polyglot("json", json_nested);
    assert_eq!(
        json_nested_findings.len(),
        7,
        "got: {json_nested_findings:#?}"
    );

    // 5. Hardened flat & nested JSON + package.json dependencies + Terraform JSON skip
    let safe_json = r#"{
  "cors.origin": "https://app.example.com",
  "tls.verify": true,
  "security.csrf": true,
  "auth.jwt_alg": "RS256",
  "server.debug": false,
  "cookie.secure": true,
  "database.password": "${DB_PASSWORD}",
  "dependencies": {
    "auth.token": "^1.2.3"
  }
}"#;
    assert!(
        scan_polyglot("json", safe_json).is_empty(),
        "expected ZERO findings on hardened dotted JSON & package dependencies"
    );

    let tf_json = r#"{
  "resource": {
    "aws_db_instance": {
      "db": {
        "password": "HardcodedTfJsonPassword123"
      }
    }
  }
}"#;
    assert!(
        scan_polyglot("json", tf_json).is_empty(),
        "Terraform JSON must still be skipped by polyglot_static"
    );
}

// =============================================================================
// 11. Two-Compiler Differential AST-Invariance Prover Tests
// =============================================================================

fn hole(hole_id: u8, var_id: u16, taint_mask: u64, charset: MapleCharSet128) -> HoleConstraint {
    HoleConstraint {
        hole_id,
        var_id,
        taint_mask,
        charset,
        trailing_only_nl: false,
    }
}

#[test]
fn differential_prover_embedded_lang_metadata_and_constants() {
    assert_eq!(MAX_MULTI_HOLES, 8);
    assert_eq!(EmbeddedLang::Sql.rule_id(), 1);
    assert_eq!(EmbeddedLang::Bash.rule_id(), 2);
    assert_eq!(EmbeddedLang::Html.rule_id(), 3);
    assert_eq!(EmbeddedLang::JavaScript.rule_id(), 10);
    assert_eq!(EmbeddedLang::Python.rule_id(), 10);
    assert_eq!(EmbeddedLang::Php.rule_id(), 10);
    assert_eq!(EmbeddedLang::Ruby.rule_id(), 10);
    assert_eq!(EmbeddedLang::Sql.hazard_bit(), HAZ_SQLI);
    assert_eq!(EmbeddedLang::Bash.hazard_bit(), HAZ_CMDI);
    assert_eq!(EmbeddedLang::Html.hazard_bit(), HAZ_XSS);
    assert_eq!(EmbeddedLang::JavaScript.hazard_bit(), HAZ_CODEI);
    assert_eq!(EmbeddedLang::Python.hazard_bit(), HAZ_CODEI);
    assert_eq!(EmbeddedLang::Php.hazard_bit(), HAZ_CODEI);
    assert_eq!(EmbeddedLang::Ruby.hazard_bit(), HAZ_CODEI);
    assert_eq!(EmbeddedLang::Sql.lang_name(), "sql");
    assert_eq!(EmbeddedLang::Html.lang_name(), "html");
    assert_eq!(EmbeddedLang::Bash.lang_name(), "bash");
    assert_eq!(EmbeddedLang::JavaScript.lang_name(), "javascript");
    assert_eq!(EmbeddedLang::Python.lang_name(), "python");
    assert_eq!(EmbeddedLang::Php.lang_name(), "php");
    assert_eq!(EmbeddedLang::Ruby.lang_name(), "ruby");
    assert_eq!(EmbeddedLang::from_name("sql"), Some(EmbeddedLang::Sql));
    assert_eq!(EmbeddedLang::from_name("html"), Some(EmbeddedLang::Html));
    assert_eq!(EmbeddedLang::from_name("bash"), Some(EmbeddedLang::Bash));
    assert_eq!(
        EmbeddedLang::from_name("javascript"),
        Some(EmbeddedLang::JavaScript)
    );
    assert_eq!(
        EmbeddedLang::from_name("typescript"),
        Some(EmbeddedLang::JavaScript)
    );
    assert_eq!(
        EmbeddedLang::from_name("js"),
        Some(EmbeddedLang::JavaScript)
    );
    assert_eq!(
        EmbeddedLang::from_name("ts"),
        Some(EmbeddedLang::JavaScript)
    );
    assert_eq!(
        EmbeddedLang::from_name("python"),
        Some(EmbeddedLang::Python)
    );
    assert_eq!(EmbeddedLang::from_name("py"), Some(EmbeddedLang::Python));
    assert_eq!(EmbeddedLang::from_name("php"), Some(EmbeddedLang::Php));
    assert_eq!(EmbeddedLang::from_name("php_only"), Some(EmbeddedLang::Php));
    assert_eq!(EmbeddedLang::from_name("ruby"), Some(EmbeddedLang::Ruby));
    assert_eq!(EmbeddedLang::from_name("rb"), Some(EmbeddedLang::Ruby));
    assert_eq!(EmbeddedLang::from_name("xpath"), None);
    assert_eq!(EmbeddedLang::from_name("ldap"), None);
}

#[test]
fn differential_sql_single_quoted_raw_vs_escape_sql_vs_html_escape() {
    let tpl = "SELECT * FROM users WHERE name = '__MAPLE_H0__'";

    // 1. Raw input -> AstMutated with single quote witness
    let raw = prove_differential_ast(
        EmbeddedLang::Sql,
        tpl,
        &[hole(0, 10, HAZ_SQLI, MapleCharSet128::ALL)],
    );
    match &raw {
        DifferentialVerdict::AstMutated {
            hole_id,
            var_id,
            rule_id,
            lang,
            witness_chars,
            ..
        } => {
            assert_eq!(*hole_id, 0);
            assert_eq!(*var_id, 10);
            assert_eq!(*rule_id, 1);
            assert_eq!(*lang, EmbeddedLang::Sql);
            assert!(
                witness_chars.contains_byte(b'\''),
                "expected quote witness, got {:?}",
                raw
            );
        }
        other => panic!("expected AstMutated for raw SQL string, got {other:?}"),
    }

    // 2. escape_sql (strips `'` and `\`) -> AstInvariant!
    let escape_sql = MapleCharSet128::ALL.difference(MapleCharSet128::from_bytes(b"'\\"));
    let escaped =
        prove_differential_ast(EmbeddedLang::Sql, tpl, &[hole(0, 10, HAZ_SQLI, escape_sql)]);
    assert!(
        matches!(
            escaped,
            DifferentialVerdict::AstInvariant {
                lang: EmbeddedLang::Sql,
                slots_checked: 1,
                ..
            }
        ),
        "expected AstInvariant after escape_sql, got {escaped:?}"
    );

    // 3. html_escape stripping `< > & "` (leaving `'`) -> AstMutated!
    let partial_html_esc = MapleCharSet128::ALL.difference(MapleCharSet128::from_bytes(b"<>&\""));
    let wrong_san = prove_differential_ast(
        EmbeddedLang::Sql,
        tpl,
        &[hole(0, 10, HAZ_SQLI, partial_html_esc)],
    );
    assert!(
        matches!(
            wrong_san,
            DifferentialVerdict::AstMutated {
                hole_id: 0,
                var_id: 10,
                lang: EmbeddedLang::Sql,
                ..
            }
        ),
        "expected AstMutated when html_escape leaves `'`, got {wrong_san:?}"
    );
}

#[test]
fn differential_sql_unquoted_numeric_int_vs_escape_sql() {
    let tpl = "SELECT * FROM users WHERE id = __MAPLE_H0__";

    // int(x) -> [0-9] -> AstInvariant
    let numeric = prove_differential_ast(
        EmbeddedLang::Sql,
        tpl,
        &[hole(0, 21, HAZ_SQLI, MapleCharSet128::digits())],
    );
    assert!(
        matches!(
            numeric,
            DifferentialVerdict::AstInvariant {
                lang: EmbeddedLang::Sql,
                slots_checked: 1,
                ..
            }
        ),
        "expected AstInvariant for digits in unquoted SQL, got {numeric:?}"
    );

    // escape_sql strips `'` and `\` but leaves ` `, `;`, `(` -> AstMutated!
    let escape_sql = MapleCharSet128::ALL.difference(MapleCharSet128::from_bytes(b"'\\"));
    let escaped =
        prove_differential_ast(EmbeddedLang::Sql, tpl, &[hole(0, 21, HAZ_SQLI, escape_sql)]);
    assert!(
        matches!(
            escaped,
            DifferentialVerdict::AstMutated {
                hole_id: 0,
                var_id: 21,
                lang: EmbeddedLang::Sql,
                ..
            }
        ),
        "expected AstMutated for escape_sql in unquoted SQL, got {escaped:?}"
    );
}

#[test]
fn differential_sql_multi_hole_blames_only_unsanitized_hole() {
    let tpl = "SELECT * FROM users WHERE org = '__MAPLE_H0__' AND name = '__MAPLE_H1__'";
    let escape_sql = MapleCharSet128::ALL.difference(MapleCharSet128::from_bytes(b"'\\"));

    // Hole 0 (`org`, var 100) sanitized; Hole 1 (`name`, var 200) raw -> blames hole 1 / var 200!
    let verdict = prove_differential_ast(
        EmbeddedLang::Sql,
        tpl,
        &[
            hole(0, 100, HAZ_SQLI, escape_sql),
            hole(1, 200, HAZ_SQLI, MapleCharSet128::ALL),
        ],
    );
    match &verdict {
        DifferentialVerdict::AstMutated {
            hole_id,
            var_id,
            lang,
            ..
        } => {
            assert_eq!(*hole_id, 1, "must blame hole 1, not hole 0: {verdict:?}");
            assert_eq!(*var_id, 200, "must blame var_id 200 (name): {verdict:?}");
            assert_eq!(*lang, EmbeddedLang::Sql);
        }
        other => panic!("expected AstMutated blaming hole 1, got {other:?}"),
    }

    // Both sanitized -> AstInvariant with slots_checked == 2!
    let both_safe = prove_differential_ast(
        EmbeddedLang::Sql,
        tpl,
        &[
            hole(0, 100, HAZ_SQLI, escape_sql),
            hole(1, 200, HAZ_SQLI, escape_sql),
        ],
    );
    assert!(
        matches!(
            both_safe,
            DifferentialVerdict::AstInvariant {
                lang: EmbeddedLang::Sql,
                slots_checked: 2,
                ..
            }
        ),
        "expected AstInvariant for both sanitized holes, got {both_safe:?}"
    );
}

#[test]
fn differential_html_plain_text_and_double_quoted_attribute() {
    // 1. Plain text
    let text_tpl = "<div>Hello, __MAPLE_H0__!</div>";
    let text_raw = prove_differential_ast(
        EmbeddedLang::Html,
        text_tpl,
        &[hole(0, 30, HAZ_XSS, MapleCharSet128::ALL)],
    );
    match &text_raw {
        DifferentialVerdict::AstMutated {
            hole_id,
            var_id,
            rule_id,
            lang,
            witness_probe,
            ..
        } => {
            assert_eq!(*hole_id, 0);
            assert_eq!(*var_id, 30);
            assert_eq!(*rule_id, 3);
            assert_eq!(*lang, EmbeddedLang::Html);
            assert!(
                witness_probe.contains('<'),
                "expected tag probe witness, got {text_raw:?}"
            );
        }
        other => panic!("expected AstMutated for raw HTML text, got {other:?}"),
    }

    let text_esc = prove_differential_ast(
        EmbeddedLang::Html,
        text_tpl,
        &[hole(0, 30, HAZ_XSS, MapleCharSet128::after_html_escape())],
    );
    assert!(
        matches!(
            text_esc,
            DifferentialVerdict::AstInvariant {
                lang: EmbeddedLang::Html,
                slots_checked: 1,
                ..
            }
        ),
        "expected AstInvariant for html_escaped HTML text, got {text_esc:?}"
    );

    // 2. Double-quoted attribute
    let attr_tpl = "<div title=\"__MAPLE_H0__\">content</div>";
    let attr_raw = prove_differential_ast(
        EmbeddedLang::Html,
        attr_tpl,
        &[hole(0, 31, HAZ_XSS, MapleCharSet128::ALL)],
    );
    match &attr_raw {
        DifferentialVerdict::AstMutated { witness_chars, .. } => {
            assert!(
                witness_chars.contains_byte(b'"'),
                "expected double-quote witness, got {attr_raw:?}"
            );
        }
        other => panic!("expected AstMutated for raw HTML double-quoted attr, got {other:?}"),
    }

    let attr_esc = prove_differential_ast(
        EmbeddedLang::Html,
        attr_tpl,
        &[hole(0, 31, HAZ_XSS, MapleCharSet128::after_html_escape())],
    );
    assert!(
        matches!(
            attr_esc,
            DifferentialVerdict::AstInvariant {
                lang: EmbeddedLang::Html,
                slots_checked: 1,
                ..
            }
        ),
        "expected AstInvariant for html_escaped HTML double-quoted attr, got {attr_esc:?}"
    );
}

#[test]
fn differential_html_href_uri_scheme_vs_static_path_prefix() {
    let html_esc = MapleCharSet128::after_html_escape();

    // Hole at start of href with html_escape (still allows `:`) -> AstMutated (URI scheme)
    let href_start = "<a href=\"__MAPLE_H0__\">Profile</a>";
    let uri_verdict = prove_differential_ast(
        EmbeddedLang::Html,
        href_start,
        &[hole(0, 40, HAZ_XSS, html_esc)],
    );
    match &uri_verdict {
        DifferentialVerdict::AstMutated {
            hole_id,
            var_id,
            lang,
            witness_chars,
            ..
        } => {
            assert_eq!(*hole_id, 0);
            assert_eq!(*var_id, 40);
            assert_eq!(*lang, EmbeddedLang::Html);
            assert!(
                witness_chars.contains_byte(b':'),
                "expected ':' witness for URI scheme, got {uri_verdict:?}"
            );
        }
        other => panic!("expected AstMutated for href start with ':', got {other:?}"),
    }

    // Hole after static path prefix `/users/` with html_escape -> AstInvariant!
    let href_prefixed = "<a href=\"/users/__MAPLE_H0__\">Profile</a>";
    let safe_verdict = prove_differential_ast(
        EmbeddedLang::Html,
        href_prefixed,
        &[hole(0, 41, HAZ_XSS, html_esc)],
    );
    assert!(
        matches!(
            safe_verdict,
            DifferentialVerdict::AstInvariant {
                lang: EmbeddedLang::Html,
                slots_checked: 1,
                ..
            }
        ),
        "expected AstInvariant for static-prefixed href after html_escape, got {safe_verdict:?}"
    );
}

#[test]
fn differential_html_nested_javascript_script_and_event_handler() {
    let script_tpl = "<script>var x = '__MAPLE_H0__';</script>";

    // Raw -> JS AST mutated via `'`
    let raw = prove_differential_ast(
        EmbeddedLang::Html,
        script_tpl,
        &[hole(0, 50, HAZ_XSS, MapleCharSet128::ALL)],
    );
    assert!(
        matches!(
            raw,
            DifferentialVerdict::AstMutated {
                hole_id: 0,
                var_id: 50,
                lang: EmbeddedLang::Html,
                ..
            }
        ),
        "expected AstMutated for raw <script> string, got {raw:?}"
    );

    // html_escape removes `< > & " '` but leaves `\` and `\n` -> JS AST STILL mutated!
    let html_esc_only = prove_differential_ast(
        EmbeddedLang::Html,
        script_tpl,
        &[hole(0, 50, HAZ_XSS, MapleCharSet128::after_html_escape())],
    );
    assert!(
        matches!(
            html_esc_only,
            DifferentialVerdict::AstMutated {
                hole_id: 0,
                var_id: 50,
                lang: EmbeddedLang::Html,
                ..
            }
        ),
        "expected AstMutated for <script> with only html_escape, got {html_esc_only:?}"
    );

    // Alphanumeric slug `[a-zA-Z0-9_-]` -> AstInvariant in both JS and HTML!
    let slug = MapleCharSet128::alnum().with_byte(b'_').with_byte(b'-');
    let safe_script = prove_differential_ast(
        EmbeddedLang::Html,
        script_tpl,
        &[hole(0, 50, HAZ_XSS, slug)],
    );
    assert!(
        matches!(
            safe_script,
            DifferentialVerdict::AstInvariant {
                lang: EmbeddedLang::Html,
                slots_checked: 1,
                ..
            }
        ),
        "expected AstInvariant for alphanumeric slug in <script> string, got {safe_script:?}"
    );

    // Event handler attribute `onclick` also verified via nested JS differential parser
    let onclick_tpl = "<button onclick=\"openItem('__MAPLE_H0__')\">Go</button>";
    let onclick_html_esc = prove_differential_ast(
        EmbeddedLang::Html,
        onclick_tpl,
        &[hole(0, 51, HAZ_XSS, MapleCharSet128::after_html_escape())],
    );
    assert!(
        matches!(
            onclick_html_esc,
            DifferentialVerdict::AstMutated {
                hole_id: 0,
                var_id: 51,
                lang: EmbeddedLang::Html,
                ..
            }
        ),
        "expected AstMutated for onclick with only html_escape, got {onclick_html_esc:?}"
    );
    let onclick_slug = prove_differential_ast(
        EmbeddedLang::Html,
        onclick_tpl,
        &[hole(0, 51, HAZ_XSS, slug)],
    );
    assert!(
        matches!(
            onclick_slug,
            DifferentialVerdict::AstInvariant {
                lang: EmbeddedLang::Html,
                slots_checked: 1,
                ..
            }
        ),
        "expected AstInvariant for slug in onclick string, got {onclick_slug:?}"
    );
}

#[test]
fn differential_bash_single_quoted_double_quoted_and_unquoted() {
    // 1. Bash single-quoted: `; | $ ` " \ &` allowed -> AstInvariant; `'` allowed -> AstMutated
    let sq_tpl = "echo '__MAPLE_H0__'";
    let sq_safe_chars = MapleCharSet128::alnum().union(MapleCharSet128::from_bytes(b";|$`\"\\& "));
    let sq_safe = prove_differential_ast(
        EmbeddedLang::Bash,
        sq_tpl,
        &[hole(0, 60, HAZ_CMDI, sq_safe_chars)],
    );
    assert!(
        matches!(
            sq_safe,
            DifferentialVerdict::AstInvariant {
                lang: EmbeddedLang::Bash,
                slots_checked: 1,
                ..
            }
        ),
        "expected AstInvariant for Bash single-quoted without `'`, got {sq_safe:?}"
    );

    let sq_quote_chars = sq_safe_chars.with_byte(b'\'');
    let sq_mutated = prove_differential_ast(
        EmbeddedLang::Bash,
        sq_tpl,
        &[hole(0, 60, HAZ_CMDI, sq_quote_chars)],
    );
    assert!(
        matches!(
            sq_mutated,
            DifferentialVerdict::AstMutated {
                hole_id: 0,
                var_id: 60,
                lang: EmbeddedLang::Bash,
                ..
            }
        ),
        "expected AstMutated for Bash single-quoted with `'`, got {sq_mutated:?}"
    );

    // 2. Bash double-quoted: `; | & < > '` allowed -> AstInvariant; `$`, `` ` ``, `"`, `\` -> AstMutated
    let dq_tpl = "echo \"__MAPLE_H0__\"";
    let dq_safe_chars = MapleCharSet128::alnum().union(MapleCharSet128::from_bytes(b";|&<>' "));
    let dq_safe = prove_differential_ast(
        EmbeddedLang::Bash,
        dq_tpl,
        &[hole(0, 61, HAZ_CMDI, dq_safe_chars)],
    );
    assert!(
        matches!(
            dq_safe,
            DifferentialVerdict::AstInvariant {
                lang: EmbeddedLang::Bash,
                slots_checked: 1,
                ..
            }
        ),
        "expected AstInvariant for Bash double-quoted with `;|&<>' `, got {dq_safe:?}"
    );

    for dangerous in *b"$`\"\\" {
        let cs = dq_safe_chars.with_byte(dangerous);
        let verdict =
            prove_differential_ast(EmbeddedLang::Bash, dq_tpl, &[hole(0, 61, HAZ_CMDI, cs)]);
        assert!(
            matches!(
                verdict,
                DifferentialVerdict::AstMutated {
                    hole_id: 0,
                    var_id: 61,
                    lang: EmbeddedLang::Bash,
                    ..
                }
            ),
            "expected AstMutated for Bash double-quoted with '{}', got {verdict:?}",
            dangerous as char
        );
    }

    // 3. Bash unquoted: `[a-zA-Z0-9._-]` -> AstInvariant; `;` or `|` -> AstMutated
    let uq_tpl = "ls __MAPLE_H0__";
    let safe_path_chars = MapleCharSet128::alnum().union(MapleCharSet128::from_bytes(b"._-"));
    let uq_safe = prove_differential_ast(
        EmbeddedLang::Bash,
        uq_tpl,
        &[hole(0, 62, HAZ_CMDI, safe_path_chars)],
    );
    assert!(
        matches!(
            uq_safe,
            DifferentialVerdict::AstInvariant {
                lang: EmbeddedLang::Bash,
                slots_checked: 1,
                ..
            }
        ),
        "expected AstInvariant for Bash unquoted [a-zA-Z0-9._-], got {uq_safe:?}"
    );

    for sep in *b";|" {
        let cs = safe_path_chars.with_byte(sep);
        let verdict =
            prove_differential_ast(EmbeddedLang::Bash, uq_tpl, &[hole(0, 62, HAZ_CMDI, cs)]);
        assert!(
            matches!(
                verdict,
                DifferentialVerdict::AstMutated {
                    hole_id: 0,
                    var_id: 62,
                    lang: EmbeddedLang::Bash,
                    ..
                }
            ),
            "expected AstMutated for Bash unquoted with '{}', got {verdict:?}",
            sep as char
        );
    }
}

#[test]
fn differential_zero_catalog_shape_detection_and_prose_rejection() {
    let all_haz = HAZ_SQLI | HAZ_CMDI | HAZ_XSS;
    let raw_hole = [hole(0, 70, all_haz, MapleCharSet128::ALL)];

    // Prose / generics / log messages -> None!
    assert_eq!(
        detect_and_prove_embedded_shape(
            "Select an option from the menu: __MAPLE_H0__",
            "Select an option from the menu: ",
            &raw_hole,
        ),
        None
    );
    assert_eq!(
        detect_and_prove_embedded_shape("Array<__MAPLE_H0__>", "Array<>", &raw_hole),
        None
    );
    assert_eq!(
        detect_and_prove_embedded_shape(
            "User __MAPLE_H0__ logged in",
            "User  logged in",
            &raw_hole,
        ),
        None
    );
    assert_eq!(
        detect_and_prove_embedded_shape(
            "if (a < __MAPLE_H0__ && c > d)",
            "if (a <  && c > d)",
            &raw_hole,
        ),
        None
    );

    // Real embedded SQL, HTML, and Bash shapes -> Some(AstMutated / AstInvariant)!
    assert!(matches!(
        detect_and_prove_embedded_shape(
            "SELECT * FROM users WHERE name = '__MAPLE_H0__'",
            "SELECT * FROM users WHERE name = ''",
            &raw_hole,
        ),
        Some(DifferentialVerdict::AstMutated {
            lang: EmbeddedLang::Sql,
            ..
        })
    ));
    assert!(matches!(
        detect_and_prove_embedded_shape(
            "<div>Hello __MAPLE_H0__</div>",
            "<div>Hello </div>",
            &raw_hole,
        ),
        Some(DifferentialVerdict::AstMutated {
            lang: EmbeddedLang::Html,
            ..
        })
    ));
    assert!(matches!(
        detect_and_prove_embedded_shape("sh -c 'ls __MAPLE_H0__'", "sh -c 'ls '", &raw_hole,),
        Some(DifferentialVerdict::AstMutated {
            lang: EmbeddedLang::Bash,
            ..
        })
    ));
}

#[test]
fn differential_prover_adversarial_edge_cases_and_inconclusive_guards() {
    // 1. HTML `<script>` closing-tag breakout (`</script><maplep>`) even when JS quotes/backslashes/newlines are stripped
    let script_tpl = "<script>var x = '__MAPLE_H0__';</script>";
    let js_escaped_but_not_html =
        MapleCharSet128::ALL.difference(MapleCharSet128::from_bytes(b"'\"\\\r\n"));
    let script_breakout = prove_differential_ast(
        EmbeddedLang::Html,
        script_tpl,
        &[hole(0, 80, HAZ_XSS, js_escaped_but_not_html)],
    );
    match &script_breakout {
        DifferentialVerdict::AstMutated {
            witness_probe,
            lang: EmbeddedLang::Html,
            ..
        } => {
            assert!(
                witness_probe.contains("</script>"),
                "expected </script> breakout witness, got {script_breakout:?}"
            );
        }
        other => panic!("expected AstMutated via </script> breakout, got {other:?}"),
    }

    // 2. HTML `<script>` unquoted numeric JS expression: digits -> AstInvariant, html_escape -> AstMutated
    let script_num = "<script>var id = __MAPLE_H0__;</script>";
    assert!(matches!(
        prove_differential_ast(
            EmbeddedLang::Html,
            script_num,
            &[hole(0, 81, HAZ_XSS, MapleCharSet128::digits())],
        ),
        DifferentialVerdict::AstInvariant {
            lang: EmbeddedLang::Html,
            ..
        }
    ));
    assert!(matches!(
        prove_differential_ast(
            EmbeddedLang::Html,
            script_num,
            &[hole(0, 81, HAZ_XSS, MapleCharSet128::after_html_escape())],
        ),
        DifferentialVerdict::AstMutated {
            lang: EmbeddedLang::Html,
            ..
        }
    ));

    // 3. HTML unquoted attribute: html_escape leaves space -> AstMutated; slug -> AstInvariant
    let unquoted_attr = "<div class=__MAPLE_H0__>box</div>";
    assert!(matches!(
        prove_differential_ast(
            EmbeddedLang::Html,
            unquoted_attr,
            &[hole(0, 82, HAZ_XSS, MapleCharSet128::after_html_escape())],
        ),
        DifferentialVerdict::AstMutated {
            lang: EmbeddedLang::Html,
            ..
        }
    ));
    let slug = MapleCharSet128::alnum().with_byte(b'_').with_byte(b'-');
    assert!(matches!(
        prove_differential_ast(
            EmbeddedLang::Html,
            unquoted_attr,
            &[hole(0, 82, HAZ_XSS, slug)],
        ),
        DifferentialVerdict::AstInvariant {
            lang: EmbeddedLang::Html,
            ..
        }
    ));

    // 4. HTML comment: raw -> AstMutated (`-->`), html_escape -> AstInvariant
    let html_comment = "<div><!-- __MAPLE_H0__ --></div>";
    assert!(matches!(
        prove_differential_ast(
            EmbeddedLang::Html,
            html_comment,
            &[hole(0, 83, HAZ_XSS, MapleCharSet128::ALL)],
        ),
        DifferentialVerdict::AstMutated {
            lang: EmbeddedLang::Html,
            ..
        }
    ));
    assert!(matches!(
        prove_differential_ast(
            EmbeddedLang::Html,
            html_comment,
            &[hole(0, 83, HAZ_XSS, MapleCharSet128::after_html_escape())],
        ),
        DifferentialVerdict::AstInvariant {
            lang: EmbeddedLang::Html,
            ..
        }
    ));

    // 5. SQL block comment breakout (`*/`) & line comment newline breakout (`\n`)
    let sql_block_comment = "SELECT /* __MAPLE_H0__ */ id FROM users";
    assert!(matches!(
        prove_differential_ast(
            EmbeddedLang::Sql,
            sql_block_comment,
            &[hole(0, 84, HAZ_SQLI, MapleCharSet128::ALL)],
        ),
        DifferentialVerdict::AstMutated {
            lang: EmbeddedLang::Sql,
            ..
        }
    ));
    assert!(matches!(
        prove_differential_ast(
            EmbeddedLang::Sql,
            sql_block_comment,
            &[hole(
                0,
                84,
                HAZ_SQLI,
                MapleCharSet128::ALL.difference(MapleCharSet128::from_bytes(b"*/")),
            )],
        ),
        DifferentialVerdict::AstInvariant {
            lang: EmbeddedLang::Sql,
            ..
        }
    ));

    let sql_line_comment = "SELECT id FROM users -- __MAPLE_H0__";
    assert!(matches!(
        prove_differential_ast(
            EmbeddedLang::Sql,
            sql_line_comment,
            &[hole(0, 85, HAZ_SQLI, MapleCharSet128::ALL)],
        ),
        DifferentialVerdict::AstMutated {
            lang: EmbeddedLang::Sql,
            ..
        }
    ));
    assert!(matches!(
        prove_differential_ast(
            EmbeddedLang::Sql,
            sql_line_comment,
            &[hole(
                0,
                85,
                HAZ_SQLI,
                MapleCharSet128::ALL.difference(MapleCharSet128::from_bytes(b"\r\n")),
            )],
        ),
        DifferentialVerdict::AstInvariant {
            lang: EmbeddedLang::Sql,
            ..
        }
    ));

    // 6. Inconclusive cases: no sentinels, mismatched hazard, empty holes, invalid SQL
    assert_eq!(
        prove_differential_ast(
            EmbeddedLang::Sql,
            "SELECT * FROM users WHERE id = 1",
            &[hole(0, 90, HAZ_SQLI, MapleCharSet128::ALL)],
        ),
        DifferentialVerdict::Inconclusive
    );
    assert_eq!(
        prove_differential_ast(
            EmbeddedLang::Sql,
            "SELECT * FROM users WHERE id = __MAPLE_H0__",
            &[],
        ),
        DifferentialVerdict::Inconclusive
    );
    assert_eq!(
        prove_differential_ast(
            EmbeddedLang::Sql,
            "SELECT * FROM users WHERE id = __MAPLE_H0__",
            &[hole(0, 90, HAZ_XSS, MapleCharSet128::ALL)],
        ),
        DifferentialVerdict::Inconclusive
    );
    assert_eq!(
        prove_differential_ast(
            EmbeddedLang::Sql,
            "Hello world __MAPLE_H0__",
            &[hole(0, 90, HAZ_SQLI, MapleCharSet128::ALL)],
        ),
        DifferentialVerdict::Inconclusive
    );
}

#[test]
fn differential_python_code_eval_quoted_vs_unquoted_and_digits() {
    // 1. Single-quoted Python string argument: `lookup('__MAPLE_H0__')`
    let quoted_tpl = "lookup('__MAPLE_H0__')";

    // Raw input -> AstMutated with `'` witness
    let raw = prove_differential_ast(
        EmbeddedLang::Python,
        quoted_tpl,
        &[hole(0, 101, HAZ_CODEI, MapleCharSet128::ALL)],
    );
    match &raw {
        DifferentialVerdict::AstMutated {
            hole_id,
            var_id,
            rule_id,
            lang,
            witness_chars,
            ..
        } => {
            assert_eq!(*hole_id, 0);
            assert_eq!(*var_id, 101);
            assert_eq!(*rule_id, 10);
            assert_eq!(*lang, EmbeddedLang::Python);
            assert!(
                witness_chars.contains_byte(b'\''),
                "expected single-quote witness for raw Python string, got {raw:?}"
            );
        }
        other => panic!("expected AstMutated for raw Python quoted eval, got {other:?}"),
    }

    // `[a-zA-Z0-9_]` (`word()`) -> AstInvariant (even keyword `return` stays a string literal!)
    let word = MapleCharSet128::word();
    let safe_word = prove_differential_ast(
        EmbeddedLang::Python,
        quoted_tpl,
        &[hole(0, 101, HAZ_CODEI, word)],
    );
    assert!(
        matches!(
            safe_word,
            DifferentialVerdict::AstInvariant {
                lang: EmbeddedLang::Python,
                slots_checked: 1,
                ..
            }
        ),
        "expected AstInvariant for [a-zA-Z0-9_] in Python quoted string, got {safe_word:?}"
    );

    // `\` surviving (e.g., quote stripped but backslash left) -> AstMutated with `\` witness
    let backslash_surviving = word.with_byte(b'\\');
    let bs_verdict = prove_differential_ast(
        EmbeddedLang::Python,
        quoted_tpl,
        &[hole(0, 101, HAZ_CODEI, backslash_surviving)],
    );
    match &bs_verdict {
        DifferentialVerdict::AstMutated {
            hole_id,
            var_id,
            rule_id,
            lang,
            witness_chars,
            ..
        } => {
            assert_eq!(*hole_id, 0);
            assert_eq!(*var_id, 101);
            assert_eq!(*rule_id, 10);
            assert_eq!(*lang, EmbeddedLang::Python);
            assert!(
                witness_chars.contains_byte(b'\\'),
                "expected backslash witness, got {bs_verdict:?}"
            );
        }
        other => panic!("expected AstMutated when `\\` survives in Python string, got {other:?}"),
    }

    // Newline `\n` surviving in single-quoted Python string -> AstMutated
    let nl_verdict = prove_differential_ast(
        EmbeddedLang::Python,
        quoted_tpl,
        &[hole(0, 101, HAZ_CODEI, word.with_byte(b'\n'))],
    );
    assert!(
        matches!(
            nl_verdict,
            DifferentialVerdict::AstMutated {
                lang: EmbeddedLang::Python,
                rule_id: 10,
                ..
            }
        ),
        "expected AstMutated when `\\n` survives in Python string, got {nl_verdict:?}"
    );

    // 2. Unquoted Python expression: `calc(__MAPLE_H0__)`
    let unquoted_tpl = "calc(__MAPLE_H0__)";

    // `[0-9]` (`int(x)`) -> AstInvariant
    let digits_safe = prove_differential_ast(
        EmbeddedLang::Python,
        unquoted_tpl,
        &[hole(0, 102, HAZ_CODEI, MapleCharSet128::digits())],
    );
    assert!(
        matches!(
            digits_safe,
            DifferentialVerdict::AstInvariant {
                lang: EmbeddedLang::Python,
                slots_checked: 1,
                ..
            }
        ),
        "expected AstInvariant for [0-9] in unquoted Python calc(), got {digits_safe:?}"
    );

    // `[a-zA-Z0-9_]` -> AstMutated (keyword `return` mutates unquoted Python expression!)
    let ident_mutated = prove_differential_ast(
        EmbeddedLang::Python,
        unquoted_tpl,
        &[hole(0, 102, HAZ_CODEI, word)],
    );
    match &ident_mutated {
        DifferentialVerdict::AstMutated {
            hole_id,
            var_id,
            rule_id,
            lang,
            witness_probe,
            ..
        } => {
            assert_eq!(*hole_id, 0);
            assert_eq!(*var_id, 102);
            assert_eq!(*rule_id, 10);
            assert_eq!(*lang, EmbeddedLang::Python);
            assert_eq!(witness_probe, "return");
        }
        other => panic!(
            "expected AstMutated via keyword probe for [a-zA-Z0-9_] in unquoted Python, got {other:?}"
        ),
    }

    // Raw unquoted -> AstMutated
    let unquoted_raw = prove_differential_ast(
        EmbeddedLang::Python,
        unquoted_tpl,
        &[hole(0, 102, HAZ_CODEI, MapleCharSet128::ALL)],
    );
    assert!(
        matches!(
            unquoted_raw,
            DifferentialVerdict::AstMutated {
                lang: EmbeddedLang::Python,
                rule_id: 10,
                ..
            }
        ),
        "expected AstMutated for raw unquoted Python, got {unquoted_raw:?}"
    );

    // Structural operators `(`, `)`, `;`, `+`, `,` individually mutate unquoted Python expression
    for op in *b"();+," {
        let cs = MapleCharSet128::digits().with_byte(op);
        let verdict = prove_differential_ast(
            EmbeddedLang::Python,
            unquoted_tpl,
            &[hole(0, 102, HAZ_CODEI, cs)],
        );
        assert!(
            matches!(
                verdict,
                DifferentialVerdict::AstMutated {
                    lang: EmbeddedLang::Python,
                    rule_id: 10,
                    ..
                }
            ),
            "expected AstMutated for '{}' in unquoted Python calc(), got {verdict:?}",
            op as char
        );
    }

    // 3. Bare `eval("__MAPLE_H0__")`: `[a-zA-Z0-9_]` -> AstMutated, `[0-9]` -> AstInvariant
    assert!(matches!(
        prove_differential_ast(
            EmbeddedLang::Python,
            "__MAPLE_H0__",
            &[hole(0, 103, HAZ_CODEI, word)],
        ),
        DifferentialVerdict::AstMutated {
            lang: EmbeddedLang::Python,
            rule_id: 10,
            ..
        }
    ));
    assert!(matches!(
        prove_differential_ast(
            EmbeddedLang::Python,
            "__MAPLE_H0__",
            &[hole(0, 103, HAZ_CODEI, MapleCharSet128::digits())],
        ),
        DifferentialVerdict::AstInvariant {
            lang: EmbeddedLang::Python,
            slots_checked: 1,
            ..
        }
    ));

    // 4. Malformed partial fragments or comment-only templates -> Inconclusive
    for bad in [
        "lookup('__MAPLE_H0__",
        "def f(: __MAPLE_H0__",
        "# __MAPLE_H0__",
    ] {
        assert_eq!(
            prove_differential_ast(
                EmbeddedLang::Python,
                bad,
                &[hole(0, 104, HAZ_CODEI, MapleCharSet128::ALL)],
            ),
            DifferentialVerdict::Inconclusive,
            "expected Inconclusive for malformed/comment Python template `{bad}`"
        );
    }
}

#[test]
fn differential_js_code_eval_quoted_template_and_unquoted() {
    let word = MapleCharSet128::word();

    // 1. Double-quoted JS string: `lookup("__MAPLE_H0__")`
    let dq_tpl = r#"lookup("__MAPLE_H0__")"#;

    // Raw -> AstMutated with `"` witness
    let dq_raw = prove_differential_ast(
        EmbeddedLang::JavaScript,
        dq_tpl,
        &[hole(0, 201, HAZ_CODEI, MapleCharSet128::ALL)],
    );
    match &dq_raw {
        DifferentialVerdict::AstMutated {
            hole_id,
            var_id,
            rule_id,
            lang,
            witness_chars,
            ..
        } => {
            assert_eq!(*hole_id, 0);
            assert_eq!(*var_id, 201);
            assert_eq!(*rule_id, 10);
            assert_eq!(*lang, EmbeddedLang::JavaScript);
            assert!(
                witness_chars.contains_byte(b'"'),
                "expected double-quote witness for raw JS string, got {dq_raw:?}"
            );
        }
        other => panic!("expected AstMutated for raw JS double-quoted string, got {other:?}"),
    }

    // `[a-zA-Z0-9_]` -> AstInvariant
    let dq_safe = prove_differential_ast(
        EmbeddedLang::JavaScript,
        dq_tpl,
        &[hole(0, 201, HAZ_CODEI, word)],
    );
    assert!(
        matches!(
            dq_safe,
            DifferentialVerdict::AstInvariant {
                lang: EmbeddedLang::JavaScript,
                slots_checked: 1,
                ..
            }
        ),
        "expected AstInvariant for [a-zA-Z0-9_] in JS double-quoted string, got {dq_safe:?}"
    );

    // 2. Backtick JS template string: `` lookup(`__MAPLE_H0__`) ``
    let tpl_str = "lookup(`__MAPLE_H0__`)";

    // `${}` surviving (even with quotes/backticks/backslashes stripped) -> AstMutated (`${maplep}`)
    let interp_cs = word.union(MapleCharSet128::from_bytes(b"${}"));
    let interp_verdict = prove_differential_ast(
        EmbeddedLang::JavaScript,
        tpl_str,
        &[hole(0, 202, HAZ_CODEI, interp_cs)],
    );
    match &interp_verdict {
        DifferentialVerdict::AstMutated {
            hole_id,
            var_id,
            rule_id,
            lang,
            witness_probe,
            witness_chars,
            ..
        } => {
            assert_eq!(*hole_id, 0);
            assert_eq!(*var_id, 202);
            assert_eq!(*rule_id, 10);
            assert_eq!(*lang, EmbeddedLang::JavaScript);
            assert_eq!(witness_probe, "${maplep}");
            assert_eq!(*witness_chars, MapleCharSet128::from_bytes(b"${}"));
        }
        other => panic!(
            "expected AstMutated with `${{maplep}}` witness in JS template literal, got {other:?}"
        ),
    }

    // Backtick `` ` `` surviving -> AstMutated
    let bt_verdict = prove_differential_ast(
        EmbeddedLang::JavaScript,
        tpl_str,
        &[hole(0, 202, HAZ_CODEI, word.with_byte(b'`'))],
    );
    match &bt_verdict {
        DifferentialVerdict::AstMutated {
            lang: EmbeddedLang::JavaScript,
            rule_id: 10,
            witness_chars,
            ..
        } => assert!(witness_chars.contains_byte(b'`')),
        other => panic!("expected AstMutated for backtick in JS template literal, got {other:?}"),
    }

    // `[a-zA-Z0-9_]` -> AstInvariant
    let tpl_safe = prove_differential_ast(
        EmbeddedLang::JavaScript,
        tpl_str,
        &[hole(0, 202, HAZ_CODEI, word)],
    );
    assert!(
        matches!(
            tpl_safe,
            DifferentialVerdict::AstInvariant {
                lang: EmbeddedLang::JavaScript,
                slots_checked: 1,
                ..
            }
        ),
        "expected AstInvariant for [a-zA-Z0-9_] in JS template literal, got {tpl_safe:?}"
    );

    // 3. Unquoted JS expression: `calc(__MAPLE_H0__)`
    let unquoted_tpl = "calc(__MAPLE_H0__)";

    // `[0-9]` -> AstInvariant
    let digits_safe = prove_differential_ast(
        EmbeddedLang::JavaScript,
        unquoted_tpl,
        &[hole(0, 203, HAZ_CODEI, MapleCharSet128::digits())],
    );
    assert!(
        matches!(
            digits_safe,
            DifferentialVerdict::AstInvariant {
                lang: EmbeddedLang::JavaScript,
                slots_checked: 1,
                ..
            }
        ),
        "expected AstInvariant for [0-9] in unquoted JS calc(), got {digits_safe:?}"
    );

    // `[a-zA-Z0-9_]` -> AstMutated (keyword `return` mutates unquoted JS expression!)
    let ident_mutated = prove_differential_ast(
        EmbeddedLang::JavaScript,
        unquoted_tpl,
        &[hole(0, 203, HAZ_CODEI, word)],
    );
    match &ident_mutated {
        DifferentialVerdict::AstMutated {
            hole_id,
            var_id,
            rule_id,
            lang,
            witness_probe,
            ..
        } => {
            assert_eq!(*hole_id, 0);
            assert_eq!(*var_id, 203);
            assert_eq!(*rule_id, 10);
            assert_eq!(*lang, EmbeddedLang::JavaScript);
            assert_eq!(witness_probe, "return");
        }
        other => panic!(
            "expected AstMutated via keyword probe for [a-zA-Z0-9_] in unquoted JS, got {other:?}"
        ),
    }

    // Structural operators `(`, `)`, `;`, `+`, `,` individually mutate unquoted JS expression
    for op in *b"();+," {
        let cs = MapleCharSet128::digits().with_byte(op);
        let verdict = prove_differential_ast(
            EmbeddedLang::JavaScript,
            unquoted_tpl,
            &[hole(0, 203, HAZ_CODEI, cs)],
        );
        assert!(
            matches!(
                verdict,
                DifferentialVerdict::AstMutated {
                    lang: EmbeddedLang::JavaScript,
                    rule_id: 10,
                    ..
                }
            ),
            "expected AstMutated for '{}' in unquoted JS calc(), got {verdict:?}",
            op as char
        );
    }

    // 4. Malformed partial fragments or comment-only JS templates -> Inconclusive
    for bad in [
        "lookup(\"__MAPLE_H0__",
        "function ( __MAPLE_H0__",
        "// __MAPLE_H0__",
    ] {
        assert_eq!(
            prove_differential_ast(
                EmbeddedLang::JavaScript,
                bad,
                &[hole(0, 204, HAZ_CODEI, MapleCharSet128::ALL)],
            ),
            DifferentialVerdict::Inconclusive,
            "expected Inconclusive for malformed/comment JS template `{bad}`"
        );
    }

    // 5. `detect_and_prove_embedded_shape` remains strictly SQL/HTML/Bash ONLY (never auto-detects JS/Python)
    let code_hole = [hole(0, 205, HAZ_CODEI, MapleCharSet128::ALL)];
    assert_eq!(
        detect_and_prove_embedded_shape("calc(__MAPLE_H0__)", "calc()", &code_hole),
        None
    );
    assert_eq!(
        detect_and_prove_embedded_shape("lookup('__MAPLE_H0__')", "lookup('')", &code_hole),
        None
    );
}

#[test]
fn differential_sql_escape_safe_in_quoted_vs_bypass_in_unquoted() {
    let sql_quote_escape = MapleCharSet128::ALL.difference(MapleCharSet128::from_bytes(b"'\\\0"));

    // 1. Single-quoted SQL string literal -> AstInvariant!
    let quoted = prove_differential_ast(
        EmbeddedLang::Sql,
        "SELECT * FROM users WHERE name = '__MAPLE_H0__'",
        &[hole(0, 301, HAZ_SQLI, sql_quote_escape)],
    );
    assert!(
        matches!(
            quoted,
            DifferentialVerdict::AstInvariant {
                lang: EmbeddedLang::Sql,
                slots_checked: 1,
                ..
            }
        ),
        "expected AstInvariant for SQL quote escape inside single-quoted string, got {quoted:?}"
    );

    // 2. Unquoted WHERE numeric expression -> AstMutated (whitespace/semicolon/paren still breaks out)!
    let unquoted_where = prove_differential_ast(
        EmbeddedLang::Sql,
        "SELECT * FROM users WHERE id = __MAPLE_H0__",
        &[hole(0, 302, HAZ_SQLI, sql_quote_escape)],
    );
    assert!(
        matches!(
            unquoted_where,
            DifferentialVerdict::AstMutated {
                hole_id: 0,
                var_id: 302,
                rule_id: 1,
                lang: EmbeddedLang::Sql,
                ..
            }
        ),
        "expected AstMutated for SQL quote escape in unquoted WHERE clause, got {unquoted_where:?}"
    );

    // 3. Unquoted ORDER BY clause -> AstMutated!
    let unquoted_order = prove_differential_ast(
        EmbeddedLang::Sql,
        "SELECT * FROM users ORDER BY __MAPLE_H0__",
        &[hole(0, 303, HAZ_SQLI, sql_quote_escape)],
    );
    assert!(
        matches!(
            unquoted_order,
            DifferentialVerdict::AstMutated {
                hole_id: 0,
                var_id: 303,
                rule_id: 1,
                lang: EmbeddedLang::Sql,
                ..
            }
        ),
        "expected AstMutated for SQL quote escape in unquoted ORDER BY clause, got {unquoted_order:?}"
    );
}

#[test]
fn differential_php_code_eval_quoted_interpolated_unquoted_and_digits() {
    let word = MapleCharSet128::word();

    // 1. Single-quoted PHP string argument (tagless `php_only`, no `<?php` required):
    //    `lookup('__MAPLE_H0__');`
    let sq_tpl = "lookup('__MAPLE_H0__');";

    // Raw input -> AstMutated with `'` witness
    let sq_raw = prove_differential_ast(
        EmbeddedLang::Php,
        sq_tpl,
        &[hole(0, 401, HAZ_CODEI, MapleCharSet128::ALL)],
    );
    match &sq_raw {
        DifferentialVerdict::AstMutated {
            hole_id,
            var_id,
            rule_id,
            lang,
            witness_chars,
            ..
        } => {
            assert_eq!(*hole_id, 0);
            assert_eq!(*var_id, 401);
            assert_eq!(*rule_id, 10);
            assert_eq!(*lang, EmbeddedLang::Php);
            assert!(
                witness_chars.contains_byte(b'\''),
                "expected single-quote witness for raw PHP string, got {sq_raw:?}"
            );
        }
        other => panic!("expected AstMutated for raw PHP single-quoted eval, got {other:?}"),
    }

    // Properly escaped / `[a-zA-Z0-9_]` -> AstInvariant (even `$` / `{` / `}` stay literal in `'...'`)
    let sq_safe = prove_differential_ast(
        EmbeddedLang::Php,
        sq_tpl,
        &[hole(
            0,
            401,
            HAZ_CODEI,
            word.union(MapleCharSet128::from_bytes(b"${}")),
        )],
    );
    assert!(
        matches!(
            sq_safe,
            DifferentialVerdict::AstInvariant {
                lang: EmbeddedLang::Php,
                slots_checked: 1,
                ..
            }
        ),
        "expected AstInvariant for word+`$`/`{{}}` inside PHP single-quoted string, got {sq_safe:?}"
    );

    // Backslash surviving inside `'...'` -> AstMutated (trailing `\` escapes closing quote)
    let sq_bs = prove_differential_ast(
        EmbeddedLang::Php,
        sq_tpl,
        &[hole(0, 401, HAZ_CODEI, word.with_byte(b'\\'))],
    );
    match &sq_bs {
        DifferentialVerdict::AstMutated {
            lang: EmbeddedLang::Php,
            rule_id: 10,
            witness_chars,
            ..
        } => assert!(
            witness_chars.contains_byte(b'\\'),
            "expected backslash witness in PHP single-quoted string, got {sq_bs:?}"
        ),
        other => panic!("expected AstMutated for `\\` in PHP single-quoted string, got {other:?}"),
    }

    // Properly quote+backslash escaped (`ALL - {'\'', '\\'}`) in PHP `'...'` -> AstInvariant
    let php_sq_escaped = MapleCharSet128::ALL.difference(MapleCharSet128::from_bytes(b"'\\"));
    assert!(
        matches!(
            prove_differential_ast(
                EmbeddedLang::Php,
                sq_tpl,
                &[hole(0, 401, HAZ_CODEI, php_sq_escaped)],
            ),
            DifferentialVerdict::AstInvariant {
                lang: EmbeddedLang::Php,
                slots_checked: 1,
                ..
            }
        ),
        "expected AstInvariant for quote+backslash-escaped PHP single-quoted string"
    );

    // 2. Double-quoted PHP string: `lookup("__MAPLE_H0__");`
    let dq_tpl = r#"lookup("__MAPLE_H0__");"#;

    // `{$}` surviving inside PHP `"..."` -> AstMutated with `{$maplep}` interpolation witness!
    let interp_cs = word.union(MapleCharSet128::from_bytes(b"{$}"));
    let dq_interp = prove_differential_ast(
        EmbeddedLang::Php,
        dq_tpl,
        &[hole(0, 402, HAZ_CODEI, interp_cs)],
    );
    match &dq_interp {
        DifferentialVerdict::AstMutated {
            hole_id,
            var_id,
            rule_id,
            lang,
            witness_probe,
            witness_chars,
            ..
        } => {
            assert_eq!(*hole_id, 0);
            assert_eq!(*var_id, 402);
            assert_eq!(*rule_id, 10);
            assert_eq!(*lang, EmbeddedLang::Php);
            assert_eq!(witness_probe, "{$maplep}");
            assert_eq!(*witness_chars, MapleCharSet128::from_bytes(b"{$}"));
        }
        other => panic!(
            "expected AstMutated with `{{$maplep}}` witness in PHP double-quoted string, got {other:?}"
        ),
    }

    // `[a-zA-Z0-9_]` in double-quoted PHP string -> AstInvariant
    let dq_safe =
        prove_differential_ast(EmbeddedLang::Php, dq_tpl, &[hole(0, 402, HAZ_CODEI, word)]);
    assert!(
        matches!(
            dq_safe,
            DifferentialVerdict::AstInvariant {
                lang: EmbeddedLang::Php,
                slots_checked: 1,
                ..
            }
        ),
        "expected AstInvariant for [a-zA-Z0-9_] in PHP double-quoted string, got {dq_safe:?}"
    );

    // Bare `$` alone in PHP `"..."` triggers `$var` interpolation -> AstMutated
    assert!(matches!(
        prove_differential_ast(
            EmbeddedLang::Php,
            dq_tpl,
            &[hole(0, 402, HAZ_CODEI, word.with_byte(b'$'))],
        ),
        DifferentialVerdict::AstMutated {
            lang: EmbeddedLang::Php,
            rule_id: 10,
            ..
        }
    ));

    // 3. Unquoted PHP expression: `calc(__MAPLE_H0__);`
    let unquoted_tpl = "calc(__MAPLE_H0__);";

    // `[0-9]` -> AstInvariant
    let digits_safe = prove_differential_ast(
        EmbeddedLang::Php,
        unquoted_tpl,
        &[hole(0, 403, HAZ_CODEI, MapleCharSet128::digits())],
    );
    assert!(
        matches!(
            digits_safe,
            DifferentialVerdict::AstInvariant {
                lang: EmbeddedLang::Php,
                slots_checked: 1,
                ..
            }
        ),
        "expected AstInvariant for [0-9] in unquoted PHP calc(), got {digits_safe:?}"
    );

    // `[a-zA-Z0-9_]` -> AstMutated (keyword probe `return` mutates unquoted PHP expression!)
    let ident_mutated = prove_differential_ast(
        EmbeddedLang::Php,
        unquoted_tpl,
        &[hole(0, 403, HAZ_CODEI, word)],
    );
    match &ident_mutated {
        DifferentialVerdict::AstMutated {
            hole_id,
            var_id,
            rule_id,
            lang,
            witness_probe,
            ..
        } => {
            assert_eq!(*hole_id, 0);
            assert_eq!(*var_id, 403);
            assert_eq!(*rule_id, 10);
            assert_eq!(*lang, EmbeddedLang::Php);
            assert_eq!(witness_probe, "return");
        }
        other => panic!(
            "expected AstMutated via keyword probe for [a-zA-Z0-9_] in unquoted PHP, got {other:?}"
        ),
    }

    // Structural operators `(`, `)`, `;`, `+`, `,` individually mutate unquoted PHP expression
    for op in *b"();+," {
        let cs = MapleCharSet128::digits().with_byte(op);
        let verdict = prove_differential_ast(
            EmbeddedLang::Php,
            unquoted_tpl,
            &[hole(0, 403, HAZ_CODEI, cs)],
        );
        assert!(
            matches!(
                verdict,
                DifferentialVerdict::AstMutated {
                    lang: EmbeddedLang::Php,
                    rule_id: 10,
                    ..
                }
            ),
            "expected AstMutated for '{}' in unquoted PHP calc(), got {verdict:?}",
            op as char
        );
    }

    // 3b. Bare PHP statement `__MAPLE_H0__;`: word -> AstMutated, digits -> AstInvariant
    assert!(matches!(
        prove_differential_ast(
            EmbeddedLang::Php,
            "__MAPLE_H0__;",
            &[hole(0, 406, HAZ_CODEI, word)],
        ),
        DifferentialVerdict::AstMutated {
            lang: EmbeddedLang::Php,
            rule_id: 10,
            ..
        }
    ));
    assert!(matches!(
        prove_differential_ast(
            EmbeddedLang::Php,
            "__MAPLE_H0__;",
            &[hole(0, 406, HAZ_CODEI, MapleCharSet128::digits())],
        ),
        DifferentialVerdict::AstInvariant {
            lang: EmbeddedLang::Php,
            slots_checked: 1,
            ..
        }
    ));

    // 4. Malformed / comment-only PHP templates -> Inconclusive
    for bad in [
        "lookup('__MAPLE_H0__",
        "function ( __MAPLE_H0__",
        "// __MAPLE_H0__",
    ] {
        assert_eq!(
            prove_differential_ast(
                EmbeddedLang::Php,
                bad,
                &[hole(0, 404, HAZ_CODEI, MapleCharSet128::ALL)],
            ),
            DifferentialVerdict::Inconclusive,
            "expected Inconclusive for malformed/comment PHP template `{bad}`"
        );
    }

    // 5. Zero-catalog `detect_and_prove_embedded_shape` never auto-detects PHP
    let code_hole = [hole(0, 405, HAZ_CODEI, MapleCharSet128::ALL)];
    assert_eq!(
        detect_and_prove_embedded_shape(
            "$x = lookup('__MAPLE_H0__');",
            "$x = lookup('');",
            &code_hole
        ),
        None
    );
}

#[test]
fn differential_ruby_code_eval_quoted_interpolated_unquoted_and_digits() {
    let word = MapleCharSet128::word();

    // 1. Single-quoted Ruby string argument: `lookup('__MAPLE_H0__')`
    let sq_tpl = "lookup('__MAPLE_H0__')";

    // Raw input -> AstMutated with `'` witness
    let sq_raw = prove_differential_ast(
        EmbeddedLang::Ruby,
        sq_tpl,
        &[hole(0, 501, HAZ_CODEI, MapleCharSet128::ALL)],
    );
    match &sq_raw {
        DifferentialVerdict::AstMutated {
            hole_id,
            var_id,
            rule_id,
            lang,
            witness_chars,
            ..
        } => {
            assert_eq!(*hole_id, 0);
            assert_eq!(*var_id, 501);
            assert_eq!(*rule_id, 10);
            assert_eq!(*lang, EmbeddedLang::Ruby);
            assert!(
                witness_chars.contains_byte(b'\''),
                "expected single-quote witness for raw Ruby string, got {sq_raw:?}"
            );
        }
        other => panic!("expected AstMutated for raw Ruby single-quoted eval, got {other:?}"),
    }

    // `[a-zA-Z0-9_]` + `#{}` inside single-quoted Ruby string -> AstInvariant (no interpolation in `'...'`)
    let sq_safe = prove_differential_ast(
        EmbeddedLang::Ruby,
        sq_tpl,
        &[hole(
            0,
            501,
            HAZ_CODEI,
            word.union(MapleCharSet128::from_bytes(b"#{}")),
        )],
    );
    assert!(
        matches!(
            sq_safe,
            DifferentialVerdict::AstInvariant {
                lang: EmbeddedLang::Ruby,
                slots_checked: 1,
                ..
            }
        ),
        "expected AstInvariant for word+`#{{}}` inside Ruby single-quoted string, got {sq_safe:?}"
    );

    // Backslash surviving inside `'...'` -> AstMutated
    let sq_bs = prove_differential_ast(
        EmbeddedLang::Ruby,
        sq_tpl,
        &[hole(0, 501, HAZ_CODEI, word.with_byte(b'\\'))],
    );
    match &sq_bs {
        DifferentialVerdict::AstMutated {
            lang: EmbeddedLang::Ruby,
            rule_id: 10,
            witness_chars,
            ..
        } => assert!(
            witness_chars.contains_byte(b'\\'),
            "expected backslash witness in Ruby single-quoted string, got {sq_bs:?}"
        ),
        other => panic!("expected AstMutated for `\\` in Ruby single-quoted string, got {other:?}"),
    }

    // Properly quote+backslash escaped (`ALL - {'\'', '\\'}`) in Ruby `'...'` -> AstInvariant
    let ruby_sq_escaped = MapleCharSet128::ALL.difference(MapleCharSet128::from_bytes(b"'\\"));
    assert!(
        matches!(
            prove_differential_ast(
                EmbeddedLang::Ruby,
                sq_tpl,
                &[hole(0, 501, HAZ_CODEI, ruby_sq_escaped)],
            ),
            DifferentialVerdict::AstInvariant {
                lang: EmbeddedLang::Ruby,
                slots_checked: 1,
                ..
            }
        ),
        "expected AstInvariant for quote+backslash-escaped Ruby single-quoted string"
    );

    // 2. Double-quoted Ruby string: `lookup("__MAPLE_H0__")`
    let dq_tpl = r#"lookup("__MAPLE_H0__")"#;

    // `#{}` surviving inside Ruby `"..."` -> AstMutated with `#{maplep}` interpolation witness!
    let interp_cs = word.union(MapleCharSet128::from_bytes(b"#{}"));
    let dq_interp = prove_differential_ast(
        EmbeddedLang::Ruby,
        dq_tpl,
        &[hole(0, 502, HAZ_CODEI, interp_cs)],
    );
    match &dq_interp {
        DifferentialVerdict::AstMutated {
            hole_id,
            var_id,
            rule_id,
            lang,
            witness_probe,
            witness_chars,
            ..
        } => {
            assert_eq!(*hole_id, 0);
            assert_eq!(*var_id, 502);
            assert_eq!(*rule_id, 10);
            assert_eq!(*lang, EmbeddedLang::Ruby);
            assert_eq!(witness_probe, "#{maplep}");
            assert_eq!(*witness_chars, MapleCharSet128::from_bytes(b"#{}"));
        }
        other => panic!(
            "expected AstMutated with `#{{maplep}}` witness in Ruby double-quoted string, got {other:?}"
        ),
    }

    // `[a-zA-Z0-9_]` in double-quoted Ruby string -> AstInvariant
    let dq_safe =
        prove_differential_ast(EmbeddedLang::Ruby, dq_tpl, &[hole(0, 502, HAZ_CODEI, word)]);
    assert!(
        matches!(
            dq_safe,
            DifferentialVerdict::AstInvariant {
                lang: EmbeddedLang::Ruby,
                slots_checked: 1,
                ..
            }
        ),
        "expected AstInvariant for [a-zA-Z0-9_] in Ruby double-quoted string, got {dq_safe:?}"
    );

    // 3. Unquoted Ruby expression: `calc(__MAPLE_H0__)`
    let unquoted_tpl = "calc(__MAPLE_H0__)";

    // `[0-9]` -> AstInvariant
    let digits_safe = prove_differential_ast(
        EmbeddedLang::Ruby,
        unquoted_tpl,
        &[hole(0, 503, HAZ_CODEI, MapleCharSet128::digits())],
    );
    assert!(
        matches!(
            digits_safe,
            DifferentialVerdict::AstInvariant {
                lang: EmbeddedLang::Ruby,
                slots_checked: 1,
                ..
            }
        ),
        "expected AstInvariant for [0-9] in unquoted Ruby calc(), got {digits_safe:?}"
    );

    // `[a-zA-Z0-9_]` -> AstMutated (keyword probe `return` or `end` mutates unquoted Ruby!)
    let ident_mutated = prove_differential_ast(
        EmbeddedLang::Ruby,
        unquoted_tpl,
        &[hole(0, 503, HAZ_CODEI, word)],
    );
    match &ident_mutated {
        DifferentialVerdict::AstMutated {
            hole_id,
            var_id,
            rule_id,
            lang,
            witness_probe,
            ..
        } => {
            assert_eq!(*hole_id, 0);
            assert_eq!(*var_id, 503);
            assert_eq!(*rule_id, 10);
            assert_eq!(*lang, EmbeddedLang::Ruby);
            assert!(
                matches!(witness_probe.as_str(), "return" | "end"),
                "expected Ruby keyword probe, got {witness_probe:?}"
            );
        }
        other => panic!(
            "expected AstMutated via keyword probe for [a-zA-Z0-9_] in unquoted Ruby, got {other:?}"
        ),
    }

    // Structural operators `(`, `)`, `;`, `+`, `,` individually mutate unquoted Ruby expression
    for op in *b"();+," {
        let cs = MapleCharSet128::digits().with_byte(op);
        let verdict = prove_differential_ast(
            EmbeddedLang::Ruby,
            unquoted_tpl,
            &[hole(0, 503, HAZ_CODEI, cs)],
        );
        assert!(
            matches!(
                verdict,
                DifferentialVerdict::AstMutated {
                    lang: EmbeddedLang::Ruby,
                    rule_id: 10,
                    ..
                }
            ),
            "expected AstMutated for '{}' in unquoted Ruby calc(), got {verdict:?}",
            op as char
        );
    }

    // 3b. Bare Ruby expression `__MAPLE_H0__`: word -> AstMutated, digits -> AstInvariant
    assert!(matches!(
        prove_differential_ast(
            EmbeddedLang::Ruby,
            "__MAPLE_H0__",
            &[hole(0, 506, HAZ_CODEI, word)],
        ),
        DifferentialVerdict::AstMutated {
            lang: EmbeddedLang::Ruby,
            rule_id: 10,
            ..
        }
    ));
    assert!(matches!(
        prove_differential_ast(
            EmbeddedLang::Ruby,
            "__MAPLE_H0__",
            &[hole(0, 506, HAZ_CODEI, MapleCharSet128::digits())],
        ),
        DifferentialVerdict::AstInvariant {
            lang: EmbeddedLang::Ruby,
            slots_checked: 1,
            ..
        }
    ));

    // 4. Malformed / comment-only Ruby templates -> Inconclusive
    for bad in [
        "lookup('__MAPLE_H0__",
        "def f( __MAPLE_H0__",
        "# __MAPLE_H0__",
    ] {
        assert_eq!(
            prove_differential_ast(
                EmbeddedLang::Ruby,
                bad,
                &[hole(0, 504, HAZ_CODEI, MapleCharSet128::ALL)],
            ),
            DifferentialVerdict::Inconclusive,
            "expected Inconclusive for malformed/comment Ruby template `{bad}`"
        );
    }

    // 5. Zero-catalog `detect_and_prove_embedded_shape` never auto-detects Ruby
    let code_hole = [hole(0, 505, HAZ_CODEI, MapleCharSet128::ALL)];
    assert_eq!(
        detect_and_prove_embedded_shape(
            "puts lookup('__MAPLE_H0__')",
            "puts lookup('')",
            &code_hole
        ),
        None
    );
}

#[test]
fn path_containment_prover_algebraic_cases() {
    let alnum = MapleCharSet128::alnum();
    let basename_with_dots = MapleCharSet128::word().with_byte(b'.').with_byte(b'-');

    // 1. Safe: `"/uploads/file_" + alnum + ".pdf"` -> PathInvariant
    assert!(matches!(
        prove_path_containment(
            "/uploads/file___MAPLE_H0__.pdf",
            &[hole(0, 601, HAZ_PATH, alnum)],
        ),
        PathVerdict::PathInvariant { .. }
    ));

    // 2. Safe: `"/uploads/" + basename_with_dots + ".pdf"` -> PathInvariant
    //    Even though `.` survives, literal `.pdf` contains non-dot chars (`p`, `d`, `f`),
    //    so the segment can NEVER equal bare `..`!
    assert!(matches!(
        prove_path_containment(
            "/uploads/__MAPLE_H0__.pdf",
            &[hole(0, 602, HAZ_PATH, basename_with_dots)],
        ),
        PathVerdict::PathInvariant { .. }
    ));

    // 3. Safe: `"/uploads/" + alnum` (no `/`, `\`, `\0`, `.`) -> PathInvariant
    assert!(matches!(
        prove_path_containment("/uploads/__MAPLE_H0__", &[hole(0, 603, HAZ_PATH, alnum)]),
        PathVerdict::PathInvariant { .. }
    ));

    // 4. Escapable: `"/uploads/" + basename_with_dots` (entire segment, `.` survives -> `..`)
    assert_eq!(
        prove_path_containment(
            "/uploads/__MAPLE_H0__",
            &[hole(0, 604, HAZ_PATH, basename_with_dots)],
        ),
        PathVerdict::PathEscapable {
            var_id: 604,
            witness_chars: vec!['.'],
            detail: "path segment allows '..' parent traversal".to_string(),
        }
    );

    // 5. Escapable: `"/uploads/" + basename_with_dots + "/profile.json"` (middle segment allows `..`)
    assert_eq!(
        prove_path_containment(
            "/uploads/__MAPLE_H0__/profile.json",
            &[hole(0, 605, HAZ_PATH, basename_with_dots)],
        ),
        PathVerdict::PathEscapable {
            var_id: 605,
            witness_chars: vec!['.'],
            detail: "path segment allows '..' parent traversal".to_string(),
        }
    );

    // 6. Escapable: `"/uploads/" + raw` (`/` & `\` & `\0` survive)
    match prove_path_containment(
        "/uploads/__MAPLE_H0__",
        &[hole(0, 606, HAZ_PATH, MapleCharSet128::ALL)],
    ) {
        PathVerdict::PathEscapable {
            var_id,
            witness_chars,
            ..
        } => {
            assert_eq!(var_id, 606);
            assert!(witness_chars.contains(&'/'));
            assert!(witness_chars.contains(&'\\'));
            assert!(witness_chars.contains(&'\0'));
        }
        other => panic!("expected PathEscapable for raw path hole, got {other:?}"),
    }

    // 7. Escapable: only `/` survives in `"/uploads/file___MAPLE_H0__.pdf"`
    match prove_path_containment(
        "/uploads/file___MAPLE_H0__.pdf",
        &[hole(0, 607, HAZ_PATH, alnum.with_byte(b'/'))],
    ) {
        PathVerdict::PathEscapable {
            var_id,
            witness_chars,
            ..
        } => {
            assert_eq!(var_id, 607);
            assert_eq!(witness_chars, vec!['/']);
        }
        other => panic!("expected PathEscapable for `/` witness, got {other:?}"),
    }

    // 8. Unprefixed hole:
    //    - raw -> PathEscapable (`/` / `\` / `\0`)
    //    - `:` or `.` at index 0 -> PathEscapable (Win32 drive letter `C:` or relative `..`)
    //    - alnum-only at index 0 -> Inconclusive (can open arbitrary file in CWD)
    assert!(matches!(
        prove_path_containment(
            "__MAPLE_H0__",
            &[hole(0, 608, HAZ_PATH, MapleCharSet128::ALL)],
        ),
        PathVerdict::PathEscapable { var_id: 608, .. }
    ));
    assert_eq!(
        prove_path_containment(
            "__MAPLE_H0__",
            &[hole(0, 609, HAZ_PATH, alnum.with_byte(b':'))],
        ),
        PathVerdict::PathEscapable {
            var_id: 609,
            witness_chars: vec![':'],
            detail: "unprefixed path hole allows drive letter or relative traversal".to_string(),
        }
    );
    assert_eq!(
        prove_path_containment("__MAPLE_H0__", &[hole(0, 610, HAZ_PATH, alnum)]),
        PathVerdict::Inconclusive
    );

    // 9. Already sanitized (`HAZ_PATH` cleared) -> PathInvariant
    assert!(matches!(
        prove_path_containment(
            "/uploads/__MAPLE_H0__",
            &[hole(0, 611, HAZ_XSS, MapleCharSet128::ALL)],
        ),
        PathVerdict::PathInvariant { .. }
    ));

    // 10. Empty holes / no placeholder / empty charset -> Inconclusive
    assert_eq!(
        prove_path_containment("/uploads/__MAPLE_H0__", &[]),
        PathVerdict::Inconclusive
    );
    assert_eq!(
        prove_path_containment("/uploads/static.txt", &[hole(0, 612, HAZ_PATH, alnum)]),
        PathVerdict::Inconclusive
    );
    assert_eq!(
        prove_path_containment(
            "/uploads/__MAPLE_H0__",
            &[hole(0, 613, HAZ_PATH, MapleCharSet128::EMPTY)],
        ),
        PathVerdict::Inconclusive
    );

    // 11. Multi-hole, Win32 backslash prefix, and dot-prefixed segment cases
    assert!(matches!(
        prove_path_containment(
            "/uploads/__MAPLE_H0__/__MAPLE_H1__.pdf",
            &[
                hole(0, 614, HAZ_PATH, alnum),
                hole(1, 615, HAZ_PATH, basename_with_dots),
            ],
        ),
        PathVerdict::PathInvariant { .. }
    ));
    assert_eq!(
        prove_path_containment(
            "/uploads/__MAPLE_H0__/__MAPLE_H1__",
            &[
                hole(0, 614, HAZ_PATH, alnum),
                hole(1, 615, HAZ_PATH, basename_with_dots),
            ],
        ),
        PathVerdict::PathEscapable {
            var_id: 615,
            witness_chars: vec!['.'],
            detail: "path segment allows '..' parent traversal".to_string(),
        }
    );
    assert!(matches!(
        prove_path_containment(r"C:\uploads\__MAPLE_H0__", &[hole(0, 616, HAZ_PATH, alnum)],),
        PathVerdict::PathInvariant { .. }
    ));
    assert_eq!(
        prove_path_containment(
            "/uploads/.__MAPLE_H0__",
            &[hole(0, 617, HAZ_PATH, basename_with_dots)],
        ),
        PathVerdict::PathEscapable {
            var_id: 617,
            witness_chars: vec!['.'],
            detail: "path segment allows '..' parent traversal".to_string(),
        }
    );
}

#[test]
fn url_origin_invariance_prover_ssrf_and_redirect_cases() {
    let raw = MapleCharSet128::ALL;
    let urlenc = MapleCharSet128::urlencoded_alphabet();
    let alnum = MapleCharSet128::alnum();

    // --- SSRF (rule_id = 5) ---
    // 1. Static scheme + authority + `/`, hole in path/query -> OriginInvariant
    assert!(matches!(
        prove_url_origin_invariance(
            "https://api.internal/v1/__MAPLE_H0__",
            &[hole(0, 701, HAZ_SSRF, raw)],
            5,
        ),
        UrlVerdict::OriginInvariant { .. }
    ));
    assert!(matches!(
        prove_url_origin_invariance(
            "https://api.internal?id=__MAPLE_H0__",
            &[hole(0, 702, HAZ_SSRF, raw)],
            5,
        ),
        UrlVerdict::OriginInvariant { .. }
    ));

    // 2. Hole in host (`https://__MAPLE_H0__/v1`) -> OriginMutable
    match prove_url_origin_invariance("https://__MAPLE_H0__/v1", &[hole(0, 703, HAZ_SSRF, raw)], 5)
    {
        UrlVerdict::OriginMutable {
            var_id,
            witness_chars,
            ..
        } => {
            assert_eq!(var_id, 703);
            assert!(witness_chars.contains(&'@'));
            assert!(witness_chars.contains(&'.'));
        }
        other => panic!("expected OriginMutable for SSRF host hole, got {other:?}"),
    }

    // 3. Hole directly appended to host without `/` (`https://api.internal__MAPLE_H0__`) -> OriginMutable
    match prove_url_origin_invariance(
        "https://api.internal__MAPLE_H0__",
        &[hole(0, 704, HAZ_SSRF, raw)],
        5,
    ) {
        UrlVerdict::OriginMutable {
            var_id,
            witness_chars,
            ..
        } => {
            assert_eq!(var_id, 704);
            assert!(witness_chars.contains(&'@'));
            assert!(witness_chars.contains(&'.'));
            assert!(witness_chars.contains(&':'));
        }
        other => panic!("expected OriginMutable for SSRF suffix on host, got {other:?}"),
    }

    // 4. Subdomain hole (`https://api.__MAPLE_H0__.com/v1`) and userinfo hole -> OriginMutable
    assert!(matches!(
        prove_url_origin_invariance(
            "https://api.__MAPLE_H0__.com/v1",
            &[hole(0, 705, HAZ_SSRF, alnum)],
            5,
        ),
        UrlVerdict::OriginMutable { var_id: 705, .. }
    ));
    assert!(matches!(
        prove_url_origin_invariance(
            "https://user:__MAPLE_H0__@api.internal/v1",
            &[hole(0, 706, HAZ_SSRF, raw)],
            5,
        ),
        UrlVerdict::OriginMutable { var_id: 706, .. }
    ));

    // 5. Relative path for SSRF -> Inconclusive (base origin unknown)
    assert_eq!(
        prove_url_origin_invariance("/users/__MAPLE_H0__", &[hole(0, 707, HAZ_SSRF, raw)], 5,),
        UrlVerdict::Inconclusive
    );

    // 6. Unprefixed hole for SSRF -> OriginMutable
    assert!(matches!(
        prove_url_origin_invariance("__MAPLE_H0__", &[hole(0, 708, HAZ_SSRF, raw)], 5),
        UrlVerdict::OriginMutable { var_id: 708, .. }
    ));

    // --- Open Redirect (rule_id = 11) ---
    // 7. Full URL locked to fixed origin -> OriginInvariant
    assert!(matches!(
        prove_url_origin_invariance(
            "https://app.example.com/dashboard?next=__MAPLE_H0__",
            &[hole(0, 710, HAZ_REDIRECT, raw)],
            11,
        ),
        UrlVerdict::OriginInvariant { .. }
    ));

    // 8. Relative path with static leading segment (`"/users/" + raw`, `"/dashboard?next=" + raw`) -> OriginInvariant
    assert!(matches!(
        prove_url_origin_invariance(
            "/users/__MAPLE_H0__",
            &[hole(0, 711, HAZ_REDIRECT, raw)],
            11,
        ),
        UrlVerdict::OriginInvariant { .. }
    ));
    assert!(matches!(
        prove_url_origin_invariance(
            "/dashboard?next=__MAPLE_H0__",
            &[hole(0, 712, HAZ_REDIRECT, raw)],
            11,
        ),
        UrlVerdict::OriginInvariant { .. }
    ));

    // 9. Leading `/` immediately followed by raw hole (`"/" + raw`) -> OriginMutable on `/` & `\`
    match prove_url_origin_invariance("/__MAPLE_H0__", &[hole(0, 713, HAZ_REDIRECT, raw)], 11) {
        UrlVerdict::OriginMutable {
            var_id,
            witness_chars,
            ..
        } => {
            assert_eq!(var_id, 713);
            assert_eq!(witness_chars, vec!['/', '\\']);
        }
        other => panic!("expected OriginMutable for `/__MAPLE_H0__` raw redirect, got {other:?}"),
    }

    // 10. Leading `/` immediately followed by hole retaining only `\` -> OriginMutable on `\`
    match prove_url_origin_invariance(
        "/__MAPLE_H0__",
        &[hole(0, 714, HAZ_REDIRECT, alnum.with_byte(b'\\'))],
        11,
    ) {
        UrlVerdict::OriginMutable {
            var_id,
            witness_chars,
            ..
        } => {
            assert_eq!(var_id, 714);
            assert_eq!(witness_chars, vec!['\\']);
        }
        other => panic!("expected OriginMutable for backslash bypass in redirect, got {other:?}"),
    }

    // 11. Leading `/` immediately followed by `urlencode(raw)` (strips both `/` and `\`) -> OriginInvariant
    assert!(matches!(
        prove_url_origin_invariance("/__MAPLE_H0__", &[hole(0, 715, HAZ_REDIRECT, urlenc)], 11,),
        UrlVerdict::OriginInvariant { .. }
    ));

    // 12. Protocol-relative `//__MAPLE_H0__` and unprefixed `__MAPLE_H0__` -> OriginMutable
    assert!(matches!(
        prove_url_origin_invariance(
            "//__MAPLE_H0__/login",
            &[hole(0, 716, HAZ_REDIRECT, raw)],
            11,
        ),
        UrlVerdict::OriginMutable { var_id: 716, .. }
    ));
    assert!(matches!(
        prove_url_origin_invariance("__MAPLE_H0__", &[hole(0, 717, HAZ_REDIRECT, raw)], 11),
        UrlVerdict::OriginMutable { var_id: 717, .. }
    ));

    // 13. Empty holes / empty charset / unsupported rule_id -> Inconclusive
    assert_eq!(
        prove_url_origin_invariance("https://api.internal/__MAPLE_H0__", &[], 5),
        UrlVerdict::Inconclusive
    );
    assert_eq!(
        prove_url_origin_invariance(
            "__MAPLE_H0__",
            &[hole(0, 718, HAZ_REDIRECT, MapleCharSet128::EMPTY)],
            11,
        ),
        UrlVerdict::Inconclusive
    );
    assert_eq!(
        prove_url_origin_invariance(
            "https://api.internal/__MAPLE_H0__",
            &[hole(0, 719, HAZ_SSRF, raw)],
            1,
        ),
        UrlVerdict::Inconclusive
    );

    // 14. Case-insensitive scheme, fixed host:port, multi-hole path/query, and dynamic port
    assert!(matches!(
        prove_url_origin_invariance(
            "HTTPS://API.INTERNAL:8443/v1/__MAPLE_H0__?q=__MAPLE_H1__",
            &[hole(0, 720, HAZ_SSRF, raw), hole(1, 721, HAZ_SSRF, raw),],
            5,
        ),
        UrlVerdict::OriginInvariant { .. }
    ));
    assert!(matches!(
        prove_url_origin_invariance(
            "https://api.internal:__MAPLE_H0__/v1",
            &[hole(0, 722, HAZ_SSRF, MapleCharSet128::digits())],
            5,
        ),
        UrlVerdict::OriginMutable { var_id: 722, .. }
    ));
    assert!(matches!(
        prove_url_origin_invariance("https://__MAPLE_H0__/v1", &[hole(0, 723, HAZ_XSS, raw)], 5,),
        UrlVerdict::OriginInvariant { .. }
    ));
}

#[test]
fn wave14_sql_dialect_lexical_fallback_and_probe_alphabet_soundness() {
    use maple_abi::{HAZ_CMDI, HAZ_SQLI};
    let h = |hole_id: u8, var_id: u16, taint_mask: u64, charset: MapleCharSet128| HoleConstraint {
        hole_id,
        var_id,
        taint_mask,
        charset,
        trailing_only_nl: false,
    };

    // 1. Dialect-extended SQL (MS Access `&` concat) with `after_sql_escape()`:
    //    unquoted WHERE slot MUST still prove AstMutated!
    let dialect_unquoted = "SELECT Trim(a.FirstName) & ' ' & Trim(a.LastName) FROM Employees AS a WHERE a.supervisor=__MAPLE_H0__";
    assert!(
        matches!(
            prove_differential_ast(
                EmbeddedLang::Sql,
                dialect_unquoted,
                &[h(0, 1, HAZ_SQLI, MapleCharSet128::after_sql_escape())],
            ),
            DifferentialVerdict::AstMutated { .. }
        ),
        "dialect SQL unquoted hole with after_sql_escape MUST fire AstMutated"
    );

    // 2. Quoted SQL with `after_sql_escape()` -> AstInvariant; with `html_escape` (leaves `\`) -> AstMutated!
    let quoted_tpl = "SELECT * FROM '__MAPLE_H0__'";
    assert!(
        matches!(
            prove_differential_ast(
                EmbeddedLang::Sql,
                quoted_tpl,
                &[h(0, 2, HAZ_SQLI, MapleCharSet128::after_sql_escape())],
            ),
            DifferentialVerdict::AstInvariant { .. }
        ),
        "quoted SQL hole with after_sql_escape MUST prove AstInvariant"
    );
    assert!(
        matches!(
            prove_differential_ast(
                EmbeddedLang::Sql,
                quoted_tpl,
                &[h(0, 3, HAZ_SQLI, MapleCharSet128::after_html_escape())],
            ),
            DifferentialVerdict::AstMutated { .. }
        ),
        "quoted SQL hole with after_html_escape (backslash survives!) MUST fire AstMutated"
    );

    // 3. Probe Alphabet Soundness: `digits() ∪ {'\n'}` (PCRE `/^[0-9]*$/` without `/D`)
    //    is AST-invariant in unquoted SQL (no letters/operators/quotes!), while STILL AstMutated
    //    in unquoted Bash (trailing `\n` splits command line!).
    let digits_nl = MapleCharSet128::digits().with_byte(b'\n');
    assert!(
        matches!(
            prove_differential_ast(
                EmbeddedLang::Sql,
                "SELECT * FROM users WHERE id = __MAPLE_H0__",
                &[h(0, 4, HAZ_SQLI, digits_nl)],
            ),
            DifferentialVerdict::AstInvariant { .. }
        ),
        "digits + trailing newline in unquoted SQL MUST prove AstInvariant"
    );
    assert!(
        matches!(
            prove_differential_ast(
                EmbeddedLang::Bash,
                "ls __MAPLE_H0__ /tmp",
                &[h(0, 5, HAZ_CMDI, digits_nl)],
            ),
            DifferentialVerdict::AstMutated { .. }
        ),
        "digits + trailing newline in unquoted Bash MUST STILL fire AstMutated"
    );

    // 4. Signed integer `^-?[0-9]+$` in non-ANSI `PREPARE ... AS SELECT ... WHERE id = __MAPLE_H0__`
    //    must prove safe under SQL lexical quote fallback (no false positive on bare `-`!).
    let signed_int = MapleCharSet128::digits().with_byte(b'-');
    assert!(
        matches!(
            prove_differential_ast(
                EmbeddedLang::Sql,
                "PREPARE user_lookup AS SELECT * FROM users WHERE id = __MAPLE_H0__; EXECUTE user_lookup;",
                &[h(0, 6, HAZ_SQLI, signed_int)],
            ),
            DifferentialVerdict::AstInvariant { .. }
        ),
        "signed integer charset in PREPARE/EXECUTE SQL must prove AstInvariant"
    );

    // 5. Red-Team Pass 2 Bypass #4: SQL comment breakout (`-- __MAPLE_H0__` with `\n` and
    //    `/* __MAPLE_H0__ */` with `*/`) and unquoted `|`, `&`, `/` under lexical fallback MUST fire!
    let line_comment_dialect = "PREPARE q AS SELECT * FROM users -- __MAPLE_H0__\n; EXECUTE q;";
    assert!(
        matches!(
            prove_differential_ast(
                EmbeddedLang::Sql,
                line_comment_dialect,
                &[h(0, 7, HAZ_SQLI, MapleCharSet128::alnum().with_byte(b'\n'))],
            ),
            DifferentialVerdict::AstMutated { .. }
        ),
        "newline inside `-- __MAPLE_H0__` SQL comment MUST fire AstMutated"
    );
    let block_comment_dialect = "PREPARE q AS SELECT /* __MAPLE_H0__ */ * FROM users; EXECUTE q;";
    assert!(
        matches!(
            prove_differential_ast(
                EmbeddedLang::Sql,
                block_comment_dialect,
                &[h(
                    0,
                    8,
                    HAZ_SQLI,
                    MapleCharSet128::alnum().union(MapleCharSet128::from_bytes(b"*/"))
                )],
            ),
            DifferentialVerdict::AstMutated { .. }
        ),
        "`*/` inside `/* __MAPLE_H0__ */` SQL block comment MUST fire AstMutated"
    );
    assert!(
        matches!(
            prove_differential_ast(
                EmbeddedLang::Sql,
                "PREPARE q AS SELECT * FROM users WHERE flags = __MAPLE_H0__; EXECUTE q;",
                &[h(0, 9, HAZ_SQLI, MapleCharSet128::digits().with_byte(b'|'))],
            ),
            DifferentialVerdict::AstMutated { .. }
        ),
        "bitwise `|` in unquoted SQL under lexical fallback MUST fire AstMutated"
    );
}
