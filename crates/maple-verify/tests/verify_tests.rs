#![forbid(unsafe_code)]

use ironoak::{Language, Parser};
use maple_abi::MapleCharSet128;
use maple_verify::{
    IacFinding, SinkVerdict, TAINT_SENTINEL, all_iac_rules, analyze_iac_file,
    default_required_charset_for_rule, format_witness_chars, lower_to_resource_graph,
    verify_bash_sink, verify_html_sink, verify_sql_sink,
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
    assert_eq!(rules.len(), 35, "expected 15 CDK + 11 Docker + 9 IaC rules");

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
