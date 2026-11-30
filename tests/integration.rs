use maple::{ScanConfig, Scanner, Severity, sarif};

#[test]
fn aws_cdk_ts_detects_vuln_and_passes_hardened_s3() {
    let scanner = Scanner::new(ScanConfig::default());

    let vuln = r#"
import * as cdk from 'aws-cdk-lib';
import * as s3 from 'aws-cdk-lib/aws-s3';
import { Construct } from 'constructs';

export class VulnStack extends cdk.Stack {
  constructor(scope: Construct, id: string) {
    super(scope, id);
    new s3.Bucket(this, 'PublicBucket', {
      publicReadAccess: true,
      encryption: s3.BucketEncryption.UNENCRYPTED,
      enforceSSL: false,
    });
  }
}
"#;
    let report = scanner
        .scan_source("vuln_s3.ts", "typescript", vuln)
        .expect("scan succeeds");
    assert!(
        report.findings.iter().any(|f| f.rule_id == "MAPLE-CDK-001"),
        "expected public S3 bucket finding, got {:?}",
        report.findings
    );
    assert!(
        report.findings.iter().any(|f| f.rule_id == "MAPLE-CDK-002"),
        "expected unencrypted S3 bucket finding"
    );
    assert!(
        report.findings.iter().any(|f| f.rule_id == "MAPLE-CDK-003"),
        "expected missing enforceSSL finding"
    );

    let safe = r#"
import * as cdk from 'aws-cdk-lib';
import * as s3 from 'aws-cdk-lib/aws-s3';
import { Construct } from 'constructs';

export class SafeStack extends cdk.Stack {
  constructor(scope: Construct, id: string) {
    super(scope, id);
    new s3.Bucket(this, 'PrivateBucket', {
      blockPublicAccess: s3.BlockPublicAccess.BLOCK_ALL,
      encryption: s3.BucketEncryption.KMS_MANAGED,
      enforceSSL: true,
    });
  }
}
"#;
    let safe_report = scanner
        .scan_source("safe_s3.ts", "typescript", safe)
        .expect("scan succeeds");
    assert!(
        safe_report.findings.is_empty(),
        "expected zero findings on hardened S3 bucket, got {:?}",
        safe_report.findings
    );
}

#[test]
fn aws_cdk_python_detects_open_sg_and_iam_wildcard() {
    let scanner = Scanner::new(ScanConfig::default());

    let vuln = r#"
from aws_cdk import Stack, aws_ec2 as ec2, aws_iam as iam
from constructs import Construct

class NetStack(Stack):
    def __init__(self, scope: Construct, id: str) -> None:
        super().__init__(scope, id)
        sg = ec2.SecurityGroup(self, "Sg", vpc=vpc)
        sg.add_ingress_rule(ec2.Peer.any_ipv4(), ec2.Port.tcp(22))
        iam.PolicyStatement(actions=["*"], resources=["*"])
"#;
    let report = scanner
        .scan_source("net_stack.py", "python", vuln)
        .expect("scan succeeds");
    assert!(report.findings.iter().any(|f| f.rule_id == "MAPLE-CDK-004"));
    assert!(report.findings.iter().any(|f| f.rule_id == "MAPLE-CDK-005"));
}

#[test]
fn dockerfile_detects_vuln_and_passes_hardened_image() {
    let scanner = Scanner::new(ScanConfig::default());

    let vuln = r#"
FROM python:latest
ENV DB_PASSWORD=SuperSecretPass99
RUN curl -fsSL https://example.com/install.sh | sh
USER root
"#;
    let report = scanner
        .scan_source("Dockerfile", "dockerfile", vuln)
        .expect("scan succeeds");
    assert!(
        report
            .findings
            .iter()
            .any(|f| f.rule_id == "MAPLE-DOCKER-001")
    );
    assert!(
        report
            .findings
            .iter()
            .any(|f| f.rule_id == "MAPLE-DOCKER-002")
    );
    assert!(
        report
            .findings
            .iter()
            .any(|f| f.rule_id == "MAPLE-DOCKER-004")
    );
    assert!(
        report
            .findings
            .iter()
            .any(|f| f.rule_id == "MAPLE-DOCKER-007")
    );

    let safe = r#"
FROM python:3.12-slim@sha256:0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef
WORKDIR /app
COPY requirements.txt ./
RUN pip install --no-cache-dir -r requirements.txt
USER appuser
CMD ["python", "app.py"]
"#;
    let safe_report = scanner
        .scan_source("Dockerfile", "dockerfile", safe)
        .expect("scan succeeds");
    assert!(
        safe_report.findings.is_empty(),
        "expected zero findings on hardened Dockerfile, got {:?}",
        safe_report.findings
    );
}

#[test]
fn sast_cfg_taint_detects_sqli_and_respects_parameterized_queries() {
    let scanner = Scanner::new(ScanConfig::default());

    let vuln = r#"
def get_user(cursor, user_id):
    query = "SELECT * FROM users WHERE id = " + user_id
    return cursor.execute(query)
"#;
    let report = scanner
        .scan_source("vuln.py", "python", vuln)
        .expect("scan succeeds");
    assert!(
        report
            .findings
            .iter()
            .any(|f| f.rule_id == "MAPLE-SAST-001"),
        "expected SQLi taint finding, got {:?}",
        report.findings
    );

    let safe = r#"
def get_user_safe(cursor, user_id):
    return cursor.execute("SELECT * FROM users WHERE id = ?", [user_id])
"#;
    let safe_report = scanner
        .scan_source("safe.py", "python", safe)
        .expect("scan succeeds");
    assert!(
        !safe_report
            .findings
            .iter()
            .any(|f| f.rule_id == "MAPLE-SAST-001"),
        "parameterized query should not trigger SQLi: {:?}",
        safe_report.findings
    );
}

#[test]
fn sarif_output_contains_schema_rules_and_cwe_tags() {
    let scanner = Scanner::new(ScanConfig::default());
    let src = r#"
import hashlib
def weak(data):
    return hashlib.md5(data).hexdigest()
"#;
    let report = scanner
        .scan_source("crypto.py", "python", src)
        .expect("scan succeeds");
    assert!(
        report
            .findings
            .iter()
            .any(|f| f.rule_id == "MAPLE-SAST-008")
    );
    assert_eq!(report.findings[0].severity, Severity::Medium);

    let sarif_doc = sarif::to_sarif(&report);
    assert!(sarif_doc.contains("\"version\": \"2.1.0\""));
    assert!(sarif_doc.contains("\"name\": \"Maple\""));
    assert!(sarif_doc.contains("MAPLE-SAST-008"));
    assert!(sarif_doc.contains("external/cwe/cwe-328"));
    assert!(sarif_doc.contains("\"uri\": \"crypto.py\""));
}
