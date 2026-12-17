//! Evaluative Declarative World-State VM for IaC & API Specifications
//! (OpenAPI 2.0/3.0, CloudFormation, Ansible, Docker Compose, Kubernetes, Terraform HCL).
//!
//! Normalizes YAML / JSON / HCL configuration documents into a unified resource-attribute
//! world state and evaluates universal monotonic security lattice invariants (cleartext
//! transport, encryption-at-rest disabled, sensitive host mounts, missing API authentication,
//! host namespace sharing) mapped to canonical `MAPLE-IAC-001..=012` rules.

/// Proof-carrying declarative configuration finding emitted by the World-State VM.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IacVmFinding {
    /// Canonical Maple IaC rule ID (`"MAPLE-IAC-001"` .. `"MAPLE-IAC-012"`).
    pub rule_id: &'static str,
    /// Optional CWE override (e.g. `"CWE-693"` for hardening controls vs `"CWE-287"` for auth).
    pub cwe: Option<&'static str>,
    /// Exact UTF-8 byte span `(start, end)` of the violating declaration.
    pub span: (u32, u32),
    /// Concrete world-state witness explaining the violated security invariant.
    pub message: String,
}

/// Evaluates a YAML, JSON, or HCL declarative specification into a normalized World State
/// and checks universal security-lattice invariants.
pub fn evaluate_declarative_world(lang: &str, source: &str) -> Vec<IacVmFinding> {
    if source.trim().is_empty() || source.len() > 512_000 {
        return Vec::new();
    }
    let mut findings = Vec::new();
    match lang {
        "yaml" | "json" => {
            let low = source.to_ascii_lowercase();
            // 1. OpenAPI 2.0 / 3.0 API Specifications
            if is_openapi_doc(&low) {
                eval_openapi_world(source, &mut findings);
            }
            // 2. Docker Compose manifests
            if is_docker_compose_doc(&low) {
                eval_docker_compose_world(source, &mut findings);
            }
            // 3. AWS CloudFormation templates
            if is_cloudformation_doc(source) {
                eval_cloudformation_world(source, &mut findings);
            }
            // 4. Ansible playbooks / tasks
            if is_ansible_doc(&low) {
                eval_ansible_world(source, &mut findings);
            }
        }
        "hcl" => {
            eval_hcl_world(source, &mut findings);
        }
        _ => {}
    }
    crate::iac_polarity::eval_declarative_polarity_lattice(lang, source, &mut findings);
    dedup_iac_findings(&mut findings);
    findings
}

fn dedup_iac_findings(v: &mut Vec<IacVmFinding>) {
    let mut seen = std::collections::HashSet::new();
    v.retain(|f| seen.insert((f.rule_id, f.span.0)));
}

#[inline]
pub(crate) fn line_span(source: &str, byte_offset: usize, line_len: usize) -> (u32, u32) {
    let s = (byte_offset.min(source.len())) as u32;
    let e = ((byte_offset + line_len).min(source.len())) as u32;
    (s, e.max(s))
}

pub(crate) fn iter_code_lines(source: &str) -> Vec<(usize, &str, &str)> {
    let mut out = Vec::new();
    let mut off = 0usize;
    for raw in source.split_inclusive('\n') {
        let stripped = raw.trim_end_matches(['\r', '\n']);
        let trimmed = stripped.trim();
        if !trimmed.is_empty() && !trimmed.starts_with('#') && !trimmed.starts_with("//") {
            out.push((off, stripped, trimmed));
        }
        off += raw.len();
    }
    if out.is_empty() && !source.trim().is_empty() {
        out.push((0, source, source.trim()));
    }
    out
}

/// Parses a YAML (`key: val`), JSON (`"key" : val,`), or HCL (`key = val`) attribute line
/// into a normalized `(lowercase_unquoted_key, trimmed_raw_value)` pair.
/// Handles arbitrary whitespace around `:` / `=`, leading YAML `- ` list prefixes, and
/// strips trailing commas and unquoted inline `#` / `//` comments.
pub(crate) fn parse_kv(trimmed: &str) -> Option<(String, String)> {
    let s = trimmed.strip_prefix("- ").unwrap_or(trimmed).trim();
    if s.is_empty()
        || s.starts_with('{')
        || s.starts_with('}')
        || s.starts_with('[')
        || s.starts_with(']')
    {
        return None;
    }
    let bytes = s.as_bytes();
    let mut in_quote: Option<u8> = None;
    let mut sep_idx: Option<usize> = None;
    let mut i = 0;
    while i < bytes.len() {
        let b = bytes[i];
        if let Some(q) = in_quote {
            if b == b'\\' && i + 1 < bytes.len() {
                i += 2;
                continue;
            }
            if b == q {
                in_quote = None;
            }
        } else {
            if b == b'"' || b == b'\'' {
                in_quote = Some(b);
            } else if b == b':' || b == b'=' {
                // Skip `==` comparison expressions
                if b == b'=' && i + 1 < bytes.len() && bytes[i + 1] == b'=' {
                    return None;
                }
                sep_idx = Some(i);
                break;
            }
        }
        i += 1;
    }
    let sep = sep_idx?;
    let key_raw = s[..sep].trim();
    if key_raw.is_empty() {
        return None;
    }
    let key = key_raw
        .trim_matches(|c| c == '"' || c == '\'')
        .trim()
        .to_ascii_lowercase();
    if key.is_empty() || key.contains(char::is_whitespace) {
        return None;
    }
    let val_raw = strip_unquoted_inline_comment(s[sep + 1..].trim())
        .trim()
        .trim_end_matches(',')
        .trim();
    Some((key, val_raw.to_string()))
}

fn strip_unquoted_inline_comment(s: &str) -> &str {
    let bytes = s.as_bytes();
    let mut in_quote: Option<u8> = None;
    let mut i = 0;
    while i < bytes.len() {
        let b = bytes[i];
        if let Some(q) = in_quote {
            if b == b'\\' && i + 1 < bytes.len() {
                i += 2;
                continue;
            }
            if b == q {
                in_quote = None;
            }
        } else if b == b'"' || b == b'\'' {
            in_quote = Some(b);
        } else if b == b'#' && (i == 0 || bytes[i - 1].is_ascii_whitespace()) {
            return &s[..i];
        } else if b == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'/' {
            // Avoid stripping `http://` or `https://`
            if i == 0 || bytes[i - 1] != b':' {
                return &s[..i];
            }
        }
        i += 1;
    }
    s
}

#[inline]
fn unquote_low(val: &str) -> String {
    val.trim()
        .trim_matches(|c| c == '"' || c == '\'')
        .trim()
        .to_ascii_lowercase()
}

fn block_kv_bool(lines: &[&str], key_low: &str) -> Option<bool> {
    let mut found = None;
    for &line in lines {
        if let Some((k, v)) = parse_kv(line)
            && k == key_low
        {
            match unquote_low(&v).as_str() {
                "true" | "yes" => found = Some(true),
                "false" | "no" => found = Some(false),
                _ => {}
            }
        }
    }
    found
}

fn block_kv_str_eq(lines: &[&str], key_low: &str, expected_low: &str) -> bool {
    lines.iter().any(|&line| {
        parse_kv(line).is_some_and(|(k, v)| k == key_low && unquote_low(&v) == expected_low)
    })
}

fn block_has_kv_key(lines: &[&str], key_low: &str) -> bool {
    lines
        .iter()
        .any(|&line| parse_kv(line).is_some_and(|(k, _)| k == key_low))
}

/// Returns true iff an OpenAPI document contains at least one NON-EMPTY `security`,
/// `securityDefinitions`, or `securitySchemes` declaration (explicitly rejecting `security: []`
/// or `"security": {}` which disables authentication per OpenAPI 2.0/3.0!).
fn openapi_has_nonempty_security(lines: &[(usize, &str, &str)]) -> bool {
    for (idx, &(_, raw, trimmed)) in lines.iter().enumerate() {
        let Some((key, val)) = parse_kv(trimmed) else {
            continue;
        };
        if !matches!(
            key.as_str(),
            "security" | "securitydefinitions" | "securityschemes"
        ) {
            continue;
        }
        let compact: String = val.chars().filter(|c| !c.is_ascii_whitespace()).collect();
        if compact == "[]" || compact == "{}" || compact.eq_ignore_ascii_case("null") {
            continue;
        }
        if compact == "[" || compact == "{" {
            // Multi-line JSON array/object: nonempty iff the next line is not the closing delimiter
            if let Some(&(_, _, next_trim)) = lines.get(idx + 1) {
                let nt = next_trim.trim_end_matches(',').trim();
                if nt != "]" && nt != "}" {
                    return true;
                }
            }
            continue;
        }
        if !compact.is_empty() {
            return true;
        }
        // Multi-line YAML block: nonempty iff the next code line is more indented (or a `-` item)
        let indent = raw.len() - raw.trim_start().len();
        if let Some(&(_, next_raw, next_trim)) = lines.get(idx + 1) {
            let next_indent = next_raw.len() - next_raw.trim_start().len();
            if next_indent > indent || (next_indent == indent && next_trim.starts_with('-')) {
                return true;
            }
        }
    }
    false
}

fn is_openapi_doc(low: &str) -> bool {
    (low.contains("openapi:")
        || low.contains("\"openapi\"")
        || low.contains("swagger:")
        || low.contains("\"swagger\""))
        && (low.contains("paths:")
            || low.contains("\"paths\"")
            || low.contains("schemes:")
            || low.contains("\"schemes\"")
            || low.contains("servers:")
            || low.contains("\"servers\""))
}

fn is_docker_compose_doc(low: &str) -> bool {
    low.contains("services:")
        && (low.contains("image:")
            || low.contains("volumes:")
            || low.contains("build:")
            || low.contains("ports:"))
}

fn is_cloudformation_doc(src: &str) -> bool {
    src.contains("AWSTemplateFormatVersion") || src.contains("AWS::")
}

fn is_ansible_doc(low: &str) -> bool {
    low.contains("tasks:")
        || low.contains("hosts:")
        || low.contains("elb_application_lb")
        || low.contains("amazon.aws.")
        || low.contains("community.aws.")
}

// =============================================================================
// 1. OpenAPI 2.0 / 3.0 World-State Invariants
// =============================================================================

fn eval_openapi_world(source: &str, out: &mut Vec<IacVmFinding>) {
    let lines = iter_code_lines(source);

    // Invariant 1 (MAPLE-IAC-006 / CWE-319): Cleartext `http` in OpenAPI 2.0 `schemes` or 3.0 `servers[].url`
    let mut in_schemes = false;
    let mut schemes_indent = 0usize;
    for &(off, raw, trimmed) in &lines {
        let indent = raw.len() - raw.trim_start().len();
        let tlow = trimmed.to_ascii_lowercase();

        if tlow.starts_with("schemes:") || tlow.starts_with("\"schemes\"") {
            if (tlow.contains("http\"")
                || tlow.contains("'http'")
                || tlow.contains("[http")
                || tlow.contains(", http"))
                && (!tlow.contains("https")
                    || tlow.contains("\"http\"")
                    || tlow.contains("'http'")
                    || tlow.contains("[http]")
                    || tlow.contains("[http,"))
            {
                out.push(IacVmFinding {
                    cwe: None,
                    rule_id: "MAPLE-IAC-006",
                    span: line_span(source, off, raw.len()),
                    message: "OpenAPI specification permits cleartext `http` transport scheme"
                        .to_string(),
                });
            }
            in_schemes = true;
            schemes_indent = indent;
            continue;
        }
        if in_schemes {
            if indent <= schemes_indent && !trimmed.starts_with('-') && !trimmed.starts_with('"') {
                in_schemes = false;
            } else {
                let item = trimmed
                    .trim_start_matches('-')
                    .trim()
                    .trim_matches(|c| c == '"' || c == '\'' || c == ',')
                    .to_ascii_lowercase();
                if item == "http" {
                    out.push(IacVmFinding {
                        cwe: None,
                        rule_id: "MAPLE-IAC-006",
                        span: line_span(source, off, raw.len()),
                        message: "OpenAPI `schemes` accepts cleartext `http` transport".to_string(),
                    });
                }
            }
        }
        // OpenAPI 3.0 server URL using cleartext `http://` (excluding localhost/127.0.0.1)
        if (tlow.starts_with("url:") || tlow.starts_with("\"url\""))
            && tlow.contains("http://")
            && !tlow.contains("http://localhost")
            && !tlow.contains("http://127.0.0.1")
        {
            out.push(IacVmFinding {
                cwe: None,
                rule_id: "MAPLE-IAC-006",
                span: line_span(source, off, raw.len()),
                message: "OpenAPI server endpoint uses cleartext `http://` transport".to_string(),
            });
        }
    }

    // Invariant 2 (MAPLE-IAC-012 / CWE-287): OpenAPI defines `paths` with ZERO non-empty
    // security definitions/requirements (explicitly catching `security: []` / `"security": []`!)
    let has_paths = lines
        .iter()
        .any(|(_, _, t)| parse_kv(t).is_some_and(|(k, _)| k == "paths"));
    let has_security = openapi_has_nonempty_security(&lines);
    if has_paths
        && !has_security
        && let Some(&(off, raw, _)) = lines
            .iter()
            .find(|(_, _, t)| parse_kv(t).is_some_and(|(k, _)| k == "paths"))
    {
        out.push(IacVmFinding {
                cwe: None,
                rule_id: "MAPLE-IAC-012",
                span: line_span(source, off, raw.len()),
                message: "OpenAPI specification exposes paths without any non-empty authentication/security requirement".to_string(),
            });
    }
}

// =============================================================================
// 2. Docker Compose World-State Invariants
// =============================================================================

fn eval_docker_compose_world(source: &str, out: &mut Vec<IacVmFinding>) {
    const SENSITIVE_HOST_PATHS: &[&str] = &[
        "/etc",
        "/proc",
        "/sys",
        "/root",
        "/var/run/docker.sock",
        "/var/log",
        "/boot",
        "/dev",
        "/usr",
        "/bin",
        "/sbin",
        "/lib",
    ];
    let lines = iter_code_lines(source);
    let mut in_volumes = false;
    let mut vol_indent = 0usize;

    for &(off, raw, trimmed) in &lines {
        let indent = raw.len() - raw.trim_start().len();
        let tlow = trimmed.to_ascii_lowercase();

        if tlow.starts_with("volumes:") {
            in_volumes = true;
            vol_indent = indent;
            continue;
        }
        if in_volumes {
            if indent <= vol_indent && !trimmed.starts_with('-') {
                in_volumes = false;
            } else if trimmed.starts_with('-') {
                let spec = trimmed
                    .trim_start_matches('-')
                    .trim()
                    .trim_matches(|c| c == '"' || c == '\'');
                if let Some((host_src, _)) = spec.split_once(':') {
                    let h = host_src.trim();
                    let is_sensitive = h == "/"
                        || SENSITIVE_HOST_PATHS
                            .iter()
                            .any(|p| h == *p || h.starts_with(&format!("{p}/")));
                    if is_sensitive {
                        out.push(IacVmFinding {
                            cwe: None,
                            rule_id: "MAPLE-IAC-002",
                            span: line_span(source, off, raw.len()),
                            message: format!(
                                "Docker Compose service mounts sensitive host path `{h}`"
                            ),
                        });
                    }
                }
            }
        }
        // Host namespace sharing (`network_mode: host`, `pid: host`, `ipc: host`, `uts: host`)
        if (tlow.starts_with("network_mode:")
            || tlow.starts_with("pid:")
            || tlow.starts_with("ipc:")
            || tlow.starts_with("uts:"))
            && tlow.contains("host")
        {
            out.push(IacVmFinding {
                cwe: None,
                rule_id: "MAPLE-IAC-002",
                span: line_span(source, off, raw.len()),
                message: format!("Docker Compose workload shares host namespace (`{trimmed}`)"),
            });
        }
    }
}

// =============================================================================
// 3. AWS CloudFormation Resource-Block World-State Invariants
// =============================================================================

struct CfnBlock<'a> {
    type_off: usize,
    type_raw: &'a str,
    res_type: String,
    body: Vec<&'a str>,
}

fn eval_cloudformation_world(source: &str, out: &mut Vec<IacVmFinding>) {
    let lines = iter_code_lines(source);
    let mut blocks: Vec<CfnBlock<'_>> = Vec::new();
    for &(off, raw, trimmed) in &lines {
        if let Some(res_type) = extract_cfn_type(trimmed) {
            blocks.push(CfnBlock {
                type_off: off,
                type_raw: raw,
                res_type,
                body: Vec::new(),
            });
        } else if let Some(cur) = blocks.last_mut() {
            cur.body.push(trimmed);
        }
    }

    for CfnBlock {
        type_off,
        type_raw,
        res_type,
        body,
    } in blocks
    {
        let body_low = body.join("\n").to_ascii_lowercase();

        match res_type.as_str() {
            // Unencrypted RDS / Aurora storage (CWE-311 / MAPLE-IAC-003)
            "AWS::RDS::DBInstance" | "AWS::RDS::DBCluster" => {
                if block_kv_bool(&body, "storageencrypted") != Some(true) {
                    out.push(IacVmFinding {
                        cwe: None,
                        rule_id: "MAPLE-IAC-003",
                        span: line_span(source, type_off, type_raw.len()),
                        message: format!(
                            "CloudFormation `{res_type}` does not enable `StorageEncrypted: true`"
                        ),
                    });
                }
                if block_kv_bool(&body, "publiclyaccessible") == Some(true) {
                    out.push(IacVmFinding {
                        cwe: None,
                        rule_id: "MAPLE-IAC-004",
                        span: line_span(source, type_off, type_raw.len()),
                        message: format!(
                            "CloudFormation `{res_type}` sets `PubliclyAccessible: true`"
                        ),
                    });
                }
            }
            // Unencrypted EBS / EFS / SQS / SNS / DynamoDB / S3
            "AWS::EC2::Volume" | "AWS::EFS::FileSystem" => {
                if block_kv_bool(&body, "encrypted") != Some(true) {
                    out.push(IacVmFinding {
                        cwe: None,
                        rule_id: "MAPLE-IAC-003",
                        span: line_span(source, type_off, type_raw.len()),
                        message: format!(
                            "CloudFormation `{res_type}` does not enable `Encrypted: true`"
                        ),
                    });
                }
            }
            "AWS::SQS::Queue" | "AWS::SNS::Topic" => {
                if !block_has_kv_key(&body, "kmsmasterkeyid") {
                    out.push(IacVmFinding {
                        cwe: None,
                        rule_id: "MAPLE-IAC-003",
                        span: line_span(source, type_off, type_raw.len()),
                        message: format!(
                            "CloudFormation `{res_type}` omits `KmsMasterKeyId` encryption at rest"
                        ),
                    });
                }
            }
            "AWS::S3::Bucket" => {
                if !block_has_kv_key(&body, "bucketencryption") {
                    out.push(IacVmFinding {
                        cwe: None,
                        rule_id: "MAPLE-IAC-003",
                        span: line_span(source, type_off, type_raw.len()),
                        message: "CloudFormation `AWS::S3::Bucket` omits `BucketEncryption`"
                            .to_string(),
                    });
                }
            }
            // Cleartext HTTP Load Balancer Listener without HTTPS redirect
            "AWS::ElasticLoadBalancingV2::Listener" => {
                let is_http = block_kv_str_eq(&body, "protocol", "http")
                    && !block_kv_str_eq(&body, "protocol", "https");
                let redirects_https =
                    block_has_kv_key(&body, "redirectconfig") && body_low.contains("https");
                if is_http && !redirects_https {
                    out.push(IacVmFinding {
                    cwe: None,
                        rule_id: "MAPLE-IAC-006",
                        span: line_span(source, type_off, type_raw.len()),
                        message: "CloudFormation ALB/ELB listener serves cleartext `HTTP` without HTTPS redirect".to_string(),
                    });
                }
            }
            // ECS TaskDefinition host networkMode
            "AWS::ECS::TaskDefinition" if block_kv_str_eq(&body, "networkmode", "host") => {
                out.push(IacVmFinding {
                    cwe: None,
                    rule_id: "MAPLE-IAC-002",
                    span: line_span(source, type_off, type_raw.len()),
                    message: "CloudFormation ECS TaskDefinition uses `NetworkMode: host`"
                        .to_string(),
                });
            }
            _ => {}
        }
    }
}

fn extract_cfn_type(trimmed: &str) -> Option<String> {
    let (key, val_raw) = parse_kv(trimmed)?;
    if key != "type" {
        return None;
    }
    let val = val_raw.trim().trim_matches(|c| c == '"' || c == '\'');
    if val.starts_with("AWS::") {
        Some(val.to_string())
    } else {
        None
    }
}

// =============================================================================
// 4. Ansible Playbook / Task World-State Invariants
// =============================================================================

fn eval_ansible_world(source: &str, out: &mut Vec<IacVmFinding>) {
    let lines = iter_code_lines(source);
    for &(off, raw, trimmed) in &lines {
        let Some((key, val)) = parse_kv(trimmed) else {
            continue;
        };
        let vlow = unquote_low(&val);
        if key == "protocol" && vlow == "http" {
            out.push(IacVmFinding {
                cwe: None,
                rule_id: "MAPLE-IAC-006",
                span: line_span(source, off, raw.len()),
                message: "Ansible task configures cleartext `HTTP` listener protocol".to_string(),
            });
        }
        if matches!(key.as_str(), "storage_encrypted" | "encrypted")
            && matches!(vlow.as_str(), "false" | "no")
        {
            out.push(IacVmFinding {
                cwe: None,
                rule_id: "MAPLE-IAC-003",
                span: line_span(source, off, raw.len()),
                message: format!("Ansible task explicitly disables encryption (`{trimmed}`)"),
            });
        }
    }
}

// =============================================================================
// 5. Terraform HCL World-State Invariants (Complementing `maple-verify/src/iac.rs`)
// =============================================================================

fn eval_hcl_world(source: &str, out: &mut Vec<IacVmFinding>) {
    let lines = iter_code_lines(source);
    let mut cur_res: Option<(usize, &str, String, Vec<&str>)> = None;
    let mut blocks = Vec::new();

    for &(off, raw, trimmed) in &lines {
        if let Some(rest) = trimmed.strip_prefix("resource ") {
            if let Some(prev) = cur_res.take() {
                blocks.push(prev);
            }
            let rtype = rest
                .trim()
                .trim_start_matches('"')
                .split('"')
                .next()
                .unwrap_or("")
                .to_string();
            cur_res = Some((off, raw, rtype, Vec::new()));
        } else if let Some(ref mut cur) = cur_res {
            cur.3.push(trimmed);
        }
    }
    if let Some(prev) = cur_res {
        blocks.push(prev);
    }

    for (off, raw, rtype, body_lines) in blocks {
        match rtype.as_str() {
            "aws_db_instance" | "aws_rds_cluster" => {
                if block_kv_bool(&body_lines, "storage_encrypted") != Some(true) {
                    out.push(IacVmFinding {
                        cwe: None,
                        rule_id: "MAPLE-IAC-003",
                        span: line_span(source, off, raw.len()),
                        message: format!(
                            "Terraform `{rtype}` does not enable `storage_encrypted = true`"
                        ),
                    });
                }
            }
            "aws_sqs_queue" | "aws_sns_topic" => {
                if !block_has_kv_key(&body_lines, "kms_master_key_id") {
                    out.push(IacVmFinding {
                        cwe: None,
                        rule_id: "MAPLE-IAC-003",
                        span: line_span(source, off, raw.len()),
                        message: format!(
                            "Terraform `{rtype}` omits `kms_master_key_id` encryption at rest"
                        ),
                    });
                }
            }
            "aws_lb_listener" | "aws_alb_listener" => {
                let is_http = block_kv_str_eq(&body_lines, "protocol", "http")
                    && !block_kv_str_eq(&body_lines, "protocol", "https");
                let redirects = block_kv_str_eq(&body_lines, "type", "redirect");
                if is_http && !redirects {
                    out.push(IacVmFinding {
                        cwe: None,
                        rule_id: "MAPLE-IAC-006",
                        span: line_span(source, off, raw.len()),
                        message: format!(
                            "Terraform `{rtype}` serves cleartext `HTTP` without HTTPS redirect"
                        ),
                    });
                }
            }
            _ => {}
        }
    }
}
