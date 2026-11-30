//! High-precision Dockerfile security analyzer built on Ironoak's Dockerfile grammar.

use crate::rules::{FileContext, RulePack};
use crate::{Confidence, Finding, Location, RuleMeta, Severity};

pub fn rules() -> Vec<RuleMeta> {
    vec![
        RuleMeta {
            id: "MAPLE-DOCKER-001".into(),
            name: "dockerfile-hardcoded-secret".into(),
            short_description: "Hardcoded secret or private credential baked into Docker image layer".into(),
            help: "Never embed secrets in `ENV`, `ARG`, or `COPY` of `.env`/private keys. Use Docker BuildKit `--mount=type=secret` or runtime secret injection.".into(),
            severity: Severity::Critical,
            confidence: Confidence::High,
            cwes: vec!["CWE-798".into()],
            languages: vec!["dockerfile".into()],
            pack: RulePack::Dockerfile,
        },
        RuleMeta {
            id: "MAPLE-DOCKER-002".into(),
            name: "dockerfile-curl-pipe-shell".into(),
            short_description: "Unverified remote script piped directly to a shell interpreter".into(),
            help: "Download scripts to a file, verify their SHA-256 checksum or GPG signature, and then execute.".into(),
            severity: Severity::High,
            confidence: Confidence::High,
            cwes: vec!["CWE-829".into()],
            languages: vec!["dockerfile".into()],
            pack: RulePack::Dockerfile,
        },
        RuleMeta {
            id: "MAPLE-DOCKER-003".into(),
            name: "dockerfile-tls-disabled".into(),
            short_description: "TLS certificate verification disabled during container build".into(),
            help: "Remove `-k`/`--insecure`, `--no-check-certificate`, `--trusted-host`, and `GIT_SSL_NO_VERIFY` flags.".into(),
            severity: Severity::High,
            confidence: Confidence::High,
            cwes: vec!["CWE-295".into()],
            languages: vec!["dockerfile".into()],
            pack: RulePack::Dockerfile,
        },
        RuleMeta {
            id: "MAPLE-DOCKER-004".into(),
            name: "dockerfile-root-or-sudo-nopasswd".into(),
            short_description: "Container runs as root or configures passwordless sudo".into(),
            help: "Switch to a dedicated non-root `USER` and avoid granting `NOPASSWD` sudo privileges.".into(),
            severity: Severity::High,
            confidence: Confidence::High,
            cwes: vec!["CWE-250".into()],
            languages: vec!["dockerfile".into()],
            pack: RulePack::Dockerfile,
        },
        RuleMeta {
            id: "MAPLE-DOCKER-005".into(),
            name: "dockerfile-insecure-permissions".into(),
            short_description: "World-writable (`chmod 777`) or setuid (`chmod u+s`) permissions set in image".into(),
            help: "Apply least-privilege file permissions (e.g. `0644` / `0755`) and avoid setuid bits.".into(),
            severity: Severity::Medium,
            confidence: Confidence::High,
            cwes: vec!["CWE-732".into()],
            languages: vec!["dockerfile".into()],
            pack: RulePack::Dockerfile,
        },
        RuleMeta {
            id: "MAPLE-DOCKER-006".into(),
            name: "dockerfile-remote-add".into(),
            short_description: "Dockerfile uses `ADD` with a remote HTTP/HTTPS URL".into(),
            help: "Use `COPY` for local files or `curl`/`wget` with explicit SHA-256 checksum verification for remote downloads.".into(),
            severity: Severity::Medium,
            confidence: Confidence::High,
            cwes: vec!["CWE-610".into()],
            languages: vec!["dockerfile".into()],
            pack: RulePack::Dockerfile,
        },
        RuleMeta {
            id: "MAPLE-DOCKER-007".into(),
            name: "dockerfile-unpinned-latest".into(),
            short_description: "Base image uses mutable `:latest` tag or omits version/digest pin".into(),
            help: "Pin base images to an explicit version tag and SHA-256 digest (`FROM image:tag@sha256:...`).".into(),
            severity: Severity::Low,
            confidence: Confidence::High,
            cwes: vec!["CWE-1357".into()],
            languages: vec!["dockerfile".into()],
            pack: RulePack::Dockerfile,
        },
    ]
}

struct Instruction {
    keyword: String,
    args: String,
    line: u32,
}

fn parse_instructions(source: &str) -> Vec<Instruction> {
    let mut out = Vec::new();
    let lines: Vec<&str> = source.lines().collect();
    let mut i = 0;
    while i < lines.len() {
        let trimmed = lines[i].trim();
        if trimmed.is_empty() || trimmed.starts_with('#') {
            i += 1;
            continue;
        }
        let start_line = (i + 1) as u32;
        let mut combined = trimmed.to_string();
        while combined.ends_with('\\') && i + 1 < lines.len() {
            combined.pop();
            i += 1;
            let next = lines[i].trim();
            if !next.starts_with('#') {
                combined.push(' ');
                combined.push_str(next);
            }
        }
        if let Some((kw, rest)) = combined.split_once(char::is_whitespace) {
            out.push(Instruction {
                keyword: kw.to_ascii_uppercase(),
                args: rest.trim().to_string(),
                line: start_line,
            });
        }
        i += 1;
    }
    out
}

pub fn analyze(ctx: &FileContext<'_>) -> Vec<Finding> {
    let mut out = Vec::new();
    let instructions = parse_instructions(ctx.source);
    let mut last_user: Option<(String, u32)> = None;

    for inst in &instructions {
        let args_low = inst.args.to_ascii_lowercase();

        match inst.keyword.as_str() {
            "FROM" => {
                // Reset user tracking per build stage
                last_user = None;
                let image = inst
                    .args
                    .split_whitespace()
                    .find(|tok| !tok.starts_with("--"))
                    .unwrap_or("");
                if !image.is_empty()
                    && !image.eq_ignore_ascii_case("scratch")
                    && !image.starts_with('$')
                    && !image.contains("@sha256:")
                    && (image.ends_with(":latest") || !image.contains(':'))
                {
                    emit(
                        &mut out,
                        ctx,
                        "MAPLE-DOCKER-007",
                        "dockerfile-unpinned-latest",
                        Severity::Low,
                        &["CWE-1357"],
                        inst.line,
                        format!(
                            "Base image `{image}` is unpinned (`:latest` or missing tag/digest)"
                        ),
                    );
                }
            }
            "ENV" | "ARG" => {
                if has_secret_assignment(&inst.args) {
                    emit(
                        &mut out,
                        ctx,
                        "MAPLE-DOCKER-001",
                        "dockerfile-hardcoded-secret",
                        Severity::Critical,
                        &["CWE-798"],
                        inst.line,
                        format!(
                            "Hardcoded secret or credential embedded in `{}` instruction",
                            inst.keyword
                        ),
                    );
                }
                if args_low.contains("git_ssl_no_verify=1")
                    || args_low.contains("git_ssl_no_verify=true")
                    || args_low.contains("node_tls_reject_unauthorized=0")
                    || args_low.contains("pythonhttpsverify=0")
                {
                    emit(
                        &mut out,
                        ctx,
                        "MAPLE-DOCKER-003",
                        "dockerfile-tls-disabled",
                        Severity::High,
                        &["CWE-295"],
                        inst.line,
                        "TLS certificate verification disabled via environment variable",
                    );
                }
            }
            "COPY" => {
                if has_sensitive_file_copy(&args_low) {
                    emit(
                        &mut out,
                        ctx,
                        "MAPLE-DOCKER-001",
                        "dockerfile-hardcoded-secret",
                        Severity::Critical,
                        &["CWE-798"],
                        inst.line,
                        "Sensitive credential or key file copied directly into container image",
                    );
                }
            }
            "ADD" => {
                if args_low.contains("http://") || args_low.contains("https://") {
                    emit(
                        &mut out,
                        ctx,
                        "MAPLE-DOCKER-006",
                        "dockerfile-remote-add",
                        Severity::Medium,
                        &["CWE-610"],
                        inst.line,
                        "`ADD` fetches a remote URL without checksum verification",
                    );
                }
            }
            "USER" => {
                let user = inst.args.split(':').next().unwrap_or("").trim().to_string();
                last_user = Some((user, inst.line));
            }
            "RUN" => {
                if is_pipe_to_shell(&args_low) {
                    emit(
                        &mut out,
                        ctx,
                        "MAPLE-DOCKER-002",
                        "dockerfile-curl-pipe-shell",
                        Severity::High,
                        &["CWE-829"],
                        inst.line,
                        "Remote script downloaded and piped directly to a shell interpreter",
                    );
                }
                if is_tls_bypass(&args_low) {
                    emit(
                        &mut out,
                        ctx,
                        "MAPLE-DOCKER-003",
                        "dockerfile-tls-disabled",
                        Severity::High,
                        &["CWE-295"],
                        inst.line,
                        "TLS certificate verification disabled in `RUN` command",
                    );
                }
                if args_low.contains("nopasswd") {
                    emit(
                        &mut out,
                        ctx,
                        "MAPLE-DOCKER-004",
                        "dockerfile-root-or-sudo-nopasswd",
                        Severity::High,
                        &["CWE-250"],
                        inst.line,
                        "Passwordless `sudo` (`NOPASSWD`) configured inside container",
                    );
                }
                if is_insecure_chmod(&args_low) {
                    emit(
                        &mut out,
                        ctx,
                        "MAPLE-DOCKER-005",
                        "dockerfile-insecure-permissions",
                        Severity::Medium,
                        &["CWE-732"],
                        inst.line,
                        "World-writable or setuid permissions granted via `chmod`",
                    );
                }
            }
            _ => {}
        }
    }

    // Final stage ends explicitly on USER root / USER 0
    if let Some((user, line)) = last_user
        && (user.eq_ignore_ascii_case("root") || user == "0")
    {
        emit(
            &mut out,
            ctx,
            "MAPLE-DOCKER-004",
            "dockerfile-root-or-sudo-nopasswd",
            Severity::High,
            &["CWE-250"],
            line,
            "Final container stage explicitly sets `USER root`",
        );
    }

    out
}

fn has_secret_assignment(args: &str) -> bool {
    let secret_names = [
        "PASSWORD",
        "PASSWD",
        "SECRET",
        "API_KEY",
        "APIKEY",
        "ACCESS_KEY",
        "PRIVATE_KEY",
        "AUTH_TOKEN",
        "BEARER_TOKEN",
        "DB_PASS",
        "AWS_SECRET",
    ];
    for token in args.split_whitespace() {
        let Some((k, v)) = token.split_once('=') else {
            continue;
        };
        let k_up = k.to_ascii_uppercase();
        let v_clean = v.trim_matches(['"', '\'']);
        if secret_names.iter().any(|s| k_up.contains(s))
            && !v_clean.is_empty()
            && !v_clean.starts_with('$')
            && v_clean.len() >= 6
        {
            return true;
        }
    }
    // Also support legacy `ENV KEY value` two-token form
    let parts: Vec<&str> = args.split_whitespace().collect();
    if parts.len() == 2 && !parts[0].contains('=') {
        let k_up = parts[0].to_ascii_uppercase();
        let v_clean = parts[1].trim_matches(['"', '\'']);
        if secret_names.iter().any(|s| k_up.contains(s))
            && !v_clean.starts_with('$')
            && v_clean.len() >= 6
        {
            return true;
        }
    }
    false
}

fn has_sensitive_file_copy(args_low: &str) -> bool {
    let sensitive = [
        ".env",
        "id_rsa",
        "id_ed25519",
        ".pem",
        ".key",
        "credentials.json",
        ".aws/credentials",
        ".netrc",
        ".npmrc",
    ];
    args_low.split_whitespace().any(|tok| {
        if tok.starts_with("--") {
            return false;
        }
        sensitive
            .iter()
            .any(|pat| tok == *pat || tok.ends_with(pat) || tok.contains(&format!("/{pat}")))
    })
}

fn is_pipe_to_shell(args_low: &str) -> bool {
    let has_fetcher = args_low.contains("curl ") || args_low.contains("wget ");
    if !has_fetcher {
        return false;
    }
    args_low.contains("| sh")
        || args_low.contains("|sh")
        || args_low.contains("| bash")
        || args_low.contains("|bash")
        || args_low.contains("| ash")
        || args_low.contains("| /bin/sh")
        || args_low.contains("| /bin/bash")
}

fn is_tls_bypass(args_low: &str) -> bool {
    (args_low.contains("curl ")
        && (args_low.contains(" -k ")
            || args_low.contains(" -k\n")
            || args_low.contains(" -ks")
            || args_low.contains(" -sk")
            || args_low.contains("--insecure")))
        || args_low.contains("--no-check-certificate")
        || args_low.contains("--trusted-host")
        || args_low.contains("sslverify=false")
        || args_low.contains("strict-ssl false")
        || args_low.contains("git_ssl_no_verify=true")
        || args_low.contains("git_ssl_no_verify=1")
}

fn is_insecure_chmod(args_low: &str) -> bool {
    args_low.contains("chmod ")
        && (args_low.contains(" 777 ")
            || args_low.contains(" 0777 ")
            || args_low.contains(" 4755 ")
            || args_low.contains(" 4777 ")
            || args_low.contains(" a+rwx ")
            || args_low.contains(" u+s ")
            || args_low.contains(" +s "))
}

#[allow(clippy::too_many_arguments)]
fn emit(
    out: &mut Vec<Finding>,
    ctx: &FileContext<'_>,
    rule_id: &str,
    rule_name: &str,
    severity: Severity,
    cwes: &[&str],
    line: u32,
    message: impl Into<String>,
) {
    out.push(Finding {
        rule_id: rule_id.into(),
        rule_name: rule_name.into(),
        message: message.into(),
        severity,
        confidence: Confidence::High,
        cwes: cwes.iter().map(|s| (*s).to_string()).collect(),
        language: ctx.language.to_string(),
        location: Location::from_line(ctx.rel_path, line),
        snippet: ctx.line_snippet(line),
        trace: Vec::new(),
    });
}
