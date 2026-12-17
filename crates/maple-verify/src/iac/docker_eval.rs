//! Rule Evaluator 2: Dockerfile (MAPLE-DOCKER-001 .. MAPLE-DOCKER-011).

use std::collections::HashSet;

use super::helpers::{get_prop, is_secret_key_name, push_finding, unquote};
use super::{IacFinding, PropVal, ResourceGraph, ResourceNode};

// =============================================================================
// Rule Evaluator 2: Dockerfile (MAPLE-DOCKER-001 .. MAPLE-DOCKER-011)
// =============================================================================

pub(super) fn eval_dockerfile_resource(
    res: &ResourceNode,
    pip_no_cache_stages: &HashSet<i64>,
    findings: &mut Vec<IacFinding>,
) {
    match res.kind.as_str() {
        "dockerfile.ENV" | "dockerfile.ARG" => {
            for (k, v) in &res.properties {
                if k == "__stage__" {
                    continue;
                }
                let val_str = v.as_str().unwrap_or("");
                let u_key = k.to_ascii_uppercase();
                // MAPLE-DOCKER-003: GIT_SSL_NO_VERIFY / NODE_TLS_REJECT_UNAUTHORIZED / PYTHONHTTPSVERIFY
                if (u_key == "GIT_SSL_NO_VERIFY" && matches!(val_str, "1" | "true" | "TRUE"))
                    || (u_key == "NODE_TLS_REJECT_UNAUTHORIZED" && val_str == "0")
                    || (u_key == "PYTHONHTTPSVERIFY" && val_str == "0")
                {
                    push_finding(
                        findings,
                        "MAPLE-DOCKER-003",
                        None,
                        res,
                        None,
                        format!("TLS certificate verification disabled via {k}={val_str}"),
                    );
                }
                // MAPLE-DOCKER-001: Secret in ENV/ARG
                if is_secret_key_name(k) && !val_str.trim().is_empty() && !val_str.starts_with('$')
                {
                    push_finding(
                        findings,
                        "MAPLE-DOCKER-001",
                        None,
                        res,
                        None,
                        format!("Hardcoded secret '{k}' embedded in {}", res.kind),
                    );
                }
            }
        }
        "dockerfile.COPY" | "dockerfile.ADD" => {
            let raw_body = get_prop(&res.properties, "raw")
                .and_then(PropVal::as_str)
                .unwrap_or("");
            let has_checksum = raw_body.contains("--checksum");
            if let Some(sources) = get_prop(&res.properties, "sources").and_then(PropVal::as_list) {
                let mut emitted_local_add = false;
                for src in sources {
                    let s = src.as_str().unwrap_or("");
                    let is_remote = s.starts_with("http://")
                        || s.starts_with("https://")
                        || s.starts_with("ftp://");
                    // MAPLE-DOCKER-006: Remote ADD http(s):// (CWE-829) or local ADD instead of COPY (CWE-610)
                    if res.kind == "dockerfile.ADD" {
                        if is_remote && !has_checksum {
                            push_finding(
                                findings,
                                "MAPLE-DOCKER-006",
                                Some("CWE-829"),
                                res,
                                None,
                                format!(
                                    "Dockerfile ADD fetches remote URL '{s}' without checksum verification"
                                ),
                            );
                        } else if !is_remote && !s.trim().is_empty() && !emitted_local_add {
                            emitted_local_add = true;
                            push_finding(
                                findings,
                                "MAPLE-DOCKER-006",
                                Some("CWE-610"),
                                res,
                                None,
                                format!(
                                    "Dockerfile ADD used for local path '{s}'; prefer COPY to avoid implicit archive extraction"
                                ),
                            );
                        }
                    }
                    // MAPLE-DOCKER-001: Secret files copied into image
                    if is_sensitive_dockerfile_path(s) {
                        push_finding(
                            findings,
                            "MAPLE-DOCKER-001",
                            None,
                            res,
                            None,
                            format!("Sensitive secret/key file '{s}' copied into image layer"),
                        );
                    }
                }
            }
        }
        "dockerfile.RUN" => {
            let cmd = get_prop(&res.properties, "command")
                .and_then(PropVal::as_str)
                .unwrap_or("");
            let stage = get_prop(&res.properties, "stage")
                .and_then(PropVal::as_i64)
                .unwrap_or(0);

            // MAPLE-DOCKER-001: Embedded credentials / tokens in RUN
            if has_embedded_secret_in_run(cmd) {
                push_finding(
                    findings,
                    "MAPLE-DOCKER-001",
                    Some("CWE-798"),
                    res,
                    None,
                    "RUN embeds a hardcoded token, credential, or private key".to_string(),
                );
            }

            // MAPLE-DOCKER-002: curl/wget piped to shell
            if is_curl_or_wget_piped_to_shell(cmd) {
                push_finding(
                    findings,
                    "MAPLE-DOCKER-002",
                    None,
                    res,
                    None,
                    "RUN pipes remote curl/wget output directly into a shell".to_string(),
                );
            }

            // MAPLE-DOCKER-003: TLS verification disabled
            if has_tls_bypass_in_run(cmd) {
                push_finding(
                    findings,
                    "MAPLE-DOCKER-003",
                    None,
                    res,
                    None,
                    "RUN disables TLS certificate verification".to_string(),
                );
            }

            // MAPLE-DOCKER-004: sudo NOPASSWD or invoking sudo
            if cmd.contains("NOPASSWD") {
                push_finding(
                    findings,
                    "MAPLE-DOCKER-004",
                    None,
                    res,
                    None,
                    "RUN configures passwordless sudo (NOPASSWD)".to_string(),
                );
            } else if has_sudo_in_run(cmd) {
                push_finding(
                    findings,
                    "MAPLE-DOCKER-004",
                    None,
                    res,
                    None,
                    "RUN invokes sudo inside container build".to_string(),
                );
            }

            // MAPLE-DOCKER-005: chmod 777 / 4755 / u+s
            if has_insecure_chmod(cmd) {
                push_finding(
                    findings,
                    "MAPLE-DOCKER-005",
                    None,
                    res,
                    None,
                    "RUN sets overly permissive file permissions (chmod 777 / 4755 / u+s)"
                        .to_string(),
                );
            }

            // MAPLE-DOCKER-011: Package manager cache not cleaned
            let pip_no_cache_env = pip_no_cache_stages.contains(&stage);
            if let Some(pkg_mgr) = find_uncleaned_pkg_cache(cmd, pip_no_cache_env) {
                push_finding(
                    findings,
                    "MAPLE-DOCKER-011",
                    None,
                    res,
                    None,
                    format!(
                        "RUN installs packages with '{pkg_mgr}' without cleaning cache or passing no-cache flags"
                    ),
                );
            }
        }
        "dockerfile.FROM" => {
            let image = get_prop(&res.properties, "image")
                .and_then(PropVal::as_str)
                .unwrap_or("");
            let is_stage_ref = get_prop(&res.properties, "is_stage_ref")
                .and_then(PropVal::as_bool)
                .unwrap_or(false);
            if !is_stage_ref && is_unpinned_docker_image(image) {
                push_finding(
                    findings,
                    "MAPLE-DOCKER-007",
                    None,
                    res,
                    None,
                    format!("Base image '{image}' uses :latest or omits an explicit version tag"),
                );
            }
        }
        "dockerfile.EXPOSE" => {
            if let Some(ports) = get_prop(&res.properties, "ports").and_then(PropVal::as_list)
                && ports
                    .iter()
                    .filter_map(PropVal::as_str)
                    .any(docker_expose_includes_ssh)
            {
                push_finding(
                    findings,
                    "MAPLE-DOCKER-008",
                    None,
                    res,
                    None,
                    "Dockerfile EXPOSE exposes SSH port 22".to_string(),
                );
            }
        }
        "dockerfile.WORKDIR" => {
            let path = get_prop(&res.properties, "path")
                .and_then(PropVal::as_str)
                .unwrap_or("");
            if is_relative_docker_workdir(path) {
                push_finding(
                    findings,
                    "MAPLE-DOCKER-009",
                    None,
                    res,
                    None,
                    format!("Dockerfile WORKDIR uses relative path '{path}'"),
                );
            }
        }
        "dockerfile.MAINTAINER" => {
            push_finding(
                findings,
                "MAPLE-DOCKER-010",
                None,
                res,
                None,
                "Dockerfile uses deprecated MAINTAINER instruction (use LABEL instead)".to_string(),
            );
        }
        _ => {}
    }
}

pub(super) fn eval_dockerfile_final_stage_user(
    graph: &ResourceGraph,
    findings: &mut Vec<IacFinding>,
) {
    let final_from = graph
        .resources
        .iter()
        .filter(|r| r.provider == "dockerfile" && r.kind == "dockerfile.FROM")
        .max_by_key(|r| get_prop(&r.properties, "stage").and_then(PropVal::as_i64));

    let Some(final_from) = final_from else {
        return;
    };
    let Some(final_stage) = get_prop(&final_from.properties, "stage").and_then(PropVal::as_i64)
    else {
        return;
    };

    let last_user_in_stage = |stage_num: i64| -> Option<&ResourceNode> {
        graph.resources.iter().rfind(|r| {
            r.provider == "dockerfile"
                && r.kind == "dockerfile.USER"
                && get_prop(&r.properties, "stage").and_then(PropVal::as_i64) == Some(stage_num)
        })
    };

    let is_root_user_spec = |user: &str| -> bool {
        let primary = user.split(':').next().unwrap_or(user).trim();
        primary.eq_ignore_ascii_case("root") || primary.parse::<u32>() == Ok(0)
    };

    if let Some(user_node) = last_user_in_stage(final_stage) {
        let user = get_prop(&user_node.properties, "user")
            .and_then(PropVal::as_str)
            .unwrap_or("")
            .trim();
        if is_root_user_spec(user) {
            push_finding(
                findings,
                "MAPLE-DOCKER-004",
                None,
                user_node,
                None,
                format!("Final stage sets privileged USER '{user}'"),
            );
        }
        return;
    }

    // Missing USER instruction in final stage: skip `FROM scratch`, distroless `:nonroot` images,
    // or a stage inheriting from an earlier named stage that already dropped to a non-root USER.
    let final_image = get_prop(&final_from.properties, "image")
        .and_then(PropVal::as_str)
        .unwrap_or("")
        .trim();
    if final_image.eq_ignore_ascii_case("scratch")
        || final_image.to_ascii_lowercase().contains("nonroot")
    {
        return;
    }

    let is_stage_ref = get_prop(&final_from.properties, "is_stage_ref")
        .and_then(PropVal::as_bool)
        .unwrap_or(false);
    if is_stage_ref {
        let parent_stage = graph
            .resources
            .iter()
            .find(|r| {
                r.provider == "dockerfile"
                    && r.kind == "dockerfile.FROM"
                    && get_prop(&r.properties, "alias")
                        .and_then(PropVal::as_str)
                        .is_some_and(|a| a.eq_ignore_ascii_case(final_image))
            })
            .and_then(|r| get_prop(&r.properties, "stage").and_then(PropVal::as_i64));
        if let Some(ps) = parent_stage
            && let Some(parent_user) = last_user_in_stage(ps)
        {
            let u = get_prop(&parent_user.properties, "user")
                .and_then(PropVal::as_str)
                .unwrap_or("")
                .trim();
            if !is_root_user_spec(u) {
                return;
            }
        }
    }

    push_finding(
        findings,
        "MAPLE-DOCKER-004",
        None,
        final_from,
        None,
        "Final stage omits a non-root USER instruction (container defaults to root)".to_string(),
    );
}

fn has_embedded_secret_in_run(cmd: &str) -> bool {
    // 1. PEM private keys
    if cmd.contains("-----BEGIN") && cmd.contains("PRIVATE KEY-----") {
        return true;
    }

    // 2. High-confidence token prefixes
    for (prefix, min_suffix) in [
        ("ghp_", 8usize),
        ("gho_", 8),
        ("glpat-", 8),
        ("xoxb-", 8),
        ("AKIA", 12),
    ] {
        let mut search_from = 0;
        while let Some(pos) = cmd[search_from..].find(prefix) {
            let abs = search_from + pos;
            let after = &cmd[abs + prefix.len()..];
            let token_len = after
                .bytes()
                .take_while(|b| b.is_ascii_alphanumeric() || *b == b'_' || *b == b'-')
                .count();
            let valid_chars = if prefix == "AKIA" {
                after
                    .bytes()
                    .take(token_len)
                    .all(|b| b.is_ascii_uppercase() || b.is_ascii_digit())
            } else {
                true
            };
            if token_len >= min_suffix && valid_chars {
                return true;
            }
            search_from = abs + prefix.len();
        }
    }

    // 3. Embedded credentials in URLs: `https://user:pass@host` or `http://token@host`
    let lower = cmd.to_ascii_lowercase();
    for scheme in ["https://", "http://"] {
        let mut offset = 0;
        while let Some(pos) = lower[offset..].find(scheme) {
            let start = offset + pos + scheme.len();
            let rest = &cmd[start..];
            let authority_end = rest
                .find(|c: char| {
                    c == '/'
                        || c.is_whitespace()
                        || matches!(c, '"' | '\'' | '`' | ';' | '|' | '&' | ')' | '>' | '<')
                })
                .unwrap_or(rest.len());
            let authority = &rest[..authority_end];
            if let Some((userinfo, host)) = authority.rsplit_once('@')
                && !host.is_empty()
            {
                let is_var = |s: &str| {
                    s.contains('$')
                        || s.contains('{')
                        || s.contains('}')
                        || s.contains('<')
                        || s.contains('>')
                };
                if let Some((user, pass)) = userinfo.split_once(':') {
                    if (!pass.is_empty() && pass.len() >= 8 && !is_var(pass))
                        || (pass.is_empty() && user.len() >= 8 && !is_var(user))
                    {
                        return true;
                    }
                } else if userinfo.len() >= 8 && !is_var(userinfo) {
                    return true;
                }
            }
            offset = start;
        }
    }

    false
}

fn has_sudo_in_run(cmd: &str) -> bool {
    let normalized = cmd.replace("\\\r\n", " ").replace("\\\n", " ");
    for segment in normalized.split([';', '\n', '|']) {
        for part in segment.split("&&") {
            let mut iter = part.split_whitespace();
            for tok in iter.by_ref() {
                if tok.contains('=') && !tok.starts_with('-') {
                    continue;
                }
                let base = tok.rsplit('/').next().unwrap_or(tok);
                if base == "sudo" {
                    return true;
                }
                break;
            }
        }
    }
    false
}

fn find_uncleaned_pkg_cache(cmd: &str, pip_no_cache_env: bool) -> Option<&'static str> {
    let normalized = cmd.replace("\\\r\n", " ").replace("\\\n", " ");
    let lower = normalized.to_ascii_lowercase();
    let has_cache_mount = lower.contains("--mount=type=cache");

    // 1. apt-get install / apt install
    let has_apt_install = has_subcommand(&normalized, &["apt-get", "apt"], "install");
    if has_apt_install
        && !has_cache_mount
        && !lower.contains("/var/lib/apt/lists")
        && !lower.contains("apt-get clean")
        && !lower.contains("apt clean")
    {
        return Some("apt-get install");
    }

    // 2. apk add
    let has_apk_add = has_subcommand(&normalized, &["apk"], "add");
    if has_apk_add
        && !has_cache_mount
        && !lower.contains("--no-cache")
        && !lower.contains("/var/cache/apk")
    {
        return Some("apk add");
    }

    // 3. pip install / pip3 install / python -m pip install
    let has_pip_install = has_subcommand(&normalized, &["pip", "pip3"], "install")
        || has_python_m_pip_install(&normalized);
    if has_pip_install
        && !has_cache_mount
        && !pip_no_cache_env
        && !lower.contains("--no-cache-dir")
        && !lower.contains("pip_no_cache_dir")
        && !lower.contains(".cache/pip")
        && !lower.contains("/root/.cache")
    {
        return Some("pip install");
    }

    None
}

fn has_subcommand(cmd: &str, tools: &[&str], subcmd: &str) -> bool {
    for segment in cmd.split([';', '\n', '|']) {
        for part in segment.split("&&") {
            for sub in part.split("||") {
                let tokens: Vec<&str> = sub.split_whitespace().collect();
                let mut i = 0;
                while i < tokens.len()
                    && (tokens[i].contains('=') && !tokens[i].starts_with('-')
                        || tokens[i] == "sudo"
                        || tokens[i] == "env")
                {
                    i += 1;
                }
                if i >= tokens.len() {
                    continue;
                }
                let base = tokens[i].rsplit('/').next().unwrap_or(tokens[i]);
                if tools.contains(&base) {
                    for arg in &tokens[i + 1..] {
                        if arg.starts_with('-') {
                            continue;
                        }
                        if *arg == subcmd {
                            return true;
                        }
                        break;
                    }
                }
            }
        }
    }
    false
}

fn has_python_m_pip_install(cmd: &str) -> bool {
    for segment in cmd.split([';', '\n', '|']) {
        for part in segment.split("&&") {
            for sub in part.split("||") {
                let tokens: Vec<&str> = sub.split_whitespace().collect();
                for win in tokens.windows(3) {
                    if win[0] == "-m"
                        && (win[1] == "pip" || win[1] == "pip3")
                        && win[2] == "install"
                    {
                        return true;
                    }
                }
            }
        }
    }
    false
}

fn docker_expose_includes_ssh(spec: &str) -> bool {
    let port_part = spec.trim().split('/').next().unwrap_or("").trim();
    if let Ok(p) = port_part.parse::<u16>() {
        return p == 22;
    }
    if let Some((a, b)) = port_part.split_once('-')
        && let (Ok(from), Ok(to)) = (a.trim().parse::<u16>(), b.trim().parse::<u16>())
    {
        return from <= 22 && 22 <= to;
    }
    false
}

fn is_relative_docker_workdir(path: &str) -> bool {
    let cleaned = unquote(path);
    let t = cleaned.trim();
    if t.is_empty() {
        return false;
    }
    if t.starts_with('/') || t.starts_with('$') || t.starts_with("\\\\") {
        return false;
    }
    let bytes = t.as_bytes();
    !(bytes.len() >= 2 && bytes[0].is_ascii_alphabetic() && bytes[1] == b':')
}

fn is_sensitive_dockerfile_path(path: &str) -> bool {
    let lower = path.trim().to_ascii_lowercase();
    let basename = lower.rsplit('/').next().unwrap_or(&lower);
    if basename.contains("example") || basename.contains("sample") || basename.contains("template")
    {
        return false;
    }
    basename == ".env"
        || basename.starts_with(".env.")
        || basename == "id_rsa"
        || basename == "id_ed25519"
        || basename == "id_dsa"
        || basename.ends_with(".pem")
        || basename.ends_with(".key")
        || basename.ends_with(".p12")
        || basename.ends_with(".pfx")
        || basename == "credentials.json"
        || basename == "service-account.json"
        || basename == ".npmrc"
        || basename == ".netrc"
        || lower.ends_with(".aws/credentials")
}

fn is_curl_or_wget_piped_to_shell(cmd: &str) -> bool {
    // Collapse Dockerfile line continuations before splitting on `;`, `\n`, `&&`, and `||`.
    let normalized = cmd.replace("\\\r\n", " ").replace("\\\n", " ");
    for segment in normalized.split([';', '\n']) {
        for and_part in segment.split("&&") {
            for pipeline in and_part.split("||") {
                let stages: Vec<&str> = pipeline.split('|').collect();
                if stages.len() < 2 {
                    continue;
                }
                let mut saw_downloader = false;
                for stage in stages {
                    let lower = stage
                        .trim()
                        .trim_start_matches('&')
                        .trim()
                        .to_ascii_lowercase();
                    if saw_downloader && is_shell_interpreter_stage(&lower) {
                        return true;
                    }
                    if stage_has_downloader(&lower) {
                        saw_downloader = true;
                    }
                }
            }
        }
    }
    false
}

fn stage_has_downloader(stage_lower: &str) -> bool {
    stage_lower.split_whitespace().any(|tok| {
        tok == "curl" || tok == "wget" || tok.ends_with("/curl") || tok.ends_with("/wget")
    })
}

fn is_shell_interpreter_stage(stage_lower: &str) -> bool {
    let mut iter = stage_lower.split_whitespace().peekable();
    while let Some(&tok) = iter.peek() {
        if tok == "sudo" || tok == "env" || tok.contains('=') {
            iter.next();
            if tok == "sudo" || tok == "env" {
                while let Some(&flag) = iter.peek() {
                    if flag.starts_with('-') {
                        iter.next();
                    } else {
                        break;
                    }
                }
            }
        } else {
            break;
        }
    }
    let target_cmd = iter.next().unwrap_or("");
    matches!(
        target_cmd.rsplit('/').next().unwrap_or(target_cmd),
        "sh" | "bash" | "ash" | "dash" | "zsh" | "ksh" | "python" | "python3" | "perl" | "ruby"
    )
}

pub(super) fn has_tls_bypass_in_run(cmd: &str) -> bool {
    if cmd.contains("--insecure")
        || cmd.contains("--no-check-certificate")
        || cmd.contains("--trusted-host")
        || cmd.contains("GIT_SSL_NO_VERIFY=1")
        || cmd.contains("GIT_SSL_NO_VERIFY=true")
        || cmd.contains("NODE_TLS_REJECT_UNAUTHORIZED=0")
        || cmd.contains("strict-ssl false")
    {
        return true;
    }
    // Check `curl` with `-k` or combined short flag containing `k` (e.g. `curl -fsSLk`)
    for segment in cmd.split([';', '\n', '|']) {
        for sub in segment.split("&&") {
            let tokens: Vec<&str> = sub.split_whitespace().collect();
            let mut in_curl = false;
            for tok in tokens {
                if tok == "curl" || tok.ends_with("/curl") {
                    in_curl = true;
                    continue;
                }
                if in_curl {
                    if tok == "-k" {
                        return true;
                    }
                    if tok.starts_with('-')
                        && !tok.starts_with("--")
                        && tok.len() > 1
                        && tok[1..].bytes().all(|b| b.is_ascii_alphabetic())
                        && tok[1..].contains('k')
                    {
                        return true;
                    }
                }
            }
        }
    }
    false
}

fn has_insecure_chmod(cmd: &str) -> bool {
    let tokens: Vec<&str> = cmd.split_whitespace().collect();
    for (i, tok) in tokens.iter().enumerate() {
        if *tok == "chmod" || tok.ends_with("/chmod") {
            for arg in tokens.iter().skip(i + 1) {
                if arg.starts_with('-') {
                    continue;
                }
                if matches!(
                    *arg,
                    "777"
                        | "0777"
                        | "4755"
                        | "4777"
                        | "2755"
                        | "6755"
                        | "a+rwx"
                        | "u+s"
                        | "g+s"
                        | "+s"
                ) || arg.contains("u+s")
                    || arg.contains("g+s")
                    || arg.contains("a+rwx")
                {
                    return true;
                }
                break;
            }
        }
    }
    false
}

fn is_unpinned_docker_image(image: &str) -> bool {
    let t = image.trim();
    if t.is_empty() || t.eq_ignore_ascii_case("scratch") {
        return false;
    }
    // Digest-pinned images (`@sha256:...`) are immutable and safe.
    if t.contains("@sha256:") {
        return false;
    }
    // Strip registry port (e.g. `localhost:5000/repo:1.0` -> inspect last `/` segment).
    let last_seg = t.rsplit('/').next().unwrap_or(t);
    if let Some((_, tag)) = last_seg.split_once(':') {
        tag.eq_ignore_ascii_case("latest")
    } else {
        // Missing tag altogether (unless it's a pure build-arg variable like `$BASE_IMAGE`).
        !last_seg.starts_with('$')
    }
}
