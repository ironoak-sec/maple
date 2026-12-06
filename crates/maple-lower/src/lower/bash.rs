//! Bash command, pipeline, redirection, and variable expansion lowering.

use super::*;

pub(super) fn lower_bash_assign_str(fb: &mut FnBuilder<'_>, raw: &str, span: (u32, u32)) -> bool {
    let Some((lhs_raw, rhs_raw)) = raw.split_once('=') else {
        return false;
    };
    let lhs_trimmed = lhs_raw.trim();
    let (lhs_clean, is_append) = match lhs_trimmed.strip_suffix('+') {
        Some(stripped) => (stripped.trim(), true),
        None => (lhs_trimmed, false),
    };
    if lhs_clean.is_empty() || !is_simple_ident(lhs_clean) {
        return false;
    }
    let lhs_var = fb.get_or_alloc_var(lhs_clean);
    let rhs_trim = rhs_raw.trim();
    // Bash weak PRNG check (`rule_id = 18`, `CWE-338`): `$RANDOM` / `${RANDOM}` assigned to a
    // security/token/password/key/nonce/salt/session/secret variable.
    if rhs_trim.contains("$RANDOM") || rhs_trim.contains("${RANDOM}") {
        let ll = lhs_clean.to_ascii_lowercase();
        if ll.contains("token")
            || ll.contains("secret")
            || ll.contains("key")
            || ll.contains("pass")
            || ll.contains("pwd")
            || ll.contains("nonce")
            || ll.contains("salt")
            || ll.contains("session")
            || ll.contains("csrf")
            || ll.contains("otp")
            || ll.contains("auth")
            || ll.contains("pin")
            || ll.contains("iv")
            || ll.contains("seed")
            || ll.contains("rand")
            || ll.ends_with("_id")
            || ll == "id"
        {
            fb.push_direct(
                18,
                span,
                format!("Bash `$RANDOM` assigned to security-sensitive variable `{lhs_clean}`"),
                lhs_clean,
            );
        }
    }
    let val_var = lower_bash_value(fb, rhs_trim, span);
    fb.invalidate_copy_aliases(lhs_var);
    if is_append {
        fb.emit(
            MapleInst {
                op: OP_MERGE,
                aux: MERGE_STR_CONCAT,
                dst: lhs_var,
                src1: lhs_var,
                src2: val_var,
                imm: 0,
            },
            span,
        );
        fb.emit_merge_metadata(lhs_var, lhs_var, val_var);
    } else {
        fb.emit(
            MapleInst {
                op: OP_COPY,
                aux: 0,
                dst: lhs_var,
                src1: val_var,
                src2: 0,
                imm: 0,
            },
            span,
        );
        fb.emit_copy_metadata(lhs_var, val_var);
        // Copy-alias equivalence for pure simple variable expansions (`arg="$data"`, `arg=$data`,
        // `arg="${data}"`), enabling sound fallback-reassignment narrowing!
        let unq = rhs_trim
            .strip_prefix('"')
            .and_then(|s| s.strip_suffix('"'))
            .unwrap_or(rhs_trim)
            .trim();
        let is_pure_var_copy = unq.strip_prefix('$').is_some_and(|rest| {
            let core = rest
                .strip_prefix('{')
                .and_then(|s| s.strip_suffix('}'))
                .unwrap_or(rest);
            is_simple_ident(core)
        });
        if is_pure_var_copy && val_var != lhs_var {
            let root = fb
                .copy_alias_parent
                .get(&val_var)
                .copied()
                .unwrap_or(val_var);
            if root != lhs_var {
                fb.copy_alias_parent.insert(lhs_var, root);
            }
        }
    }
    true
}

pub(super) fn extract_bash_input_redirect_var(
    fb: &mut FnBuilder<'_>,
    node: NodeRef<'_, '_>,
) -> Option<u16> {
    let mut stack = vec![node];
    while let Some(cur) = stack.pop() {
        if cur.kind() == "redirect" {
            let mut is_input = false;
            let mut target_word = None;
            for ch in cur.children() {
                let ck = ch.kind();
                let ct = node_text(ch).trim();
                if ck == "redirect_<<<" || ck == "redirect_<" || matches!(ct, "<<<" | "<") {
                    is_input = true;
                } else if ck == "word" {
                    target_word = Some(ch);
                }
            }
            if is_input {
                if let Some(w) = target_word {
                    return Some(lower_bash_word(fb, w));
                }
                let raw = node_text(cur).trim();
                let stripped = raw
                    .strip_prefix("<<<")
                    .or_else(|| raw.strip_prefix('<'))
                    .unwrap_or("")
                    .trim();
                if !stripped.is_empty() {
                    return Some(lower_bash_value(fb, stripped, node_span(cur)));
                }
            }
            continue;
        }
        push_children_rev(&mut stack, cur);
    }
    None
}

pub(super) fn check_bash_net_redirects(
    fb: &mut FnBuilder<'_>,
    node: NodeRef<'_, '_>,
    span: (u32, u32),
) {
    let mut stack = vec![node];
    while let Some(cur) = stack.pop() {
        if cur.kind() == "redirect" {
            let raw = node_text(cur);
            if raw.contains("/dev/tcp/") || raw.contains("/dev/udp/") {
                let target_txt = cur
                    .children()
                    .find(|c| c.kind() == "word")
                    .map(|w| node_text(w).trim())
                    .unwrap_or_else(|| raw.trim());
                let v = lower_bash_value(fb, target_txt, node_span(cur));
                emit_sink_inst(fb, 5, HAZ_SSRF, None, v, span);
            }
            continue;
        }
        push_children_rev(&mut stack, cur);
    }
}

pub(super) fn lower_bash_command(fb: &mut FnBuilder<'_>, node: NodeRef<'_, '_>) {
    let span = node_span(node);
    let mut words = Vec::new();
    let mut assignments = Vec::new();
    let mut redirects = Vec::new();
    let mut stack = vec![node];
    while let Some(cur) = stack.pop() {
        if cur.kind() == "redirect" {
            redirects.push(cur);
            continue;
        }
        if cur.kind() == "word" {
            words.push(cur);
            continue;
        }
        if matches!(cur.kind(), "assignment" | "variable_assignment") {
            assignments.push(cur);
            continue;
        }
        if matches!(
            cur.kind(),
            "command_substitution" | "subshell" | "brace_group"
        ) {
            continue;
        }
        push_children_rev(&mut stack, cur);
    }

    // Check network redirects (`/dev/tcp/$host/80`, `/dev/udp/$host/53`) on `exec` or any command
    for &rnode in &redirects {
        check_bash_net_redirects(fb, rnode, span);
    }

    // Handle `local user_hook="$1"`, `export x="$1"`, `data+=...`, or bare `x="$1"`
    for assign_node in &assignments {
        let raw = node_text(*assign_node).trim();
        let _ = lower_bash_assign_str(fb, raw, node_span(*assign_node));
    }

    if words.is_empty() {
        return;
    }
    let cmd = node_text(words[0]).trim();
    let cmd_words_str: Vec<String> = words
        .iter()
        .map(|w| unquote_string(node_text(*w).trim()))
        .collect();
    check_bash_direct_command(fb, &cmd_words_str, span);
    if matches!(cmd, "exit" | "return") {
        fb.mark_terminated();
        return;
    }
    if matches!(cmd, "local" | "export" | "declare" | "readonly" | "typeset") {
        for &w in &words[1..] {
            let wt = node_text(w).trim();
            let _ = lower_bash_assign_str(fb, wt, node_span(w));
        }
        return;
    }
    if cmd == "printf" && words.len() >= 2 {
        // `printf -v <var> <fmt> <args...>` vs stdout `printf <fmt> <args...>`
        let mut idx = 1usize;
        let mut target_name: Option<&str> = None;
        while idx < words.len() {
            let wt = node_text(words[idx]).trim();
            if wt == "--" {
                idx += 1;
                break;
            }
            if wt == "-v" && idx + 1 < words.len() {
                target_name = Some(node_text(words[idx + 1]).trim());
                idx += 2;
                break;
            }
            if let Some(rest) = wt.strip_prefix("-v")
                && !rest.is_empty()
            {
                target_name = Some(rest);
                idx += 1;
                break;
            }
            if wt.starts_with('-') {
                idx += 1;
                continue;
            }
            break;
        }
        if let Some(tname) = target_name {
            if is_simple_ident(tname) && idx < words.len() {
                let fmt_word = words[idx];
                let val_words = &words[idx + 1..];
                let dst = fb.get_or_alloc_var(tname);
                if val_words.is_empty() {
                    let v = lower_bash_word(fb, fmt_word);
                    fb.emit(
                        MapleInst {
                            op: OP_COPY,
                            aux: 0,
                            dst,
                            src1: v,
                            src2: 0,
                            imm: 0,
                        },
                        span,
                    );
                    fb.emit_copy_metadata(dst, v);
                } else {
                    let mut val_vars = Vec::with_capacity(val_words.len());
                    for &vw in val_words {
                        val_vars.push(lower_bash_word(fb, vw));
                    }
                    let fmt_raw = unquote_string(node_text(fmt_word).trim());
                    let (parts, used_count) = split_format_parts(&fmt_raw, &val_vars);
                    let mut fmt_acc = emit_interleaved_str_parts(fb, &parts, span);
                    for &extra_v in val_vars.iter().skip(used_count) {
                        let tmp = fb.alloc_tmp();
                        fb.emit(
                            MapleInst {
                                op: OP_MERGE,
                                aux: MERGE_STR_CONCAT,
                                dst: tmp,
                                src1: fmt_acc,
                                src2: extra_v,
                                imm: 0,
                            },
                            span,
                        );
                        fb.emit_merge_metadata(tmp, fmt_acc, extra_v);
                        fmt_acc = tmp;
                    }
                    fb.emit(
                        MapleInst {
                            op: OP_COPY,
                            aux: 0,
                            dst,
                            src1: fmt_acc,
                            src2: 0,
                            imm: 0,
                        },
                        span,
                    );
                    fb.emit_copy_metadata(dst, fmt_acc);
                }
            }
            return;
        }
        // Inside non-`<top_level>` Bash functions, stdout `printf` acts as a command-substitution
        // return value (`OP_RETURN` without terminating subsequent commands in the function).
        if fb.name != "<top_level>" && idx < words.len() {
            let val_words = if idx + 1 < words.len() {
                &words[idx + 1..]
            } else {
                &words[idx..idx + 1]
            };
            let mut acc: Option<u16> = None;
            for &vw in val_words {
                let v = lower_bash_word(fb, vw);
                acc = Some(merge_bash_acc(fb, acc, v, span));
            }
            if let Some(res_v) = acc {
                emit_bash_stdout_return(fb, res_v, span);
            }
        }
        return;
    }
    if cmd == "echo" && fb.name != "<top_level>" && words.len() >= 2 {
        let mut acc: Option<u16> = None;
        for &w in &words[1..] {
            let wt = node_text(w).trim();
            if matches!(wt, "-n" | "-e" | "-E" | "-ne" | "-en") {
                continue;
            }
            let v = lower_bash_word(fb, w);
            acc = Some(merge_bash_acc(fb, acc, v, span));
        }
        if let Some(res_v) = acc {
            emit_bash_stdout_return(fb, res_v, span);
        }
        return;
    }
    if cmd == "read" && words.len() >= 2 {
        let mut inline_redir: Option<u16> = None;
        for &rnode in &redirects {
            if let Some(rv) = extract_bash_input_redirect_var(fb, rnode) {
                inline_redir = Some(rv);
            }
        }
        let source_redir = inline_redir.or(fb.pending_bash_redir_var);
        let mut targets = Vec::new();
        let mut i = 1usize;
        while i < words.len() {
            let wt = node_text(words[i]).trim();
            if matches!(wt, "-d" | "-n" | "-N" | "-p" | "-t" | "-u" | "-i" | "-a") {
                i += 2;
                continue;
            }
            if wt.starts_with('-') {
                i += 1;
                continue;
            }
            if is_simple_ident(wt) {
                targets.push(wt);
            }
            i += 1;
        }
        for target in targets {
            let v = fb.get_or_alloc_var(target);
            if let Some(rv) = source_redir {
                fb.emit(
                    MapleInst {
                        op: OP_COPY,
                        aux: 0,
                        dst: v,
                        src1: rv,
                        src2: 0,
                        imm: 0,
                    },
                    span,
                );
                fb.emit_copy_metadata(v, rv);
            } else {
                let mask = maple_abi::BIT_CLI_ARG | ALL_INJECTION_HAZ;
                fb.emit(
                    MapleInst {
                        op: OP_SOURCE,
                        aux: 0,
                        dst: v,
                        src1: 0,
                        src2: 0,
                        imm: mask,
                    },
                    span,
                );
                fb.var_source_mask.insert(v, mask);
            }
        }
        return;
    }
    if cmd == "cat"
        && words
            .iter()
            .skip(1)
            .any(|w| unquote_string(node_text(*w).trim()) == "/dev/stdin")
    {
        let dst = fb.alloc_tmp();
        let mask = maple_abi::BIT_HTTP_BODY | maple_abi::BIT_CLI_ARG | ALL_INJECTION_HAZ;
        fb.emit(
            MapleInst {
                op: OP_SOURCE,
                aux: 0,
                dst,
                src1: 0,
                src2: 0,
                imm: mask,
            },
            span,
        );
        fb.var_source_mask.insert(dst, mask);
        return;
    }
    if matches!(cmd, "eval" | "sh" | "bash") && words.len() >= 2 {
        for &w in &words[1..] {
            let wt = node_text(w).trim();
            if wt.starts_with('-') && wt.len() <= 4 {
                continue;
            }
            let v = lower_bash_word(fb, w);
            emit_sink_inst(fb, 2, HAZ_CMDI, Some("bash"), v, span);
        }
        return;
    }
    if matches!(cmd, "sqlite3" | "mysql" | "psql") && words.len() >= 2 {
        let mut i = 1usize;
        while i < words.len() {
            let wt = node_text(words[i]).trim();
            if matches!(wt, "-c" | "-e" | "--execute" | "--command") && i + 1 < words.len() {
                let v = lower_bash_word(fb, words[i + 1]);
                emit_sink_inst(fb, 1, HAZ_SQLI, Some("sql"), v, span);
                i += 2;
                continue;
            }
            if matches!(wt, "-u" | "-p" | "-h" | "-P" | "-d" | "-U" | "-D" | "-f") {
                i += 2;
                continue;
            }
            if wt.starts_with('-') {
                i += 1;
                continue;
            }
            let v = lower_bash_word(fb, words[i]);
            if !fb.var_const_str.contains_key(&v) {
                emit_sink_inst(fb, 1, HAZ_SQLI, Some("sql"), v, span);
            }
            i += 1;
        }
        return;
    }
    if matches!(cmd, "curl" | "wget") && words.len() >= 2 {
        let mut i = 1usize;
        while i < words.len() {
            let wt = node_text(words[i]).trim();
            if cmd == "curl"
                && (wt == "--data-urlencode" && i + 1 < words.len()
                    || wt.starts_with("--data-urlencode="))
            {
                let (val_word, raw_val, advance) =
                    if let Some(eq_rest) = wt.strip_prefix("--data-urlencode=") {
                        (words[i], eq_rest.trim(), 1usize)
                    } else {
                        (words[i + 1], node_text(words[i + 1]).trim(), 2usize)
                    };
                let is_double_quoted =
                    raw_val.len() >= 2 && raw_val.starts_with('"') && raw_val.ends_with('"');
                if is_double_quoted {
                    let inner = &raw_val[1..raw_val.len() - 1];
                    // Unprefixed `--data-urlencode "$x"` or `--data-urlencode="$x"` (no literal `name=`
                    // before `$`) lets attacker-controlled `@/etc/passwd` read arbitrary local files (CWE-22)!
                    let has_literal_eq_prefix = inner
                        .find('$')
                        .is_some_and(|dollar_pos| inner[..dollar_pos].contains('='));
                    if !has_literal_eq_prefix && inner.contains('$') {
                        let v = lower_bash_word(fb, val_word);
                        emit_sink_inst(fb, 4, HAZ_PATH, None, v, span);
                    }
                    i += advance;
                    continue;
                }
                // Unquoted `--data-urlencode $x` / `--data-urlencode=$x` allows word-splitting into
                // extra curl URLs/flags AND `@file` read -> check both!
                if raw_val.contains('$') {
                    let v = lower_bash_word(fb, val_word);
                    emit_sink_inst(fb, 4, HAZ_PATH, None, v, span);
                    emit_sink_inst(fb, 5, HAZ_SSRF, None, v, span);
                }
                i += advance;
                continue;
            }
            if matches!(
                wt,
                "-X" | "-H"
                    | "-d"
                    | "-o"
                    | "-O"
                    | "-A"
                    | "-u"
                    | "-m"
                    | "-T"
                    | "--request"
                    | "--header"
                    | "--data"
                    | "--data-raw"
                    | "--data-binary"
                    | "--output"
                    | "--output-document"
                    | "--max-time"
                    | "--connect-timeout"
                    | "--user-agent"
            ) {
                i += 2;
                continue;
            }
            if wt == "-k"
                || wt == "--insecure"
                || wt == "--no-check-certificate"
                || (cmd == "curl"
                    && wt.starts_with('-')
                    && !wt.starts_with("--")
                    && wt.contains('k'))
            {
                fb.push_direct(
                    19,
                    span,
                    format!("TLS certificate verification disabled via `{cmd} {wt}`"),
                    wt,
                );
                i += 1;
                continue;
            }
            if wt.starts_with('-') {
                i += 1;
                continue;
            }
            let v = lower_bash_word(fb, words[i]);
            emit_sink_inst(fb, 5, HAZ_SSRF, None, v, span);
            i += 1;
        }
        return;
    }
    if cmd == "xmllint" && words.len() >= 2 {
        let mut has_xxe_flag = false;
        let mut xxe_targets: Vec<u16> = Vec::new();
        let mut i = 1usize;
        while i < words.len() {
            let wt = node_text(words[i]).trim();
            if wt == "--xpath" && i + 1 < words.len() {
                let v = lower_bash_word(fb, words[i + 1]);
                emit_sink_inst(fb, 9, HAZ_XPATHI, None, v, span);
                i += 2;
                continue;
            }
            if matches!(wt, "--noent" | "--loaddtd" | "--dtdattr") {
                has_xxe_flag = true;
                i += 1;
                continue;
            }
            if wt.starts_with('-') {
                i += 1;
                continue;
            }
            let v = lower_bash_word(fb, words[i]);
            xxe_targets.push(v);
            i += 1;
        }
        if has_xxe_flag {
            if !xxe_targets.is_empty() {
                for tv in xxe_targets {
                    emit_sink_inst(fb, 7, HAZ_XXE, None, tv, span);
                }
            } else {
                for &rnode in &redirects {
                    if let Some(rv) = extract_bash_input_redirect_var(fb, rnode) {
                        emit_sink_inst(fb, 7, HAZ_XXE, None, rv, span);
                    }
                }
            }
        }
        return;
    }
    if cmd == "ldapsearch" && words.len() >= 2 {
        let mut i = 1usize;
        while i < words.len() {
            let wt = node_text(words[i]).trim();
            if matches!(
                wt,
                "-H" | "-h" | "-p" | "-D" | "-w" | "-b" | "-s" | "-a" | "-l" | "-z" | "-f" | "-o"
            ) {
                i += 2;
                continue;
            }
            if wt.starts_with('-') {
                i += 1;
                continue;
            }
            let v = lower_bash_word(fb, words[i]);
            if !fb.var_const_str.contains_key(&v) {
                emit_sink_inst(fb, 8, HAZ_LDAPI, None, v, span);
            }
            i += 1;
        }
        return;
    }
    if matches!(
        cmd,
        "cat" | "head" | "tail" | "rm" | "cp" | "mv" | "source" | "."
    ) && words.len() >= 2
    {
        let mut i = 1usize;
        while i < words.len() {
            let wt = node_text(words[i]).trim();
            if matches!(cmd, "head" | "tail") && matches!(wt, "-n" | "-c") {
                i += 2;
                continue;
            }
            if wt.starts_with('-') {
                i += 1;
                continue;
            }
            let unq = unquote_string(wt);
            if matches!(
                unq.as_str(),
                "/dev/stdin" | "/dev/null" | "/dev/stdout" | "/dev/stderr"
            ) {
                i += 1;
                continue;
            }
            let v = lower_bash_word(fb, words[i]);
            if !fb.var_const_str.contains_key(&v) {
                emit_sink_inst(fb, 4, HAZ_PATH, None, v, span);
            }
            i += 1;
        }
    }
}

fn check_bash_direct_command(fb: &mut FnBuilder<'_>, words: &[String], span: (u32, u32)) {
    let Some(cmd_raw) = words.first() else {
        return;
    };
    let cmd = cmd_raw.rsplit('/').next().unwrap_or(cmd_raw);
    let args = &words[1..];
    // Weak hash (`rule_id = 17`, CWE-328): `md5sum`, `sha1sum`, `openssl dgst -md5/-sha1`
    if matches!(cmd, "md5sum" | "sha1sum" | "md5" | "shasum") {
        let is_safe_shasum = cmd == "shasum"
            && args
                .windows(2)
                .any(|w| w[0] == "-a" && matches!(w[1].as_str(), "256" | "384" | "512"));
        if !is_safe_shasum {
            fb.push_direct(
                17,
                span,
                format!("Weak cryptographic hash command `{cmd}`"),
                cmd,
            );
        }
        return;
    }
    if cmd == "openssl" && !args.is_empty() {
        let sub = args[0].to_ascii_lowercase();
        let rest: Vec<String> = args[1..].iter().map(|s| s.to_ascii_lowercase()).collect();
        if (sub == "dgst" || sub == "md5" || sub == "sha1")
            && (matches!(sub.as_str(), "md5" | "sha1")
                || rest.iter().any(|a| matches!(a.as_str(), "-md5" | "-sha1")))
        {
            fb.push_direct(
                17,
                span,
                "Weak cryptographic hash algorithm in `openssl dgst`".to_string(),
                "openssl",
            );
        }
        if sub == "enc"
            && rest.iter().any(|a| {
                matches!(
                    a.as_str(),
                    "-des" | "-des3" | "-des-ede" | "-des-ede3" | "-rc4" | "-rc2" | "-bf"
                ) || a.ends_with("-ecb")
            })
        {
            fb.push_direct(
                16,
                span,
                "Weak cipher or ECB mode in `openssl enc`".to_string(),
                "openssl",
            );
        }
        return;
    }
    // Overly permissive world-writable file permissions (`rule_id = 35`): `chmod 777`, `chmod 0777`,
    // `chmod 666`, `chmod 0666`, `chmod a+rwx`, `chmod -R 777` (NOT `755`/`644`/`600`!).
    if cmd == "chmod" {
        for a in args {
            let trimmed = a.trim();
            if trimmed.starts_with('-') {
                continue;
            }
            let al = trimmed.to_ascii_lowercase();
            let is_world_writable = matches!(
                al.as_str(),
                "777" | "0777" | "666" | "0666" | "a+rwx" | "ugo+rwx" | "o+w" | "a+w" | "a=rwx"
            );
            if is_world_writable {
                fb.push_direct(
                    35,
                    span,
                    format!("Overly permissive world-writable permissions via `chmod {trimmed}`"),
                    trimmed,
                );
            }
            break;
        }
    }
}

fn lower_bash_word(fb: &mut FnBuilder<'_>, word: NodeRef<'_, '_>) -> u16 {
    lower_bash_value(fb, node_text(word).trim(), node_span(word))
}

fn lower_bash_value(fb: &mut FnBuilder<'_>, txt: &str, span: (u32, u32)) -> u16 {
    // Single-quoted strings in Bash do not expand variables.
    if txt.len() >= 2 && txt.starts_with('\'') && txt.ends_with('\'') {
        return fb.emit_const_str(&txt[1..txt.len() - 1], span);
    }
    // Strip surrounding double quotes (`"$user_hook"` -> `$user_hook`, `"$1"` -> `$1`)
    let inner = txt
        .strip_prefix('"')
        .and_then(|s| s.strip_suffix('"'))
        .unwrap_or(txt)
        .trim();

    // Command substitution `$(...)` / `` `...` ``:
    // 1. Direct security checks on every pipeline stage (`$(echo "$x" | md5sum)`, `$(curl -k ...)`).
    // 2. `basename -- "$data"` / `basename "$data"` -> Path traversal sanitizer (`HAZ_PATH`)!
    // 3. Stdin-reading command/pipeline -> tainted stdin/HTTP body source.
    // 4. Bash helper function invocation (`$(make_reader)`, `$(helper "$x")`) -> `OP_CALL_SUMMARY`.
    if let Some(sub_cmd) = inner
        .strip_prefix("$(")
        .and_then(|s| s.strip_suffix(')'))
        .or_else(|| inner.strip_prefix('`').and_then(|s| s.strip_suffix('`')))
    {
        for stage in sub_cmd.split('|') {
            let stoks = tokenize_bash_stage(stage.trim());
            let swords: Vec<String> = stoks.iter().map(|(s, _)| s.clone()).collect();
            check_bash_direct_command(fb, &swords, span);
            if let Some(first) = swords.first()
                && matches!(first.as_str(), "curl" | "wget")
            {
                for w in &swords[1..] {
                    if w == "-k"
                        || w == "--insecure"
                        || w == "--no-check-certificate"
                        || (first == "curl"
                            && w.starts_with('-')
                            && !w.starts_with("--")
                            && w.contains('k'))
                    {
                        fb.push_direct(
                            19,
                            span,
                            format!("TLS certificate verification disabled via `{first} {w}`"),
                            w,
                        );
                    }
                }
            }
        }
        let first_stage = split_bash_first_pipeline_stage(sub_cmd);
        let stage_tokens = tokenize_bash_stage(first_stage);
        // `basename -- "$data"` / `basename "$data"`: strips directory traversal components (`HAZ_PATH`)!
        if stage_tokens.first().is_some_and(|(tok, is_sq)| {
            !*is_sq && (tok == "basename" || tok.ends_with("/basename"))
        }) {
            let mut idx = 1usize;
            while idx < stage_tokens.len() {
                let (ref tok, is_sq) = stage_tokens[idx];
                if !is_sq && tok == "--" {
                    idx += 1;
                    break;
                }
                if !is_sq && tok == "-s" {
                    idx += 2;
                    continue;
                }
                if !is_sq && tok.starts_with('-') {
                    idx += 1;
                    continue;
                }
                break;
            }
            if let Some((arg_raw, is_sq)) = stage_tokens.get(idx) {
                let src_v = if *is_sq {
                    fb.emit_const_str(arg_raw, span)
                } else {
                    lower_bash_value(fb, arg_raw, span)
                };
                let dst = fb.alloc_tmp();
                fb.emit(
                    MapleInst {
                        op: OP_SANITIZE,
                        aux: 0,
                        dst,
                        src1: src_v,
                        src2: 0,
                        imm: HAZ_PATH,
                    },
                    span,
                );
                fb.emit_copy_metadata(dst, src_v);
                let cs = MapleCharSet128::ALL.difference(MapleCharSet128::from_bytes(b"/\\"));
                let mask_idx = fb.intern_charset_mask(cs);
                let narrowed = fb.alloc_tmp();
                fb.emit(
                    MapleInst {
                        op: OP_CHARSET_INTERSECT,
                        aux: 0,
                        dst: narrowed,
                        src1: dst,
                        src2: 0,
                        imm: mask_idx,
                    },
                    span,
                );
                fb.emit_copy_metadata(narrowed, dst);
                return narrowed;
            }
        }
        /// Splits a Bash pipeline command on unquoted top-level `|` characters (respecting `'...'`,
        /// `"..."`, and `\` escapes outside single quotes).
        fn split_bash_pipeline_stages(cmd: &str) -> Vec<&str> {
            let b = cmd.as_bytes();
            let mut stages = Vec::new();
            let mut start = 0usize;
            let mut i = 0usize;
            let mut in_sq = false;
            let mut in_dq = false;
            while i < b.len() {
                let ch = b[i];
                if in_sq {
                    if ch == b'\'' {
                        in_sq = false;
                    }
                    i += 1;
                    continue;
                }
                if ch == b'\\' && i + 1 < b.len() {
                    i += 2;
                    continue;
                }
                if ch == b'"' {
                    in_dq = !in_dq;
                    i += 1;
                    continue;
                }
                if !in_dq && ch == b'\'' {
                    in_sq = true;
                    i += 1;
                    continue;
                }
                if !in_dq && ch == b'|' {
                    stages.push(cmd[start..i].trim());
                    start = i + 1;
                }
                i += 1;
            }
            stages.push(cmd[start..].trim());
            stages
        }

        /// Parses a single `sed` `s<d>pat<d>repl<d>[flags]` command, returning `(pat, repl)`.
        fn parse_sed_subst_cmd(cmd: &str) -> Option<(&str, &str)> {
            let t = cmd.trim();
            let rest = t.strip_prefix('s')?;
            let b = rest.as_bytes();
            let delim = *b.first()?;
            if !matches!(delim, b'|' | b'/' | b'#' | b',' | b'@' | b':') {
                return None;
            }
            let mut i = 1usize;
            let mut d2 = None;
            while i < b.len() {
                if b[i] == b'\\' && i + 1 < b.len() {
                    i += 2;
                    continue;
                }
                if b[i] == delim {
                    d2 = Some(i);
                    break;
                }
                i += 1;
            }
            let d2 = d2?;
            let pat = &rest[1..d2];
            let mut j = d2 + 1;
            let mut d3 = None;
            while j < b.len() {
                if b[j] == b'\\' && j + 1 < b.len() {
                    j += 2;
                    continue;
                }
                if b[j] == delim {
                    d3 = Some(j);
                    break;
                }
                j += 1;
            }
            let d3 = d3?;
            let repl = &rest[d2 + 1..d3];
            let flags = &rest[d3 + 1..];
            if !flags.bytes().all(|f| matches!(f, b'g' | b'i' | b'I')) {
                return None;
            }
            Some((pat, repl))
        }

        /// Strictly validates a 2-stage Bash RFC 3986 authority extraction pipeline:
        /// `printf '%s' "$url" | sed -E 's|^[a-zA-Z]+://||; s|[/?#].*||'` (or `echo [-n] "$url" | sed ...`).
        /// Rejects 3+ stage pipes, arbitrary stage-1 commands, non-empty replacements, or malformed `sed` scripts.
        fn extract_bash_sed_url_authority_src(sub_cmd: &str) -> Option<String> {
            let stages = split_bash_pipeline_stages(sub_cmd);
            if stages.len() != 2 {
                return None;
            }
            let s1_toks = tokenize_bash_stage(stages[0]);
            let extract_var = |(tok, is_sq): &(String, bool)| -> Option<String> {
                if *is_sq {
                    return None;
                }
                let t = tok
                    .strip_prefix('"')
                    .and_then(|s| s.strip_suffix('"'))
                    .unwrap_or(tok);
                let rest = t.strip_prefix('$')?;
                let core = rest
                    .strip_prefix('{')
                    .and_then(|s| s.strip_suffix('}'))
                    .unwrap_or(rest);
                is_simple_ident(core).then(|| core.to_string())
            };
            let src_var_name = match s1_toks.as_slice() {
                [(cmd, false), (fmt, _), val] if cmd == "printf" && fmt == "%s" => {
                    extract_var(val)?
                }
                [(cmd, false), val] if cmd == "echo" => extract_var(val)?,
                [(cmd, false), (flag, false), val]
                    if cmd == "echo" && matches!(flag.as_str(), "-n" | "--") =>
                {
                    extract_var(val)?
                }
                _ => return None,
            };

            let s2_toks = tokenize_bash_stage(stages[1]);
            let (sed_cmd, sed_sq) = s2_toks.first()?;
            if *sed_sq || !(sed_cmd == "sed" || sed_cmd.ends_with("/sed")) {
                return None;
            }
            let mut scripts: Vec<&str> = Vec::new();
            let mut idx = 1usize;
            while idx < s2_toks.len() {
                let (ref tok, is_sq) = s2_toks[idx];
                if !is_sq && matches!(tok.as_str(), "-E" | "-r") {
                    idx += 1;
                    continue;
                }
                if !is_sq && tok == "-e" {
                    let (next_script, _) = s2_toks.get(idx + 1)?;
                    scripts.push(next_script.as_str());
                    idx += 2;
                    continue;
                }
                if !is_sq && tok.starts_with('-') {
                    return None;
                }
                scripts.push(tok.as_str());
                idx += 1;
            }
            if scripts.is_empty() {
                return None;
            }
            let mut saw_scheme_strip = false;
            let mut saw_path_strip = false;
            for script in scripts {
                for piece in script.split([';', '\n']) {
                    let p = piece.trim();
                    if p.is_empty() {
                        continue;
                    }
                    let (pat, repl) = parse_sed_subst_cmd(p)?;
                    if !repl.is_empty() {
                        return None;
                    }
                    if matches!(
                        pat,
                        "^[a-zA-Z]+://"
                            | "^[a-zA-Z][a-zA-Z0-9+.-]*://"
                            | "^[a-zA-Z0-9+.-]+://"
                            | "^https?://"
                            | "^https\\?://"
                    ) {
                        saw_scheme_strip = true;
                    } else if matches!(pat, "[/?#].*" | "[/?#].*$") {
                        saw_path_strip = true;
                    } else {
                        return None;
                    }
                }
            }
            (saw_scheme_strip && saw_path_strip).then_some(src_var_name)
        }

        // Bash RFC 3986 authority extraction pipeline:
        // Strictly 2-stage `printf '%s' "$url" | sed -E 's|^[a-zA-Z]+://||; s|[/?#].*||'`.
        // Preserves FULL taint (never clears any hazard here!), while recording
        // `bash_url_authority_from[dst] = src_url` so downstream `@`-rejection + anchored host
        // regex + prior `^https?://` scheme check can prove SSRF/Redirect origin confinement!
        if let Some(src_var_name) = extract_bash_sed_url_authority_src(sub_cmd) {
            let src_v = fb.get_or_alloc_var(&src_var_name);
            let dst = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_COPY,
                    aux: 0,
                    dst,
                    src1: src_v,
                    src2: 0,
                    imm: 0,
                },
                span,
            );
            fb.emit_copy_metadata(dst, src_v);
            fb.record_derived_from(dst, src_v);
            fb.bash_url_authority_from.insert(dst, src_v);
            return dst;
        }
        let parts: Vec<&str> = sub_cmd.split_whitespace().collect();
        if (parts.len() >= 2 && parts[0] == "cat" && parts[1] == "/dev/stdin")
            || is_bash_stdin_filter_stage(first_stage, &stage_tokens)
        {
            let dst = fb.alloc_tmp();
            let mask = maple_abi::BIT_HTTP_BODY | maple_abi::BIT_CLI_ARG | ALL_INJECTION_HAZ;
            fb.emit(
                MapleInst {
                    op: OP_SOURCE,
                    aux: 0,
                    dst,
                    src1: 0,
                    src2: 0,
                    imm: mask,
                },
                span,
            );
            fb.var_source_mask.insert(dst, mask);
            return dst;
        }
        if let Some((cmd_tok, false)) = stage_tokens.first()
            && is_simple_ident(cmd_tok)
            && !is_bash_builtin_or_external_cmd(cmd_tok)
        {
            let mut arg_vars = Vec::new();
            for (arg_raw, is_sq) in &stage_tokens[1..] {
                let av = if *is_sq {
                    fb.emit_const_str(arg_raw, span)
                } else {
                    lower_bash_value(fb, arg_raw, span)
                };
                arg_vars.push(av);
            }
            let capped = arg_vars.len().min(MAPLE_MAX_PARAMS);
            let mut arg_param_map = [MAPLE_ARG_NONE; MAPLE_MAX_PARAMS];
            let mut arg_sanitize_mask = 0u64;
            for (idx, &av) in arg_vars.iter().take(capped).enumerate() {
                fb.emit(
                    MapleInst {
                        op: OP_ARG,
                        aux: idx as u8,
                        dst: 0,
                        src1: av,
                        src2: 0,
                        imm: 0,
                    },
                    span,
                );
                if let Some(&p) = fb.var_param_origin.get(&av) {
                    arg_param_map[idx] = p;
                }
                if let Some(&sm) = fb.var_sanitize_mask.get(&av) {
                    arg_sanitize_mask |= sm;
                }
            }
            let ret_var = fb.alloc_tmp();
            let (blk, local_off) = fb.emit(
                MapleInst {
                    op: OP_CALL_SUMMARY,
                    aux: capped as u8,
                    dst: ret_var,
                    src1: u16::MAX,
                    src2: 0,
                    imm: u32::MAX as u64,
                },
                span,
            );
            let cs_idx = fb.call_sites.len();
            fb.call_sites.push(PendingCallSite {
                inst_idx: 0,
                block_idx: blk as u16,
                callee_raw: cmd_tok.clone(),
                receiver_name: None,
                receiver_type: None,
                method_name: cmd_tok.clone(),
                receiver_var: None,
                arg_vars,
                arg_kw_names: Vec::new(),
                ret_var,
                arg_param_map,
                arg_sanitize_mask,
                ret_reaches_caller_ret: false,
                start_byte: span.0,
                end_byte: span.1,
                resolved_targets: Vec::new(),
                receiver_source_call: None,
                speculative_sink_insts: Vec::new(),
            });
            fb.call_locs.push((cs_idx, blk, local_off));
            fb.var_from_call.insert(ret_var, cs_idx);
            return ret_var;
        }
    }

    if let Some(mask) = catalog::classify_source_expr("bash", inner) {
        let dst = fb.alloc_tmp();
        fb.emit(
            MapleInst {
                op: OP_SOURCE,
                aux: 0,
                dst,
                src1: 0,
                src2: 0,
                imm: mask,
            },
            span,
        );
        fb.var_source_mask.insert(dst, mask);
        return dst;
    }
    if let Some(var) = inner.strip_prefix('$') {
        let stripped = var
            .strip_prefix('{')
            .and_then(|s| s.strip_suffix('}'))
            .unwrap_or(var);
        let name = stripped
            .split([':', '-', '+', '=', '?', '/', '#', '%'])
            .next()
            .unwrap_or(stripped)
            .trim();
        if is_simple_ident(name) {
            let v = fb.get_or_alloc_var(name);
            // Bash port-stripping parameter expansion (`${_authority%%:*}` / `${_authority%:*}`):
            // propagate `(auth_v, url_v)` into `bash_url_host_auth` while preserving full taint!
            if var.starts_with('{')
                && (stripped.ends_with("%%:*}")
                    || stripped.ends_with("%%:*")
                    || stripped.ends_with("%:*"))
                && let Some(&url_v) = fb.bash_url_authority_from.get(&v)
            {
                let dst = fb.alloc_tmp();
                fb.emit(
                    MapleInst {
                        op: OP_COPY,
                        aux: 0,
                        dst,
                        src1: v,
                        src2: 0,
                        imm: 0,
                    },
                    span,
                );
                fb.emit_copy_metadata(dst, v);
                fb.bash_url_host_auth.insert(dst, (v, url_v));
                return dst;
            }
            return v;
        }
    }

    // Handle embedded `$1`..`$9` / `$var` / `${var}` / `$(...)` / `` `...` `` inside a larger double-quoted string
    if inner.contains('$') || inner.contains('`') {
        let mut parts: Vec<StrPart> = Vec::new();
        let mut cur_const = String::new();
        let mut has_var = false;
        let bytes = inner.as_bytes();
        let mut idx = 0;
        while idx < bytes.len() {
            if bytes[idx] == b'`' {
                let mut j = idx + 1;
                while j < bytes.len() {
                    if bytes[j] == b'\\' && j + 1 < bytes.len() {
                        j += 2;
                        continue;
                    }
                    if bytes[j] == b'`' {
                        j += 1;
                        break;
                    }
                    j += 1;
                }
                if j > idx + 1 && bytes[j - 1] == b'`' && (idx > 0 || j < bytes.len()) {
                    if !cur_const.is_empty() {
                        parts.push(StrPart::Const(std::mem::take(&mut cur_const)));
                    }
                    let sub_v = lower_bash_value(fb, &inner[idx..j], span);
                    parts.push(StrPart::Var(sub_v));
                    has_var = true;
                    idx = j;
                    continue;
                }
            }
            if bytes[idx] == b'$' && idx + 1 < bytes.len() {
                let next = bytes[idx + 1];
                if next == b'(' {
                    let mut depth_p = 1usize;
                    let mut j = idx + 2;
                    while j < bytes.len() && depth_p > 0 {
                        if bytes[j] == b'(' {
                            depth_p += 1;
                        } else if bytes[j] == b')' {
                            depth_p -= 1;
                        }
                        j += 1;
                    }
                    if depth_p == 0 && (idx > 0 || j < bytes.len()) {
                        if !cur_const.is_empty() {
                            parts.push(StrPart::Const(std::mem::take(&mut cur_const)));
                        }
                        let sub_v = lower_bash_value(fb, &inner[idx..j], span);
                        parts.push(StrPart::Var(sub_v));
                        has_var = true;
                        idx = j;
                        continue;
                    }
                }
                if next.is_ascii_digit() || matches!(next, b'@' | b'*') {
                    if !cur_const.is_empty() {
                        parts.push(StrPart::Const(std::mem::take(&mut cur_const)));
                    }
                    let src_v = fb.alloc_tmp();
                    let mask = maple_abi::BIT_CLI_ARG | ALL_INJECTION_HAZ;
                    fb.emit(
                        MapleInst {
                            op: OP_SOURCE,
                            aux: 0,
                            dst: src_v,
                            src1: 0,
                            src2: 0,
                            imm: mask,
                        },
                        span,
                    );
                    fb.var_source_mask.insert(src_v, mask);
                    parts.push(StrPart::Var(src_v));
                    has_var = true;
                    idx += 2;
                    continue;
                }
                if next == b'{'
                    && let Some(rel_end) = inner[idx + 2..].find('}')
                {
                    if !cur_const.is_empty() {
                        parts.push(StrPart::Const(std::mem::take(&mut cur_const)));
                    }
                    let tok = &inner[idx + 2..idx + 2 + rel_end];
                    let v = if tok.as_bytes().first().is_some_and(u8::is_ascii_digit) {
                        let src_v = fb.alloc_tmp();
                        let mask = maple_abi::BIT_CLI_ARG | ALL_INJECTION_HAZ;
                        fb.emit(
                            MapleInst {
                                op: OP_SOURCE,
                                aux: 0,
                                dst: src_v,
                                src1: 0,
                                src2: 0,
                                imm: mask,
                            },
                            span,
                        );
                        fb.var_source_mask.insert(src_v, mask);
                        src_v
                    } else {
                        let vn = tok
                            .split([':', '-', '+', '=', '?', '/', '#', '%'])
                            .next()
                            .unwrap_or(tok)
                            .trim();
                        if catalog::is_cgi_http_env_var(vn) {
                            let src_v = fb.alloc_tmp();
                            let mask = maple_abi::BIT_HTTP_HEADER
                                | maple_abi::BIT_HTTP_PARAM
                                | ALL_INJECTION_HAZ;
                            fb.emit(
                                MapleInst {
                                    op: OP_SOURCE,
                                    aux: 0,
                                    dst: src_v,
                                    src1: 0,
                                    src2: 0,
                                    imm: mask,
                                },
                                span,
                            );
                            fb.var_source_mask.insert(src_v, mask);
                            src_v
                        } else {
                            fb.get_or_alloc_var(vn)
                        }
                    };
                    parts.push(StrPart::Var(v));
                    has_var = true;
                    idx += 3 + rel_end;
                    continue;
                }
                if next.is_ascii_alphabetic() || next == b'_' {
                    if !cur_const.is_empty() {
                        parts.push(StrPart::Const(std::mem::take(&mut cur_const)));
                    }
                    let start = idx + 1;
                    let mut j = start;
                    while j < bytes.len() && (bytes[j].is_ascii_alphanumeric() || bytes[j] == b'_')
                    {
                        j += 1;
                    }
                    let vn = &inner[start..j];
                    let v = if catalog::is_cgi_http_env_var(vn) {
                        let src_v = fb.alloc_tmp();
                        let mask = maple_abi::BIT_HTTP_HEADER
                            | maple_abi::BIT_HTTP_PARAM
                            | ALL_INJECTION_HAZ;
                        fb.emit(
                            MapleInst {
                                op: OP_SOURCE,
                                aux: 0,
                                dst: src_v,
                                src1: 0,
                                src2: 0,
                                imm: mask,
                            },
                            span,
                        );
                        fb.var_source_mask.insert(src_v, mask);
                        src_v
                    } else {
                        fb.get_or_alloc_var(vn)
                    };
                    parts.push(StrPart::Var(v));
                    has_var = true;
                    idx = j;
                    continue;
                }
            }
            if let Some(ch) = inner[idx..].chars().next() {
                cur_const.push(ch);
                idx += ch.len_utf8();
            } else {
                break;
            }
        }
        if has_var {
            if !cur_const.is_empty() {
                parts.push(StrPart::Const(cur_const));
            }
            return emit_interleaved_str_parts(fb, &parts, span);
        }
    }

    fb.emit_const_str(inner, span)
}

fn merge_bash_acc(fb: &mut FnBuilder<'_>, acc: Option<u16>, next: u16, span: (u32, u32)) -> u16 {
    match acc {
        None => next,
        Some(prev) => {
            let tmp = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_MERGE,
                    aux: MERGE_STR_CONCAT,
                    dst: tmp,
                    src1: prev,
                    src2: next,
                    imm: 0,
                },
                span,
            );
            fb.emit_merge_metadata(tmp, prev, next);
            tmp
        }
    }
}

/// Emits `OP_RETURN` for Bash function stdout output (`printf` without `-v` / `echo`) WITHOUT
/// marking the current block terminated, so subsequent commands in the same Bash function still execute.
fn emit_bash_stdout_return(fb: &mut FnBuilder<'_>, ret_var: u16, span: (u32, u32)) {
    if let Some(&cs_idx) = fb.var_from_call.get(&ret_var)
        && let Some(cs) = fb.call_sites.get_mut(cs_idx)
    {
        cs.ret_reaches_caller_ret = true;
    }
    fb.emit(
        MapleInst {
            op: OP_RETURN,
            aux: 0,
            dst: 0,
            src1: ret_var,
            src2: 0,
            imm: 0,
        },
        span,
    );
}

/// Extracts Bash variable names referenced via `$var` / `${var...}` in `text`.
pub(super) fn extract_bash_referenced_vars(text: &str) -> Vec<String> {
    let mut out = Vec::new();
    let bytes = text.as_bytes();
    let mut i = 0usize;
    let mut in_single_quote = false;
    while i < bytes.len() {
        let b = bytes[i];
        if b == b'\'' {
            in_single_quote = !in_single_quote;
            i += 1;
            continue;
        }
        if !in_single_quote && b == b'$' && i + 1 < bytes.len() {
            let next = bytes[i + 1];
            if next == b'{'
                && let Some(rel_end) = text[i + 2..].find('}')
            {
                let tok = &text[i + 2..i + 2 + rel_end];
                let name = tok
                    .split([':', '-', '+', '=', '?', '/', '#', '%'])
                    .next()
                    .unwrap_or(tok)
                    .trim();
                if is_simple_ident(name) && !out.iter().any(|s| s == name) {
                    out.push(name.to_string());
                }
                i += 3 + rel_end;
                continue;
            }
            if next.is_ascii_alphabetic() || next == b'_' {
                let start = i + 1;
                let mut j = start;
                while j < bytes.len() && (bytes[j].is_ascii_alphanumeric() || bytes[j] == b'_') {
                    j += 1;
                }
                let name = &text[start..j];
                if !out.iter().any(|s| s == name) {
                    out.push(name.to_string());
                }
                i = j;
                continue;
            }
        }
        i += 1;
    }
    out
}

/// Seeds Bash dynamic-scope variables from an enclosing scope's tainted variables into `fb`
/// whenever they are referenced inside `body`.
pub(super) fn seed_bash_dynamic_scope_vars(
    fb: &mut FnBuilder<'_>,
    enclosing_taint: &HashMap<String, u64>,
    body: NodeRef<'_, '_>,
    span: (u32, u32),
) {
    for vn in extract_bash_referenced_vars(node_text(body)) {
        if let Some(&mask) = enclosing_taint.get(&vn)
            && mask != 0
        {
            let v = fb.get_or_alloc_var(&vn);
            fb.emit(
                MapleInst {
                    op: OP_SOURCE,
                    aux: 0,
                    dst: v,
                    src1: 0,
                    src2: 0,
                    imm: mask,
                },
                span,
            );
            fb.var_source_mask.insert(v, mask);
        }
    }
}

/// Extracts the first pipeline stage of a Bash command substitution respecting single/double quotes.
fn split_bash_first_pipeline_stage(cmd: &str) -> &str {
    let bytes = cmd.as_bytes();
    let mut in_sq = false;
    let mut in_dq = false;
    let mut i = 0usize;
    while i < bytes.len() {
        let b = bytes[i];
        if b == b'\\' && !in_sq {
            i += 2;
            continue;
        }
        if b == b'\'' && !in_dq {
            in_sq = !in_sq;
        } else if b == b'"' && !in_sq {
            in_dq = !in_dq;
        } else if !in_sq && !in_dq && b == b'|' {
            return cmd[..i].trim();
        }
        i += 1;
    }
    cmd.trim()
}

/// Tokenizes a single Bash pipeline stage into `(token, was_single_quoted)` pairs.
fn tokenize_bash_stage(stage: &str) -> Vec<(String, bool)> {
    let mut out = Vec::new();
    let bytes = stage.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        while i < bytes.len() && bytes[i].is_ascii_whitespace() {
            i += 1;
        }
        if i >= bytes.len() {
            break;
        }
        if bytes[i] == b'\'' {
            let start = i + 1;
            i += 1;
            while i < bytes.len() && bytes[i] != b'\'' {
                i += 1;
            }
            out.push((stage[start..i].to_string(), true));
            if i < bytes.len() {
                i += 1;
            }
            continue;
        }
        if bytes[i] == b'"' {
            let start = i;
            i += 1;
            while i < bytes.len() && bytes[i] != b'"' {
                if bytes[i] == b'\\' && i + 1 < bytes.len() {
                    i += 2;
                } else {
                    i += 1;
                }
            }
            if i < bytes.len() {
                i += 1;
            }
            out.push((stage[start..i].to_string(), false));
            continue;
        }
        let start = i;
        while i < bytes.len() && !bytes[i].is_ascii_whitespace() {
            if bytes[i] == b'\\' && i + 1 < bytes.len() {
                i += 2;
            } else {
                i += 1;
            }
        }
        out.push((stage[start..i].to_string(), false));
    }
    out
}

/// Returns true if the first stage of a Bash command substitution is a stdin-reading filter
/// (`tr`, `grep`, `sed`, `awk`, `cut`, `jq`, `cat`, `head`, `tail`) with NO unquoted `$var`
/// reference and NO regular file path operand.
fn is_bash_stdin_filter_stage(stage: &str, tokens: &[(String, bool)]) -> bool {
    let Some((cmd, false)) = tokens.first() else {
        return false;
    };
    let cmd = cmd.as_str();
    if !matches!(
        cmd,
        "tr" | "grep"
            | "egrep"
            | "fgrep"
            | "sed"
            | "awk"
            | "gawk"
            | "mawk"
            | "cut"
            | "jq"
            | "cat"
            | "head"
            | "tail"
    ) {
        return false;
    }
    // If an unquoted `$var` / `$1` is already referenced in the first stage, let variable
    // propagation handle it rather than synthesizing a fresh stdin source.
    for (tok, is_sq) in &tokens[1..] {
        if !*is_sq && tok.contains('$') {
            return false;
        }
    }
    // Check for explicit file redirection `< file` (allow `/dev/stdin`, reject regular files).
    if stage.contains('<') && !stage.contains("/dev/stdin") {
        return false;
    }
    let is_stdin_operand = |t: &str| matches!(t, "-" | "/dev/stdin");
    match cmd {
        // `tr` never takes file operands — it always reads stdin.
        "tr" => true,
        "cat" => {
            let mut has_file = false;
            for (tok, is_sq) in &tokens[1..] {
                if !*is_sq && tok.starts_with('-') && tok != "-" {
                    continue;
                }
                if !is_stdin_operand(tok) {
                    has_file = true;
                    break;
                }
            }
            !has_file
        }
        "head" | "tail" => {
            let mut i = 1usize;
            while i < tokens.len() {
                let (tok, is_sq) = &tokens[i];
                if !*is_sq && matches!(tok.as_str(), "-n" | "-c") {
                    i += 2;
                    continue;
                }
                if !*is_sq && tok.starts_with('-') && tok != "-" {
                    i += 1;
                    continue;
                }
                if !is_stdin_operand(tok) {
                    return false;
                }
                i += 1;
            }
            true
        }
        "cut" => {
            let mut i = 1usize;
            while i < tokens.len() {
                let (tok, is_sq) = &tokens[i];
                if !*is_sq && matches!(tok.as_str(), "-d" | "-f" | "-c" | "-b") {
                    i += 2;
                    continue;
                }
                if !*is_sq && tok.starts_with('-') && tok != "-" {
                    i += 1;
                    continue;
                }
                if !is_stdin_operand(tok) {
                    return false;
                }
                i += 1;
            }
            true
        }
        "grep" | "egrep" | "fgrep" => {
            let mut has_pattern = false;
            let mut i = 1usize;
            while i < tokens.len() {
                let (tok, is_sq) = &tokens[i];
                if !*is_sq && tok == "-e" {
                    has_pattern = true;
                    i += 2;
                    continue;
                }
                if !*is_sq && matches!(tok.as_str(), "-f" | "-m" | "-A" | "-B" | "-C") {
                    if tok == "-f" {
                        has_pattern = true;
                    }
                    i += 2;
                    continue;
                }
                if !*is_sq && tok.starts_with('-') && tok != "-" {
                    i += 1;
                    continue;
                }
                if !has_pattern {
                    has_pattern = true;
                    i += 1;
                    continue;
                }
                if !is_stdin_operand(tok) {
                    return false;
                }
                i += 1;
            }
            true
        }
        "sed" => {
            let mut has_script = false;
            let mut i = 1usize;
            while i < tokens.len() {
                let (tok, is_sq) = &tokens[i];
                if !*is_sq && matches!(tok.as_str(), "-e" | "-f") {
                    has_script = true;
                    i += 2;
                    continue;
                }
                if !*is_sq && tok.starts_with('-') && tok != "-" {
                    i += 1;
                    continue;
                }
                if !has_script {
                    has_script = true;
                    i += 1;
                    continue;
                }
                if !is_stdin_operand(tok) {
                    return false;
                }
                i += 1;
            }
            true
        }
        "awk" | "gawk" | "mawk" => {
            let mut has_prog = false;
            let mut i = 1usize;
            while i < tokens.len() {
                let (tok, is_sq) = &tokens[i];
                if !*is_sq && matches!(tok.as_str(), "-F" | "-v" | "-f") {
                    if tok == "-f" {
                        has_prog = true;
                    }
                    i += 2;
                    continue;
                }
                if !*is_sq && tok.starts_with('-') && tok != "-" {
                    i += 1;
                    continue;
                }
                if !has_prog {
                    has_prog = true;
                    i += 1;
                    continue;
                }
                if !is_stdin_operand(tok) {
                    return false;
                }
                i += 1;
            }
            true
        }
        "jq" => {
            let mut has_filter = false;
            let mut i = 1usize;
            while i < tokens.len() {
                let (tok, is_sq) = &tokens[i];
                if !*is_sq && matches!(tok.as_str(), "--arg" | "--argjson") {
                    i += 3;
                    continue;
                }
                if !*is_sq && matches!(tok.as_str(), "-f" | "--from-file") {
                    has_filter = true;
                    i += 2;
                    continue;
                }
                if !*is_sq && tok.starts_with('-') && tok != "-" {
                    i += 1;
                    continue;
                }
                if !has_filter {
                    has_filter = true;
                    i += 1;
                    continue;
                }
                if !is_stdin_operand(tok) {
                    return false;
                }
                i += 1;
            }
            true
        }
        _ => false,
    }
}

/// Returns true if `cmd` is a standard shell builtin or external utility rather than a
/// user-defined Bash helper function.
fn is_bash_builtin_or_external_cmd(cmd: &str) -> bool {
    matches!(
        cmd,
        "echo"
            | "printf"
            | "tr"
            | "grep"
            | "egrep"
            | "fgrep"
            | "sed"
            | "awk"
            | "gawk"
            | "mawk"
            | "cut"
            | "jq"
            | "cat"
            | "head"
            | "tail"
            | "sort"
            | "uniq"
            | "wc"
            | "ls"
            | "date"
            | "uname"
            | "pwd"
            | "basename"
            | "dirname"
            | "mktemp"
            | "id"
            | "whoami"
            | "hostname"
            | "true"
            | "false"
            | "test"
            | "expr"
            | "seq"
            | "env"
            | "printenv"
            | "readlink"
            | "realpath"
            | "base64"
            | "rev"
            | "xargs"
            | "find"
            | "curl"
            | "wget"
            | "python"
            | "python3"
            | "perl"
            | "ruby"
            | "node"
            | "sh"
            | "bash"
            | "eval"
            | "sqlite3"
            | "mysql"
            | "psql"
    )
}
