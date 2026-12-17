//! Assembly (`asm`) CST static security analyzer.

use std::collections::HashMap;

use ironoak::{NodeRef, Tree};

use crate::iac::IacFinding;

use super::asm_helpers::{
    RegValState, classify_weak_crypto_symbol, format_has_unbounded_string_spec,
    is_hw_crypto_mnemonic, is_single_byte_const_xor, is_strong_cipher_symbol, normalize_asm_symbol,
    update_asm_reg_state,
};
use super::helpers::{
    FindingTarget, emit_finding, has_known_secret_prefix, is_env_or_secret_ref,
    is_placeholder_secret, is_secret_key_name, node_span, node_text, unquote_simple,
};

#[derive(Debug, Clone, Default)]
struct AsmFnCryptoState {
    fn_name: Option<String>,
    saw_ret: bool,
    has_real_cipher: bool,
    xor_const_site: Option<((usize, usize), String)>,
}

fn is_crypto_fn_name(name: &str) -> bool {
    let lower = name.to_ascii_lowercase();
    lower.contains("encrypt") || lower.contains("cipher") || lower.contains("obfuscate")
}

fn flush_asm_fn_crypto(state: &mut AsmFnCryptoState, source: &str, findings: &mut Vec<IacFinding>) {
    if let Some(ref fn_name) = state.fn_name
        && is_crypto_fn_name(fn_name)
        && !state.has_real_cipher
        && let Some((span, instr_text)) = state.xor_const_site.take()
    {
        emit_finding(
            findings,
            "MAPLE-ASM-004",
            Some("CWE-327"),
            FindingTarget::new("asm", "asm.instruction", fn_name, span),
            source,
            format!(
                "Assembly routine `{fn_name}` uses naive constant-key XOR (`{instr_text}`) instead of a strong cryptographic cipher."
            ),
        );
    }
    *state = AsmFnCryptoState::default();
}

pub(super) fn analyze_asm(tree: &Tree<'_>, source: &str, findings: &mut Vec<IacFinding>) {
    // First pass: collect label -> string literal mappings from data directives
    // (`.asciz`, `.ascii`, `.string`, `.string8`, etc.) in CST order.
    let mut label_strings: HashMap<String, String> = HashMap::new();
    let mut active_label: Option<String> = None;

    walk_asm_statements(tree.root(), source, &mut |node| match node.kind() {
        "label" => {
            let lbl = extract_asm_label_name(node);
            if !lbl.is_empty() {
                active_label = Some(lbl);
            }
        }
        "directive" => {
            if let Some((dir_name, args)) = extract_asm_directive(node) {
                if is_asm_string_directive(&dir_name) {
                    if let Some(first_str) = args.iter().find_map(|a| extract_quoted_string(a))
                        && let Some(ref lbl) = active_label
                    {
                        label_strings
                            .entry(lbl.clone())
                            .or_insert_with(|| first_str.clone());
                    }
                } else if matches!(
                    dir_name.as_str(),
                    ".text" | ".bss" | ".section" | ".globl" | ".global" | ".func"
                ) {
                    active_label = None;
                }
            }
        }
        "instruction" => {
            active_label = None;
        }
        _ => {}
    });

    // Second pass: evaluate directives, secrets, calls, format strings, weak XOR crypto, and mprotect.
    let mut current_label: Option<String> = None;
    let mut reg_state: HashMap<String, RegValState> = HashMap::new();
    let mut arg2_written_since_call = false;
    let mut fn_crypto = AsmFnCryptoState::default();

    walk_asm_statements(tree.root(), source, &mut |node| match node.kind() {
        "label" => {
            let lbl = extract_asm_label_name(node);
            if !lbl.is_empty() {
                if !lbl.starts_with('.') {
                    // New function / top-level symbol resets intra-function register tracking.
                    reg_state.clear();
                    arg2_written_since_call = false;
                    if fn_crypto.fn_name.is_none() || fn_crypto.saw_ret || is_crypto_fn_name(&lbl) {
                        flush_asm_fn_crypto(&mut fn_crypto, source, findings);
                        fn_crypto.fn_name = Some(lbl.clone());
                    }
                }
                current_label = Some(lbl);
            }
        }
        "directive" => {
            if let Some((dir_name, args)) = extract_asm_directive(node) {
                check_asm_directive(
                    node,
                    &dir_name,
                    &args,
                    current_label.as_deref(),
                    source,
                    findings,
                );
                if matches!(
                    dir_name.as_str(),
                    ".text" | ".data" | ".rodata" | ".bss" | ".section" | ".globl" | ".global"
                ) {
                    flush_asm_fn_crypto(&mut fn_crypto, source, findings);
                    current_label = None;
                }
            }
        }
        "instruction" => {
            current_label = None;
            check_asm_instruction(
                node,
                &label_strings,
                &mut reg_state,
                &mut arg2_written_since_call,
                &mut fn_crypto,
                source,
                findings,
            );
        }
        _ => {}
    });

    flush_asm_fn_crypto(&mut fn_crypto, source, findings);
}

/// Walks top-level and label-tailed assembly statements in exact source order,
/// skipping lines that begin with `;` (Intel/NASM comment lines).
fn walk_asm_statements<'t, 'g, F>(root: NodeRef<'t, 'g>, source: &str, visitor: &mut F)
where
    F: FnMut(NodeRef<'t, 'g>),
{
    let mut stack: Vec<NodeRef<'t, 'g>> = vec![root];
    while let Some(node) = stack.pop() {
        match node.kind() {
            "label" | "directive" | "instruction" | "assignment" => {
                if !is_semicolon_comment_line(source, node.byte_range().start) {
                    visitor(node);
                }
                continue;
            }
            "preprocessor_directive" => {
                continue;
            }
            _ => {}
        }
        let mut kids: Vec<_> = node.children().collect();
        kids.reverse();
        stack.extend(kids);
    }
}

fn is_semicolon_comment_line(source: &str, byte_offset: usize) -> bool {
    let clamped = byte_offset.min(source.len());
    let line_start = source[..clamped].rfind('\n').map_or(0, |i| i + 1);
    let prefix = source[line_start..clamped].trim_start();
    prefix.starts_with(';')
}

fn extract_asm_label_name(node: NodeRef<'_, '_>) -> String {
    node_text(node).trim().trim_end_matches(':').to_string()
}

fn extract_asm_directive(node: NodeRef<'_, '_>) -> Option<(String, Vec<String>)> {
    let mut dir_name = None;
    let mut args = Vec::new();
    let mut stack: Vec<NodeRef<'_, '_>> = node.children().collect();
    stack.reverse();
    while let Some(cur) = stack.pop() {
        match cur.kind() {
            "directive_name" => {
                dir_name = Some(node_text(cur).trim().to_ascii_lowercase());
            }
            "directive_arg" => {
                args.push(node_text(cur).trim().to_string());
            }
            _ => {
                let mut kids: Vec<_> = cur.children().collect();
                kids.reverse();
                stack.extend(kids);
            }
        }
    }
    dir_name.map(|n| (n, args))
}

fn is_asm_string_directive(dir_name: &str) -> bool {
    matches!(
        dir_name,
        ".asciz" | ".ascii" | ".string" | ".string8" | ".string16" | ".string32"
    )
}

fn extract_quoted_string(arg: &str) -> Option<String> {
    let t = arg.trim();
    if t.len() >= 2 && t.starts_with('"') && t.ends_with('"') {
        Some(t[1..t.len() - 1].to_string())
    } else {
        None
    }
}

fn check_asm_directive(
    node: NodeRef<'_, '_>,
    dir_name: &str,
    args: &[String],
    current_label: Option<&str>,
    source: &str,
    findings: &mut Vec<IacFinding>,
) {
    let span = node_span(node);

    // MAPLE-ASM-005: Executable GNU stack section (`.section .note.GNU-stack,"x"`)
    if matches!(dir_name, ".section" | ".pushsection" | ".sect") && args.len() >= 2 {
        let sec_name = unquote_simple(&args[0]);
        if sec_name.eq_ignore_ascii_case(".note.GNU-stack") {
            let flags = unquote_simple(&args[1]);
            if flags.contains('x') || flags.contains('X') {
                emit_finding(
                    findings,
                    "MAPLE-ASM-005",
                    None,
                    FindingTarget::new("asm", "asm.directive", node_text(node), span),
                    source,
                    format!(
                        "Executable stack section `{}` enables stack execution (flags `{flags}`).",
                        sec_name
                    ),
                );
            }
        }
    }

    // MAPLE-ASM-006: Hardcoded secret in assembly string directive
    if is_asm_string_directive(dir_name) {
        for arg in args {
            let Some(val) = extract_quoted_string(arg) else {
                continue;
            };
            if has_known_secret_prefix(&val) {
                emit_finding(
    findings,
    "MAPLE-ASM-006",
    None,
    FindingTarget::new("asm", "asm.directive", current_label.unwrap_or(dir_name), span),
    source,
    "Hardcoded credential or private key literal embedded in assembly data section."
                        .to_string(),
);
                continue;
            }
            if let Some(lbl) = current_label
                && is_secret_key_name(lbl)
                && val.trim().len() >= 6
                && !is_env_or_secret_ref(&val)
                && !is_placeholder_secret(&val)
                && !looks_like_format_or_prompt(&val)
            {
                emit_finding(
                    findings,
                    "MAPLE-ASM-006",
                    None,
                    FindingTarget::new("asm", "asm.directive", lbl, span),
                    source,
                    format!(
                        "Assembly data symbol `{lbl}` embeds a hardcoded secret string literal."
                    ),
                );
            }
        }
    }
}

fn looks_like_format_or_prompt(val: &str) -> bool {
    let trimmed = val.trim();
    trimmed.ends_with(':')
        || trimmed.contains("%s")
        || trimmed.contains("%d")
        || trimmed.contains("%x")
        || trimmed.contains("%p")
        || trimmed.to_ascii_lowercase().starts_with("enter ")
        || trimmed.to_ascii_lowercase().starts_with("invalid ")
        || trimmed.to_ascii_lowercase().starts_with("missing ")
}

fn extract_asm_instruction(node: NodeRef<'_, '_>) -> Option<(String, Vec<String>)> {
    let mut mnemonic = None;
    let mut operands = Vec::new();
    let mut stack: Vec<NodeRef<'_, '_>> = node.children().collect();
    stack.reverse();
    while let Some(cur) = stack.pop() {
        match cur.kind() {
            "mnemonic" => {
                mnemonic = Some(node_text(cur).trim().to_ascii_lowercase());
            }
            "operand" => {
                operands.push(node_text(cur).trim().to_string());
            }
            _ => {
                let mut kids: Vec<_> = cur.children().collect();
                kids.reverse();
                stack.extend(kids);
            }
        }
    }
    mnemonic.map(|m| (m, operands))
}

fn check_asm_instruction(
    node: NodeRef<'_, '_>,
    label_strings: &HashMap<String, String>,
    reg_state: &mut HashMap<String, RegValState>,
    arg2_written_since_call: &mut bool,
    fn_crypto: &mut AsmFnCryptoState,
    source: &str,
    findings: &mut Vec<IacFinding>,
) {
    let Some((mnemonic, operands)) = extract_asm_instruction(node) else {
        return;
    };

    if matches!(mnemonic.as_str(), "ret" | "retq" | "retl")
        || (mnemonic == "bx"
            && operands
                .first()
                .is_some_and(|o| o.trim().eq_ignore_ascii_case("lr")))
    {
        fn_crypto.saw_ret = true;
    }

    if is_hw_crypto_mnemonic(&mnemonic) {
        fn_crypto.has_real_cipher = true;
    }

    if is_single_byte_const_xor(&mnemonic, &operands) {
        fn_crypto
            .xor_const_site
            .get_or_insert_with(|| (node_span(node), node_text(node).trim().to_string()));
    }

    // Track register writes for format-string, scanf, execve, and mprotect checks.
    update_asm_reg_state(
        &mnemonic,
        &operands,
        label_strings,
        reg_state,
        arg2_written_since_call,
    );

    let is_call_like = matches!(
        mnemonic.as_str(),
        "call" | "callq" | "calll" | "bl" | "blx" | "jmp" | "jmpq" | "b" | "jal"
    );
    if !is_call_like || operands.is_empty() {
        return;
    }

    let is_direct_call = matches!(
        mnemonic.as_str(),
        "call" | "callq" | "calll" | "bl" | "blx" | "jal"
    );
    let target = normalize_asm_symbol(&operands[0]);
    let span = node_span(node);

    if is_strong_cipher_symbol(&target) {
        fn_crypto.has_real_cipher = true;
    }

    // 1. MAPLE-ASM-001: Unsafe unbounded C library calls (CWE-120)
    if matches!(
        target.as_str(),
        "gets"
            | "strcpy"
            | "strcat"
            | "sprintf"
            | "vsprintf"
            | "wcscpy"
            | "wcscat"
            | "stpcpy"
            | "getwd"
    ) {
        emit_finding(
            findings,
            "MAPLE-ASM-001",
            None,
            FindingTarget::new("asm", "asm.instruction", &target, span),
            source,
            format!(
                "Assembly instruction `{}` calls unbounded C library function `{target}` (buffer overflow risk).",
                node_text(node).trim()
            ),
        );
    } else if matches!(target.as_str(), "scanf" | "sscanf" | "fscanf") {
        let fmt_slot = if target == "scanf" { "arg1" } else { "arg2" };
        let has_unbounded_fmt = match reg_state.get(fmt_slot) {
            Some(RegValState::ConstLabel(Some(lbl))) => label_strings
                .get(lbl)
                .is_some_and(|fmt| format_has_unbounded_string_spec(fmt)),
            _ => false,
        };
        if has_unbounded_fmt {
            emit_finding(
                findings,
                "MAPLE-ASM-001",
                None,
                FindingTarget::new("asm", "asm.instruction", &target, span),
                source,
                format!(
                    "Assembly call to `{target}` uses an unbounded `%s`/`%[` format specifier."
                ),
            );
        }
    }

    // 2. MAPLE-ASM-002: OS command execution (CWE-78)
    if matches!(target.as_str(), "system" | "popen") {
        emit_finding(
            findings,
            "MAPLE-ASM-002",
            None,
            FindingTarget::new("asm", "asm.instruction", &target, span),
            source,
            format!("Assembly instruction invokes shell command execution function `{target}`."),
        );
    } else if target == "execve" {
        let executes_shell = match reg_state.get("arg1") {
            Some(RegValState::ConstLabel(Some(lbl))) => label_strings
                .get(lbl)
                .is_some_and(|s| s.contains("/bin/sh") || s.contains("/bin/bash")),
            _ => false,
        };
        if executes_shell {
            emit_finding(
                findings,
                "MAPLE-ASM-002",
                None,
                FindingTarget::new("asm", "asm.instruction", &target, span),
                source,
                "Assembly call to `execve` invokes a shell interpreter (`/bin/sh` or `/bin/bash`)."
                    .to_string(),
            );
        }
    }

    // 3. MAPLE-ASM-003: Format string vulnerability (CWE-134)
    let fmt_slot_opt = match target.as_str() {
        "printf" | "vprintf" | "wprintf" => Some("arg1"),
        "fprintf" | "vfprintf" | "dprintf" | "syslog" => Some("arg2"),
        _ => None,
    };
    if let Some(fmt_slot) = fmt_slot_opt {
        let is_non_const = match reg_state.get(fmt_slot) {
            Some(RegValState::ConstLabel(_)) => false,
            Some(RegValState::NonConst) => true,
            // Direct 1-arg `call printf` without loading a constant format literal or arg2.
            _ => is_direct_call && fmt_slot == "arg1" && !*arg2_written_since_call,
        };
        if is_non_const {
            emit_finding(
                findings,
                "MAPLE-ASM-003",
                None,
                FindingTarget::new("asm", "asm.instruction", &target, span),
                source,
                format!(
                    "Assembly call to `{target}` does not load a constant read-only format string literal into the format argument register."
                ),
            );
        }
    }

    // 4. MAPLE-ASM-004: Weak crypto / hash / PRNG (CWE-327, CWE-328, CWE-338)
    if let Some((cwe, category)) = classify_weak_crypto_symbol(&target) {
        emit_finding(
            findings,
            "MAPLE-ASM-004",
            Some(cwe),
            FindingTarget::new("asm", "asm.instruction", &target, span),
            source,
            format!("Assembly routine calls {category} function `{target}`."),
        );
    }

    // 5. MAPLE-ASM-005: mprotect with RWX (`PROT_READ|PROT_WRITE|PROT_EXEC` == 7)
    if target == "mprotect" && matches!(reg_state.get("arg3"), Some(RegValState::ImmediateInt(7))) {
        emit_finding(
    findings,
    "MAPLE-ASM-005",
    None,
    FindingTarget::new("asm", "asm.instruction", &target, span),
    source,
    "Assembly call to `mprotect` requests simultaneous read, write, and execute permissions (RWX = 7)."
                .to_string(),
);
    }

    // Clobber caller-saved argument registers after a call; return value is non-const.
    reg_state.remove("arg1");
    reg_state.remove("arg2");
    reg_state.remove("arg3");
    reg_state.insert("ret".to_string(), RegValState::NonConst);
    *arg2_written_since_call = false;
}
