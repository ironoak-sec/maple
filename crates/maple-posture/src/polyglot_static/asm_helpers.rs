//! Register state tracking, operand classification, and symbol lookup helpers for assembly analysis.

use std::collections::HashMap;

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum RegValState {
    ConstLabel(Option<String>),
    NonConst,
    ImmediateInt(i64),
}

pub(super) fn normalize_asm_symbol(raw_operand: &str) -> String {
    let mut s = raw_operand.trim();
    // Strip indirect `*` or Intel `plt`/`offset` prefix.
    s = s.trim_start_matches('*').trim();
    if let Some(rest) = s.strip_prefix("plt ") {
        s = rest.trim();
    }
    // Strip ELF/Mach-O relocation suffixes (`@PLT`, `@GOTPCREL(%rip)`, `@PAGE`, etc.)
    if let Some(idx) = s.find('@') {
        s = &s[..idx];
    }
    if let Some(idx) = s.find('(') {
        s = &s[..idx];
    }
    let s = s.trim();
    // Strip leading single Mach-O underscore (`_strcpy` -> `strcpy`), but keep `__` internals intact unless known.
    if let Some(stripped) = s.strip_prefix('_')
        && !stripped.starts_with('_')
        && !stripped.is_empty()
    {
        return stripped.to_string();
    }
    s.to_string()
}

fn canonical_reg_slot(raw: &str) -> Option<&'static str> {
    let r = raw.trim().trim_start_matches('%').to_ascii_lowercase();
    match r.as_str() {
        "rdi" | "edi" | "di" | "dil" | "x0" | "w0" | "r0" | "a0" => Some("arg1"),
        "rsi" | "esi" | "si" | "sil" | "x1" | "w1" | "r1" | "a1" => Some("arg2"),
        "rdx" | "edx" | "dx" | "dl" | "x2" | "w2" | "r2" | "a2" => Some("arg3"),
        "rax" | "eax" | "ax" | "al" => Some("ret"),
        _ => None,
    }
}

fn is_att_syntax_instruction(mnemonic: &str, operands: &[String]) -> bool {
    if operands
        .iter()
        .any(|op| op.contains('%') || op.starts_with('$'))
    {
        return true;
    }
    // AT&T sized mnemonics like `movq`, `movl`, `leaq`, `leal`, `addq`
    matches!(
        mnemonic,
        "movq" | "movl" | "movw" | "movb" | "leaq" | "leal" | "addq" | "addl" | "xorl" | "xorq"
    )
}

fn extract_const_label_from_operand(
    op: &str,
    label_strings: &HashMap<String, String>,
) -> Option<Option<String>> {
    let t = op.trim();
    // Stack / frame-relative addresses are NEVER constant format literals!
    let lower = t.to_ascii_lowercase();
    if lower.contains("rbp")
        || lower.contains("rsp")
        || lower.contains("ebp")
        || lower.contains("esp")
        || lower.contains("[sp")
        || lower.contains("(sp)")
        || lower == "sp"
    {
        return None;
    }

    // Immediate symbol in AT&T (`$.LC0`, `$fmt`)
    if let Some(rest) = t.strip_prefix('$') {
        let sym = rest.trim();
        if !sym.is_empty()
            && !sym
                .bytes()
                .next()
                .is_some_and(|b| b.is_ascii_digit() || b == b'-')
        {
            return Some(Some(sym.to_string()));
        }
        return None;
    }

    // ARM literal pool (`=fmt`)
    if let Some(rest) = t.strip_prefix('=') {
        let sym = rest.trim();
        if !sym.is_empty()
            && !sym
                .bytes()
                .next()
                .is_some_and(|b| b.is_ascii_digit() || b == b'-')
        {
            return Some(Some(sym.to_string()));
        }
        return None;
    }

    // RIP-relative in AT&T (`fmt(%rip)`) or Intel (`[rip + fmt]`)
    if lower.contains("%rip") {
        let sym = t.split('(').next().unwrap_or("").trim();
        if !sym.is_empty() {
            let clean = sym.split('@').next().unwrap_or(sym).trim();
            return Some(Some(clean.to_string()));
        }
    }
    if lower.starts_with('[') && lower.contains("rip") {
        // e.g. `[rip + .Lfmt]`
        let inner = t.trim_start_matches('[').trim_end_matches(']');
        for part in inner.split(['+', '-']) {
            let p = part.trim();
            if !p.is_empty() && !p.eq_ignore_ascii_case("rip") {
                return Some(Some(p.to_string()));
            }
        }
    }

    // Intel `OFFSET FLAT:fmt` / `offset fmt`
    if lower.starts_with("offset ") {
        let rest = t[7..].trim();
        let sym = rest.rsplit(':').next().unwrap_or(rest).trim();
        if !sym.is_empty() {
            return Some(Some(sym.to_string()));
        }
    }

    // AArch64 relocations (`:lo12:fmt`, `fmt@PAGE`, `fmt@PAGEOFF`)
    if t.contains("@PAGE") || t.contains("@page") || t.contains(":lo12:") || t.contains(":got:") {
        let sym = t
            .rsplit(':')
            .next()
            .unwrap_or(t)
            .split('@')
            .next()
            .unwrap_or(t)
            .trim();
        if !sym.is_empty() {
            return Some(Some(sym.to_string()));
        }
    }

    // Direct reference to a known data label from pass 1
    let sym = t.split('@').next().unwrap_or(t).trim();
    if label_strings.contains_key(sym) {
        return Some(Some(sym.to_string()));
    }

    // Bare non-register symbol in `adr`/`adrp`/`lea` (e.g. `adr x0, fmt_str`)
    if !t.starts_with('[')
        && !t.contains('(')
        && !t.starts_with('#')
        && !t.starts_with('%')
        && canonical_reg_slot(t).is_none()
        && !is_common_register(t)
        && parse_asm_immediate(t).is_none()
    {
        return Some(Some(sym.to_string()));
    }

    None
}

fn is_common_register(raw: &str) -> bool {
    let r = raw.trim().trim_start_matches('%').to_ascii_lowercase();
    if matches!(
        r.as_str(),
        "rax"
            | "rbx"
            | "rcx"
            | "rdx"
            | "rsi"
            | "rdi"
            | "rbp"
            | "rsp"
            | "eax"
            | "ebx"
            | "ecx"
            | "edx"
            | "esi"
            | "edi"
            | "ebp"
            | "esp"
            | "sp"
            | "lr"
            | "fp"
            | "pc"
            | "xzr"
            | "wzr"
    ) {
        return true;
    }
    if let Some(rest) = r.strip_prefix('r')
        && rest.bytes().all(|b| b.is_ascii_digit())
        && !rest.is_empty()
    {
        return true;
    }
    if let Some(rest) = r.strip_prefix('x').or_else(|| r.strip_prefix('w'))
        && rest.bytes().all(|b| b.is_ascii_digit())
        && !rest.is_empty()
    {
        return true;
    }
    false
}

fn parse_asm_immediate(raw: &str) -> Option<i64> {
    let t = raw
        .trim()
        .trim_start_matches('#')
        .trim_start_matches('$')
        .trim();
    if let Some(hex) = t.strip_prefix("0x").or_else(|| t.strip_prefix("0X")) {
        i64::from_str_radix(hex, 16).ok()
    } else {
        t.parse::<i64>().ok()
    }
}

pub(super) fn is_hw_crypto_mnemonic(mnemonic: &str) -> bool {
    matches!(
        mnemonic,
        "aesenc"
            | "aesenclast"
            | "aesdec"
            | "aesdeclast"
            | "aesimc"
            | "aeskeygenassist"
            | "vaesenc"
            | "vaesenclast"
            | "vaesdec"
            | "vaesdeclast"
            | "aese"
            | "aesd"
            | "aesmc"
            | "sm4e"
            | "sm4ekey"
    )
}

pub(super) fn is_strong_cipher_symbol(sym: &str) -> bool {
    if classify_weak_crypto_symbol(sym).is_some() {
        return false;
    }
    let lower = sym.to_ascii_lowercase();
    lower.starts_with("evp_encrypt")
        || lower.starts_with("evp_cipher")
        || lower.starts_with("evp_aes_")
        || lower.starts_with("evp_chacha20")
        || lower.starts_with("aes_ctr")
        || lower.starts_with("aes_gcm")
        || lower.starts_with("aes_cbc")
        || lower.starts_with("crypto_aead_")
        || lower.starts_with("crypto_stream_")
        || lower.starts_with("chacha20")
        || lower.starts_with("mbedtls_")
        || lower.starts_with("cccrypt")
        || lower.starts_with("wolfssl_")
        || lower.starts_with("sodium_")
        || lower.starts_with("gcry_cipher")
}

pub(super) fn is_single_byte_const_xor(mnemonic: &str, operands: &[String]) -> bool {
    if !matches!(mnemonic, "xor" | "xorb" | "xorw" | "xorl" | "xorq" | "eor") || operands.len() < 2
    {
        return false;
    }
    operands
        .iter()
        .any(|op| parse_asm_immediate(op).is_some_and(|imm| (1..=255).contains(&imm)))
}

pub(super) fn update_asm_reg_state(
    mnemonic: &str,
    operands: &[String],
    label_strings: &HashMap<String, String>,
    reg_state: &mut HashMap<String, RegValState>,
    arg2_written_since_call: &mut bool,
) {
    if operands.len() < 2 {
        return;
    }
    let att = is_att_syntax_instruction(mnemonic, operands);
    let (dst_raw, src_raw) = if att {
        (operands[operands.len() - 1].as_str(), operands[0].as_str())
    } else {
        (operands[0].as_str(), operands[1].as_str())
    };
    let Some(dst_slot) = canonical_reg_slot(dst_raw) else {
        return;
    };
    if dst_slot == "arg2" {
        *arg2_written_since_call = true;
    }

    // AArch64 `add x0, x0, :lo12:sym` or `add x0, x0, sym@PAGEOFF` preserves ConstLabel.
    if matches!(mnemonic, "add" | "addq" | "addl") && operands.len() >= 3 && !att {
        let base_slot = canonical_reg_slot(&operands[1]);
        if base_slot == Some(dst_slot)
            && matches!(reg_state.get(dst_slot), Some(RegValState::ConstLabel(_)))
        {
            if let Some(lbl) = extract_const_label_from_operand(&operands[2], label_strings) {
                reg_state.insert(dst_slot.to_string(), RegValState::ConstLabel(lbl));
            }
            return;
        }
        // `add x0, sp, #16` -> stack pointer -> NonConst
        if operands[1].trim().eq_ignore_ascii_case("sp") {
            reg_state.insert(dst_slot.to_string(), RegValState::NonConst);
            return;
        }
    }

    // `xor reg, reg` zeroes the register (immediate 0).
    if matches!(mnemonic, "xor" | "xorl" | "xorq" | "eor")
        && canonical_reg_slot(src_raw) == Some(dst_slot)
    {
        reg_state.insert(dst_slot.to_string(), RegValState::ImmediateInt(0));
        return;
    }

    let is_load_or_move = matches!(
        mnemonic,
        "mov"
            | "movq"
            | "movl"
            | "movw"
            | "movb"
            | "movz"
            | "movzx"
            | "movsx"
            | "lea"
            | "leaq"
            | "leal"
            | "adr"
            | "adrp"
            | "ldr"
            | "la"
            | "li"
            | "mv"
    );
    if !is_load_or_move {
        return;
    }

    if let Some(imm) = parse_asm_immediate(src_raw) {
        reg_state.insert(dst_slot.to_string(), RegValState::ImmediateInt(imm));
        return;
    }

    if let Some(lbl) = extract_const_label_from_operand(src_raw, label_strings) {
        reg_state.insert(dst_slot.to_string(), RegValState::ConstLabel(lbl));
        return;
    }

    // Copy from another tracked slot preserves its state if known.
    if let Some(src_slot) = canonical_reg_slot(src_raw) {
        let final_state = reg_state
            .get(src_slot)
            .cloned()
            .unwrap_or(RegValState::NonConst);
        reg_state.insert(dst_slot.to_string(), final_state);
        return;
    }

    // Any other register or stack/memory operand is non-constant runtime data.
    reg_state.insert(dst_slot.to_string(), RegValState::NonConst);
}

pub(super) fn format_has_unbounded_string_spec(fmt: &str) -> bool {
    let bytes = fmt.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] != b'%' {
            i += 1;
            continue;
        }
        i += 1;
        if i >= bytes.len() {
            break;
        }
        if bytes[i] == b'%' {
            i += 1;
            continue;
        }
        let mut suppressed = false;
        let mut has_width = false;
        while i < bytes.len() && matches!(bytes[i], b'*' | b'-' | b'+' | b' ' | b'#' | b'0') {
            if bytes[i] == b'*' {
                suppressed = true;
            }
            i += 1;
        }
        while i < bytes.len() && bytes[i].is_ascii_digit() {
            has_width = true;
            i += 1;
        }
        while i < bytes.len() && matches!(bytes[i], b'h' | b'l' | b'j' | b'z' | b't' | b'L') {
            i += 1;
        }
        if i < bytes.len() && matches!(bytes[i], b's' | b'[') && !has_width && !suppressed {
            return true;
        }
        i += 1;
    }
    false
}

pub(super) fn classify_weak_crypto_symbol(sym: &str) -> Option<(&'static str, &'static str)> {
    // Broken cryptographic hash functions (CWE-328)
    if matches!(
        sym,
        "MD5"
            | "MD5_Init"
            | "MD5_Update"
            | "MD5_Final"
            | "SHA1"
            | "SHA1_Init"
            | "SHA1_Update"
            | "SHA1_Final"
            | "EVP_md5"
            | "EVP_sha1"
            | "EVP_md4"
            | "EVP_md2"
            | "CC_MD5"
            | "CC_SHA1"
            | "CC_MD4"
            | "CC_MD2"
            | "md5_init"
            | "md5_update"
            | "md5_final"
            | "md5_hash"
            | "sha1_init"
            | "sha1_update"
            | "sha1_final"
            | "sha1_hash"
            | "md4_init"
            | "md4_update"
            | "md4_final"
            | "md4_hash"
            | "md2_init"
    ) || sym.starts_with("MD4")
        || sym.starts_with("MD2")
    {
        return Some(("CWE-328", "weak hash"));
    }

    // Weak symmetric ciphers / ECB mode (CWE-327)
    let lower = sym.to_ascii_lowercase();
    if matches!(
        sym,
        "AES_ecb_encrypt"
            | "BF_ecb_encrypt"
            | "BF_cbc_encrypt"
            | "BF_cfb64_encrypt"
            | "BF_ofb64_encrypt"
            | "BF_set_key"
            | "BF_encrypt"
            | "RC4"
            | "RC2"
    ) || matches!(
        lower.as_str(),
        "des_encrypt"
            | "des_decrypt"
            | "des_ecb_encrypt"
            | "des_cbc_encrypt"
            | "des_set_key"
            | "rc4_crypt"
            | "rc4_init"
            | "rc4_encrypt"
            | "rc4_decrypt"
            | "rc4_setup"
            | "rc2_encrypt"
            | "rc2_decrypt"
            | "bf_encrypt"
            | "bf_ecb_encrypt"
            | "bf_cbc_encrypt"
            | "blowfish_encrypt"
    ) || sym.starts_with("DES_")
        || sym.starts_with("RC2_")
        || sym.starts_with("RC4_")
        || sym.starts_with("CAST_")
        || sym.starts_with("IDEA_")
        || sym.starts_with("EVP_des_")
        || sym.starts_with("EVP_rc4")
        || sym.starts_with("EVP_rc2_")
        || sym.starts_with("EVP_bf_")
        || sym.starts_with("EVP_cast5_")
        || sym.starts_with("EVP_idea_")
        || sym.starts_with("EVP_seed_")
        || (sym.starts_with("EVP_aes_") && sym.ends_with("_ecb"))
        || lower.starts_with("aes_ecb")
    {
        return Some(("CWE-327", "weak cipher"));
    }

    // Predictable non-cryptographic PRNGs (CWE-338)
    if matches!(
        sym,
        "rand" | "srand" | "random" | "srandom" | "rand_r" | "lrand48" | "drand48"
    ) {
        return Some(("CWE-338", "weak PRNG"));
    }

    None
}
