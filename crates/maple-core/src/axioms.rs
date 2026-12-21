//! Irreducible Language-Specification, Hardware & Wire-Format Core Axioms.
//!
//! Single auditable source of truth strictly enforced by **Sealed Hard Gate 2**
//! (`maple/tests/alpha_equivalence_test.rs` raw Rust CST audit across ALL 3 crates).
//!
//! ZERO framework names, ZERO third-party libraries, ZERO stdlib API shims, ZERO CLI downloaders.
//! Organized into three explicitly capped specification-only sections:
//! 1. **CORE_RUNTIME_AXIOMS** (`<= 20` literals): irreducible runtime primitives (`NULL`, `malloc`, `free`, `exit`, `INT_MAX`, `location`, etc.).
//! 2. **LANG_SPEC_KEYWORDS_AND_LIMITS**: ISO C/C++, Java JLS §4.2.1/§10.7, C# ECMA-334 §8.3.6/§17.2, Go, Kotlin, Python, and PHP syntax keywords, type qualifiers, and primitive numeric limits.
//! 3. **RFC_ISA_GRAMMAR**: NIST SP 800-38A / JCA cipher wire tokens, POSIX shell vectors/modes, and Intel/AMD64 GAS ISA mnemonics & directives.

// ============================================================================
// SECTION 1: CORE_RUNTIME_AXIOMS (Hard mechanical cap: <= 20 literals)
// ============================================================================

/// Returns `true` iff `name` is an irreducible language null token lowered as an identifier.
pub fn is_null_ident(name: &str) -> bool {
    matches!(name, "NULL" | "nullptr" | "None" | "nil")
}

/// Standard OOP implicit receiver names (`self`, `cls`, `this`).
pub fn is_receiver_ident(name: &str) -> bool {
    matches!(name, "self" | "cls" | "this")
}

/// ISO C program entry (`main`).
pub fn is_std_program_entry(name: &str) -> bool {
    name == "main"
}

/// ISO C irreducible heap allocator (`malloc`/`calloc`/`realloc`).
pub fn is_c_alloc(leaf: &str) -> bool {
    matches!(leaf, "malloc" | "calloc" | "realloc")
}

/// ISO C irreducible heap deallocator (`free`).
pub fn is_c_free(leaf: &str) -> bool {
    leaf == "free"
}

/// ISO C irreducible `noreturn` process termination (`exit`/`abort`/`_exit`).
pub fn is_c_noreturn(leaf: &str) -> bool {
    matches!(leaf, "exit" | "abort" | "_exit")
}

/// ISO C `<limits.h>` signed integer extreme constants (`(value, signed_bits)`).
pub fn parse_c_limit_const(name: &str) -> Option<(i128, u16)> {
    match name {
        "INT_MAX" => Some((i32::MAX as i128, 32)),
        "INT_MIN" => Some((i32::MIN as i128, 32)),
        "CHAR_MAX" => Some((i8::MAX as i128, 8)),
        "SHRT_MAX" => Some((i16::MAX as i128, 16)),
        _ => None,
    }
}

/// RFC 9110 Section 10.2.2 HTTP `Location` header key.
pub fn is_rfc9110_location_header(key: &str) -> bool {
    key.eq_ignore_ascii_case("location")
}

// ============================================================================
// SECTION 2: LANG_SPEC_KEYWORDS_AND_LIMITS
// ============================================================================

/// Languages where executable entries live inside classes rather than top-level functions.
pub fn is_class_only_entry_lang(lang: &str) -> bool {
    matches!(lang, "java" | "csharp" | "kotlin" | "swift")
}

/// ISO C/C++ `<stdint.h>` / `<limits.h>` extended integer extreme macros `(val, is_unsigned, is_64bit)`.
pub fn parse_c_stdint_limit(name: &str) -> Option<(i128, bool, bool)> {
    let tuple = match name {
        "INT32_MAX" => (i32::MAX as i128, false, false),
        "INT32_MIN" => (i32::MIN as i128, false, false),
        "UINT_MAX" | "UINT32_MAX" => (u32::MAX as i128, true, false),
        "INT16_MAX" => (i16::MAX as i128, false, false),
        "SHRT_MIN" | "INT16_MIN" => (i16::MIN as i128, false, false),
        "USHRT_MAX" | "UINT16_MAX" => (u16::MAX as i128, true, false),
        "SCHAR_MAX" | "INT8_MAX" => (i8::MAX as i128, false, false),
        "CHAR_MIN" | "SCHAR_MIN" | "INT8_MIN" => (i8::MIN as i128, false, false),
        "UCHAR_MAX" | "UINT8_MAX" => (u8::MAX as i128, true, false),
        "LLONG_MAX" | "INT64_MAX" | "LONG_MAX" => (i64::MAX as i128, false, true),
        "LLONG_MIN" | "INT64_MIN" | "LONG_MIN" => (i64::MIN as i128, false, true),
        "ULONG_MAX" | "ULLONG_MAX" | "UINT64_MAX" | "SIZE_MAX" => (u64::MAX as i128, true, true),
        _ => return None,
    };
    Some(tuple)
}

/// JLS §4.2.1 & ECMA-334 §8.3.6 fixed-width integer type extreme constants `(val, bits, is_unsigned)`.
pub fn parse_polyglot_int_limit(
    language: &str,
    base: &str,
    field: &str,
) -> Option<(i128, u8, bool)> {
    match language {
        "java" => {
            let is_max = field == "MAX_VALUE";
            let is_min = field == "MIN_VALUE";
            if !is_max && !is_min {
                return None;
            }
            match base {
                "Byte" => Some((if is_max { i8::MAX } else { i8::MIN } as i128, 8, false)),
                "Short" => Some((if is_max { i16::MAX } else { i16::MIN } as i128, 16, false)),
                "Integer" => Some((if is_max { i32::MAX } else { i32::MIN } as i128, 32, false)),
                "Long" => Some((if is_max { i64::MAX } else { i64::MIN } as i128, 64, false)),
                _ => None,
            }
        }
        "csharp" => {
            let is_max = field == "MaxValue";
            let is_min = field == "MinValue";
            if !is_max && !is_min {
                return None;
            }
            match base {
                "sbyte" | "SByte" => {
                    Some((if is_max { i8::MAX } else { i8::MIN } as i128, 8, false))
                }
                "byte" | "Byte" => Some((if is_max { u8::MAX as i128 } else { 0 }, 8, true)),
                "short" | "Int16" => {
                    Some((if is_max { i16::MAX } else { i16::MIN } as i128, 16, false))
                }
                "ushort" | "UInt16" => Some((if is_max { u16::MAX as i128 } else { 0 }, 16, true)),
                "int" | "Int32" => {
                    Some((if is_max { i32::MAX } else { i32::MIN } as i128, 32, false))
                }
                "uint" | "UInt32" => Some((if is_max { u32::MAX as i128 } else { 0 }, 32, true)),
                "long" | "Int64" => {
                    Some((if is_max { i64::MAX } else { i64::MIN } as i128, 64, false))
                }
                "ulong" | "UInt64" => Some((if is_max { u64::MAX as i128 } else { 0 }, 64, true)),
                _ => None,
            }
        }
        _ => None,
    }
}

/// JLS §4.2.3 & ECMA-334 §8.3.7 IEEE-754 floating-point extreme constants `(val, bits)`.
pub fn parse_polyglot_float_limit(language: &str, base: &str, field: &str) -> Option<(f64, u8)> {
    match language {
        "java" => {
            if field != "MAX_VALUE" {
                return None;
            }
            match base {
                "Float" => Some((f32::MAX as f64, 32)),
                "Double" => Some((f64::MAX, 64)),
                _ => None,
            }
        }
        "csharp" => {
            let is_max = field == "MaxValue";
            let is_min = field == "MinValue";
            if !is_max && !is_min {
                return None;
            }
            match base {
                "float" | "Single" => Some((
                    if is_max {
                        f32::MAX as f64
                    } else {
                        f32::MIN as f64
                    },
                    32,
                )),
                "double" | "Double" => Some((if is_max { f64::MAX } else { f64::MIN }, 64)),
                _ => None,
            }
        }
        _ => None,
    }
}

/// Returns the bit width if `raw` is an ECMA-334 §8.3.6 C# unsigned integer primitive (`byte`/`ushort`/`uint`/`ulong`).
pub fn csharp_unsigned_primitive_bits(raw: &str) -> Option<u8> {
    let base = raw.trim().trim_end_matches('?');
    match parse_polyglot_int_limit("csharp", base, "MaxValue") {
        Some((_, bits, true)) => Some(bits),
        _ => None,
    }
}

/// Language-spec primitive string type identifiers (`String`, `string`, `str`).
pub fn is_string_type_name(name: &str) -> bool {
    let base = name
        .trim()
        .trim_end_matches('?')
        .rsplit('.')
        .next()
        .unwrap_or("");
    matches!(base, "String" | "string" | "str")
}

/// ISO C/C++ type qualifier & declaration keywords.
pub fn is_c_volatile_kw(tok: &str) -> bool {
    tok == "volatile"
}

pub fn is_c_union_kw(tok: &str) -> bool {
    tok == "union"
}

pub fn is_c_struct_kw(tok: &str) -> bool {
    tok == "struct"
}

pub fn is_c_const_or_static_kw(tok: &str) -> bool {
    matches!(tok, "const" | "static")
}

pub fn is_c_static_or_extern_kw(tok: &str) -> bool {
    matches!(tok, "static" | "extern")
}

pub fn strip_c_type_qualifier_prefix(s: &str) -> Option<&str> {
    for kw in [
        "const ",
        "struct ",
        "volatile ",
        "static ",
        "extern ",
        "unsigned ",
        "signed ",
    ] {
        if let Some(rest) = s.strip_prefix(kw) {
            return Some(rest.trim());
        }
    }
    None
}

/// ISO C/C++/Rust/Go unsigned scalar type tokens.
pub fn is_unsigned_type_tok(tok: &str) -> bool {
    matches!(
        tok,
        "unsigned"
            | "size_t"
            | "uintptr_t"
            | "uint8_t"
            | "uint16_t"
            | "uint32_t"
            | "uint64_t"
            | "u_int"
            | "u_int8_t"
            | "u_int16_t"
            | "u_int32_t"
            | "u_int64_t"
            | "uint"
            | "ulong"
            | "ushort"
            | "uchar"
            | "u8"
            | "u16"
            | "u32"
            | "u64"
            | "usize"
    )
}

/// ISO C/C++ 64-bit integer type tokens.
pub fn is_64bit_type_tok(tok: &str) -> bool {
    matches!(
        tok,
        "long" | "size_t" | "ssize_t" | "int64_t" | "uint64_t" | "uintptr_t" | "intptr_t"
    )
}

/// Pure language-specification keywords and built-in syntax forms.
pub fn is_assert_kw(name: &str) -> bool {
    name == "assert"
}

pub fn is_go_panic_kw(name: &str) -> bool {
    name == "panic"
}

pub fn is_go_error_ty(tok: &str) -> bool {
    tok == "error"
}

pub fn is_kotlin_early_exit_kw(tok: &str) -> bool {
    matches!(tok, "return" | "throw" | "continue" | "break")
}

pub fn is_array_length_prop(language: &str, field: &str) -> bool {
    (language == "java" && field == "length") || (language == "csharp" && field == "Length")
}

pub fn is_csharp_has_value_prop(field: &str) -> bool {
    field == "HasValue"
}

pub fn is_py_repr_or_str(name: &str) -> bool {
    matches!(name, "__repr__" | "__str__")
}

pub fn is_py_range_builtin(name: &str) -> bool {
    name == "range"
}

pub fn is_py_numeric_ctor(name: &str) -> bool {
    matches!(name, "int" | "float")
}

/// PHP Language Specification built-in superglobals & language constructs.
pub fn is_php_superglobal(name: &str) -> bool {
    matches!(
        name,
        "$_GET" | "$_POST" | "$_REQUEST" | "$_COOKIE" | "$_SERVER" | "$_FILES" | "$_SESSION"
    )
}

pub fn is_php_echo_kw(name: &str) -> bool {
    matches!(name, "echo" | "print")
}

pub fn is_php_include_or_eval_kw(name: &str) -> bool {
    matches!(
        name,
        "include" | "include_once" | "require" | "require_once" | "eval"
    )
}

/// Language-specification class constructor method names (`__construct`, `__init__`, `constructor`, or class name).
pub fn is_class_ctor_name(class_name: &str, method_name: &str) -> bool {
    method_name == class_name || matches!(method_name, "__construct" | "__init__" | "constructor")
}

// ============================================================================
// SECTION 3: RFC_ISA_GRAMMAR (NIST/JCA, POSIX Shell, Intel/AMD64 GAS ISA)
// ============================================================================

/// Explicit POSIX / Windows shell command-vector binary & flag (`["sh", "-c", tpl]`).
pub fn is_shell_vector_bin(s: &str) -> bool {
    let lo = s.to_ascii_lowercase();
    matches!(
        lo.as_str(),
        "sh" | "/bin/sh" | "bash" | "/bin/bash" | "cmd.exe"
    )
}

pub fn is_shell_vector_flag(s: &str) -> bool {
    let lo = s.to_ascii_lowercase();
    matches!(lo.as_str(), "-c" | "/c")
}

/// POSIX shell interpreter basenames & Dockerfile POSIX tokens (ZERO third-party CLI tools!).
pub fn is_posix_shell_bin(base: &str) -> bool {
    matches!(base, "sh" | "bash" | "dash" | "ash" | "zsh")
}

pub fn is_posix_root_user(user: &str) -> bool {
    let lo = user.to_ascii_lowercase();
    matches!(lo.as_str(), "root" | "0")
}

pub fn is_posix_chmod_cmd(base: &str) -> bool {
    base == "chmod"
}

pub fn is_world_writable_mode(tok: &str) -> bool {
    matches!(tok, "777" | "0777" | "a+rwx")
}

/// NIST SP 800-38A / JCA 3-tuple cipher-transform grammar tokens (`ALG/MODE/PADDING`).
pub fn is_jca_padding_token(upper: &str) -> bool {
    upper.ends_with("PADDING") || upper == "NOPADDING"
}

pub fn is_jca_ecb_mode(upper: &str) -> bool {
    upper == "ECB"
}

pub fn is_jca_rsa_alg(upper: &str) -> bool {
    upper == "RSA"
}

pub fn is_nist_broken_cipher_alg(upper: &str) -> bool {
    matches!(upper, "DES" | "DESEDE" | "RC2" | "RC4" | "ARCFOUR")
}

/// NIST SP 800-131A / RFC 7465 explicit broken cipher mode/flag literals (`-aes-256-ecb`, `DES-ECB`, `MODE_ECB`, `CAST5`).
pub fn is_nist_broken_cipher_flag_or_mode(raw: &str) -> bool {
    let t = raw.trim().to_ascii_uppercase();
    matches!(
        t.as_str(),
        "-AES-256-ECB"
            | "-AES-128-ECB"
            | "-AES-192-ECB"
            | "-DES-ECB"
            | "-DES-CBC"
            | "-RC4"
            | "AES-256-ECB"
            | "AES-128-ECB"
            | "AES-192-ECB"
            | "AES-ECB"
            | "DES-ECB"
            | "RC4"
            | "CAST5"
            | "MODE_ECB"
    )
}

/// RFC 6265 HTTP `Set-Cookie` header & attribute tokens.
pub fn is_rfc6265_set_cookie_key(key: &str) -> bool {
    key.trim().eq_ignore_ascii_case("set-cookie")
}

pub fn is_rfc6265_secure_attr(tok: &str) -> bool {
    tok.trim().eq_ignore_ascii_case("secure")
}

pub fn is_rfc6265_httponly_or_samesite(tok: &str) -> bool {
    let lo = tok.trim().to_ascii_lowercase();
    lo == "httponly" || lo.starts_with("samesite=")
}

pub fn is_rfc9110_text_html_mime(s: &str) -> bool {
    s.trim().to_ascii_lowercase().starts_with("text/html")
}

/// W3C HTML5 / SVG / MathML / CSS / RFC 3986 active-content specification tokens.
pub fn is_w3c_url_attr(attr_lower: &str) -> bool {
    matches!(
        attr_lower,
        "href" | "xlink:href" | "src" | "action" | "formaction" | "data" | "poster" | "background"
    )
}

pub fn is_w3c_active_uri_prefix(norm_lower: &str) -> bool {
    norm_lower.starts_with("javascript:")
        || norm_lower.starts_with("vbscript:")
        || norm_lower.starts_with("livescript:")
        || norm_lower.starts_with("data:text/html")
        || norm_lower.starts_with("data:application/xhtml")
}

pub fn is_w3c_benign_js_uri(norm_lower: &str) -> bool {
    matches!(
        norm_lower,
        "javascript:void(0)" | "javascript:void(0);" | "javascript:;" | "javascript:"
    )
}

pub fn is_w3c_data_svg_prefix(norm_lower: &str) -> bool {
    norm_lower.starts_with("data:image/svg+xml")
}

pub fn is_w3c_svg_or_math_tag(tag_lower: &str) -> bool {
    matches!(tag_lower, "svg" | "math")
}

pub fn is_w3c_foreign_active_child(tag_lower: &str) -> bool {
    matches!(
        tag_lower,
        "script" | "foreignobject" | "animate" | "set" | "handler"
    )
}

pub fn is_w3c_dangerous_embed_tag(tag_lower: &str) -> bool {
    matches!(tag_lower, "embed" | "applet")
}

pub fn is_w3c_interactive_ui_tag(tag_lower: &str) -> bool {
    matches!(
        tag_lower,
        "a" | "button" | "input" | "form" | "select" | "textarea"
    )
}

pub fn is_w3c_srcdoc_attr(attr_lower: &str) -> bool {
    attr_lower == "srcdoc"
}

pub fn is_w3c_style_attr(attr_lower: &str) -> bool {
    attr_lower == "style"
}

pub fn is_w3c_xml_event_attr(attr_lower: &str) -> bool {
    matches!(attr_lower, "ev:event" | "ev:handler")
}

pub fn is_w3c_object_classid_or_param(tag_lower: &str, attr_lower: &str) -> bool {
    (tag_lower == "object" && attr_lower == "classid")
        || (tag_lower == "param" && attr_lower == "value")
}

pub fn is_w3c_script_xmlns(tag_lower: &str, attr_lower: &str) -> bool {
    tag_lower == "script" && attr_lower == "xmlns"
}

pub fn has_w3c_css_active_expr(norm_lower: &str) -> bool {
    norm_lower.contains("expression(")
        || norm_lower.contains("javascript:")
        || norm_lower.contains("vbscript:")
        || norm_lower.contains("behavior:")
        || norm_lower.contains("-moz-binding:")
}

/// POSIX Bash & CGI/RFC 3875 environment tokens.
pub fn is_posix_eval_cmd(cmd: &str) -> bool {
    cmd == "eval"
}

pub fn is_posix_case_kw(line: &str) -> Option<&str> {
    let rest = line.strip_prefix("case")?;
    if rest.starts_with(char::is_whitespace) {
        Some(rest.trim_start())
    } else {
        None
    }
}

pub fn is_posix_esac_kw(line: &str) -> bool {
    line == "esac" || line.starts_with("esac;")
}

pub fn is_sql_lang(lang: &str) -> bool {
    lang == "sql"
}

/// W3C HTML5 named character references relevant to URI/tag obfuscation.
pub fn decode_w3c_named_entity(ent_lower: &str) -> Option<char> {
    match ent_lower {
        "colon" => Some(':'),
        "tab" => Some('\t'),
        "newline" => Some('\n'),
        "lt" => Some('<'),
        "gt" => Some('>'),
        "quot" => Some('"'),
        "apos" => Some('\''),
        "amp" => Some('&'),
        _ => None,
    }
}

pub fn is_rfc3875_http_env_var(name: &str) -> bool {
    name.starts_with("HTTP_") || matches!(name, "QUERY_STRING" | "REQUEST_URI" | "PATH_INFO")
}

/// ISO/IEC 9075 SQL injection breakout keyword tokens for standalone `.sql` RFC 3986 decoded payloads.
pub fn is_iso_sql_stmt_kw(upper: &str) -> bool {
    matches!(
        upper,
        "SELECT" | "UNION" | "INSERT" | "UPDATE" | "DELETE" | "DROP" | "ALTER" | "EXEC" | "WAITFOR"
    )
}

pub fn is_iso_sql_bool_kw(upper: &str) -> bool {
    matches!(
        upper,
        "AND" | "OR" | "XOR" | "HAVING" | "ORDER" | "GROUP" | "INTO"
    )
}

/// Pure x86_64 GAS ISA opcode classification (Intel/AMD64 SDM).
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum AsmOp {
    Mov,
    MovQ,
    MovL,
    LeaQ,
    Xor,
    Add,
    Sub,
    Cmp,
    Test,
    Div,
    Call,
    Ret,
    Jmp,
    Je,
    Jne,
    Jg,
    Jge,
    Jl,
    Jle,
    Ja,
    Jae,
    Jb,
    Jbe,
}

pub fn parse_x86_64_op(op: &str) -> Option<AsmOp> {
    Some(match op {
        "movq" => AsmOp::MovQ,
        "movl" => AsmOp::MovL,
        "movw" | "movb" | "movslq" | "movzbl" | "movsbl" => AsmOp::Mov,
        "leaq" => AsmOp::LeaQ,
        "xorl" | "xorq" => AsmOp::Xor,
        "addl" | "addq" => AsmOp::Add,
        "subl" | "subq" => AsmOp::Sub,
        "cmpl" | "cmpq" => AsmOp::Cmp,
        "testl" | "testq" => AsmOp::Test,
        "idivl" | "idivq" | "divl" | "divq" => AsmOp::Div,
        "callq" | "call" => AsmOp::Call,
        "retq" | "ret" => AsmOp::Ret,
        "jmp" => AsmOp::Jmp,
        "je" | "jz" => AsmOp::Je,
        "jne" | "jnz" => AsmOp::Jne,
        "jg" => AsmOp::Jg,
        "jge" => AsmOp::Jge,
        "jl" => AsmOp::Jl,
        "jle" => AsmOp::Jle,
        "ja" => AsmOp::Ja,
        "jae" => AsmOp::Jae,
        "jb" => AsmOp::Jb,
        "jbe" => AsmOp::Jbe,
        _ => return None,
    })
}

/// Pure GAS assembler data/section directives.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum AsmDir {
    Section,
    Text,
    Long,
    Quad,
    Short,
    Byte,
    Zero,
}

pub fn parse_gas_directive(dir: &str) -> Option<AsmDir> {
    Some(match dir {
        ".section" => AsmDir::Section,
        ".text" => AsmDir::Text,
        ".long" => AsmDir::Long,
        ".quad" => AsmDir::Quad,
        ".short" => AsmDir::Short,
        ".byte" => AsmDir::Byte,
        ".zero" | ".space" => AsmDir::Zero,
        _ => return None,
    })
}

pub fn is_gas_text_section_line(line: &str) -> bool {
    line.contains("__text") || line.contains(".text")
}

pub fn is_gas_rbp(tok: &str) -> bool {
    tok == "%rbp"
}

pub fn is_gas_rip(tok: &str) -> bool {
    tok == "%rip"
}
