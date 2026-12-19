//! Single audited ISO / POSIX / W3C / RFC / SQL Language-Specification Axiom Table.
//!
//! This file is the **ONLY** place in Maple permitted to name language, OS,
//! W3C DOM, or RFC/SQL specification tokens. Every other crate (`maple-graph`,
//! `maple-oracle`, `maple-prover`) is mechanically audited by Ironoak's own
//! Rust parser to ensure ZERO ad-hoc identifier string matching exists outside
//! this table — eliminating framework whack-a-mole by construction.

/// Standard compiler/language metadata attributes (not external runtime hooks).
pub fn is_lang_metadata_attr(leaf: &str) -> bool {
    matches!(
        leaf,
        "property"
            | "staticmethod"
            | "classmethod"
            | "abstractmethod"
            | "override"
            | "inline"
            | "allow"
            | "expect"
            | "cfg"
            | "derive"
            | "test"
            | "deprecated"
            | "dataclass"
            | "cached_property"
            | "lru_cache"
    )
}

/// Standard program entry symbols (ISO C / libFuzzer).
pub fn is_std_program_entry(name: &str) -> bool {
    matches!(name, "main" | "LLVMFuzzerTestOneInput")
}

/// W3C standard browser network constructors/APIs (`XMLHttpRequest`, `fetch`).
pub fn is_w3c_network_api(leaf: &str) -> bool {
    matches!(leaf, "XMLHttpRequest" | "fetch")
}

/// W3C standard browser `location` properties (`search`, `hash`, `href`).
pub fn is_w3c_location_source(obj: &str, field: &str) -> bool {
    obj == "location" && matches!(field, "search" | "hash" | "href")
}

/// W3C DOM HTML injection properties (`innerHTML`, `outerHTML`).
pub fn is_w3c_dom_html_prop(field: &str) -> bool {
    matches!(field, "innerHTML" | "outerHTML")
}

/// W3C HTML navigation redirect target (`window.location = ...` / `location.href = ...`).
pub fn is_w3c_redirect_target(base_ident: Option<&str>, field: &str) -> bool {
    field == "location" || (field == "href" && base_ident == Some("location"))
}

/// W3C `document.write`.
pub fn is_w3c_document_write(qual: &str) -> bool {
    qual == "document.write"
}

/// RFC 9110 Section 10.2.2 HTTP `Location` header key.
pub fn is_rfc9110_location_header(key: &str) -> bool {
    key.eq_ignore_ascii_case("location")
}

/// Language literal null / boolean tokens.
pub fn parse_lang_literal_ident(name: &str) -> Option<LangLitToken> {
    match name {
        "NULL" | "nullptr" | "None" | "nil" => Some(LangLitToken::Null),
        "true" | "True" => Some(LangLitToken::Bool(true)),
        "false" | "False" => Some(LangLitToken::Bool(false)),
        _ => None,
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LangLitToken {
    Null,
    Bool(bool),
}

/// ISO C stdlib heap allocators.
pub fn is_c_allocator(leaf: &str) -> bool {
    matches!(leaf, "malloc" | "calloc" | "realloc" | "strdup")
}

/// ISO C stdlib `free`.
pub fn is_c_free(leaf: &str) -> bool {
    leaf == "free"
}

/// ISO C stdlib raw buffer copy/fill functions.
pub fn is_c_mem_op(leaf: &str) -> bool {
    matches!(leaf, "memcpy" | "memset" | "strcpy" | "strncpy")
}

/// ISO C `strcpy`.
pub fn is_c_strcpy(leaf: &str) -> bool {
    leaf == "strcpy"
}

/// Standard integer coercion functions across Python/C/JS/Go stdlib.
pub fn is_stdlib_int_parse(leaf: &str) -> bool {
    matches!(
        leaf,
        "int" | "atoi" | "atol" | "parseInt" | "Atoi" | "ParseInt"
    )
}

/// Standard string/path wrapper constructors.
pub fn is_stdlib_str_wrapper(leaf: &str) -> bool {
    matches!(leaf, "str" | "String" | "Path" | "PurePosixPath")
}

/// ECMA-262 `JSON.parse`.
pub fn is_ecma_json_parse(qual: &str) -> bool {
    qual == "JSON.parse"
}

/// Standard HTML entity escaping (`html.escape`, `html.EscapeString`).
pub fn is_stdlib_html_escape(leaf: &str, qual: &str) -> bool {
    matches!(qual, "html.escape" | "html.EscapeString") || leaf == "escape"
}

/// POSIX shell quoting (`shlex.quote`, `pipes.quote`).
pub fn is_stdlib_shell_quote(qual: &str) -> bool {
    matches!(qual, "shlex.quote" | "pipes.quote")
}

/// POSIX path basename (`os.path.basename`, `filepath.Base`).
pub fn is_stdlib_path_basename(leaf: &str, qual: &str) -> bool {
    matches!(qual, "os.path.basename" | "filepath.Base") || leaf == "basename"
}

/// POSIX path join (`os.path.join`, `posixpath.join`, `filepath.Join`).
pub fn is_stdlib_path_join(qual: &str) -> bool {
    matches!(
        qual,
        "os.path.join" | "posixpath.join" | "ntpath.join" | "path.join" | "filepath.Join"
    )
}

/// Standard string methods (`strip`, `trim`, `lower`, `upper`, `startswith`, `endswith`, `format`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StdStrMethod {
    Trim,
    Lower,
    Upper,
    StartsWith,
    EndsWith,
    Format,
}

pub fn classify_std_str_method(leaf: &str) -> Option<StdStrMethod> {
    match leaf {
        "strip" | "trim" => Some(StdStrMethod::Trim),
        "lower" | "toLowerCase" => Some(StdStrMethod::Lower),
        "upper" | "toUpperCase" => Some(StdStrMethod::Upper),
        "startswith" | "startsWith" => Some(StdStrMethod::StartsWith),
        "endswith" | "endsWith" => Some(StdStrMethod::EndsWith),
        "format" => Some(StdStrMethod::Format),
        _ => None,
    }
}

/// Language dynamic evaluation (`eval`, `exec`).
pub fn is_stdlib_code_eval(leaf: &str) -> bool {
    matches!(leaf, "eval" | "exec")
}

/// POSIX / OS shell execution (`os.system`, `os.popen`, `subprocess.*`).
pub fn is_stdlib_shell_call(leaf: &str, qual: &str) -> bool {
    matches!(qual, "os.system" | "os.popen")
        || (matches!(
            leaf,
            "run" | "Popen" | "call" | "check_call" | "check_output"
        ) && qual.contains("subprocess"))
}

/// Standard OS file open/read APIs.
pub fn is_stdlib_file_fn(leaf: &str) -> bool {
    matches!(leaf, "open" | "Open" | "ReadFile" | "read_to_string")
}

/// Standard `Path` file read/write methods.
pub fn is_stdlib_file_method(leaf: &str) -> bool {
    matches!(leaf, "read_text" | "read_bytes" | "write_text")
}

/// Standard SQL statement leading keywords (ISO SQL).
pub fn is_iso_sql_leading_keyword(upper_word: &str) -> bool {
    matches!(
        upper_word,
        "SELECT" | "INSERT" | "UPDATE" | "DELETE" | "WITH" | "CREATE" | "DROP" | "ALTER"
    )
}

/// Standard HTML AST element node kinds emitted by Ironoak's HTML grammar.
pub fn is_ironoak_html_element_kind(kind: &str) -> bool {
    matches!(kind, "element" | "start_tag" | "script_element")
}

/// Keyword argument names from Python stdlib / HTTP (`shell`, `content_type`).
pub fn is_shell_kwarg(name: &str) -> bool {
    name == "shell"
}

pub fn is_non_html_media_type(kw_name: &str, val: &str) -> bool {
    kw_name == "content_type" && !val.to_ascii_lowercase().contains("html")
}

/// Standard exception class names for division-by-zero catches.
pub fn is_div_zero_exception(ty: &str) -> bool {
    ty.is_empty()
        || ty.contains("ZeroDivisionError")
        || ty.contains("ArithmeticError")
        || ty.contains("Exception")
}

/// Complete set of language/ISO/POSIX/W3C stdlib identifiers preserved by the
/// Ironoak-powered automatic alpha-renamer (everything else gets scrambled to `sym_N`!).
pub const STDLIB_PRESERVED_IDENTIFIERS: &[&str] = &[
    // Python / JS / Go / Rust / C stdlib & builtins
    "os",
    "path",
    "join",
    "basename",
    "html",
    "escape",
    "shlex",
    "quote",
    "subprocess",
    "run",
    "shell",
    "system",
    "popen",
    "open",
    "eval",
    "exec",
    "int",
    "float",
    "str",
    "len",
    "bool",
    "True",
    "False",
    "None",
    "startswith",
    "endswith",
    "strip",
    "lower",
    "upper",
    "format",
    "content_type",
    "ZeroDivisionError",
    "ValueError",
    "Exception",
    "sys",
    "stdin",
    "read",
    "globals",
    // C stdlib & primitive type keywords
    "char",
    "void",
    "long",
    "short",
    "double",
    "unsigned",
    "signed",
    "stdlib",
    "malloc",
    "calloc",
    "realloc",
    "strdup",
    "free",
    "memcpy",
    "memset",
    "strcpy",
    "strncpy",
    "NULL",
    "nullptr",
    "int32_t",
    "int64_t",
    "uint32_t",
    "uint64_t",
    "size_t",
    "main",
    // W3C / JS stdlib
    "JSON",
    "parse",
    "XMLHttpRequest",
    "fetch",
    "document",
    "write",
    "window",
    "location",
    "href",
    "innerHTML",
    "outerHTML",
    "search",
    "hash",
    "String",
    "parseInt",
];
