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

/// Standard language visibility/linkage header checks (C `static`, OOP `private`).
pub fn is_c_static_header(header_line: &str) -> bool {
    header_line.starts_with("static ") || header_line.contains(" static ")
}

pub fn is_oop_private_header(header_line: &str) -> bool {
    header_line.starts_with("private ") || header_line.contains(" private ")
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

/// Standard receiver identifiers across OOP languages (`self`, `cls`, `this`, `$this`).
pub fn is_receiver_ident(name: &str) -> bool {
    matches!(name, "self" | "cls" | "this" | "$this" | "super")
}

/// W3C HTML navigation redirect target (`window.location = ...` / `location.href = ...`).
/// Strictly scoped to W3C browser JS/TS languages (prevents Java `Builder.location` FPs).
pub fn is_w3c_redirect_target(lang: &str, base_ident: Option<&str>, field: &str) -> bool {
    if !matches!(lang, "javascript" | "typescript") {
        return false;
    }
    (field == "location" && matches!(base_ident, Some("window" | "document" | "self" | "top")))
        || (field == "href" && base_ident == Some("location"))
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

/// ISO C `calloc(nmemb, size)` (two-arg allocator).
pub fn is_c_calloc(leaf: &str) -> bool {
    leaf == "calloc"
}

/// ISO C `realloc(ptr, size)` (re-sizes/frees previous block).
pub fn is_c_realloc(leaf: &str) -> bool {
    leaf == "realloc"
}

/// ISO C stdlib `free`.
pub fn is_c_free(leaf: &str) -> bool {
    leaf == "free"
}

/// ISO C / POSIX non-returning process termination functions.
pub fn is_c_noreturn(leaf: &str) -> bool {
    matches!(
        leaf,
        "exit" | "_exit" | "_Exit" | "abort" | "quick_exit" | "longjmp" | "__assert_fail"
    )
}

/// ISO C / POSIX file stream open/close functions (P2 resource lifecycle).
pub fn is_c_file_open(leaf: &str) -> bool {
    matches!(leaf, "fopen" | "fdopen" | "popen")
}

pub fn is_c_file_close(leaf: &str) -> bool {
    matches!(leaf, "fclose" | "pclose")
}

/// ISO C / POSIX I/O functions that read external bytes into a destination buffer (arg 0).
pub fn is_c_io_buf_read(leaf: &str) -> bool {
    matches!(leaf, "fgets" | "gets" | "fread")
}

/// POSIX `read(fd, buf, count)` / `recv(sock, buf, len, flags)` (destination buffer is arg 1).
pub fn is_posix_fd_read(leaf: &str) -> bool {
    matches!(leaf, "read" | "recv")
}

/// ISO C formatted input (`scanf` / `fscanf`) writing into `&var` out-arguments.
pub fn is_c_scanf(leaf: &str) -> bool {
    matches!(leaf, "scanf" | "fscanf")
}

/// Returns true for languages where executable entry points must live as methods on classes
/// (Java, C#, Kotlin, Swift) rather than top-level functions or scripts.
pub fn is_class_only_entry_lang(lang: &str) -> bool {
    matches!(lang, "java" | "csharp" | "kotlin" | "swift")
}

/// Standard OS/language environment or console input reads returning external string/bytes.
pub fn is_stdlib_env_or_stdin_read(leaf: &str, qual: &str) -> bool {
    matches!(leaf, "getenv" | "readLine" | "ReadLine")
        || matches!(
            qual,
            "System.getenv" | "os.getenv" | "os.Getenv" | "env::var"
        )
}

/// PHP language-spec superglobal variables carrying external HTTP/CGI input.
pub fn is_php_superglobal(name: &str) -> bool {
    matches!(
        name,
        "$_GET"
            | "$_POST"
            | "$_REQUEST"
            | "$_COOKIE"
            | "$_SERVER"
            | "$_ENV"
            | "$_FILES"
            | "_GET"
            | "_POST"
            | "_REQUEST"
            | "_COOKIE"
            | "_SERVER"
            | "_ENV"
            | "_FILES"
    )
}

/// ISO C stdlib raw buffer copy/fill functions.
pub fn is_c_mem_op(leaf: &str) -> bool {
    matches!(
        leaf,
        "memcpy" | "memmove" | "memset" | "strcpy" | "strncpy" | "strcat" | "strncat" | "sprintf"
    )
}

/// ISO C `strcpy` / `strcat`.
pub fn is_c_strcpy(leaf: &str) -> bool {
    matches!(leaf, "strcpy" | "strcat")
}

/// ISO C bounded copy (`memcpy` / `memmove` / `strncpy` / `memset`) where arg 2 is byte count.
pub fn is_c_bounded_mem_op(leaf: &str) -> bool {
    matches!(leaf, "memcpy" | "memmove" | "strncpy" | "memset")
}

/// ISO C `sprintf(dst, fmt, ...)`.
pub fn is_c_sprintf(leaf: &str) -> bool {
    leaf == "sprintf"
}

/// Standard string formatting functions (`sprintf`, `String.format`, `fmt.Sprintf`).
pub fn is_stdlib_sprintf(leaf: &str, qual: &str) -> bool {
    matches!(leaf, "sprintf" | "Sprintf") || matches!(qual, "String.format" | "fmt.Sprintf")
}

/// Standard URL decoding functions (identity-preserving for P1 payload semantics).
pub fn is_stdlib_url_decode(leaf: &str, qual: &str) -> bool {
    matches!(
        leaf,
        "unquote" | "unquote_plus" | "decodeURIComponent" | "decodeURI" | "urldecode"
    ) || matches!(qual, "URLDecoder.decode" | "url.QueryUnescape")
}

/// Standard integer coercion functions across Python/C/JS/Java/C#/Go/PHP stdlib.
pub fn is_stdlib_int_parse(leaf: &str) -> bool {
    matches!(
        leaf,
        "int"
            | "atoi"
            | "atol"
            | "strtol"
            | "parseInt"
            | "Atoi"
            | "ParseInt"
            | "intval"
            | "Parse"
            | "TryParse"
    )
}

/// Standard collection/buffer mutation & lookup methods (`Map`/`List`/`StringBuilder` across Java/C#/Python/JS/PHP).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StdContainerMethod {
    MapPut,
    MapGet,
    ListAdd,
    ListGet,
    ListRemove,
    StrBufAppend,
    ToStr,
    Length,
}

pub fn classify_std_container_method(leaf: &str) -> Option<StdContainerMethod> {
    match leaf {
        "put" | "set" => Some(StdContainerMethod::MapPut),
        "get" => Some(StdContainerMethod::MapGet),
        "add" | "push" | "Add" => Some(StdContainerMethod::ListAdd),
        "remove" | "pop" | "Remove" => Some(StdContainerMethod::ListRemove),
        "append" | "Append" => Some(StdContainerMethod::StrBufAppend),
        "toString" | "ToString" => Some(StdContainerMethod::ToStr),
        "len" | "length" | "size" | "Count" | "strlen" => Some(StdContainerMethod::Length),
        _ => None,
    }
}

/// Standard string methods (`strip`, `trim`, `lower`, `upper`, `startswith`, `endswith`, `format`, `substring`, `replace`, `split`, `concat`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StdStrMethod {
    Trim,
    Lower,
    Upper,
    StartsWith,
    EndsWith,
    Format,
    Substring,
    Replace,
    Concat,
    Contains,
    CharAt,
}

pub fn classify_std_str_method(leaf: &str) -> Option<StdStrMethod> {
    match leaf {
        "strip" | "trim" | "Trim" => Some(StdStrMethod::Trim),
        "lower" | "toLowerCase" | "ToLower" => Some(StdStrMethod::Lower),
        "upper" | "toUpperCase" | "ToUpper" => Some(StdStrMethod::Upper),
        "startswith" | "startsWith" | "StartsWith" => Some(StdStrMethod::StartsWith),
        "endswith" | "endsWith" | "EndsWith" => Some(StdStrMethod::EndsWith),
        "format" | "Format" => Some(StdStrMethod::Format),
        "substring" | "substr" | "Substring" | "slice" => Some(StdStrMethod::Substring),
        "replace" | "replaceAll" | "Replace" => Some(StdStrMethod::Replace),
        "concat" => Some(StdStrMethod::Concat),
        "contains" | "includes" | "Contains" => Some(StdStrMethod::Contains),
        "charAt" => Some(StdStrMethod::CharAt),
        _ => None,
    }
}

/// Standard constructor names for collections & string buffers (`HashMap`, `ArrayList`, `StringBuilder`, etc.).
pub fn is_stdlib_map_ctor(leaf: &str) -> bool {
    matches!(
        leaf,
        "HashMap" | "LinkedHashMap" | "TreeMap" | "Dictionary" | "Map" | "dict"
    )
}

pub fn is_stdlib_list_ctor(leaf: &str) -> bool {
    matches!(
        leaf,
        "ArrayList" | "LinkedList" | "List" | "Vector" | "list" | "array"
    )
}

pub fn is_stdlib_strbuf_ctor(leaf: &str) -> bool {
    matches!(leaf, "StringBuilder" | "StringBuffer" | "StringIO")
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

/// Language dynamic evaluation (`eval`, `exec`).
/// In JS/TS, excludes method calls (`RegExp.prototype.exec`) per ECMA-262.
pub fn is_stdlib_code_eval(lang: &str, leaf: &str, is_method: bool) -> bool {
    if matches!(lang, "javascript" | "typescript") {
        return leaf == "eval" && !is_method;
    }
    if lang == "php" {
        return leaf == "eval";
    }
    if lang == "python" {
        return matches!(leaf, "eval" | "exec") && !is_method;
    }
    leaf == "eval" && !is_method
}

/// POSIX / OS shell execution across language standard libraries.
pub fn is_stdlib_shell_call(lang: &str, leaf: &str, qual: &str) -> bool {
    match lang {
        "python" => {
            matches!(qual, "os.system" | "os.popen")
                || (matches!(
                    leaf,
                    "run" | "Popen" | "call" | "check_call" | "check_output"
                ) && qual.contains("subprocess"))
        }
        "c" | "cpp" => matches!(leaf, "system" | "popen"),
        "php" | "php_only" => matches!(
            leaf,
            "system" | "exec" | "shell_exec" | "passthru" | "popen" | "proc_open"
        ),
        "java" | "kotlin" => {
            (leaf == "exec" && qual.contains("Runtime"))
                || leaf == "ProcessBuilder"
                || qual.ends_with("ProcessBuilder")
        }
        "javascript" | "typescript" => {
            matches!(leaf, "execSync" | "spawnSync")
                || (leaf == "exec" && qual.contains("child_process"))
        }
        "go" => qual == "exec.Command" || qual.ends_with(".Command"),
        "ruby" => matches!(leaf, "system" | "exec"),
        "csharp" => qual == "Process.Start" || leaf == "ProcessStartInfo",
        _ => false,
    }
}

/// Standard OS file open/read APIs across language standard libraries.
pub fn is_stdlib_file_fn(lang: &str, leaf: &str, qual: &str, is_method: bool) -> bool {
    match lang {
        "python" => {
            (!is_method && leaf == "open") || matches!(qual, "io.open" | "codecs.open" | "os.open")
        }
        "c" | "cpp" => matches!(leaf, "fopen" | "open"),
        "java" | "kotlin" => {
            matches!(
                leaf,
                "File"
                    | "FileInputStream"
                    | "FileOutputStream"
                    | "FileReader"
                    | "FileWriter"
                    | "RandomAccessFile"
            ) || matches!(
                qual,
                "Files.readAllBytes"
                    | "Files.readString"
                    | "Files.newInputStream"
                    | "Files.lines"
                    | "Paths.get"
            )
        }
        "php" | "php_only" => matches!(
            leaf,
            "fopen" | "file_get_contents" | "readfile" | "file" | "include" | "require"
        ),
        "go" => matches!(
            qual,
            "os.Open" | "os.ReadFile" | "os.Create" | "ioutil.ReadFile"
        ),
        "rust" => {
            matches!(
                qual,
                "fs::read_to_string" | "fs::read" | "File::open" | "std::fs::read_to_string"
            ) || leaf == "read_to_string"
        }
        "javascript" | "typescript" => {
            matches!(
                leaf,
                "readFile" | "readFileSync" | "createReadStream" | "writeFileSync"
            ) && qual.contains("fs")
        }
        "csharp" => matches!(
            qual,
            "File.ReadAllText" | "File.ReadAllBytes" | "File.OpenRead" | "File.Open"
        ),
        _ => false,
    }
}

/// Standard `Path` file read/write methods.
pub fn is_stdlib_file_method(leaf: &str) -> bool {
    matches!(leaf, "read_text" | "read_bytes" | "write_text")
}

/// Language-standard raw HTML/response output sinks (verified by Ironoak HTML AST parser).
pub fn is_stdlib_raw_output_sink(lang: &str, leaf: &str, qual: &str) -> bool {
    match lang {
        "php" | "php_only" => matches!(leaf, "echo" | "print"),
        "java" | "kotlin" => {
            matches!(leaf, "println" | "print" | "write" | "format" | "printf")
                && (qual.contains("Writer") || qual.contains("writer") || qual.contains("out"))
        }
        "csharp" => matches!(leaf, "Write" | "WriteLine") && qual.contains("Response"),
        _ => false,
    }
}

/// Language-standard HTML escaping functions (PHP/Python/Go/C# stdlib).
pub fn is_stdlib_html_escape_ext(leaf: &str, qual: &str) -> bool {
    is_stdlib_html_escape(leaf, qual)
        || matches!(leaf, "htmlspecialchars" | "htmlentities" | "HtmlEncode")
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
