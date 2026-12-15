//! Minimal OS / language process-boundary ABI kernel & entrypoint classifiers.
//!
//! Zero framework catalogs! This module defines ONLY:
//! - Irreducible OS/language process-boundary inputs (`lookup_process_source_expr`,
//!   `lookup_os_io_source`)
//! - Irreducible OS/language runtime execution primitives (`lookup_os_exec_sink`)
//! - Entrypoint & runtime-enforced scalar type predicates
//! - Pure non-exec / reversible-decoder classifiers for Grammar-Driven Boundary Inference

use maple_abi::{
    ALL_INJECTION_HAZ, BIT_CLI_ARG, BIT_ENV_VAR, BIT_FILE_INPUT, BIT_HTTP_BODY, BIT_HTTP_COOKIE,
    BIT_HTTP_HEADER, BIT_HTTP_PARAM, BIT_IPC_NET, HAZ_CMDI, HAZ_CODEI, HAZ_DESER, HAZ_HEADER,
    HAZ_LDAPI, HAZ_PATH, HAZ_REDIRECT, HAZ_SQLI, HAZ_SSRF, HAZ_XSS,
};

use crate::catalog::{callee_suffix_matches, token_list_contains};

// -----------------------------------------------------------------------------
// Entrypoint & Runtime-Enforced Scalar Type Classifiers
// -----------------------------------------------------------------------------

pub const ENTRYPOINT_DECORATORS: &str = "route get post put delete patch head options \
    requestmapping getmapping postmapping putmapping deletemapping patchmapping \
    httpget httppost httpput httpdelete httppatch api_view endpoint webservlet webfilter \
    path controller restcontroller apicontroller handler websocket graphql query_field mutation_field";

pub const REQUEST_PARAM_TYPES: &str = "httpservletrequest servletrequest httprequest httprequestbase \
    wsgirequest httplib::request httplib::request& \
    httpcontext http.request *http.request serverrequest webrequest incomingmessage request \
    iformcollection iformfile multipartfile routingcontext applicationcall routingcall \
    gin.context echo.context fiber.ctx";

pub const RESPONSE_PARAM_TYPES: &str = "httpservletresponse servletresponse httpresponse \
    httpresponsebase httplib::response httplib::response& response http.responsewriter \
    responsewriter printwriter servletoutputstream serverresponse webresponse \
    httpserverresponse outgoingmessage";

pub const ENTRYPOINT_PARAM_HINTS: &str = "requestparam pathvariable requestbody requestheader \
    cookievalue queryparam pathparam headerparam formparam matrixparam beanparam \
    fromquery frombody fromroute fromheader fromform query path body header cookie form";

const RUST_REQUEST_EXTRACTORS: &str = "query path form json httprequest";

const INFRA_PARAM_NAMES: &str = "self this cls res resp response w out writer ctx context \
    logger log conn db tx pool client bus store repo service helper config cfg opts options _";

const INFRA_PARAM_TYPES: &str = "connection sqlconnection idbconnection dbconnection datasource \
    entitymanager jdbctemplate statement preparedstatement callablestatement \
    httpresponse httpservletresponse servletresponse httplib::response httplib::response& \
    responsewriter writer printwriter \
    outputstream logger ilogger context httpcontext cancellationtoken bus client httpclient \
    sql.db sql.tx db tx pool";

const STRICT_SCALAR_TYPES: &str = "int integer int8 int16 int32 int64 uint uint8 uint16 uint32 \
    uint64 uintptr i8 i16 i32 i64 i128 isize u8 u16 u32 u64 u128 usize f32 f64 float float32 \
    float64 double decimal short long byte sbyte bool boolean size_t ssize_t ptrdiff_t off_t \
    int32_t int64_t uint32_t uint64_t unsigned signed number";

/// Returns `true` when `ty` is a compile/runtime-enforced numeric or boolean scalar in `lang`.
/// Erased type annotations in Python/TypeScript are NEVER treated as runtime-safe.
pub fn is_typed_scalar_safe(lang: &str, ty: &str) -> bool {
    if matches!(
        lang,
        "python" | "typescript" | "javascript" | "ruby" | "bash"
    ) {
        return false;
    }
    let clean = ty
        .trim()
        .trim_start_matches("const ")
        .trim_start_matches("mut ")
        .trim_start_matches('&')
        .trim_end_matches('?')
        .trim()
        .to_ascii_lowercase();
    if clean.contains('*') || clean.contains('[') || clean.contains("char") || clean.contains("str")
    {
        return false;
    }
    token_list_contains(STRICT_SCALAR_TYPES, &clean)
}

fn normalize_annotation_leaf(ann: &str) -> String {
    let s = ann
        .trim()
        .trim_start_matches('@')
        .trim_start_matches("#[")
        .trim_start_matches('[')
        .trim_end_matches(']');
    let head = s.split('(').next().unwrap_or(s).trim();
    head.rsplit(['.', ':', ' '])
        .next()
        .unwrap_or(head)
        .to_ascii_lowercase()
}

fn normalize_param_type(ty: &str) -> (String, bool) {
    let low = ty.trim().to_ascii_lowercase();
    let has_generics = low.contains('<');
    let head = low.split('<').next().unwrap_or(&low).trim();
    let clean = head
        .trim_start_matches("const ")
        .trim_start_matches("mut ")
        .trim_start_matches('*')
        .trim_start_matches('&')
        .trim_start_matches("mut ")
        .trim_end_matches(|c: char| c.is_ascii_whitespace() || matches!(c, '&' | '*' | '?'))
        .trim();
    (clean.to_string(), has_generics)
}

pub fn is_entrypoint_fn(
    lang: &str,
    name: &str,
    annotations: &[String],
    params: &[(String, Option<String>, Vec<String>)],
) -> bool {
    if annotations
        .iter()
        .any(|a| token_list_contains(ENTRYPOINT_DECORATORS, &normalize_annotation_leaf(a)))
    {
        return true;
    }
    if matches!(
        name,
        "doGet" | "doPost" | "doPut" | "doDelete" | "doPatch" | "service" | "ServeHTTP"
    ) {
        return true;
    }
    if lang == "go"
        && params.len() == 2
        && params[1]
            .1
            .as_deref()
            .is_some_and(|t| t.to_ascii_lowercase().contains("http.request"))
    {
        return true;
    }
    if lang == "python"
        && params.iter().any(|(pname, ty, anns)| {
            matches!(pname.as_str(), "request" | "req")
                && (ty.is_none() || is_request_param(lang, ty.as_deref(), anns))
        })
    {
        return true;
    }
    params
        .iter()
        .any(|(_, ty, anns)| is_request_param(lang, ty.as_deref(), anns))
}

pub fn is_request_param(lang: &str, ty: Option<&str>, annotations: &[String]) -> bool {
    if annotations
        .iter()
        .any(|a| token_list_contains(ENTRYPOINT_PARAM_HINTS, &normalize_annotation_leaf(a)))
    {
        return true;
    }
    if let Some(t) = ty {
        let (leaf, has_generics) = normalize_param_type(t);
        let tail = leaf.rsplit(['.', ':', '/']).next().unwrap_or(&leaf);
        if token_list_contains(REQUEST_PARAM_TYPES, &leaf)
            || token_list_contains(REQUEST_PARAM_TYPES, tail)
        {
            return true;
        }
        if lang == "rust" && has_generics && token_list_contains(RUST_REQUEST_EXTRACTORS, tail) {
            return true;
        }
    }
    false
}

/// Returns `true` when a function parameter is an inbound HTTP request channel
/// (by HTTP request type/annotation, or by unambiguous untyped parameter name).
pub fn is_request_channel_param(
    lang: &str,
    param_name: &str,
    ty: Option<&str>,
    annotations: &[String],
) -> bool {
    if is_request_param(lang, ty, annotations) {
        return true;
    }
    if ty.is_none() {
        let nlow = param_name.trim_start_matches('$').to_ascii_lowercase();
        return matches!(
            nlow.as_str(),
            "req" | "request" | "httprequest" | "http_request"
        );
    }
    false
}

/// Returns `true` when a function parameter is an outbound HTTP response channel
/// (`HttpServletResponse`, `ServletResponse`, `HttpResponse`, `Response`, `http.ResponseWriter`,
/// `ResponseWriter`, `HttpResponseBase`, `PrintWriter`, `ServletOutputStream`, etc.).
pub fn is_response_param(lang: &str, param_name: &str, ty: Option<&str>) -> bool {
    if let Some(t) = ty {
        let (leaf, _) = normalize_param_type(t);
        let tail = leaf.rsplit(['.', ':', '/']).next().unwrap_or(&leaf);
        return token_list_contains(RESPONSE_PARAM_TYPES, &leaf)
            || token_list_contains(RESPONSE_PARAM_TYPES, tail);
    }
    if matches!(
        lang,
        "javascript" | "typescript" | "python" | "ruby" | "php" | "php_only"
    ) {
        let nlow = param_name.trim_start_matches('$').to_ascii_lowercase();
        return matches!(
            nlow.as_str(),
            "response"
                | "resp"
                | "httpresponse"
                | "http_response"
                | "servletresponse"
                | "responsewriter"
        );
    }
    false
}

/// Returns `true` if a parameter is an infrastructure/context/connection/response handle
/// rather than attacker-controlled data (used when seeding standalone uncalled entrypoints).
pub fn is_infra_param(param_name: &str, param_ty: Option<&str>) -> bool {
    let nlow = param_name.trim().to_ascii_lowercase();
    if token_list_contains(INFRA_PARAM_NAMES, &nlow) {
        return true;
    }
    if let Some(t) = param_ty {
        let (leaf, _) = normalize_param_type(t);
        let tail = leaf.rsplit(['.', ':', '/']).next().unwrap_or(&leaf);
        if token_list_contains(INFRA_PARAM_TYPES, &leaf)
            || token_list_contains(INFRA_PARAM_TYPES, tail)
        {
            return true;
        }
    }
    false
}

// -----------------------------------------------------------------------------
// OS / Language Process-Boundary Input ABI Primitives
// -----------------------------------------------------------------------------

/// Irreducible OS/language process-boundary input expressions (superglobals,
/// `argv`, `env`, `stdin`, bash positional args).
pub fn lookup_process_source_expr(lang: &str, expr_path: &str) -> Option<u64> {
    let low = expr_path.to_ascii_lowercase();
    if matches!(lang, "php" | "php_only") {
        return match low.as_str() {
            "$_get" | "$_post" | "$_request" => Some(BIT_HTTP_PARAM | ALL_INJECTION_HAZ),
            "$_cookie" => Some(BIT_HTTP_COOKIE | ALL_INJECTION_HAZ),
            "$_files" => Some(BIT_HTTP_BODY | ALL_INJECTION_HAZ),
            "$_server" => Some(BIT_HTTP_HEADER | ALL_INJECTION_HAZ),
            "$_env" => Some(BIT_ENV_VAR | ALL_INJECTION_HAZ),
            _ => None,
        };
    }
    if lang == "bash"
        && token_list_contains(
            "$1 $2 $3 $4 $5 $6 $7 $8 $9 $@ $* 1 2 3 4 5 6 7 8 9 @ *",
            &low,
        )
    {
        return Some(BIT_CLI_ARG | ALL_INJECTION_HAZ);
    }
    if token_list_contains("argv sys.argv process.argv os.args std::env::args", &low) {
        return Some(BIT_CLI_ARG | ALL_INJECTION_HAZ);
    }
    if token_list_contains("os.environ process.env env", &low) {
        return Some(BIT_ENV_VAR | ALL_INJECTION_HAZ);
    }
    if token_list_contains("stdin sys.stdin system.in cin std::cin", &low) {
        return Some(BIT_FILE_INPUT | ALL_INJECTION_HAZ);
    }
    None
}

/// Irreducible OS/network/file I/O syscalls & language process-boundary input calls,
/// plus HTTP request parameter getters ONLY when the receiver is an entrypoint request param.
pub fn lookup_os_io_source(
    lang: &str,
    full_callee: &str,
    leaf: &str,
    recv_is_request_param: bool,
) -> Option<u64> {
    let full = full_callee.to_ascii_lowercase();
    let leaf = leaf.to_ascii_lowercase();
    if token_list_contains("getenv wgetenv _wgetenv", &leaf)
        || callee_suffix_matches(
            "os.getenv os.environ.get std::env::var env::var env::var_os std::env::args \
             env::args system.getenv environment.getenvironmentvariable",
            &full,
        )
        || matches!(
            full_callee.rsplit_once('.'),
            Some(("System" | "java.lang.System", "getProperty"))
        )
    {
        return Some(BIT_ENV_VAR | ALL_INJECTION_HAZ);
    }
    if token_list_contains("recv recvfrom recvmsg", &leaf) {
        return Some(BIT_IPC_NET | ALL_INJECTION_HAZ);
    }
    if token_list_contains(
        "fgets fgetws gets scanf fscanf getline fread readline read_line input raw_input \
         stream_get_contents",
        &leaf,
    ) || (matches!(lang, "c" | "cpp" | "bash") && leaf == "read")
    {
        return Some(BIT_FILE_INPUT | ALL_INJECTION_HAZ);
    }
    // Input-channel fallback when receiver is a known HTTP request parameter:
    // any non-predicate, non-session read on an inbound request channel yields tainted HTTP input.
    if recv_is_request_param && !is_pure_predicate_or_numeric(&leaf) && leaf != "getsession" {
        return Some(BIT_HTTP_PARAM | ALL_INJECTION_HAZ);
    }
    None
}

// -----------------------------------------------------------------------------
// OS / Language Runtime Execution ABI Primitives
// -----------------------------------------------------------------------------

/// Irreducible OS/language runtime execution boundary where a bare string variable
/// (with no embedded SQL/HTML/XPath/LDAP syntax) executes directly.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OsExecSink {
    pub rule_id: u32,
    pub hazard_mask: u64,
    pub primary_arg: Option<usize>,
    pub array_execve_safe: bool,
    pub check_recv: bool,
    /// True when the OS process execution primitive also returns the child process's stdout
    /// (return-channel dual of `lookup_os_exec_sink`).
    pub returns_process_stdout: bool,
}

const fn os_sink(
    rule_id: u32,
    hazard_mask: u64,
    primary_arg: Option<usize>,
    array_execve_safe: bool,
    check_recv: bool,
) -> OsExecSink {
    OsExecSink {
        rule_id,
        hazard_mask,
        primary_arg,
        array_execve_safe,
        check_recv,
        returns_process_stdout: false,
    }
}

/// Returns `true` when an OS process-execution primitive returns the child process's stdout
/// (`shell_exec`, `popen`, `_popen`, `wpopen`, `_wpopen`, `execSync`, `check_output`).
pub fn returns_os_process_stdout(full_callee: &str, leaf: &str) -> bool {
    let full = full_callee.to_ascii_lowercase();
    let leaf = leaf.to_ascii_lowercase();
    token_list_contains(
        "shell_exec popen _popen wpopen _wpopen execsync check_output",
        &leaf,
    ) || callee_suffix_matches(
        "os.popen child_process.execsync subprocess.check_output",
        &full,
    )
}

/// Matches ONLY irreducible OS/language process-boundary execution primitives
/// (process exec, dynamic code eval/include, filesystem open, language
/// deserialization, outbound network request, and non-stdout HTTP output/header/redirect).
pub fn lookup_os_exec_sink(
    lang: &str,
    full_callee: &str,
    leaf: &str,
    recv_is_stdout: bool,
) -> Option<OsExecSink> {
    let full = full_callee.to_ascii_lowercase();
    let leaf = leaf.to_ascii_lowercase();
    let returns_stdout = returns_os_process_stdout(&full, &leaf);

    // 1. OS process execution (CWE-78)
    if token_list_contains(
        "system wsystem _wsystem popen _popen wpopen _wpopen shell_exec passthru execsync",
        &leaf,
    ) || callee_suffix_matches(
        "os.system os.popen child_process.exec child_process.execsync kernel.system",
        &full,
    ) || (matches!(lang, "c" | "cpp" | "php" | "php_only" | "ruby") && leaf == "exec")
    {
        let mut s = os_sink(2, HAZ_CMDI, Some(0), false, false);
        s.returns_process_stdout = returns_stdout;
        return Some(s);
    }
    if lang == "bash" && token_list_contains("eval sh bash zsh dash", &leaf) {
        return Some(os_sink(2, HAZ_CMDI, None, false, false));
    }
    if token_list_contains(
        "_spawnl _spawnlp _spawnle _spawnlpe _spawnv _spawnvp _spawnve _spawnvpe \
         _wspawnl _wspawnlp _wspawnle _wspawnlpe _wspawnv _wspawnvp _wspawnve _wspawnvpe \
         spawnl spawnlp spawnle spawnlpe spawnv spawnvp spawnve spawnvpe \
         posix_spawn posix_spawnp \
         createprocess createprocessa createprocessw \
         shellexecute shellexecutea shellexecutew",
        &leaf,
    ) {
        return Some(os_sink(2, HAZ_CMDI, None, false, false));
    }
    if token_list_contains(
        "execl execlp execle execv execvp execve \
         _execl _execlp _execle _execv _execvp _execve \
         _wexecl _wexeclp _wexecle _wexecv _wexecvp _wexecve",
        &leaf,
    ) {
        return Some(os_sink(2, HAZ_CMDI, None, true, false));
    }
    if token_list_contains(
        "proc_open spawn spawnsync processbuilder check_output",
        &leaf,
    ) || callee_suffix_matches(
        "process.start command::new subprocess.run subprocess.popen subprocess.call \
             subprocess.check_call subprocess.check_output exec.command exec.commandcontext",
        &full,
    ) {
        let mut s = os_sink(2, HAZ_CMDI, Some(0), true, false);
        s.returns_process_stdout = returns_stdout;
        return Some(s);
    }
    if callee_suffix_matches("runtime.exec runtime.getruntime.exec", &full) {
        return Some(os_sink(2, HAZ_CMDI, None, true, false));
    }

    // 2. Language dynamic code eval / include / reflection & library load (CWE-94 / CWE-470)
    if leaf == "eval"
        || token_list_contains("dlopen loadlibrary loadlibrarya loadlibraryw", &leaf)
        || callee_suffix_matches("class.forname type.gettype assembly.loadfrom", &full)
        || (lang == "python"
            && (leaf == "exec" || matches!(full.as_str(), "compile" | "builtins.compile")))
        || (matches!(lang, "javascript" | "typescript") && leaf == "function")
    {
        return Some(os_sink(10, HAZ_CODEI, Some(0), false, false));
    }
    if token_list_contains(
        "compileassemblyfromsource compileassemblyfromfile compileassemblyfromdom",
        &leaf,
    ) || callee_suffix_matches("activator.createinstance assembly.createinstance", &full)
    {
        return Some(os_sink(10, HAZ_CODEI, None, false, false));
    }

    // 3. OS filesystem open / read / write / PHP file inclusion (CWE-22 / CWE-98)
    if token_list_contains(
        "fopen wfopen _wfopen _wopen _wsopen freopen openat createfile createfilea createfilew \
         readfile readfilesync writefile writefilesync file_get_contents file_put_contents \
         fileinputstream fileoutputstream filereader filewriter ifstream ofstream fstream",
        &leaf,
    ) || (matches!(lang, "python" | "c" | "cpp" | "ruby") && leaf == "open")
        || (matches!(lang, "php" | "php_only")
            && token_list_contains("include include_once require require_once", &leaf))
        || callee_suffix_matches(
            "file.readalltext file.open os.open os.readfile os.writefile \
             std::fs::read std::fs::read_to_string fs::read fs::read_to_string \
             std::fs::file::open file::open",
            &full,
        )
    {
        return Some(os_sink(4, HAZ_PATH, Some(0), false, false));
    }

    // 3b. Win32 / POSIX LDAP C-API search boundary (CWE-90): `ldap_search_*(ld, base, scope, filter, ...)`
    if token_list_contains(
        "ldap_search_s ldap_search_ext_s ldap_search_st ldap_search_sa ldap_search_sw \
         ldap_search_ext_sa ldap_search_ext_sw ldap_search_ext ldap_search_exta ldap_search_extw",
        &leaf,
    ) {
        return Some(os_sink(8, HAZ_LDAPI, Some(3), false, false));
    }

    // 3c. JDK JDBC stored-procedure SQL preparation boundary (CWE-89)
    if matches!(lang, "java" | "kotlin") && leaf == "preparecall" {
        return Some(os_sink(1, HAZ_SQLI, Some(0), false, false));
    }

    // 4. Language deserialization (CWE-502)
    if token_list_contains("unserialize readobject", &leaf)
        || callee_suffix_matches(
            "pickle.loads pickle.load yaml.load yaml.unsafe_load marshal.load \
             marshal.loads binaryformatter.deserialize",
            &full,
        )
    {
        return Some(os_sink(6, HAZ_DESER, Some(0), false, false));
    }

    // 5. Outbound OS/language network I/O (CWE-918)
    if leaf == "openconnection" {
        return Some(os_sink(5, HAZ_SSRF, Some(0), false, true));
    }
    if lang == "bash" && token_list_contains("curl wget", &leaf) {
        return Some(os_sink(5, HAZ_SSRF, None, false, false));
    }
    if callee_suffix_matches("http.newrequestwithcontext", &full) {
        return Some(os_sink(5, HAZ_SSRF, Some(2), false, false));
    }
    if callee_suffix_matches(
        "requests.request httpx.request aiohttp.request clientsession.request http.newrequest",
        &full,
    ) {
        return Some(os_sink(5, HAZ_SSRF, Some(1), false, false));
    }
    if token_list_contains(
        "urlopen fetch curl_exec getasync postasync putasync deleteasync patchasync \
         getstringasync getstreamasync getbytearrayasync sendasync \
         downloadstring downloadstringasync downloaddata downloaddataasync \
         downloadfile downloadfileasync",
        &leaf,
    ) || (matches!(lang, "javascript" | "typescript") && leaf == "axios")
        || callee_suffix_matches(
            "http.get https.get http.post https.post http.head https.head http.request https.request \
             requests.get requests.post requests.put requests.delete requests.head requests.patch \
             httpx.get httpx.post httpx.put httpx.delete httpx.head httpx.patch \
             axios.get axios.post axios.put axios.delete axios.head axios.patch axios.request \
             clientsession.get clientsession.post clientsession.put clientsession.delete \
             clientsession.head clientsession.patch webclient.openread net.dial",
            &full,
        )
    {
        return Some(os_sink(5, HAZ_SSRF, Some(0), false, false));
    }

    // 6. Irreducible HTTP output / header / redirect primitives (never when receiver is stdout/stderr).
    //    Typed response writers (`PrintWriter`, `ServletOutputStream`, `http.ResponseWriter`, etc.)
    //    are handled generically via `ChannelKind::OutputHttp` channel algebra — zero method lists.
    if !recv_is_stdout {
        if (matches!(lang, "php" | "php_only") && token_list_contains("echo print", &leaf))
            || callee_suffix_matches("res.send res.write response.write", &full)
        {
            return Some(os_sink(3, HAZ_XSS, None, false, false));
        }
        if token_list_contains("sendredirect redirect set_redirect", &leaf) {
            return Some(os_sink(11, HAZ_REDIRECT, Some(0), false, false));
        }
        if (matches!(lang, "php" | "php_only") && leaf == "header")
            || token_list_contains("setheader addheader set_header", &leaf)
        {
            return Some(os_sink(12, HAZ_HEADER, None, false, false));
        }
    }

    None
}

// -----------------------------------------------------------------------------
// Reversible Decoders & Pure Non-Exec Call Classifiers
// -----------------------------------------------------------------------------

const DECODER_METHODS: &str = "unquote unquote_plus urldecode rawurldecode decodeuricomponent \
    decodeuri html_entity_decode htmlspecialchars_decode b64decode base64_decode atob hex2bin \
    queryunescape pathunescape frombase64string decode_www_form_component";

const DECODER_CALLEES: &str = "urllib.parse.unquote urllib.parse.unquote_plus urldecoder.decode \
    html.unescape base64.b64decode base64.decode base64.getdecoder.decode \
    convert.frombase64string url.queryunescape url.pathunescape uri.decode_www_form_component \
    cgi.unescapehtml";

pub fn is_reversible_decoder(full_callee: &str, method_leaf: &str) -> bool {
    let full_low = full_callee.to_ascii_lowercase();
    let leaf_low = method_leaf.to_ascii_lowercase();
    token_list_contains(DECODER_METHODS, &leaf_low)
        || callee_suffix_matches(DECODER_CALLEES, &full_low)
}

const PURE_PREDICATE_OR_NUMERIC_METHODS: &str = "is_empty isempty startswith starts_with \
    endswith ends_with contains includes equals equalsignorecase matches test is_match \
    is_some is_none is_ok is_err has haskey containskey containsvalue isset empty \
    is_null isnull is_numeric isnumeric isdigit isalpha isalnum isdecimal iswhitespace \
    isblank isdefined exists is_file isfile is_dir isdir isdirectory canread canwrite \
    instanceof isinstance issubclass callable hasattr defined respond_to \
    len length strlen size count indexof lastindexof index_of find rfind strpos stripos strrpos \
    cmp compare compareto compare_to strcmp strncmp strcasecmp hashcode hash_code hash \
    ord charcodeat codepointat byte_length bytesize capacity cap";

pub fn is_pure_predicate_or_numeric(leaf_low: &str) -> bool {
    leaf_low.ends_with('?') || token_list_contains(PURE_PREDICATE_OR_NUMERIC_METHODS, leaf_low)
}

const STRING_VIEW_PASSTHROUGH_METHODS: &str = "trim strip lstrip rstrip trimstart trimend \
    trim_start trim_end lower upper tolowercase touppercase to_lowercase to_uppercase \
    as_str as_ptr as_bytes c_str to_string tostring to_owned clone into string getvalue \
    unwrap expect unwrap_or unwrap_or_default unwrap_or_else ok as_ref deref borrow str []byte";

pub fn is_string_view_passthrough(leaf_low: &str) -> bool {
    token_list_contains(STRING_VIEW_PASSTHROUGH_METHODS, leaf_low)
}

const NON_EXEC_ZERO_CATALOG_METHODS: &str = "trim strip lstrip rstrip lower upper \
    tolowercase touppercase to_lowercase to_uppercase as_str as_ptr as_bytes c_str \
    to_string tostring to_owned clone into string getvalue append push push_str write_str \
    writestring format sprintf snprintf vsprintf vsnprintf println print eprintln eprint \
    printf fprintf log logger debug info warn warning error trace fatal write_to_buffer \
    escape unescape encode decode quote unquote split join concat replace replaceall sub gsub \
    substr substring slice len length strlen size count contains includes startswith starts_with \
    endswith ends_with indexof find match matches test equals compare strcmp hash puts p \
    writeline assert assert_eq assert_ne assertequals asserttrue assertfalse put set add \
    insert extend realpath canonicalize abspath normpath getcanonicalpath getfullpath";

const NON_EXEC_ZERO_CATALOG_CALLEES: &str = "console.log console.info console.warn console.error \
    console.debug fmt.println fmt.printf fmt.print system.out.println system.out.print \
    console.writeline console.write log.println log.printf log.print re.search re.match \
    re.fullmatch re.compile re.sub re.findall pattern.compile regex.new";

/// Returns `true` when a call is a pure non-exec helper (string formatting, logging,
/// comparison, collection mutator) for Grammar-Driven Boundary Inference.
///
/// NOTE: Calls whose receiver carries `ChannelKind::OutputHttp` MUST be verified by
/// Dual-Boundary Channel Algebra BEFORE this filter (so `writer.println(s)` on an HTTP
/// response writer is verified while `System.out.println(s)` is cleanly ignored).
pub fn is_non_exec_for_zero_catalog(full_low: &str, leaf_low: &str) -> bool {
    token_list_contains(NON_EXEC_ZERO_CATALOG_METHODS, leaf_low)
        || callee_suffix_matches(NON_EXEC_ZERO_CATALOG_CALLEES, full_low)
        || is_pure_predicate_or_numeric(leaf_low)
}

const SHELL_BINARIES: &str = "sh bash zsh dash ash ksh csh tcsh fish cmd cmd.exe \
    powershell pwsh python python3 perl ruby node php";

pub fn is_shell_binary(bin: &str) -> bool {
    let leaf = bin
        .rsplit(['/', '\\'])
        .next()
        .unwrap_or(bin)
        .to_ascii_lowercase();
    token_list_contains(SHELL_BINARIES, &leaf)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn response_and_request_channel_param_classification() {
        assert!(is_response_param(
            "java",
            "resp",
            Some("HttpServletResponse")
        ));
        assert!(is_response_param(
            "java",
            "out",
            Some("javax.servlet.ServletOutputStream")
        ));
        assert!(is_response_param("java", "pw", Some("PrintWriter")));
        assert!(is_response_param("go", "w", Some("http.ResponseWriter")));
        assert!(is_response_param("csharp", "r", Some("HttpResponseBase")));
        assert!(is_response_param("javascript", "response", None));
        assert!(!is_response_param("javascript", "res", None));
        assert!(!is_response_param(
            "java",
            "req",
            Some("HttpServletRequest")
        ));

        assert!(is_request_channel_param(
            "java",
            "r",
            Some("HttpServletRequest"),
            &[]
        ));
        assert!(is_request_channel_param(
            "go",
            "r",
            Some("*http.Request"),
            &[]
        ));
        assert!(is_request_channel_param("javascript", "req", None, &[]));
        assert!(!is_request_channel_param(
            "java",
            "resp",
            Some("HttpServletResponse"),
            &[]
        ));
    }

    #[test]
    fn os_process_stdout_return_dual() {
        assert!(returns_os_process_stdout("shell_exec", "shell_exec"));
        assert!(returns_os_process_stdout(
            "subprocess.check_output",
            "check_output"
        ));
        assert!(returns_os_process_stdout(
            "child_process.execSync",
            "execSync"
        ));
        assert!(returns_os_process_stdout("_popen", "_popen"));
        assert!(returns_os_process_stdout("wpopen", "wpopen"));
        assert!(!returns_os_process_stdout("system", "system"));

        let s = lookup_os_exec_sink("php", "shell_exec", "shell_exec", false).unwrap();
        assert_eq!(s.rule_id, 2);
        assert!(s.returns_process_stdout);

        let s2 = lookup_os_exec_sink("python", "subprocess.check_output", "check_output", false)
            .unwrap();
        assert_eq!(s2.rule_id, 2);
        assert!(s2.returns_process_stdout);
        assert!(s2.array_execve_safe);
    }

    #[test]
    fn request_channel_source_is_zero_method_list() {
        assert!(
            lookup_os_io_source("java", "req.getAnyCustomField", "getAnyCustomField", true)
                .is_some()
        );
        assert!(lookup_os_io_source("java", "req.isEmpty", "isEmpty", true).is_none());
        assert!(lookup_os_io_source("java", "req.getSession", "getSession", true).is_none());
        assert!(lookup_os_io_source("java", "map.get", "get", false).is_none());
    }

    #[test]
    fn posix_crt_win32_process_spawn_and_dynamic_load_primitives() {
        for sym in [
            "_spawnl",
            "_spawnlp",
            "_spawnv",
            "_spawnvp",
            "_wspawnlp",
            "_wspawnvp",
            "spawnl",
            "spawnvp",
            "posix_spawn",
            "posix_spawnp",
            "CreateProcessA",
            "CreateProcessW",
            "ShellExecuteA",
            "ShellExecuteW",
        ] {
            let s = lookup_os_exec_sink("c", sym, sym, false)
                .unwrap_or_else(|| panic!("{sym} must resolve as OS process sink"));
            assert_eq!(s.rule_id, 2);
            assert_eq!(s.primary_arg, None);
            assert!(!s.array_execve_safe);
        }

        for sym in [
            "_execl", "_execle", "_execve", "_wexecl", "_wexecvp", "_wexecve",
        ] {
            let s = lookup_os_exec_sink("c", sym, sym, false)
                .unwrap_or_else(|| panic!("{sym} must resolve as OS exec sink"));
            assert_eq!(s.rule_id, 2);
            assert_eq!(s.primary_arg, None);
            assert!(s.array_execve_safe);
        }

        for (lang, full, leaf) in [
            ("java", "Class.forName", "forName"),
            ("java", "java.lang.Class.forName", "forName"),
            ("csharp", "Type.GetType", "GetType"),
            ("csharp", "Assembly.LoadFrom", "LoadFrom"),
            ("c", "LoadLibrary", "LoadLibrary"),
            ("c", "LoadLibraryA", "LoadLibraryA"),
            ("cpp", "LoadLibraryW", "LoadLibraryW"),
        ] {
            let s = lookup_os_exec_sink(lang, full, leaf, false)
                .unwrap_or_else(|| panic!("{full} must resolve as dynamic code-load sink"));
            assert_eq!(s.rule_id, 10);
            assert_eq!(s.hazard_mask, HAZ_CODEI);
            assert_eq!(s.primary_arg, Some(0));
        }
    }

    #[test]
    fn python_wsgi_cpp_httplib_and_fs_open_include_boundaries() {
        assert!(is_entrypoint_fn(
            "python",
            "index",
            &[],
            &[("request".into(), None, vec![])]
        ));
        assert!(is_entrypoint_fn(
            "python",
            "detail",
            &[],
            &[("req".into(), Some("WSGIRequest".into()), vec![])]
        ));
        assert!(!is_entrypoint_fn(
            "python",
            "helper",
            &[],
            &[("request".into(), Some("int".into()), vec![])]
        ));
        assert!(is_request_channel_param("python", "request", None, &[]));
        assert!(is_request_channel_param(
            "python",
            "req",
            Some("HttpRequest"),
            &[]
        ));
        assert!(is_request_channel_param(
            "python",
            "r",
            Some("WSGIRequest"),
            &[]
        ));

        assert!(is_entrypoint_fn(
            "cpp",
            "handle",
            &[],
            &[
                ("req".into(), Some("const httplib::Request&".into()), vec![]),
                ("res".into(), Some("httplib::Response&".into()), vec![]),
            ]
        ));
        assert!(is_request_channel_param(
            "cpp",
            "req",
            Some("const httplib::Request&"),
            &[]
        ));
        assert!(is_request_channel_param(
            "cpp",
            "req",
            Some("const httplib::Request"),
            &[]
        ));
        assert!(is_response_param("cpp", "out", Some("httplib::Response&")));
        assert!(is_infra_param("out", Some("httplib::Response&")));
        assert!(!is_request_param("cpp", Some("const std::string&"), &[]));

        let py_open = lookup_os_exec_sink("python", "codecs.open", "open", false).unwrap();
        assert_eq!(py_open.rule_id, 4);
        assert_eq!(py_open.hazard_mask, HAZ_PATH);
        let php_inc = lookup_os_exec_sink("php", "include", "include", false).unwrap();
        assert_eq!(php_inc.rule_id, 4);
        let php_req = lookup_os_exec_sink("php", "require_once", "require_once", false).unwrap();
        assert_eq!(php_req.rule_id, 4);
    }

    #[test]
    fn os_runtime_spec_boundaries_jvm_win32_ldap_clr_jdbc_and_http() {
        // JVM System.getProperty (case-sensitive receiver)
        assert_eq!(
            lookup_os_io_source("java", "System.getProperty", "getProperty", false),
            Some(BIT_ENV_VAR | ALL_INJECTION_HAZ)
        );
        assert_eq!(
            lookup_os_io_source("java", "java.lang.System.getProperty", "getProperty", false),
            Some(BIT_ENV_VAR | ALL_INJECTION_HAZ)
        );
        assert!(lookup_os_io_source("java", "props.getProperty", "getProperty", false).is_none());
        assert!(lookup_os_io_source("java", "system.getProperty", "getProperty", false).is_none());

        // Win32 filesystem open primitives
        for sym in [
            "CreateFile",
            "CreateFileA",
            "CreateFileW",
            "_wfopen",
            "_wopen",
            "_wsopen",
        ] {
            let s = lookup_os_exec_sink("c", sym, sym, false)
                .unwrap_or_else(|| panic!("{sym} must resolve as filesystem open sink"));
            assert_eq!(s.rule_id, 4);
            assert_eq!(s.hazard_mask, HAZ_PATH);
            assert_eq!(s.primary_arg, Some(0));
        }

        // Win32 / POSIX LDAP C-API search primitives (filter is arg 3)
        for sym in [
            "ldap_search_s",
            "ldap_search_ext_s",
            "ldap_search_st",
            "ldap_search_sA",
            "ldap_search_sW",
            "ldap_search_ext_sA",
            "ldap_search_ext_sW",
            "ldap_search_ext",
        ] {
            let s = lookup_os_exec_sink("c", sym, sym, false)
                .unwrap_or_else(|| panic!("{sym} must resolve as LDAP search sink"));
            assert_eq!(s.rule_id, 8);
            assert_eq!(s.hazard_mask, HAZ_LDAPI);
            assert_eq!(s.primary_arg, Some(3));
        }

        // .NET CLR reflection / CodeDom & Python builtin compile (without colliding on re.compile)
        for (lang, full, leaf, arg) in [
            ("csharp", "Type.GetType", "GetType", Some(0)),
            ("csharp", "Activator.CreateInstance", "CreateInstance", None),
            ("csharp", "Assembly.CreateInstance", "CreateInstance", None),
            (
                "csharp",
                "provider.CompileAssemblyFromSource",
                "CompileAssemblyFromSource",
                None,
            ),
            (
                "csharp",
                "provider.CompileAssemblyFromFile",
                "CompileAssemblyFromFile",
                None,
            ),
            (
                "csharp",
                "provider.CompileAssemblyFromDom",
                "CompileAssemblyFromDom",
                None,
            ),
            ("python", "compile", "compile", Some(0)),
        ] {
            let s = lookup_os_exec_sink(lang, full, leaf, false)
                .unwrap_or_else(|| panic!("{full} must resolve as dynamic code boundary"));
            assert_eq!(s.rule_id, 10);
            assert_eq!(s.hazard_mask, HAZ_CODEI);
            assert_eq!(s.primary_arg, arg);
        }
        assert!(lookup_os_exec_sink("python", "re.compile", "compile", false).is_none());

        // JDBC stored-procedure preparation boundary
        let jdbc = lookup_os_exec_sink("java", "connection.prepareCall", "prepareCall", false)
            .expect("prepareCall must resolve as SQL boundary");
        assert_eq!(jdbc.rule_id, 1);
        assert_eq!(jdbc.hazard_mask, HAZ_SQLI);
        assert_eq!(jdbc.primary_arg, Some(0));

        // Outbound HTTP client boundaries
        for (lang, full, leaf, arg) in [
            ("python", "requests.get", "get", Some(0)),
            ("python", "requests.put", "put", Some(0)),
            ("python", "requests.request", "request", Some(1)),
            ("python", "httpx.get", "get", Some(0)),
            ("python", "httpx.request", "request", Some(1)),
            ("python", "urllib.request.urlopen", "urlopen", Some(0)),
            ("python", "aiohttp.request", "request", Some(1)),
            ("go", "http.Get", "Get", Some(0)),
            ("go", "http.NewRequest", "NewRequest", Some(1)),
            (
                "go",
                "http.NewRequestWithContext",
                "NewRequestWithContext",
                Some(2),
            ),
            ("javascript", "fetch", "fetch", Some(0)),
            ("javascript", "axios.post", "post", Some(0)),
            ("csharp", "client.GetAsync", "GetAsync", Some(0)),
            ("csharp", "wc.DownloadString", "DownloadString", Some(0)),
        ] {
            let s = lookup_os_exec_sink(lang, full, leaf, false)
                .unwrap_or_else(|| panic!("{full} must resolve as outbound HTTP boundary"));
            assert_eq!(s.rule_id, 5);
            assert_eq!(s.hazard_mask, HAZ_SSRF);
            assert_eq!(s.primary_arg, arg);
        }
    }
}
