//! Compact declarative boundary-effect tables and dual-lattice typestate algebra
//! shared identically by structured CST lowering (`lower_call_expr`) and flat
//! balanced-token lowering (`lower_flat_call`).
//!
//! All external API boundary contracts (typestate transitions, template XSS
//! verification via `maple_verify::verify_template_xss`, exact sanitizers,
//! taint propagators, and parameterized sinks) live here as auditable data
//! tables rather than imperative framework `if`-trees inside `lower.rs`.

use std::collections::HashMap;

use maple_abi::{
    HAZ_DESER, HAZ_LDAPI, HAZ_XSS, HAZ_XXE, MapleCharSet128, TS_DESER_SAFE, TS_OP_CHECK,
    TS_OP_CLEAR, TS_OP_SET, TS_XML_UNSAFE,
};
use maple_verify::{SinkVerdict, TemplateSyntax, verify_template_xss};

// -----------------------------------------------------------------------------
// Dual-Lattice Typestate Bitmasks (Library-Agnostic)
// -----------------------------------------------------------------------------

/// Per-variable MUST-safe typestate flags (**AND-joined** / bitwise intersection
/// across CFG merges): a safety property holds after a join ONLY if proven on
/// ALL incoming paths.
pub const TS_FLAG_XML_HARDENED: u64 = 1 << 0;
pub const TS_FLAG_DESER_HARDENED: u64 = 1 << 1;
pub const TS_FLAG_TEMPLATE_AUTOESCAPE: u64 = 1 << 2;
pub const TS_FLAG_TEMPLATE_SAFE: u64 = 1 << 3;
pub const TS_FLAG_MARKDOWN_SAFE: u64 = 1 << 4;
pub const TS_FLAG_DESER_FILTER_SAFE: u64 = 1 << 5;

/// Per-variable MAY-unsafe typestate flags (**OR-joined** / bitwise union across
/// CFG merges): an unsafe property holds after a join if enabled on ANY incoming
/// path.
pub const TS_FLAG_DESER_UNSAFE: u64 = 1 << 0;
pub const TS_FLAG_TEMPLATE_UNSAFE: u64 = 1 << 1;
pub const TS_FLAG_XML_PARSER: u64 = 1 << 2;
pub const TS_FLAG_TEMPLATE_ENV_DISABLED: u64 = 1 << 3;

/// Process/file-wide MAY-unsafe configuration flags (**OR-joined** across CFG merges).
pub const FILE_FLAG_YAML_OBJECT_DECODE: u64 = 1 << 0;

/// Conservative MUST-safe join (bitwise intersection): a flag survives a CFG join
/// if and only if BOTH incoming states prove it on the same variable.
pub fn join_must_safe(a: &HashMap<u16, u64>, b: &HashMap<u16, u64>) -> HashMap<u16, u64> {
    let mut out = HashMap::new();
    for (&var, &fa) in a {
        if let Some(&fb) = b.get(&var) {
            let joined = fa & fb;
            if joined != 0 {
                out.insert(var, joined);
            }
        }
    }
    out
}

/// Conservative MAY-unsafe join (bitwise union): a flag holds after a CFG join
/// whenever EITHER incoming state has it set on that variable.
pub fn join_may_unsafe(a: &HashMap<u16, u64>, b: &HashMap<u16, u64>) -> HashMap<u16, u64> {
    let mut out = a.clone();
    for (&var, &fb) in b {
        let entry = out.entry(var).or_insert(0);
        *entry |= fb;
    }
    out
}

// -----------------------------------------------------------------------------
// Static Namespace & Functional-Interface Metadata Tables
// -----------------------------------------------------------------------------

/// Known single-abstract-method functional interfaces whose lambda parameter 0
/// carries a specific sink-relevant JVM type.
pub const FUNCTIONAL_INTERFACE_PARAM0_TYPES: &[(&str, &str)] =
    &[("streamingoutput", "OutputStream")];

/// Standard dotted JVM / .NET namespace prefixes that denote static namespaces
/// rather than mutable instance receivers.
pub const STD_PACKAGE_PREFIXES: &[&str] =
    &["java.", "javax.", "jakarta.", "jdk.", "sun.", "System."];

/// Standard Servlet `Cookie` constructor package namespaces.
pub const COOKIE_NAMESPACES: &[&str] = &["javax.servlet.http", "jakarta.servlet.http"];

pub fn functional_interface_param0_type(lang: &str, raw_type: &str) -> Option<&'static str> {
    if lang != "java" {
        return None;
    }
    let low = raw_type.to_ascii_lowercase();
    FUNCTIONAL_INTERFACE_PARAM0_TYPES
        .iter()
        .find_map(|&(pat, param_ty)| low.contains(pat).then_some(param_ty))
}

pub fn is_std_package_prefix(receiver: &str) -> bool {
    STD_PACKAGE_PREFIXES
        .iter()
        .any(|prefix| receiver.starts_with(prefix))
}

pub fn is_cookie_namespace(recv_str: Option<&str>) -> bool {
    match recv_str {
        None => true,
        Some(r) => COOKIE_NAMESPACES.contains(&r),
    }
}

// -----------------------------------------------------------------------------
// Generic Call View & Host Trait
// -----------------------------------------------------------------------------

/// Normalized call-site view passed identically by both `lower_call_expr` and
/// `lower_flat_call` to [`try_apply_declarative_effect`].
pub struct EffectCall<'a> {
    pub callee_lower: &'a str,
    pub method_name: &'a str,
    pub method_lower: &'a str,
    pub recv_str: Option<&'a str>,
    pub recv_type: Option<&'a str>,
    pub resolved_recv_var: Option<u16>,
    pub arg_vars: &'a [u16],
    pub arg_texts: &'a [String],
    pub arg_const_strs: &'a [Option<String>],
    pub span: (u32, u32),
}

impl EffectCall<'_> {
    fn recv_or_type_contains_any(&self, hints: &[&str]) -> bool {
        if hints.is_empty() {
            return true;
        }
        let check = |s: &str| {
            let low = s.to_ascii_lowercase();
            hints.iter().any(|h| low.contains(h))
        };
        self.recv_str.is_some_and(check) || self.recv_type.is_some_and(check)
    }

    fn recv_resolved_type_contains_any(&self, host: &dyn EffectHost, hints: &[&str]) -> bool {
        if hints.is_empty() {
            return true;
        }
        let check = |s: &str| {
            let low = s.to_ascii_lowercase();
            hints.iter().any(|h| low.contains(h))
        };
        self.recv_type.is_some_and(check)
            || self
                .resolved_recv_var
                .and_then(|rv| host.var_resolved_type(rv))
                .is_some_and(check)
    }
}

/// Minimal lowering-host abstraction so `effects.rs` remains completely decoupled
/// from CST node internals and can be unit-tested in isolation.
pub trait EffectHost {
    fn language(&self) -> &'static str;

    fn has_must_safe(&self, var: u16, flag: u64) -> bool;
    fn set_must_safe(&mut self, var: u16, flag: u64);
    fn clear_must_safe(&mut self, var: u16, flag: u64);

    fn has_may_unsafe(&self, var: u16, flag: u64) -> bool;
    fn set_may_unsafe(&mut self, var: u16, flag: u64);
    fn clear_may_unsafe(&mut self, var: u16, flag: u64);

    fn has_file_may_unsafe(&self, flag: u64) -> bool;
    fn set_file_may_unsafe(&mut self, flag: u64);
    fn clear_file_may_unsafe(&mut self, flag: u64);

    fn insert_safe_named_template(&mut self, env_var: u16, name: String);
    fn remove_safe_named_template(&mut self, env_var: u16, name: &str);
    fn clear_safe_named_templates(&mut self, env_var: u16);
    fn has_safe_named_template(&self, env_var: u16, name: &str) -> bool;

    fn var_const_str(&self, var: u16) -> Option<&str>;
    fn var_list_items(&self, var: u16) -> Option<&[u16]>;
    fn var_dict_entry_vars(&self, var: u16) -> Option<Vec<u16>>;
    fn var_resolved_type(&self, var: u16) -> Option<&str>;
    fn set_var_resolved_type(&mut self, var: u16, ty: String);
    fn wrapped_buffer_target(&self, var: u16) -> Option<u16>;
    fn lambda_for_var_or_arg(&self, var: u16, arg_text: Option<&str>) -> Option<String>;
    fn set_tmp_lambda_fn(&mut self, var: u16, lname: String);

    fn emit_unknown_clean(&mut self, span: (u32, u32)) -> u16;
    fn emit_copy(&mut self, src: u16, span: (u32, u32)) -> u16;
    fn emit_merge_into(&mut self, dst: u16, src1: u16, src2: u16, span: (u32, u32));
    fn emit_merge_new(&mut self, src1: u16, src2: u16, span: (u32, u32)) -> u16;
    fn emit_sanitize(
        &mut self,
        src: u16,
        clear_mask: u64,
        charset: Option<MapleCharSet128>,
        span: (u32, u32),
    ) -> u16;
    fn emit_typestate(&mut self, aux: u8, dst: u16, src1: u16, imm: u64, span: (u32, u32));
    fn emit_sink(
        &mut self,
        rule_id: u32,
        hazard_mask: u64,
        secondary_lang: Option<&'static str>,
        var: u16,
        span: (u32, u32),
    );
    fn emit_lifted_lambda_escape(&mut self, lname: &str, span: (u32, u32));
}

// -----------------------------------------------------------------------------
// Declarative Effect Tables
// -----------------------------------------------------------------------------

#[derive(Clone, Copy, Debug)]
pub enum TypestateOp {
    /// XML parser/builder child factory (`newDocumentBuilder`, `newSAXParser`).
    XmlDeriveParser,
    /// XML StAX stream/event reader (`createXMLStreamReader`, `createXMLEventReader`):
    /// fires XXE if `!TS_FLAG_XML_HARDENED`.
    XmlStaxReader,
    /// XSLT transformer factory (`newTransformer`): checks `TS_XML_UNSAFE` and proves
    /// constant stylesheet safety via `maple_verify::verify_template_xss(Xslt)`.
    XsltNewTransformer,
    /// XSLT `setParameter(k, v)` merges value into transformer handle.
    XsltSetParameter,
    /// XSLT `transform(src, res)` checks `TS_XML_UNSAFE` and propagates (sanitizing
    /// `HAZ_XSS` ONLY if `!TS_FLAG_TEMPLATE_UNSAFE`).
    XsltTransform,
    /// XML `setFeature` / `setProperty` / `setAttribute`: hardens or re-enables XXE.
    XmlConfigureFeature,
    /// Default-safe XML parser factory (Python `xml.sax.make_parser()`).
    XmlCreateDefaultSafe,
    /// Sets a MAY-unsafe flag on receiver (e.g. polymorphic default typing enabled).
    RecvSetMayUnsafe(u64),
    /// Clears a MAY-unsafe flag on receiver (e.g. polymorphic default typing disabled).
    RecvClearMayUnsafe(u64),
    /// Fires sink when receiver has a MAY-unsafe flag set, then copies `arg0`.
    RecvCheckMayUnsafeSink {
        flag: u64,
        rule_id: u32,
        hazard_mask: u64,
    },
    /// Marks `arg0` as MUST-safe deserialization handle (`setupDefaultSecurity(xs)`).
    Arg0SetMustSafe(u64),
    /// Parses permission argument (`NoTypePermission.NONE` vs `AnyTypePermission` /
    /// permissive wildcard/regex permissions).
    DeserAddPermission,
    /// Verifies wildcard (`is_regex = false`) or regex (`is_regex = true`) type allowlist
    /// patterns via [`is_restrictive_type_pattern`].
    DeserAllowTypePatterns { is_regex: bool },
    /// Safe YAML constructor (`new Yaml(new SafeConstructor(...))`).
    YamlSafeCtor,
    /// JEP 290 filter factory (`ObjectInputFilter.Config.createFilter(pat)`).
    DeserCreateFilter,
    /// Attaches JEP 290 filter (`setObjectInputFilter(filter)`).
    DeserSetFilter,
    /// Process-wide PHP `ini_set('yaml.decode_php', truthy/falsy)`.
    FileFlagIniSet { key: &'static str, flag: u64 },
    /// Process-wide conditional sink (`yaml_parse` when `FILE_FLAG_YAML_OBJECT_DECODE` set).
    FileFlagCheckSink {
        flag: u64,
        rule_id: u32,
        hazard_mask: u64,
    },
    /// Python `Environment(autoescape=True)` -> sets `TS_FLAG_TEMPLATE_AUTOESCAPE`.
    TemplateEnvCreateIfArg { required_compact_arg: &'static str },
    /// Python `env.from_string(tpl)` -> proves `BraceDouble` safety when env has
    /// `TS_FLAG_TEMPLATE_AUTOESCAPE`.
    TemplateFromString { syntax: TemplateSyntax },
    /// Rust `env.set_auto_escape_callback(...)` -> disables env autoescape & clears safe map.
    TemplateEnvDisableAutoescape,
    /// Rust `env.add_template(name, src)` -> registers `name` if HTML/XML ext & safe.
    TemplateEnvAddNamed { syntax: TemplateSyntax },
    /// Rust `env.get_template(name)` -> returns handle with `TS_FLAG_TEMPLATE_SAFE` if safe.
    TemplateEnvGetNamed,
    /// Markdown `setSafeMode(true/false)` -> toggles `TS_FLAG_MARKDOWN_SAFE`.
    RecvToggleMustSafeBool {
        flag: u64,
        recv_hints: &'static [&'static str],
    },
}

pub struct TypestateEffect {
    /// Empty slice matches all languages.
    pub langs: &'static [&'static str],
    /// Lowercase method names matched (empty matches via `callees_lower`).
    pub methods_lower: &'static [&'static str],
    /// Optional lowercase full-callee matches (used when `methods_lower` is empty or qualified).
    pub callees_lower: &'static [&'static str],
    pub op: TypestateOp,
}

pub const TYPESTATE_EFFECTS: &[TypestateEffect] = &[
    // --- XML / StAX / XSLT Typestate ---
    TypestateEffect {
        langs: &[],
        methods_lower: &["newdocumentbuilder", "newsaxparser"],
        callees_lower: &[],
        op: TypestateOp::XmlDeriveParser,
    },
    TypestateEffect {
        langs: &[],
        methods_lower: &["createxmlstreamreader", "createxmleventreader"],
        callees_lower: &[],
        op: TypestateOp::XmlStaxReader,
    },
    TypestateEffect {
        langs: &[],
        methods_lower: &["newtransformer"],
        callees_lower: &[],
        op: TypestateOp::XsltNewTransformer,
    },
    TypestateEffect {
        langs: &[],
        methods_lower: &["setparameter"],
        callees_lower: &[],
        op: TypestateOp::XsltSetParameter,
    },
    TypestateEffect {
        langs: &[],
        methods_lower: &["transform"],
        callees_lower: &[],
        op: TypestateOp::XsltTransform,
    },
    TypestateEffect {
        langs: &[],
        methods_lower: &["setfeature", "setproperty", "setattribute"],
        callees_lower: &[],
        op: TypestateOp::XmlConfigureFeature,
    },
    TypestateEffect {
        langs: &["python"],
        methods_lower: &[],
        callees_lower: &["xml.sax.make_parser", "sax.make_parser", "make_parser"],
        op: TypestateOp::XmlCreateDefaultSafe,
    },
    // --- Deserialization Typestate (Polymorphic opt-in unsafe + Allowlist opt-in safe) ---
    TypestateEffect {
        langs: &["java", "kotlin"],
        methods_lower: &[
            "enabledefaulttyping",
            "enabledefaulttypingasproperty",
            "activatedefaulttyping",
            "activatedefaulttypingasproperty",
            "setdefaulttyping",
        ],
        callees_lower: &[],
        op: TypestateOp::RecvSetMayUnsafe(TS_FLAG_DESER_UNSAFE),
    },
    TypestateEffect {
        langs: &["java", "kotlin"],
        methods_lower: &["deactivatedefaulttyping"],
        callees_lower: &[],
        op: TypestateOp::RecvClearMayUnsafe(TS_FLAG_DESER_UNSAFE),
    },
    TypestateEffect {
        langs: &["java", "kotlin"],
        methods_lower: &["readvalue", "readvalues", "treetovalue", "convertvalue"],
        callees_lower: &[],
        op: TypestateOp::RecvCheckMayUnsafeSink {
            flag: TS_FLAG_DESER_UNSAFE,
            rule_id: 6,
            hazard_mask: HAZ_DESER,
        },
    },
    TypestateEffect {
        langs: &["java", "kotlin"],
        methods_lower: &["setupdefaultsecurity"],
        callees_lower: &[],
        op: TypestateOp::Arg0SetMustSafe(TS_FLAG_DESER_HARDENED),
    },
    TypestateEffect {
        langs: &["java", "kotlin"],
        methods_lower: &["addpermission"],
        callees_lower: &[],
        op: TypestateOp::DeserAddPermission,
    },
    TypestateEffect {
        langs: &["java", "kotlin"],
        methods_lower: &["allowtypesbywildcard"],
        callees_lower: &[],
        op: TypestateOp::DeserAllowTypePatterns { is_regex: false },
    },
    TypestateEffect {
        langs: &["java", "kotlin"],
        methods_lower: &["allowtypesbyregexp"],
        callees_lower: &[],
        op: TypestateOp::DeserAllowTypePatterns { is_regex: true },
    },
    TypestateEffect {
        langs: &["java", "kotlin"],
        methods_lower: &["yaml"],
        callees_lower: &[],
        op: TypestateOp::YamlSafeCtor,
    },
    TypestateEffect {
        langs: &["java", "kotlin"],
        methods_lower: &["createfilter"],
        callees_lower: &[],
        op: TypestateOp::DeserCreateFilter,
    },
    TypestateEffect {
        langs: &["java", "kotlin"],
        methods_lower: &["setobjectinputfilter"],
        callees_lower: &[],
        op: TypestateOp::DeserSetFilter,
    },
    TypestateEffect {
        langs: &["php", "php_only"],
        methods_lower: &["ini_set"],
        callees_lower: &[],
        op: TypestateOp::FileFlagIniSet {
            key: "yaml.decode_php",
            flag: FILE_FLAG_YAML_OBJECT_DECODE,
        },
    },
    TypestateEffect {
        langs: &["php", "php_only"],
        methods_lower: &["yaml_parse"],
        callees_lower: &[],
        op: TypestateOp::FileFlagCheckSink {
            flag: FILE_FLAG_YAML_OBJECT_DECODE,
            rule_id: 6,
            hazard_mask: HAZ_DESER,
        },
    },
    // --- Auto-Escaped Template & Safe-Mode Markdown Typestate ---
    TypestateEffect {
        langs: &["python"],
        methods_lower: &["environment"],
        callees_lower: &[],
        op: TypestateOp::TemplateEnvCreateIfArg {
            required_compact_arg: "autoescape=True",
        },
    },
    TypestateEffect {
        langs: &["python"],
        methods_lower: &["from_string"],
        callees_lower: &[],
        op: TypestateOp::TemplateFromString {
            syntax: TemplateSyntax::BraceDouble,
        },
    },
    TypestateEffect {
        langs: &["rust"],
        methods_lower: &["set_auto_escape_callback"],
        callees_lower: &[],
        op: TypestateOp::TemplateEnvDisableAutoescape,
    },
    TypestateEffect {
        langs: &["rust"],
        methods_lower: &["add_template"],
        callees_lower: &[],
        op: TypestateOp::TemplateEnvAddNamed {
            syntax: TemplateSyntax::BraceDouble,
        },
    },
    TypestateEffect {
        langs: &["rust"],
        methods_lower: &["get_template"],
        callees_lower: &[],
        op: TypestateOp::TemplateEnvGetNamed,
    },
    TypestateEffect {
        langs: &["php", "php_only"],
        methods_lower: &["setsafemode"],
        callees_lower: &[],
        op: TypestateOp::RecvToggleMustSafeBool {
            flag: TS_FLAG_MARKDOWN_SAFE,
            recv_hints: &["parsedown"],
        },
    },
];

/// Declarative template XSS verification rules routed straight to Ironoak's
/// unified `maple_verify::verify_template_xss`.
#[derive(Clone, Copy, Debug)]
pub enum TemplateEffectKind {
    /// Render call on a receiver proven `TS_FLAG_TEMPLATE_SAFE` (merges all args,
    /// clears `HAZ_XSS`, intersects `after_html_escape()`).
    SafeHandleRender,
    /// Direct static template render call (`render(tpl_const, data_arg)`): proves
    /// `tpl_const` via `verify_template_xss(tpl, syntax)`; returns clean if `Safe`,
    /// otherwise propagates taint from `data_arg` (including dict entry values)
    /// without clearing `HAZ_XSS`.
    DirectConstRender {
        syntax: TemplateSyntax,
        tpl_arg: usize,
        data_arg: usize,
        callee_contains: &'static str,
        recv_ends_with: &'static str,
    },
}

pub struct TemplateEffect {
    pub langs: &'static [&'static str],
    pub method_lower: &'static str,
    pub kind: TemplateEffectKind,
}

pub const TEMPLATE_EFFECTS: &[TemplateEffect] = &[
    TemplateEffect {
        langs: &["python", "rust"],
        method_lower: "render",
        kind: TemplateEffectKind::SafeHandleRender,
    },
    TemplateEffect {
        langs: &["php", "php_only"],
        method_lower: "render",
        kind: TemplateEffectKind::DirectConstRender {
            syntax: TemplateSyntax::BraceDouble,
            tpl_arg: 0,
            data_arg: 1,
            callee_contains: "blade::render",
            recv_ends_with: "blade",
        },
    },
];

/// Declarative exact boundary sanitizers.
pub struct SanitizerEffect {
    pub langs: &'static [&'static str],
    pub method_lower: &'static str,
    pub required_must_safe_flag: Option<u64>,
    pub recv_type_hints: &'static [&'static str],
    pub exact_arity: Option<usize>,
    pub clear_mask: u64,
    pub apply_html_escape_charset: bool,
}

pub const SANITIZER_EFFECTS: &[SanitizerEffect] = &[
    SanitizerEffect {
        langs: &["java", "kotlin"],
        method_lower: "sanitize",
        required_must_safe_flag: None,
        recv_type_hints: &["policyfactory"],
        exact_arity: None,
        clear_mask: HAZ_XSS,
        apply_html_escape_charset: false,
    },
    SanitizerEffect {
        langs: &["php", "php_only"],
        method_lower: "text",
        required_must_safe_flag: Some(TS_FLAG_MARKDOWN_SAFE),
        recv_type_hints: &[],
        exact_arity: Some(1),
        clear_mask: HAZ_XSS,
        apply_html_escape_charset: true,
    },
];

/// Declarative taint & type propagators (JSON tree carriers, fluent HTTP response builders).
#[derive(Clone, Copy, Debug)]
pub enum PropagatorOp {
    /// Copies `arg0` and attaches `resolved_type` to the destination register.
    CopyArg0WithType(&'static str),
    /// Emits a clean value tagged with `resolved_type` when receiver matches `recv_str_hints`
    /// (factory type provenance, e.g. `ldap.createClient(...) -> LdapClient`).
    CleanWithType {
        recv_str_hints: &'static [&'static str],
        resolved_type: &'static str,
    },
    /// Copies receiver when receiver type matches `recv_type_hints`, attaching `resolved_type`.
    CopyRecvWithType {
        recv_type_hints: &'static [&'static str],
        resolved_type: &'static str,
    },
    /// Fluent response-builder `.entity(arg0)`: copies `arg0`, preserves lifted lambda,
    /// tags `resolved_type`.
    ResponseBuilderEntity {
        recv_type_hints: &'static [&'static str],
        recv_str_hints: &'static [&'static str],
        resolved_type: &'static str,
    },
    /// Fluent response-builder `.type(content_type)`: when `arg0` selects HTML,
    /// dispatches any attached lifted lambda or emits `OP_SINK(rule_id, hazard_mask, rv)`.
    ResponseBuilderHtmlType {
        recv_type_hints: &'static [&'static str],
        recv_str_hints: &'static [&'static str],
        rule_id: u32,
        hazard_mask: u64,
    },
}

pub struct PropagatorEffect {
    pub langs: &'static [&'static str],
    pub methods_lower: &'static [&'static str],
    pub op: PropagatorOp,
}

pub const PROPAGATOR_EFFECTS: &[PropagatorEffect] = &[
    PropagatorEffect {
        langs: &["javascript", "typescript"],
        methods_lower: &["createclient"],
        op: PropagatorOp::CleanWithType {
            recv_str_hints: &["ldap"],
            resolved_type: "LdapClient",
        },
    },
    PropagatorEffect {
        langs: &["java", "kotlin"],
        methods_lower: &["readtree"],
        op: PropagatorOp::CopyArg0WithType("JsonNode"),
    },
    PropagatorEffect {
        langs: &["java", "kotlin"],
        methods_lower: &["path", "get", "at"],
        op: PropagatorOp::CopyRecvWithType {
            recv_type_hints: &["jsonnode", "objectnode", "arraynode"],
            resolved_type: "JsonNode",
        },
    },
    PropagatorEffect {
        langs: &["java", "kotlin"],
        methods_lower: &["entity"],
        op: PropagatorOp::ResponseBuilderEntity {
            recv_type_hints: &["response", "builder"],
            recv_str_hints: &["response.", "responsebuilder"],
            resolved_type: "ResponseBuilder",
        },
    },
    PropagatorEffect {
        langs: &["java", "kotlin"],
        methods_lower: &["type"],
        op: PropagatorOp::ResponseBuilderHtmlType {
            recv_type_hints: &["response", "builder"],
            recv_str_hints: &["response.", "responsebuilder"],
            rule_id: 3,
            hazard_mask: HAZ_XSS,
        },
    },
];

/// Declarative parameterized multi-argument sinks where only specific positional
/// arguments are unescaped (e.g., JNDI 4-arg `DirContext.search` checks base DN
/// and filter template args 0 & 1, while arg 2 `filterArgs` is RFC-4515-escaped).
pub struct ParameterizedSinkEffect {
    pub langs: &'static [&'static str],
    pub method_lower: &'static str,
    pub exact_arity: usize,
    pub recv_or_type_hints: &'static [&'static str],
    pub rule_id: u32,
    pub hazard_mask: u64,
    pub checked_args: &'static [usize],
}

pub const PARAMETERIZED_SINK_EFFECTS: &[ParameterizedSinkEffect] = &[ParameterizedSinkEffect {
    langs: &["java", "kotlin"],
    method_lower: "search",
    exact_arity: 4,
    recv_or_type_hints: &["ldap", "dir", "dircontext", "ctx"],
    rule_id: 8,
    hazard_mask: HAZ_LDAPI,
    checked_args: &[0, 1],
}];

/// Declarative sink-time typestate overrides evaluated after `catalog` classifies a sink.
#[derive(Clone, Copy, Debug)]
pub enum SinkOverrideAction {
    /// Emit `OP_TYPESTATE(TS_OP_CHECK, rule_id, rv, ts_mask)` instead of unconditional sink
    /// when receiver carries `TS_FLAG_XML_PARSER`.
    CheckReceiverTypestate {
        required_may_unsafe: u64,
        ts_mask: u64,
    },
    /// Suppress sink when receiver carries `required_must_safe`.
    SuppressIfRecvMustSafe(u64),
    /// Suppress sink when `arg_vars[arg_idx]` carries `required_must_safe`.
    SuppressIfArgMustSafe { arg_idx: usize, flag: u64 },
}

pub struct SinkTypestateOverride {
    pub langs: &'static [&'static str],
    pub rule_id: u32,
    pub methods_lower: &'static [&'static str],
    pub action: SinkOverrideAction,
}

pub const SINK_TYPESTATE_OVERRIDES: &[SinkTypestateOverride] = &[
    SinkTypestateOverride {
        langs: &[],
        rule_id: 7,
        methods_lower: &["parse", "transform"],
        action: SinkOverrideAction::CheckReceiverTypestate {
            required_may_unsafe: TS_FLAG_XML_PARSER,
            ts_mask: TS_XML_UNSAFE,
        },
    },
    SinkTypestateOverride {
        langs: &["python"],
        rule_id: 7,
        methods_lower: &["parsestring", "parse"],
        action: SinkOverrideAction::SuppressIfArgMustSafe {
            arg_idx: 1,
            flag: TS_FLAG_XML_HARDENED,
        },
    },
    SinkTypestateOverride {
        langs: &[],
        rule_id: 6,
        methods_lower: &[
            "load",
            "loadall",
            "loadas",
            "fromxml",
            "readobject",
            "readunshared",
        ],
        action: SinkOverrideAction::SuppressIfRecvMustSafe(TS_FLAG_DESER_HARDENED),
    },
];

// -----------------------------------------------------------------------------
// Generic Table Interpreter (Shared by CST & Flat Lowerers)
// -----------------------------------------------------------------------------

/// Evaluates all declarative effect tables (`TYPESTATE_EFFECTS`, `TEMPLATE_EFFECTS`,
/// `SANITIZER_EFFECTS`, `PROPAGATOR_EFFECTS`, `PARAMETERIZED_SINK_EFFECTS`) for a call site.
/// Returns `Some(dst)` when a declarative contract handled the call.
#[inline(never)]
pub fn try_apply_declarative_effect(
    host: &mut dyn EffectHost,
    call: &EffectCall<'_>,
) -> Option<u16> {
    let lang = host.language();
    let method_norm = call.method_lower.trim_start_matches('\\');

    // 1. Typestate transitions & checks
    for eff in TYPESTATE_EFFECTS {
        if !lang_matches(eff.langs, lang) {
            continue;
        }
        let matched = if !eff.methods_lower.is_empty() {
            eff.methods_lower.contains(&method_norm)
        } else {
            eff.callees_lower.contains(&call.callee_lower)
        };
        if !matched {
            continue;
        }
        if let Some(dst) = apply_typestate_op(host, call, eff.op) {
            return Some(dst);
        }
    }

    // 2. Template XSS verification & safe-handle rendering
    for eff in TEMPLATE_EFFECTS {
        if !lang_matches(eff.langs, lang) || method_norm != eff.method_lower {
            continue;
        }
        if let Some(dst) = apply_template_effect(host, call, eff.kind) {
            return Some(dst);
        }
    }

    // 3. Exact boundary sanitizers
    for eff in SANITIZER_EFFECTS {
        if !lang_matches(eff.langs, lang) || method_norm != eff.method_lower {
            continue;
        }
        if let Some(arity) = eff.exact_arity
            && call.arg_vars.len() != arity
        {
            continue;
        }
        if let Some(flag) = eff.required_must_safe_flag
            && !call
                .resolved_recv_var
                .is_some_and(|rv| host.has_must_safe(rv, flag))
        {
            continue;
        }
        if !eff.recv_type_hints.is_empty()
            && !call.recv_resolved_type_contains_any(host, eff.recv_type_hints)
        {
            continue;
        }
        if let Some(&a0) = call.arg_vars.first() {
            let cs = eff
                .apply_html_escape_charset
                .then(MapleCharSet128::after_html_escape);
            return Some(host.emit_sanitize(a0, eff.clear_mask, cs, call.span));
        }
    }

    // 4. Taint & type propagators
    for eff in PROPAGATOR_EFFECTS {
        if !lang_matches(eff.langs, lang) || !eff.methods_lower.contains(&method_norm) {
            continue;
        }
        if let Some(dst) = apply_propagator_op(host, call, eff.op) {
            return Some(dst);
        }
    }

    // 5. Parameterized multi-argument sinks
    for eff in PARAMETERIZED_SINK_EFFECTS {
        if !lang_matches(eff.langs, lang)
            || method_norm != eff.method_lower
            || call.arg_vars.len() != eff.exact_arity
        {
            continue;
        }
        if !call.recv_or_type_contains_any(eff.recv_or_type_hints)
            && !call.recv_resolved_type_contains_any(host, eff.recv_or_type_hints)
        {
            continue;
        }
        for &idx in eff.checked_args {
            if let Some(&av) = call.arg_vars.get(idx) {
                host.emit_sink(eff.rule_id, eff.hazard_mask, None, av, call.span);
            }
        }
        return Some(host.emit_unknown_clean(call.span));
    }

    None
}

/// Evaluates `SINK_TYPESTATE_OVERRIDES` for a `catalog`-classified sink.
#[inline(never)]
pub fn try_apply_sink_typestate_override(
    host: &mut dyn EffectHost,
    rule_id: u32,
    call: &EffectCall<'_>,
) -> Option<u16> {
    let lang = host.language();
    for ov in SINK_TYPESTATE_OVERRIDES {
        if ov.rule_id != rule_id
            || !lang_matches(ov.langs, lang)
            || !ov.methods_lower.contains(&call.method_lower)
        {
            continue;
        }
        match ov.action {
            SinkOverrideAction::CheckReceiverTypestate {
                required_may_unsafe,
                ts_mask,
            } => {
                if let Some(rv) = call.resolved_recv_var
                    && host.has_may_unsafe(rv, required_may_unsafe)
                {
                    host.emit_typestate(TS_OP_CHECK, rule_id as u16, rv, ts_mask, call.span);
                    return Some(host.emit_unknown_clean(call.span));
                }
            }
            SinkOverrideAction::SuppressIfRecvMustSafe(flag) => {
                if let Some(rv) = call.resolved_recv_var
                    && host.has_must_safe(rv, flag)
                {
                    return Some(host.emit_unknown_clean(call.span));
                }
            }
            SinkOverrideAction::SuppressIfArgMustSafe { arg_idx, flag } => {
                if let Some(&av) = call.arg_vars.get(arg_idx)
                    && host.has_must_safe(av, flag)
                {
                    return Some(host.emit_unknown_clean(call.span));
                }
            }
        }
    }
    None
}

fn lang_matches(langs: &[&str], lang: &str) -> bool {
    langs.is_empty() || langs.contains(&lang)
}

fn apply_typestate_op(
    host: &mut dyn EffectHost,
    call: &EffectCall<'_>,
    op: TypestateOp,
) -> Option<u16> {
    match op {
        TypestateOp::XmlDeriveParser => {
            let rv = call.resolved_recv_var?;
            let dst = host.emit_copy(rv, call.span);
            host.set_may_unsafe(dst, TS_FLAG_XML_PARSER);
            Some(dst)
        }
        TypestateOp::XmlStaxReader => {
            let rv = call.resolved_recv_var?;
            if let Some(&xml_in) = call.arg_vars.first()
                && !host.has_must_safe(rv, TS_FLAG_XML_HARDENED)
            {
                host.emit_sink(7, HAZ_XXE, None, xml_in, call.span);
            }
            let dst = host.emit_copy(rv, call.span);
            host.set_may_unsafe(dst, TS_FLAG_XML_PARSER);
            Some(dst)
        }
        TypestateOp::XsltNewTransformer => {
            let rv = call.resolved_recv_var?;
            if !call.arg_vars.is_empty() && host.has_may_unsafe(rv, TS_FLAG_XML_PARSER) {
                host.emit_typestate(TS_OP_CHECK, 7, rv, TS_XML_UNSAFE, call.span);
            }
            let dst = host.emit_copy(rv, call.span);
            host.set_may_unsafe(dst, TS_FLAG_XML_PARSER);
            let xslt_safe = call
                .arg_vars
                .first()
                .and_then(|&v| host.var_const_str(v))
                .is_some_and(is_safe_xslt_stylesheet);
            if !xslt_safe {
                host.set_may_unsafe(dst, TS_FLAG_TEMPLATE_UNSAFE);
            }
            Some(dst)
        }
        TypestateOp::XsltSetParameter => {
            let rv = call.resolved_recv_var?;
            let &val_v = call.arg_vars.get(1)?;
            if !(host.has_may_unsafe(rv, TS_FLAG_XML_PARSER)
                || call.recv_resolved_type_contains_any(host, &["transformer"]))
            {
                return None;
            }
            host.emit_merge_into(rv, rv, val_v, call.span);
            host.set_may_unsafe(rv, TS_FLAG_XML_PARSER);
            Some(rv)
        }
        TypestateOp::XsltTransform => {
            let rv = call.resolved_recv_var?;
            if !host.has_may_unsafe(rv, TS_FLAG_XML_PARSER) {
                return None;
            }
            host.emit_typestate(TS_OP_CHECK, 7, rv, TS_XML_UNSAFE, call.span);
            if let Some(&res_v) = call.arg_vars.get(1) {
                let mut out_v = if let Some(&src_v) = call.arg_vars.first() {
                    host.emit_merge_new(rv, src_v, call.span)
                } else {
                    host.emit_copy(rv, call.span)
                };
                if !host.has_may_unsafe(rv, TS_FLAG_TEMPLATE_UNSAFE) {
                    out_v = host.emit_sanitize(out_v, HAZ_XSS, None, call.span);
                }
                host.emit_merge_into(res_v, res_v, out_v, call.span);
                if let Some(backing) = host.wrapped_buffer_target(res_v) {
                    host.emit_merge_into(backing, backing, out_v, call.span);
                }
            }
            Some(host.emit_unknown_clean(call.span))
        }
        TypestateOp::XmlConfigureFeature => {
            let rv = call.resolved_recv_var?;
            if host.language() == "python"
                && host.has_must_safe(rv, TS_FLAG_XML_HARDENED)
                && is_python_xml_external_entity_enable(call.arg_texts, call.arg_const_strs)
            {
                host.clear_must_safe(rv, TS_FLAG_XML_HARDENED);
                return Some(rv);
            }
            if is_xxe_hardening_call(call.arg_texts, call.arg_const_strs) {
                host.emit_typestate(TS_OP_CLEAR, rv, 0, TS_XML_UNSAFE, call.span);
                host.set_must_safe(rv, TS_FLAG_XML_HARDENED);
                return Some(rv);
            }
            if is_xxe_reenabling_call(call.arg_texts, call.arg_const_strs)
                && host.has_may_unsafe(rv, TS_FLAG_XML_PARSER)
            {
                host.clear_must_safe(rv, TS_FLAG_XML_HARDENED);
                host.emit_typestate(TS_OP_SET, rv, 0, TS_XML_UNSAFE, call.span);
                return Some(rv);
            }
            None
        }
        TypestateOp::XmlCreateDefaultSafe => {
            let dst = host.emit_unknown_clean(call.span);
            host.set_must_safe(dst, TS_FLAG_XML_HARDENED);
            Some(dst)
        }
        TypestateOp::RecvSetMayUnsafe(flag) => {
            let rv = call.resolved_recv_var?;
            host.set_may_unsafe(rv, flag);
            Some(rv)
        }
        TypestateOp::RecvClearMayUnsafe(flag) => {
            let rv = call.resolved_recv_var?;
            host.clear_may_unsafe(rv, flag);
            Some(rv)
        }
        TypestateOp::RecvCheckMayUnsafeSink {
            flag,
            rule_id,
            hazard_mask,
        } => {
            let rv = call.resolved_recv_var?;
            let &a0 = call.arg_vars.first()?;
            if !host.has_may_unsafe(rv, flag) {
                return None;
            }
            host.emit_sink(rule_id, hazard_mask, None, a0, call.span);
            Some(host.emit_copy(a0, call.span))
        }
        TypestateOp::Arg0SetMustSafe(flag) => {
            let &target = call.arg_vars.first()?;
            host.set_must_safe(target, flag);
            Some(host.emit_unknown_clean(call.span))
        }
        TypestateOp::DeserAddPermission => {
            let rv = call.resolved_recv_var?;
            let a0_txt = call.arg_texts.first()?;
            let compact = a0_txt.replace([' ', '\t', '\n', '\r'], "");
            if compact.contains("AnyTypePermission") {
                host.clear_must_safe(rv, TS_FLAG_DESER_HARDENED);
                return Some(rv);
            }
            if compact.contains("NoTypePermission.NONE") {
                host.set_must_safe(rv, TS_FLAG_DESER_HARDENED);
                return Some(rv);
            }
            if (compact.contains("WildcardTypePermission")
                || compact.contains("RegExpTypePermission"))
                && (compact.contains("\"**\"")
                    || compact.contains("\"*\"")
                    || compact.contains("\".*\"")
                    || compact.contains("\".+\""))
            {
                host.clear_must_safe(rv, TS_FLAG_DESER_HARDENED);
                return Some(rv);
            }
            None
        }
        TypestateOp::DeserAllowTypePatterns { is_regex } => {
            let rv = call.resolved_recv_var?;
            let all_restrictive = if let Some(&a0) = call.arg_vars.first() {
                if let Some(items) = host.var_list_items(a0) {
                    !items.is_empty()
                        && items.iter().all(|&iv| {
                            host.var_const_str(iv)
                                .is_some_and(|s| is_restrictive_type_pattern(is_regex, s))
                        })
                } else if let Some(s) = host.var_const_str(a0) {
                    is_restrictive_type_pattern(is_regex, s)
                } else {
                    false
                }
            } else {
                false
            };
            if !all_restrictive {
                host.clear_must_safe(rv, TS_FLAG_DESER_HARDENED);
            }
            Some(rv)
        }
        TypestateOp::YamlSafeCtor => {
            if !call
                .arg_texts
                .iter()
                .any(|a| is_safe_yaml_constructor_arg(a))
            {
                return None;
            }
            let dst = host.emit_unknown_clean(call.span);
            host.emit_typestate(TS_OP_SET, dst, 0, TS_DESER_SAFE, call.span);
            host.set_must_safe(dst, TS_FLAG_DESER_HARDENED);
            Some(dst)
        }
        TypestateOp::DeserCreateFilter => {
            if !call.callee_lower.contains("objectinputfilter") {
                return None;
            }
            let dst = host.emit_unknown_clean(call.span);
            if let Some(Some(pat)) = call.arg_const_strs.first()
                && is_strict_jep290_allowlist_filter(pat)
            {
                host.set_must_safe(dst, TS_FLAG_DESER_FILTER_SAFE);
            }
            Some(dst)
        }
        TypestateOp::DeserSetFilter => {
            let rv = call.resolved_recv_var?;
            let &f = call.arg_vars.first()?;
            if !host.has_must_safe(f, TS_FLAG_DESER_FILTER_SAFE) {
                return None;
            }
            host.emit_typestate(TS_OP_SET, rv, 0, TS_DESER_SAFE, call.span);
            host.set_must_safe(rv, TS_FLAG_DESER_HARDENED);
            Some(rv)
        }
        TypestateOp::FileFlagIniSet { key, flag } => {
            let is_target_key = call
                .arg_const_strs
                .first()
                .and_then(|o| o.as_deref())
                .is_some_and(|k| k.trim().eq_ignore_ascii_case(key));
            if !is_target_key {
                return None;
            }
            let val_raw = call
                .arg_const_strs
                .get(1)
                .and_then(|o| o.as_deref())
                .or_else(|| call.arg_texts.get(1).map(String::as_str))?;
            let vclean = val_raw
                .trim()
                .trim_matches(['"', '\''])
                .trim()
                .to_ascii_lowercase();
            if matches!(vclean.as_str(), "1" | "true" | "on" | "yes") {
                host.set_file_may_unsafe(flag);
            } else if matches!(vclean.as_str(), "0" | "false" | "off" | "no" | "") {
                host.clear_file_may_unsafe(flag);
            }
            Some(host.emit_unknown_clean(call.span))
        }
        TypestateOp::FileFlagCheckSink {
            flag,
            rule_id,
            hazard_mask,
        } => {
            let &a0 = call.arg_vars.first()?;
            if host.has_file_may_unsafe(flag) {
                host.emit_sink(rule_id, hazard_mask, None, a0, call.span);
            }
            Some(host.emit_copy(a0, call.span))
        }
        TypestateOp::TemplateEnvCreateIfArg {
            required_compact_arg,
        } => {
            if call.method_name != "Environment" {
                return None;
            }
            let has_flag = call
                .arg_texts
                .iter()
                .any(|a| a.replace([' ', '\t', '\n', '\r'], "") == required_compact_arg);
            if !has_flag {
                return None;
            }
            let dst = host.emit_unknown_clean(call.span);
            host.set_must_safe(dst, TS_FLAG_TEMPLATE_AUTOESCAPE);
            Some(dst)
        }
        TypestateOp::TemplateFromString { syntax } => {
            let rv = call.resolved_recv_var?;
            if !host.has_must_safe(rv, TS_FLAG_TEMPLATE_AUTOESCAPE) {
                return None;
            }
            let tpl_src = call.arg_const_strs.first()?.as_deref()?;
            if matches!(
                verify_template_xss(tpl_src, syntax),
                SinkVerdict::Safe { .. }
            ) {
                let dst = host.emit_unknown_clean(call.span);
                host.set_must_safe(dst, TS_FLAG_TEMPLATE_SAFE);
                return Some(dst);
            }
            None
        }
        TypestateOp::TemplateEnvDisableAutoescape => {
            let rv = call.resolved_recv_var?;
            host.clear_safe_named_templates(rv);
            host.set_may_unsafe(rv, TS_FLAG_TEMPLATE_ENV_DISABLED);
            Some(host.emit_unknown_clean(call.span))
        }
        TypestateOp::TemplateEnvAddNamed { syntax } => {
            let rv = call.resolved_recv_var?;
            let tname = call.arg_const_strs.first()?.as_deref()?;
            let tsrc = call.arg_const_strs.get(1)?.as_deref()?;
            if !host.has_may_unsafe(rv, TS_FLAG_TEMPLATE_ENV_DISABLED)
                && is_html_or_xml_template_name(tname)
                && matches!(verify_template_xss(tsrc, syntax), SinkVerdict::Safe { .. })
            {
                host.insert_safe_named_template(rv, tname.to_string());
            } else {
                host.remove_safe_named_template(rv, tname);
            }
            Some(host.emit_unknown_clean(call.span))
        }
        TypestateOp::TemplateEnvGetNamed => {
            let rv = call.resolved_recv_var?;
            let tname = call.arg_const_strs.first()?.as_deref()?;
            let dst = host.emit_unknown_clean(call.span);
            if !host.has_may_unsafe(rv, TS_FLAG_TEMPLATE_ENV_DISABLED)
                && host.has_safe_named_template(rv, tname)
            {
                host.set_must_safe(dst, TS_FLAG_TEMPLATE_SAFE);
            }
            Some(dst)
        }
        TypestateOp::RecvToggleMustSafeBool { flag, recv_hints } => {
            let a0 = call.arg_texts.first()?;
            if !(call.recv_or_type_contains_any(recv_hints)
                || call.recv_resolved_type_contains_any(host, recv_hints))
            {
                return None;
            }
            let dst = call
                .resolved_recv_var
                .unwrap_or_else(|| host.emit_unknown_clean(call.span));
            if a0.trim().eq_ignore_ascii_case("true") {
                host.set_must_safe(dst, flag);
            } else {
                host.clear_must_safe(dst, flag);
            }
            Some(dst)
        }
    }
}

fn apply_template_effect(
    host: &mut dyn EffectHost,
    call: &EffectCall<'_>,
    kind: TemplateEffectKind,
) -> Option<u16> {
    match kind {
        TemplateEffectKind::SafeHandleRender => {
            let rv = call.resolved_recv_var?;
            if !host.has_must_safe(rv, TS_FLAG_TEMPLATE_SAFE) {
                return None;
            }
            let mut acc_opt: Option<u16> = None;
            for &av in call.arg_vars {
                acc_opt = Some(match acc_opt {
                    None => av,
                    Some(prev) => host.emit_merge_new(prev, av, call.span),
                });
            }
            let input_v = acc_opt.unwrap_or_else(|| host.emit_unknown_clean(call.span));
            Some(host.emit_sanitize(
                input_v,
                HAZ_XSS,
                Some(MapleCharSet128::after_html_escape()),
                call.span,
            ))
        }
        TemplateEffectKind::DirectConstRender {
            syntax,
            tpl_arg,
            data_arg,
            callee_contains,
            recv_ends_with,
        } => {
            let matches_target = call.callee_lower.contains(callee_contains)
                || call
                    .recv_str
                    .is_some_and(|r| r.to_ascii_lowercase().ends_with(recv_ends_with));
            if !matches_target {
                return None;
            }
            let tpl = call.arg_const_strs.get(tpl_arg)?.as_deref()?;
            let &data_v = call.arg_vars.get(data_arg)?;
            if matches!(verify_template_xss(tpl, syntax), SinkVerdict::Safe { .. }) {
                return Some(host.emit_unknown_clean(call.span));
            }
            // Template failed Ironoak HTML+JS XSS verification: propagate all data
            // bindings (dictionary values when available, else whole data register)
            // without clearing `HAZ_XSS`.
            if let Some(entry_vars) = host.var_dict_entry_vars(data_v)
                && !entry_vars.is_empty()
            {
                let mut acc = entry_vars[0];
                for &ev in &entry_vars[1..] {
                    acc = host.emit_merge_new(acc, ev, call.span);
                }
                return Some(host.emit_copy(acc, call.span));
            }
            Some(host.emit_copy(data_v, call.span))
        }
    }
}

fn apply_propagator_op(
    host: &mut dyn EffectHost,
    call: &EffectCall<'_>,
    op: PropagatorOp,
) -> Option<u16> {
    match op {
        PropagatorOp::CopyArg0WithType(ty) => {
            let &a0 = call.arg_vars.first()?;
            let dst = host.emit_copy(a0, call.span);
            host.set_var_resolved_type(dst, ty.to_string());
            Some(dst)
        }
        PropagatorOp::CleanWithType {
            recv_str_hints,
            resolved_type,
        } => {
            if !call.recv_or_type_contains_any(recv_str_hints) {
                return None;
            }
            let dst = host.emit_unknown_clean(call.span);
            host.set_var_resolved_type(dst, resolved_type.to_string());
            Some(dst)
        }
        PropagatorOp::CopyRecvWithType {
            recv_type_hints,
            resolved_type,
        } => {
            let rv = call.resolved_recv_var?;
            if !call.recv_resolved_type_contains_any(host, recv_type_hints) {
                return None;
            }
            let dst = host.emit_copy(rv, call.span);
            host.set_var_resolved_type(dst, resolved_type.to_string());
            Some(dst)
        }
        PropagatorOp::ResponseBuilderEntity {
            recv_type_hints,
            recv_str_hints,
            resolved_type,
        } => {
            let &a0 = call.arg_vars.first()?;
            let is_rb = call.recv_resolved_type_contains_any(host, recv_type_hints)
                || call.recv_or_type_contains_any(recv_str_hints);
            if !is_rb {
                return None;
            }
            let dst = host.emit_copy(a0, call.span);
            if let Some(lname) =
                host.lambda_for_var_or_arg(a0, call.arg_texts.first().map(String::as_str))
            {
                host.set_tmp_lambda_fn(dst, lname);
            }
            host.set_var_resolved_type(dst, resolved_type.to_string());
            Some(dst)
        }
        PropagatorOp::ResponseBuilderHtmlType {
            recv_type_hints,
            recv_str_hints,
            rule_id,
            hazard_mask,
        } => {
            let rv = call.resolved_recv_var?;
            let is_rb = call.recv_resolved_type_contains_any(host, recv_type_hints)
                || call.recv_or_type_contains_any(recv_str_hints);
            if !is_rb || call.arg_texts.is_empty() {
                return None;
            }
            let ct = call
                .arg_const_strs
                .first()
                .and_then(|o| o.as_deref())
                .unwrap_or(&call.arg_texts[0])
                .to_ascii_lowercase();
            if !(ct.contains("text/html") || ct.contains("text_html")) {
                return None;
            }
            if let Some(lname) = host.lambda_for_var_or_arg(rv, None) {
                host.emit_lifted_lambda_escape(&lname, call.span);
            } else {
                host.emit_sink(rule_id, hazard_mask, None, rv, call.span);
            }
            Some(rv)
        }
    }
}

// -----------------------------------------------------------------------------
// Pure Verification Predicates (Zero Framework Whack-a-Mole)
// -----------------------------------------------------------------------------

pub fn is_safe_xslt_stylesheet(src: &str) -> bool {
    matches!(
        verify_template_xss(src, TemplateSyntax::Xslt),
        SinkVerdict::Safe { .. }
    )
}

fn is_html_or_xml_template_name(template_name: &str) -> bool {
    let low = template_name.trim().to_ascii_lowercase();
    low.ends_with(".html") || low.ends_with(".htm") || low.ends_with(".xml")
}

/// Returns `true` ONLY when a deserializer type-allowlist wildcard or regex
/// pattern is provably restricted to a concrete package/class prefix (rejecting
/// `"**"`, `"*"`, `".*"`, `".+"`, leading wildcards, or unanchored/alternating
/// catch-all regexes).
pub fn is_restrictive_type_pattern(is_regex: bool, raw: &str) -> bool {
    let p = raw.trim();
    if p.is_empty() || matches!(p, "*" | "**" | ".*" | ".+" | "*.*" | "**.**") {
        return false;
    }
    if !is_regex {
        if p.starts_with('*') || p.starts_with('.') {
            return false;
        }
        let prefix = p.split('*').next().unwrap_or("");
        return prefix
            .as_bytes()
            .first()
            .is_some_and(u8::is_ascii_alphabetic)
            && prefix.contains('.');
    }

    let mut core = p;
    loop {
        if let Some(rest) = core.strip_prefix('^') {
            core = rest;
        } else if let Some(rest) = core.strip_prefix("\\A") {
            core = rest;
        } else {
            break;
        }
    }
    if core.is_empty() || core.contains('|') {
        return false;
    }
    let bytes = core.as_bytes();
    if !bytes[0].is_ascii_alphabetic() {
        return false;
    }
    let mut i = 1usize;
    while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
        i += 1;
    }
    if i + 2 < bytes.len() && bytes[i] == b'\\' && bytes[i + 1] == b'.' {
        bytes[i + 2].is_ascii_alphabetic()
    } else if i + 1 < bytes.len() && bytes[i] == b'.' {
        bytes[i + 1].is_ascii_alphabetic()
    } else {
        false
    }
}

/// Verifies a JEP 290 `ObjectInputFilter` pattern string is a strict reject-by-default
/// allowlist (e.g. `"com.acme.JobSpec;!*"`): MUST end with `"!*"` and NEVER contain a
/// preceding bare `"*"` or `"**"`.
pub fn is_strict_jep290_allowlist_filter(pat: &str) -> bool {
    let clauses: Vec<&str> = pat
        .split(';')
        .map(str::trim)
        .filter(|c| !c.is_empty())
        .collect();
    let Some((&last, prefix)) = clauses.split_last() else {
        return false;
    };
    if last != "!*" {
        return false;
    }
    !prefix.iter().any(|c| matches!(*c, "*" | "**"))
}

/// UTF-8-safe check for a YAML `SafeConstructor` argument: strips `/* ... */` and
/// `// ...` comments, rejects ternary `?` / `:`, and requires exact `SafeConstructor(...)`
/// construction (rejecting `UnsafeConstructor` and comment spoofing).
pub fn is_safe_yaml_constructor_arg(arg: &str) -> bool {
    let mut cleaned = String::with_capacity(arg.len());
    let b = arg.as_bytes();
    let mut i = 0usize;
    let mut seg_start = 0usize;
    while i < b.len() {
        if i + 1 < b.len() && b[i] == b'/' && b[i + 1] == b'*' {
            cleaned.push_str(&arg[seg_start..i]);
            cleaned.push(' ');
            i += 2;
            while i + 1 < b.len() && !(b[i] == b'*' && b[i + 1] == b'/') {
                i += 1;
            }
            i = (i + 2).min(b.len());
            seg_start = i;
            continue;
        }
        if i + 1 < b.len() && b[i] == b'/' && b[i + 1] == b'/' {
            cleaned.push_str(&arg[seg_start..i]);
            while i < b.len() && b[i] != b'\n' {
                i += 1;
            }
            seg_start = i;
            continue;
        }
        i += 1;
    }
    cleaned.push_str(&arg[seg_start..]);
    let s = cleaned.trim().trim_matches(['(', ')']).trim();
    if s.contains('?') || s.contains(':') {
        return false;
    }
    let rest = s.strip_prefix("new ").unwrap_or(s).trim_start();
    let callee = rest.split('(').next().unwrap_or("").trim();
    callee.eq_ignore_ascii_case("SafeConstructor") || callee.ends_with(".SafeConstructor")
}

pub fn is_xxe_hardening_call(arg_texts: &[String], arg_const_strs: &[Option<String>]) -> bool {
    let k = arg_const_strs
        .first()
        .and_then(|o| o.as_deref())
        .or_else(|| arg_texts.first().map(String::as_str))
        .unwrap_or("")
        .to_ascii_lowercase();
    let v = arg_const_strs
        .get(1)
        .and_then(|o| o.as_deref())
        .or_else(|| arg_texts.get(1).map(String::as_str))
        .unwrap_or("")
        .trim()
        .to_ascii_lowercase();
    (k.contains("disallow-doctype-decl") && v == "true")
        || ((k.contains("external-general-entities")
            || k.contains("external-parameter-entities")
            || k.contains("load-external-dtd")
            || k.contains("support_dtd")
            || k.contains("is_supporting_external_entities"))
            && v == "false")
        || (k.contains("feature_secure_processing") && v == "true")
        || ((k.contains("access_external_dtd")
            || k.contains("access_external_schema")
            || k.contains("access_external_stylesheet"))
            && (v.is_empty() || v == "\"\"" || v == "''"))
}

pub fn is_xxe_reenabling_call(arg_texts: &[String], arg_const_strs: &[Option<String>]) -> bool {
    let k = arg_const_strs
        .first()
        .and_then(|o| o.as_deref())
        .or_else(|| arg_texts.first().map(String::as_str))
        .unwrap_or("")
        .to_ascii_lowercase();
    let v = arg_const_strs
        .get(1)
        .and_then(|o| o.as_deref())
        .or_else(|| arg_texts.get(1).map(String::as_str))
        .unwrap_or("")
        .trim()
        .to_ascii_lowercase();
    (k.contains("disallow-doctype-decl") && v == "false")
        || ((k.contains("support_dtd")
            || k.contains("is_supporting_external_entities")
            || k.contains("external-general-entities")
            || k.contains("external-parameter-entities"))
            && v == "true")
}

pub fn is_python_xml_external_entity_enable(
    arg_texts: &[String],
    arg_const_strs: &[Option<String>],
) -> bool {
    let k = arg_const_strs
        .first()
        .and_then(|o| o.as_deref())
        .or_else(|| arg_texts.first().map(String::as_str))
        .unwrap_or("")
        .to_ascii_lowercase();
    let v = arg_const_strs
        .get(1)
        .and_then(|o| o.as_deref())
        .or_else(|| arg_texts.get(1).map(String::as_str))
        .unwrap_or("")
        .trim()
        .to_ascii_lowercase();
    (k.contains("external_ges")
        || k.contains("external_pes")
        || k.contains("external-general-entities")
        || k.contains("external-parameter-entities")
        || k.contains("external_entities")
        || k.contains("dtd"))
        && matches!(v.as_str(), "true" | "1")
}

#[cfg(test)]
mod tests {
    use std::collections::{HashMap, HashSet};

    use super::*;

    struct MockHost {
        lang: &'static str,
        next_var: u16,
        ts_must_safe: HashMap<u16, u64>,
        ts_may_unsafe: HashMap<u16, u64>,
        file_may_unsafe: u64,
        safe_named_templates: HashMap<u16, HashSet<String>>,
        const_strs: HashMap<u16, String>,
        list_items: HashMap<u16, Vec<u16>>,
        dict_entries: HashMap<u16, Vec<u16>>,
        resolved_types: HashMap<u16, String>,
        sinks: Vec<(u32, u64, u16)>,
        sanitizes: Vec<(u16, u64)>,
        typestate_ops: Vec<(u8, u16, u16, u64)>,
    }

    impl MockHost {
        fn new(lang: &'static str) -> Self {
            Self {
                lang,
                next_var: 10,
                ts_must_safe: HashMap::new(),
                ts_may_unsafe: HashMap::new(),
                file_may_unsafe: 0,
                safe_named_templates: HashMap::new(),
                const_strs: HashMap::new(),
                list_items: HashMap::new(),
                dict_entries: HashMap::new(),
                resolved_types: HashMap::new(),
                sinks: Vec::new(),
                sanitizes: Vec::new(),
                typestate_ops: Vec::new(),
            }
        }
    }

    impl EffectHost for MockHost {
        fn language(&self) -> &'static str {
            self.lang
        }
        fn has_must_safe(&self, var: u16, flag: u64) -> bool {
            (self.ts_must_safe.get(&var).copied().unwrap_or(0) & flag) == flag
        }
        fn set_must_safe(&mut self, var: u16, flag: u64) {
            *self.ts_must_safe.entry(var).or_insert(0) |= flag;
        }
        fn clear_must_safe(&mut self, var: u16, flag: u64) {
            if let Some(v) = self.ts_must_safe.get_mut(&var) {
                *v &= !flag;
                if *v == 0 {
                    self.ts_must_safe.remove(&var);
                }
            }
        }
        fn has_may_unsafe(&self, var: u16, flag: u64) -> bool {
            (self.ts_may_unsafe.get(&var).copied().unwrap_or(0) & flag) != 0
        }
        fn set_may_unsafe(&mut self, var: u16, flag: u64) {
            *self.ts_may_unsafe.entry(var).or_insert(0) |= flag;
        }
        fn clear_may_unsafe(&mut self, var: u16, flag: u64) {
            if let Some(v) = self.ts_may_unsafe.get_mut(&var) {
                *v &= !flag;
                if *v == 0 {
                    self.ts_may_unsafe.remove(&var);
                }
            }
        }
        fn has_file_may_unsafe(&self, flag: u64) -> bool {
            (self.file_may_unsafe & flag) != 0
        }
        fn set_file_may_unsafe(&mut self, flag: u64) {
            self.file_may_unsafe |= flag;
        }
        fn clear_file_may_unsafe(&mut self, flag: u64) {
            self.file_may_unsafe &= !flag;
        }
        fn insert_safe_named_template(&mut self, env_var: u16, name: String) {
            self.safe_named_templates
                .entry(env_var)
                .or_default()
                .insert(name);
        }
        fn remove_safe_named_template(&mut self, env_var: u16, name: &str) {
            if let Some(set) = self.safe_named_templates.get_mut(&env_var) {
                set.remove(name);
            }
        }
        fn clear_safe_named_templates(&mut self, env_var: u16) {
            self.safe_named_templates.remove(&env_var);
        }
        fn has_safe_named_template(&self, env_var: u16, name: &str) -> bool {
            self.safe_named_templates
                .get(&env_var)
                .is_some_and(|set| set.contains(name))
        }
        fn var_const_str(&self, var: u16) -> Option<&str> {
            self.const_strs.get(&var).map(String::as_str)
        }
        fn var_list_items(&self, var: u16) -> Option<&[u16]> {
            self.list_items.get(&var).map(Vec::as_slice)
        }
        fn var_dict_entry_vars(&self, var: u16) -> Option<Vec<u16>> {
            self.dict_entries.get(&var).cloned()
        }
        fn var_resolved_type(&self, var: u16) -> Option<&str> {
            self.resolved_types.get(&var).map(String::as_str)
        }
        fn set_var_resolved_type(&mut self, var: u16, ty: String) {
            self.resolved_types.insert(var, ty);
        }
        fn wrapped_buffer_target(&self, _var: u16) -> Option<u16> {
            None
        }
        fn lambda_for_var_or_arg(&self, _var: u16, _arg_text: Option<&str>) -> Option<String> {
            None
        }
        fn set_tmp_lambda_fn(&mut self, _var: u16, _lname: String) {}
        fn emit_unknown_clean(&mut self, _span: (u32, u32)) -> u16 {
            let v = self.next_var;
            self.next_var += 1;
            v
        }
        fn emit_copy(&mut self, _src: u16, _span: (u32, u32)) -> u16 {
            let v = self.next_var;
            self.next_var += 1;
            v
        }
        fn emit_merge_into(&mut self, _dst: u16, _src1: u16, _src2: u16, _span: (u32, u32)) {}
        fn emit_merge_new(&mut self, _src1: u16, _src2: u16, _span: (u32, u32)) -> u16 {
            let v = self.next_var;
            self.next_var += 1;
            v
        }
        fn emit_sanitize(
            &mut self,
            src: u16,
            clear_mask: u64,
            _charset: Option<MapleCharSet128>,
            _span: (u32, u32),
        ) -> u16 {
            let v = self.next_var;
            self.next_var += 1;
            self.sanitizes.push((src, clear_mask));
            v
        }
        fn emit_typestate(&mut self, aux: u8, dst: u16, src1: u16, imm: u64, _span: (u32, u32)) {
            self.typestate_ops.push((aux, dst, src1, imm));
        }
        fn emit_sink(
            &mut self,
            rule_id: u32,
            hazard_mask: u64,
            _secondary_lang: Option<&'static str>,
            var: u16,
            _span: (u32, u32),
        ) {
            self.sinks.push((rule_id, hazard_mask, var));
        }
        fn emit_lifted_lambda_escape(&mut self, _lname: &str, _span: (u32, u32)) {}
    }

    #[test]
    fn dual_lattice_joins_enforce_must_safe_and_may_unsafe_soundness() {
        let mut branch_a_safe = HashMap::new();
        branch_a_safe.insert(1, TS_FLAG_XML_HARDENED | TS_FLAG_DESER_HARDENED);
        branch_a_safe.insert(2, TS_FLAG_MARKDOWN_SAFE);

        let mut branch_b_safe = HashMap::new();
        branch_b_safe.insert(1, TS_FLAG_XML_HARDENED);

        // MUST-safe join (AND): var 1 retains ONLY XML hardening; var 2 is dropped!
        let joined_safe = join_must_safe(&branch_a_safe, &branch_b_safe);
        assert_eq!(joined_safe.get(&1), Some(&TS_FLAG_XML_HARDENED));
        assert!(!joined_safe.contains_key(&2));

        let mut branch_a_unsafe = HashMap::new();
        branch_a_unsafe.insert(3, TS_FLAG_DESER_UNSAFE);

        let mut branch_b_unsafe = HashMap::new();
        branch_b_unsafe.insert(3, TS_FLAG_TEMPLATE_UNSAFE);
        branch_b_unsafe.insert(4, TS_FLAG_DESER_UNSAFE);

        // MAY-unsafe join (OR): var 3 has BOTH unsafe bits; var 4 stays unsafe!
        let joined_unsafe = join_may_unsafe(&branch_a_unsafe, &branch_b_unsafe);
        assert_eq!(
            joined_unsafe.get(&3),
            Some(&(TS_FLAG_DESER_UNSAFE | TS_FLAG_TEMPLATE_UNSAFE))
        );
        assert_eq!(joined_unsafe.get(&4), Some(&TS_FLAG_DESER_UNSAFE));
    }

    #[test]
    fn xslt_stylesheet_safety_checks_contexts_and_utf8() {
        assert!(is_safe_xslt_stylesheet(
            r#"<?xml version="1.0" encoding="UTF-8" standalone="yes"?>
               <xsl:stylesheet version="1.0" xmlns:xsl="http://www.w3.org/1999/XSL/Transform">
                 <xsl:output method="html" omit-xml-declaration="yes"/>
                 <xsl:template match="/"><p>Héllo — <xsl:value-of select="$x"/></p></xsl:template>
               </xsl:stylesheet>"#
        ));
        assert!(!is_safe_xslt_stylesheet(
            r#"<p><xsl:value-of select="$x" disable-output-escaping = "yes"/></p>"#
        ));
        assert!(!is_safe_xslt_stylesheet(
            r#"<script><xsl:value-of select="$x"/></script>"#
        ));
        assert!(!is_safe_xslt_stylesheet(r#"<a href="{$url}">x</a>"#));
        assert!(!is_safe_xslt_stylesheet(
            r#"<a><xsl:attribute name="href"><xsl:value-of select="$u"/></xsl:attribute></a>"#
        ));
    }

    #[test]
    fn type_allowlist_pattern_rejects_wildcards_and_allows_concrete_packages() {
        assert!(!is_restrictive_type_pattern(false, "**"));
        assert!(!is_restrictive_type_pattern(false, "*"));
        assert!(!is_restrictive_type_pattern(false, ".*"));
        assert!(!is_restrictive_type_pattern(false, "*.MyDto"));
        assert!(!is_restrictive_type_pattern(false, ""));
        assert!(is_restrictive_type_pattern(false, "com.example.dto.**"));
        assert!(is_restrictive_type_pattern(false, "com.example.User"));

        assert!(!is_restrictive_type_pattern(true, ".*"));
        assert!(!is_restrictive_type_pattern(true, "^.*$"));
        assert!(!is_restrictive_type_pattern(true, "com\\.example\\..*|.*"));
        assert!(is_restrictive_type_pattern(
            true,
            "com\\.example\\.dto\\..*"
        ));
        assert!(is_restrictive_type_pattern(
            true,
            "^com\\.example\\.dto\\.[A-Za-z]+$"
        ));
    }

    #[test]
    fn yaml_safe_constructor_and_jep290_reject_bypasses() {
        assert!(is_safe_yaml_constructor_arg("new SafeConstructor(opts)"));
        assert!(is_safe_yaml_constructor_arg("SafeConstructor()"));
        assert!(!is_safe_yaml_constructor_arg(
            "/* SafeConstructor */ new Constructor()"
        ));
        assert!(!is_safe_yaml_constructor_arg(
            "cond ? new SafeConstructor() : new Constructor()"
        ));
        assert!(!is_safe_yaml_constructor_arg("new UnsafeConstructor()"));
        assert!(is_safe_yaml_constructor_arg(
            "/* café */ new SafeConstructor()"
        ));

        assert!(is_strict_jep290_allowlist_filter("com.acme.JobSpec;!*"));
        assert!(!is_strict_jep290_allowlist_filter("com.acme.JobSpec"));
        assert!(!is_strict_jep290_allowlist_filter("*;!*"));
        assert!(!is_strict_jep290_allowlist_filter("**;!*"));
    }

    #[test]
    fn declarative_effects_dispatch_stax_deser_jndi_and_templates() {
        // 1. Unhardened StAX reader fires XXE; hardened StAX reader is clean
        let mut host = MockHost::new("java");
        let call = EffectCall {
            callee_lower: "factory.createxmlstreamreader",
            method_name: "createXMLStreamReader",
            method_lower: "createxmlstreamreader",
            recv_str: Some("factory"),
            recv_type: Some("XMLInputFactory"),
            resolved_recv_var: Some(1),
            arg_vars: &[2],
            arg_texts: &["xml".to_string()],
            arg_const_strs: &[None],
            span: (0, 10),
        };
        assert!(try_apply_declarative_effect(&mut host, &call).is_some());
        assert_eq!(host.sinks, vec![(7, HAZ_XXE, 2)]);

        host.sinks.clear();
        host.set_must_safe(1, TS_FLAG_XML_HARDENED);
        assert!(try_apply_declarative_effect(&mut host, &call).is_some());
        assert!(host.sinks.is_empty());

        // 2. Parameterized 4-arg JNDI search checks ONLY args 0 & 1 (not filterArgs arg 2)
        let mut jndi = MockHost::new("java");
        let search_call = EffectCall {
            callee_lower: "ctx.search",
            method_name: "search",
            method_lower: "search",
            recv_str: Some("ctx"),
            recv_type: Some("DirContext"),
            resolved_recv_var: Some(1),
            arg_vars: &[2, 3, 4, 5],
            arg_texts: &[
                "base".to_string(),
                "filter".to_string(),
                "args".to_string(),
                "cons".to_string(),
            ],
            arg_const_strs: &[None, None, None, None],
            span: (0, 10),
        };
        assert!(try_apply_declarative_effect(&mut jndi, &search_call).is_some());
        assert_eq!(jndi.sinks, vec![(8, HAZ_LDAPI, 2), (8, HAZ_LDAPI, 3)]);

        // 3. Direct template render suppresses safe HTML and propagates unsafe href
        let mut php = MockHost::new("php");
        php.dict_entries.insert(2, vec![3]);
        let safe_tpl = EffectCall {
            callee_lower: "blade::render",
            method_name: "render",
            method_lower: "render",
            recv_str: Some("Blade"),
            recv_type: None,
            resolved_recv_var: None,
            arg_vars: &[1, 2],
            arg_texts: &["tpl".to_string(), "data".to_string()],
            arg_const_strs: &[Some("<p>{{ $x }}</p>".to_string()), None],
            span: (0, 10),
        };
        assert!(try_apply_declarative_effect(&mut php, &safe_tpl).is_some());

        let unsafe_tpl = EffectCall {
            arg_const_strs: &[Some("<a href=\"{{ $x }}\">go</a>".to_string()), None],
            ..safe_tpl
        };
        assert!(try_apply_declarative_effect(&mut php, &unsafe_tpl).is_some());
    }
}
