#![forbid(unsafe_code)]

//! Parallel Ironoak callsite feature miner for Maple's 24-class `MNET0002` classifier.
//!
//! Usage:
//!   cargo run --profile ci -p maple --example mine_calls -- <DIR_OR_FILE> [--labeled]
//!
//! Walks the target recursively, parses supported application language files in parallel
//! with `ironoak::parse_polyglot_map`, lowers each CST via `ironoak_ir::lower_tree`,
//! extracts callsite attributes matching Maple's inference feature schema, and emits one
//! compact JSON line per callsite to stdout.

use std::borrow::Cow;
use std::collections::{HashMap, HashSet};
use std::env;
use std::fmt::Write as _;
use std::fs;
use std::io::{self, BufWriter, Write};
use std::path::{Path, PathBuf};
use std::process;

use ironoak::{Language, Limits, ParallelConfig, parse_polyglot_map};
use ironoak_ir::{Binding, CallSite, FileId, FileIr, SymbolId, lower_tree};

const MAX_FILE_BYTES: usize = 2 * 1024 * 1024;

const OSS_SKIP_DIRS: &[&str] = &[
    ".git",
    "node_modules",
    "target",
    "dist",
    "build",
    "vendor",
    "__pycache__",
    ".venv",
    "venv",
];

const VALID_LABELS: &[&str] = &[
    "NONE",
    "SOURCE_HTTP",
    "SOURCE_ENV_FILE",
    "SINK_SQLI",
    "SINK_CMDI",
    "SINK_XSS",
    "SINK_PATH",
    "SINK_SSRF",
    "SINK_DESER",
    "SINK_XXE",
    "SINK_LDAPI",
    "SINK_XPATHI",
    "SINK_CODEI",
    "SINK_REDIRECT",
    "SINK_HEADER_LOG",
    "PROPAGATOR",
    "SAN_HTML",
    "SAN_SQL",
    "SAN_SHELL",
    "SAN_PATH",
    "SAN_URL",
    "SAN_STRICT",
    "GUARD_PRED",
    "SAFE_DESER_XML",
];

fn main() {
    let mut target: Option<PathBuf> = None;
    let mut labeled = false;

    for arg in env::args().skip(1) {
        match arg.as_str() {
            "--labeled" => labeled = true,
            "-h" | "--help" => {
                eprintln!("Usage: mine_calls <DIR_OR_FILE> [--labeled]");
                process::exit(0);
            }
            other if other.starts_with('-') => {
                eprintln!("unknown option: {other}");
                eprintln!("Usage: mine_calls <DIR_OR_FILE> [--labeled]");
                process::exit(2);
            }
            path_str => {
                if target.is_some() {
                    eprintln!("unexpected extra positional argument: {path_str}");
                    process::exit(2);
                }
                target = Some(PathBuf::from(path_str));
            }
        }
    }

    let Some(target) = target else {
        eprintln!("Usage: mine_calls <DIR_OR_FILE> [--labeled]");
        process::exit(2);
    };
    if !target.exists() {
        eprintln!("path does not exist: {}", target.display());
        process::exit(1);
    }

    let mut paths = Vec::new();
    if let Err(err) = collect_files(&target, labeled, &mut paths) {
        eprintln!("error walking {}: {err}", target.display());
        process::exit(1);
    }
    paths.sort();

    let mut inputs: Vec<(String, &'static str, String)> = Vec::with_capacity(paths.len());
    for p in paths {
        let Some(lang_name) = Language::name_for_path(&p) else {
            continue;
        };
        if !is_supported_app_language(lang_name) {
            continue;
        }
        let Ok(meta) = fs::metadata(&p) else {
            continue;
        };
        if meta.len() as usize > MAX_FILE_BYTES {
            continue;
        }
        let Ok(content) = fs::read_to_string(&p) else {
            continue;
        };
        let display = format_display_path(&target, &p);
        inputs.push((display, lang_name, content));
    }

    if inputs.is_empty() {
        return;
    }

    let parse_sources: Vec<Cow<'_, str>> = inputs
        .iter()
        .map(|(_, lang_name, src)| {
            if *lang_name == "python" && has_leading_tab(src) {
                Cow::Owned(expand_leading_tabs(src))
            } else {
                Cow::Borrowed(src.as_str())
            }
        })
        .collect();

    let parse_max_len = parse_sources.iter().map(|s| s.len()).max().unwrap_or(0);

    let jobs: Vec<(Language<'static>, &str)> = inputs
        .iter()
        .enumerate()
        .map(|(idx, (_, lang_name, _))| {
            (
                Language::by_name(lang_name).expect("validated Ironoak language"),
                parse_sources[idx].as_ref(),
            )
        })
        .collect();

    let parallel_cfg = ParallelConfig {
        limits: limits_for_source(parse_max_len),
        ..ParallelConfig::default()
    };

    let mut per_file_records: Vec<(usize, Vec<String>)> =
        parse_polyglot_map(&jobs, parallel_cfg, |idx, res| {
            let Ok(tree) = res else {
                return (idx, Vec::new());
            };
            let (ref path, lang_name, _) = inputs[idx];
            let src = parse_sources[idx].as_ref();
            let ir = lower_tree(FileId(idx as u32), path.clone(), lang_name, &tree);
            let records = mine_file_calls(&ir, src, labeled);
            (idx, records)
        });

    per_file_records.sort_by_key(|(idx, _)| *idx);

    let stdout = io::stdout();
    let mut out = BufWriter::new(stdout.lock());
    for (_, records) in per_file_records {
        for line in records {
            if writeln!(out, "{line}").is_err() {
                process::exit(0);
            }
        }
    }
    let _ = out.flush();
}

fn collect_files(path: &Path, labeled: bool, out: &mut Vec<PathBuf>) -> io::Result<()> {
    if path.is_file() {
        out.push(path.to_path_buf());
        return Ok(());
    }
    for entry in fs::read_dir(path)? {
        let entry = entry?;
        let p = entry.path();
        if p.is_dir() {
            let name = entry.file_name();
            let name_str = name.to_string_lossy();
            if name_str == ".git" {
                continue;
            }
            if !labeled && OSS_SKIP_DIRS.contains(&name_str.as_ref()) {
                continue;
            }
            collect_files(&p, labeled, out)?;
        } else if p.is_file() {
            out.push(p);
        }
    }
    Ok(())
}

fn format_display_path(root: &Path, file: &Path) -> String {
    let raw = if root.is_dir() {
        file.strip_prefix(root)
            .ok()
            .filter(|p| !p.as_os_str().is_empty())
            .map(|p| p.to_string_lossy().into_owned())
            .unwrap_or_else(|| file.to_string_lossy().into_owned())
    } else {
        file.file_name()
            .map(|n| n.to_string_lossy().into_owned())
            .unwrap_or_else(|| file.to_string_lossy().into_owned())
    };
    raw.replace('\\', "/")
}

fn is_supported_app_language(lang: &str) -> bool {
    matches!(
        lang,
        "python"
            | "javascript"
            | "typescript"
            | "java"
            | "go"
            | "rust"
            | "ruby"
            | "php"
            | "php_only"
            | "kotlin"
            | "swift"
            | "csharp"
            | "c"
            | "cpp"
            | "bash"
    )
}

fn limits_for_source(len: usize) -> Limits {
    let default = Limits::default();
    if len <= 32_768 {
        return default;
    }
    Limits {
        nodes: len
            .saturating_mul(3)
            .clamp(default.nodes as usize, 16_777_216) as u32,
        stack: (len / 2).clamp(default.stack as usize, 1_048_576) as u32,
        tokens: len.clamp(default.tokens as usize, 8_388_608) as u32,
    }
}

fn has_leading_tab(src: &str) -> bool {
    let mut at_line_start = true;
    for &b in src.as_bytes() {
        if at_line_start {
            if b == b'\t' {
                return true;
            }
            if b != b' ' {
                at_line_start = false;
            }
        }
        if b == b'\n' {
            at_line_start = true;
        }
    }
    false
}

fn expand_leading_tabs(src: &str) -> String {
    let mut out = String::with_capacity(src.len() + src.len() / 8);
    let mut at_line_start = true;
    for ch in src.chars() {
        if at_line_start {
            if ch == '\t' {
                out.push_str("    ");
                continue;
            }
            if ch != ' ' {
                at_line_start = false;
            }
        }
        out.push(ch);
        if ch == '\n' {
            at_line_start = true;
        }
    }
    out
}

// -----------------------------------------------------------------------------
// Callsite Feature Extraction (Zero Train/Inference Skew with `maple-lower`)
// -----------------------------------------------------------------------------

struct ScopeContext {
    var_types: HashMap<(Option<SymbolId>, String), String>,
    binding_rhs: HashMap<(Option<SymbolId>, String), String>,
    url_vars: HashSet<(Option<SymbolId>, String)>,
}

impl ScopeContext {
    fn build(ir: &FileIr, lines: &[&str]) -> Self {
        let mut var_types = HashMap::new();
        let mut binding_rhs = HashMap::new();
        let mut url_vars = HashSet::new();

        for sym in &ir.symbols {
            let scope_key = Some(sym.id);
            for param in &sym.params {
                if let Some((name, ty)) = parse_param_type(ir.language, param) {
                    var_types.entry((scope_key, name)).or_insert(ty);
                }
            }
        }

        for b in &ir.bindings {
            let key = (b.enclosing_symbol, clean_var_name(&b.name));
            if !key.1.is_empty() {
                let rhs = b.rhs_literal.as_deref().unwrap_or(b.rhs_text.as_str());
                if looks_like_url_text(rhs) || looks_like_url_ctor(&b.rhs_text) {
                    url_vars.insert(key.clone());
                }
                if !rhs.is_empty() {
                    binding_rhs.insert(key.clone(), rhs.to_string());
                }
                if let Some(ty) = infer_type_from_binding(ir.language, b, lines) {
                    var_types.entry(key).or_insert(ty);
                }
            }
        }

        Self {
            var_types,
            binding_rhs,
            url_vars,
        }
    }

    fn lookup_type(&self, sym: Option<SymbolId>, recv: &str) -> &str {
        let base = extract_receiver_var(recv);
        if base.is_empty() {
            return "";
        }
        if let Some(ty) = self.var_types.get(&(sym, base.clone())) {
            return ty.as_str();
        }
        if let Some(ty) = self.var_types.get(&(None, base)) {
            return ty.as_str();
        }
        ""
    }

    fn lookup_rhs(&self, sym: Option<SymbolId>, ident: &str) -> Option<&str> {
        let clean = clean_var_name(ident);
        self.binding_rhs
            .get(&(sym, clean.clone()))
            .or_else(|| self.binding_rhs.get(&(None, clean)))
            .map(String::as_str)
    }

    fn is_url_var(&self, sym: Option<SymbolId>, ident: &str) -> bool {
        let clean = clean_var_name(ident);
        self.url_vars.contains(&(sym, clean.clone())) || self.url_vars.contains(&(None, clean))
    }
}

fn mine_file_calls(ir: &FileIr, src: &str, labeled: bool) -> Vec<String> {
    let lines: Vec<&str> = src.lines().collect();
    let ctx = ScopeContext::build(ir, &lines);
    let lang = if ir.language == "php_only" {
        "php"
    } else {
        ir.language
    };

    let mut out = Vec::with_capacity(ir.calls.len());

    for call in &ir.calls {
        let callee_name = call.callee_name.trim();
        if callee_name.is_empty() {
            continue;
        }

        let receiver = call.receiver.as_deref().unwrap_or("").trim();
        let receiver_type = if receiver.is_empty() {
            ""
        } else {
            ctx.lookup_type(call.enclosing_symbol, receiver)
        };

        let mut has_sql_tpl = false;
        let mut has_html_tpl = false;
        let mut has_bash_tpl = false;
        let mut has_url_arg = false;
        let mut has_out_ref = false;

        for arg in &call.args {
            let trimmed = arg.text.trim();
            if trimmed.starts_with('&')
                || trimmed.starts_with("out ")
                || trimmed.starts_with("ref ")
            {
                has_out_ref = true;
            }

            let probe = arg.literal_value.as_deref().unwrap_or(trimmed);
            check_template_flags(
                probe,
                &mut has_sql_tpl,
                &mut has_html_tpl,
                &mut has_bash_tpl,
                &mut has_url_arg,
            );
            if arg.literal_value.is_some() {
                check_template_flags(
                    trimmed,
                    &mut has_sql_tpl,
                    &mut has_html_tpl,
                    &mut has_bash_tpl,
                    &mut has_url_arg,
                );
            }

            for ident in &arg.identifiers {
                if ctx.is_url_var(call.enclosing_symbol, ident) {
                    has_url_arg = true;
                }
                if let Some(rhs) = ctx.lookup_rhs(call.enclosing_symbol, ident) {
                    check_template_flags(
                        rhs,
                        &mut has_sql_tpl,
                        &mut has_html_tpl,
                        &mut has_bash_tpl,
                        &mut has_url_arg,
                    );
                }
            }
        }

        let is_in_condition = detect_in_condition(call, &lines);

        let label = if labeled {
            if is_nested_call_on_same_line(call, &ir.calls) {
                "UNLABELED"
            } else {
                extract_maple_label(call.span.start_line, &lines).unwrap_or("UNLABELED")
            }
        } else {
            "UNLABELED"
        };

        let mut json = String::with_capacity(256);
        json.push_str("{\"callee_name\":");
        push_json_str(&mut json, callee_name);
        json.push_str(",\"receiver\":");
        push_json_str(&mut json, receiver);
        json.push_str(",\"receiver_type\":");
        push_json_str(&mut json, receiver_type);
        let _ = write!(json, ",\"arg_count\":{}", call.args.len());
        json.push_str(",\"lang\":");
        push_json_str(&mut json, lang);
        let _ = write!(
            json,
            ",\"has_sql_tpl\":{},\"has_html_tpl\":{},\"has_bash_tpl\":{},\"has_url_arg\":{},\"is_in_condition\":{},\"has_out_ref\":{}",
            has_sql_tpl, has_html_tpl, has_bash_tpl, has_url_arg, is_in_condition, has_out_ref
        );
        json.push_str(",\"label\":");
        push_json_str(&mut json, label);
        json.push_str(",\"file\":");
        push_json_str(&mut json, &ir.path);
        let _ = write!(json, ",\"line\":{}}}", call.span.start_line);
        out.push(json);
    }

    out
}

fn check_template_flags(
    text: &str,
    has_sql_tpl: &mut bool,
    has_html_tpl: &mut bool,
    has_bash_tpl: &mut bool,
    has_url_arg: &mut bool,
) {
    if !*has_sql_tpl && looks_like_sql_text(text) {
        *has_sql_tpl = true;
    }
    if !*has_html_tpl && looks_like_html_template(text) {
        *has_html_tpl = true;
    }
    if !*has_bash_tpl && looks_like_bash_text(text) {
        *has_bash_tpl = true;
    }
    if !*has_url_arg && looks_like_url_text(text) {
        *has_url_arg = true;
    }
}

fn looks_like_sql_text(s: &str) -> bool {
    let upper = s.to_ascii_uppercase();
    (upper.contains("SELECT ") && upper.contains(" FROM "))
        || upper.contains("INSERT INTO ")
        || (upper.contains("UPDATE ") && upper.contains(" SET "))
        || upper.contains("DELETE FROM ")
}

fn looks_like_html_template(tpl: &str) -> bool {
    let lower = tpl.to_ascii_lowercase();
    const HTML_MARKERS: &[&str] = &[
        "<html",
        "<body",
        "<div",
        "<span",
        "<p>",
        "<p ",
        "<h1",
        "<h2",
        "<h3",
        "<h4",
        "<a ",
        "<img",
        "<script",
        "<iframe",
        "<form",
        "<input",
        "<table",
        "<ul",
        "<li",
        "<section",
        "<title",
        "<pre",
        "<strong",
        "<!doctype",
    ];
    HTML_MARKERS.iter().any(|m| lower.contains(m))
}

fn looks_like_bash_text(s: &str) -> bool {
    let lower = s.to_ascii_lowercase();
    lower.contains("; ")
        || lower.contains("&&")
        || lower.contains("| ")
        || lower.contains("sh -c")
        || lower.contains("bash -c")
        || lower.contains("rm -")
        || lower.contains("grep ")
        || lower.contains("curl ")
        || lower.contains("wget ")
}

fn looks_like_url_text(s: &str) -> bool {
    let lower = s.to_ascii_lowercase();
    lower.contains("http://") || lower.contains("https://")
}

fn looks_like_url_ctor(rhs: &str) -> bool {
    let trimmed = rhs.trim();
    trimmed.starts_with("URL(")
        || trimmed.starts_with("new URL(")
        || trimmed.starts_with("Url::parse(")
        || trimmed.starts_with("url.Parse(")
        || trimmed.starts_with("URI.parse(")
        || trimmed.starts_with("Uri.parse(")
}

fn detect_in_condition(call: &CallSite, lines: &[&str]) -> bool {
    let line_idx = call.span.start_line.saturating_sub(1) as usize;
    let Some(&line) = lines.get(line_idx) else {
        return false;
    };
    let col_idx = call.span.start_col.saturating_sub(1).min(line.len() as u32) as usize;
    let prefix = if line.is_char_boundary(col_idx) {
        line[..col_idx].trim()
    } else {
        line.trim()
    };

    if prefix.starts_with("if ")
        || prefix.starts_with("if(")
        || prefix.starts_with("elif ")
        || prefix.starts_with("elif(")
        || prefix.starts_with("else if ")
        || prefix.starts_with("else if(")
        || prefix.starts_with("while ")
        || prefix.starts_with("while(")
        || prefix.starts_with("guard ")
        || prefix.starts_with("unless ")
        || prefix.starts_with("assert ")
        || prefix.starts_with("assert(")
        || prefix.starts_with("return !")
    {
        return true;
    }

    if prefix.contains(" if ")
        || prefix.contains(" if(")
        || prefix.contains(" elif ")
        || prefix.contains(" while ")
        || prefix.contains(" while(")
        || prefix.contains(" guard ")
        || prefix.contains(" unless ")
        || prefix.ends_with("&&")
        || prefix.ends_with("||")
        || prefix.ends_with("&& !")
        || prefix.ends_with("|| !")
        || prefix.ends_with(" and")
        || prefix.ends_with(" or")
        || prefix.ends_with(" and not")
        || prefix.ends_with(" or not")
    {
        return true;
    }

    let end_col = call.span.end_col.saturating_sub(1).min(line.len() as u32) as usize;
    if call.span.end_line == call.span.start_line && line.is_char_boundary(end_col) {
        let suffix = line[end_col..].trim_start();
        if suffix.starts_with("? ") || suffix.starts_with("&&") || suffix.starts_with("||") {
            return true;
        }
    }

    false
}

fn is_nested_call_on_same_line(call: &CallSite, all_calls: &[CallSite]) -> bool {
    all_calls.iter().any(|other| {
        other.id != call.id
            && other.span.start_line == call.span.start_line
            && other.span.start_byte <= call.span.start_byte
            && other.span.end_byte >= call.span.end_byte
            && (other.span.start_byte < call.span.start_byte
                || other.span.end_byte > call.span.end_byte)
    })
}

fn extract_maple_label(start_line_1based: u32, lines: &[&str]) -> Option<&'static str> {
    let idx = start_line_1based.checked_sub(1)? as usize;
    if let Some(&line) = lines.get(idx)
        && let Some(lbl) = parse_maple_label_from_line(line)
    {
        return Some(lbl);
    }
    if idx > 0
        && let Some(&prev) = lines.get(idx - 1)
    {
        let trimmed = prev.trim();
        if (trimmed.starts_with('#') || trimmed.starts_with("//") || trimmed.starts_with("/*"))
            && let Some(lbl) = parse_maple_label_from_line(trimmed)
        {
            return Some(lbl);
        }
    }
    None
}

fn parse_maple_label_from_line(line: &str) -> Option<&'static str> {
    let pos = line.find("MAPLE_LABEL:")?;
    let rest = line[pos + "MAPLE_LABEL:".len()..].trim_start();
    let token: String = rest
        .chars()
        .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
        .collect();
    VALID_LABELS.iter().copied().find(|&valid| valid == token)
}

// -----------------------------------------------------------------------------
// Lightweight Local Receiver-Type Inference
// -----------------------------------------------------------------------------

fn clean_var_name(raw: &str) -> String {
    let s = raw
        .trim()
        .trim_start_matches('$')
        .trim_start_matches("self.")
        .trim_start_matches("this.")
        .trim_start_matches("$this->");
    s.chars()
        .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
        .collect()
}

fn extract_receiver_var(recv: &str) -> String {
    let trimmed = recv.trim();
    if trimmed.contains('.') || trimmed.contains("->") || trimmed.contains("::") {
        let stripped = trimmed
            .strip_prefix("self.")
            .or_else(|| trimmed.strip_prefix("this."))
            .or_else(|| trimmed.strip_prefix("$this->"));
        if let Some(rest) = stripped
            && !rest.contains('.')
            && !rest.contains("->")
            && !rest.contains("::")
        {
            return clean_var_name(rest);
        }
        return String::new();
    }
    clean_var_name(trimmed)
}

fn clean_type_name(raw: &str) -> Option<String> {
    let mut s = raw.trim();
    for prefix in [
        "const ",
        "final ",
        "mut ",
        "var ",
        "let ",
        "ref ",
        "out ",
        "in ",
        "struct ",
        "unsigned ",
        "signed ",
    ] {
        while let Some(rest) = s.strip_prefix(prefix) {
            s = rest.trim_start();
        }
    }
    s = s
        .trim_start_matches('&')
        .trim_start_matches("mut ")
        .trim_start_matches('*')
        .trim_start_matches('?');

    if let Some(lt) = s.find('<') {
        s = &s[..lt];
    }
    if let Some(lb) = s.find('[') {
        s = &s[..lb];
    }
    s = s.trim_end_matches(['?', '!', '*', '&', ',']).trim();

    let leaf = s
        .rsplit(['.', ':', '\\'])
        .next()
        .unwrap_or(s)
        .trim_start_matches('*');
    if leaf.len() >= 2
        && leaf.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
        && leaf.chars().next().is_some_and(|c| c.is_ascii_alphabetic())
    {
        Some(leaf.to_string())
    } else {
        None
    }
}

fn parse_param_type(lang: &str, raw_param: &str) -> Option<(String, String)> {
    let param = raw_param.split('=').next()?.trim();
    if param.is_empty() {
        return None;
    }

    if let Some((lhs, rhs)) = param.split_once(':') {
        let name = lhs.split_whitespace().last().map(clean_var_name)?;
        let ty = clean_type_name(rhs)?;
        if !name.is_empty() {
            return Some((name, ty));
        }
    }

    let parts: Vec<&str> = param.split_whitespace().collect();
    if parts.len() >= 2 {
        if lang == "go" {
            let name = clean_var_name(parts[0]);
            let ty = clean_type_name(parts[parts.len() - 1])?;
            if !name.is_empty() {
                return Some((name, ty));
            }
        } else {
            let name = clean_var_name(parts[parts.len() - 1].trim_start_matches('*'));
            let ty = clean_type_name(parts[parts.len() - 2])?;
            if !name.is_empty() {
                return Some((name, ty));
            }
        }
    }

    None
}

fn infer_type_from_binding(lang: &str, b: &Binding, lines: &[&str]) -> Option<String> {
    let rhs = b.rhs_text.trim();
    if let Some(after_new) = rhs.strip_prefix("new ") {
        let head = after_new.split(['(', '<', '{', ' ']).next()?;
        if let Some(ty) = clean_type_name(head) {
            return Some(ty);
        }
    }

    if let Some((before_paren, _)) = rhs.split_once('(') {
        let head = before_paren.trim();
        let leaf = head.rsplit(['.', ':', '\\', '>']).next().unwrap_or(head);
        if leaf.chars().next().is_some_and(|c| c.is_ascii_uppercase())
            && let Some(ty) = clean_type_name(leaf)
        {
            return Some(ty);
        }
        if let Some(ty) = known_factory_return_type(leaf) {
            return Some(ty.to_string());
        }
    }

    let line_idx = b.span.start_line.checked_sub(1)? as usize;
    let line = lines.get(line_idx)?.trim();
    if let Some((lhs, _)) = line.split_once('=') {
        let lhs = lhs.trim();
        if let Some((_, ty_part)) = lhs.split_once(':') {
            return clean_type_name(ty_part);
        }
        if !matches!(lang, "python" | "ruby" | "javascript" | "php" | "php_only") {
            let parts: Vec<&str> = lhs.split_whitespace().collect();
            if parts.len() >= 2 {
                let candidate = parts[parts.len() - 2];
                if !matches!(
                    candidate,
                    "let" | "var" | "val" | "const" | "mut" | "final" | "auto"
                ) {
                    return clean_type_name(candidate);
                }
            }
        }
    }

    None
}

fn known_factory_return_type(method: &str) -> Option<&'static str> {
    match method {
        "cursor" => Some("Cursor"),
        "prepareStatement" | "prepare" | "Prepare" => Some("PreparedStatement"),
        "createStatement" => Some("Statement"),
        "StrictPolicy" | "UGCPolicy" => Some("Policy"),
        "newDocumentBuilder" => Some("DocumentBuilder"),
        "newXPath" => Some("XPath"),
        "newSAXParser" => Some("SAXParser"),
        "createEntityManager" => Some("EntityManager"),
        "openConnection" => Some("HttpURLConnection"),
        "session" | "Session" => Some("Session"),
        "client" | "Client" => Some("Client"),
        _ => None,
    }
}

fn push_json_str(out: &mut String, s: &str) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\x08' => out.push_str("\\b"),
            '\x0c' => out.push_str("\\f"),
            c if (c as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
}
