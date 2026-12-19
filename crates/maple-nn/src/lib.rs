mod engine;
mod ffi;
mod format;
mod tokenizer;

#[cfg(test)]
mod tests;

pub use engine::{ClassificationResult, MapleNnModel, NnScratch};
pub use format::{
    FORMAT_VERSION, HEADER_BYTES, LayerWeights, MAGIC, ModelConfig, ModelWeights, NnError,
    ParsedModel, Q8_BLOCK_BYTES, Q8_BLOCK_ELEMS, QUANT_Q8_0_F32, TokenizerBlob, parse_maplenn1,
    q8_matrix_bytes, quantize_q8_0, write_maplenn1,
};
pub use tokenizer::{BpeTokenizer, build_gpt2_byte_to_unicode};

/// Maps a Maple rule ID (e.g. `maple/path-traversal`, `maple/buffer-overflow`)
/// into the canonical claim family used by the contrastive AST/SAST verifier.
pub fn rule_id_to_claim(rule_id: &str) -> &'static str {
    let r = rule_id.to_ascii_lowercase();
    if r.contains("sqli") || r.contains("sql") {
        return "sqli";
    }
    if r.contains("xss") || r.contains("html") {
        return "xss";
    }
    if r.contains("path-traversal") || r.contains("path_traversal") || r.contains("zip-slip") {
        return "path_traversal";
    }
    if r.contains("cmdi")
        || r.contains("command")
        || r.contains("argument-injection")
        || r.contains("code-injection")
        || r.contains("eval")
    {
        return "cmdi_code_exec";
    }
    if r.contains("buffer-overflow")
        || r.contains("oob-")
        || r.contains("stack-")
        || r.contains("heap-")
        || r.contains("nul-term")
    {
        return "memory_bounds";
    }
    if r.contains("null-deref") || r.contains("null_deref") {
        return "null_deref";
    }
    if r.contains("use-after-free")
        || r.contains("double-free")
        || r.contains("invalid-free")
        || r.contains("memory-leak")
        || r.contains("resource-leak")
    {
        return "memory_lifecycle";
    }
    if r.contains("unchecked-return") || r.contains("unchecked_return") {
        return "unchecked_return";
    }
    if r.contains("int-overflow")
        || r.contains("div-by-zero")
        || r.contains("uninitialized")
        || r.contains("wrong-return-check")
        || r.contains("format-string")
        || r.contains("type-confusion")
        || r.contains("assertion")
    {
        return "numeric_state";
    }
    if r.contains("deser")
        || r.contains("xxe")
        || r.contains("ssrf")
        || r.contains("redirect")
        || r.contains("ldap")
        || r.contains("xpath")
        || r.contains("ssti")
        || r.contains("prototype")
        || r.contains("header-injection")
        || r.contains("log-injection")
    {
        return "deser_xxe_ssrf";
    }
    if r.contains("race")
        || r.contains("lock")
        || r.contains("toctou")
        || r.contains("recursion")
        || r.contains("exhaustion")
        || r.contains("redos")
        || r.contains("uncontrolled-alloc")
    {
        return "resource_conc";
    }
    "crypto_auth"
}

#[derive(Clone, Copy)]
struct AstCounts {
    lines: usize,
    branches: usize,
    loops: usize,
    calls: usize,
    guards: usize,
    interp: usize,
    mem: usize,
}

fn count_ast_stats(src: &str) -> AstCounts {
    let lines = if src.is_empty() {
        1
    } else {
        src.bytes().filter(|&b| b == b'\n').count() + 1
    };
    let mut branches = 0usize;
    let mut loops = 0usize;
    let mut calls = 0usize;
    let mut guards = 0usize;
    let mut interp = 0usize;
    let mut mem = 0usize;

    let bytes = src.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        let b = bytes[i];
        if b.is_ascii_alphabetic() || b == b'_' {
            let start = i;
            i += 1;
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            let word = &src[start..i];
            match word {
                "if" | "else" | "switch" | "case" | "match" | "try" | "catch" | "except" => {
                    branches += 1;
                }
                "for" | "while" | "loop" | "do" => loops += 1,
                "sizeof" | "length" => guards += 1,
                "malloc" | "calloc" | "realloc" | "free" | "new" | "delete" | "strcpy"
                | "strncpy" | "memcpy" | "sprintf" | "snprintf" | "gets" | "fgets" | "scanf" => {
                    mem += 1;
                }
                _ => {}
            }
            let mut j = i;
            while j < bytes.len() && bytes[j].is_ascii_whitespace() {
                j += 1;
            }
            if j < bytes.len() && bytes[j] == b'(' {
                calls += 1;
                if matches!(word, "len" | "isinstance") {
                    guards += 1;
                }
            }
            if word == "f" && i < bytes.len() && matches!(bytes[i], b'"' | b'\'') {
                interp += 1;
            }
            continue;
        }
        if b == b'$' && i + 1 < bytes.len() && bytes[i + 1] == b'{' {
            interp += 1;
            i += 2;
            continue;
        }
        if b == b'%' && i + 1 < bytes.len() && matches!(bytes[i + 1], b's' | b'd' | b'x') {
            interp += 1;
            i += 2;
            continue;
        }
        if (b == b'=' || b == b'!') && i + 1 < bytes.len() && bytes[i + 1] == b'=' {
            let mut j = i + 2;
            while j < bytes.len() && bytes[j].is_ascii_whitespace() {
                j += 1;
            }
            let tail = &src[j..];
            if tail.starts_with("NULL")
                || tail.starts_with("null")
                || tail.starts_with("None")
                || tail.starts_with("nullptr")
                || (b == b'=' && (tail.starts_with('0') || tail.starts_with("-1")))
            {
                guards += 1;
            }
            i += 2;
            continue;
        }
        i += 1;
    }

    AstCounts {
        lines,
        branches,
        loops,
        calls,
        guards,
        interp,
        mem,
    }
}

fn format_prefixed_ast_input(prefix: &str, language: &str, code: &str) -> String {
    let src = code.trim();
    let c = count_ast_stats(src);
    let lang = language.to_ascii_lowercase();
    format!(
        "{prefix} [LANG:{lang}] [AST lines={} branches={} loops={} calls={} guards={} interp={} mem={}]\n{src}",
        c.lines, c.branches, c.loops, c.calls, c.guards, c.interp, c.mem
    )
}

/// Formats a candidate finding context into a deterministic Claim + AST/CFG-annotated
/// UniXcoder/RoBERTa prompt matching the Colab v2 contrastive training pipeline byte-for-byte.
///
/// A leading `">>> "` focus marker on any line only contains `'>'` and `' '`, so it passes
/// through unchanged in the body without altering `n_lines` or any AST/CFG counter.
pub fn format_ast_sast_input(language: &str, rule_id: &str, code: &str) -> String {
    let claim = rule_id_to_claim(rule_id);
    format_prefixed_ast_input(&format!("[CLAIM:{claim}]"), language, code)
}

/// Formats a source file or slice for 12-class AST vulnerability discovery matching the
/// Colab trainer prompt format byte-for-byte.
pub fn format_discover_ast_input(language: &str, code: &str) -> String {
    format_prefixed_ast_input("[DISCOVER]", language, code)
}

/// Inserts `">>> "` before `focus_line_1based` (if present and in range) and delegates
/// to [`format_ast_sast_input`].
pub fn format_focused_ast_input(
    language: &str,
    rule_id: &str,
    code: &str,
    focus_line_1based: Option<usize>,
) -> String {
    let Some(target_line) = focus_line_1based.filter(|&line| line > 0) else {
        return format_ast_sast_input(language, rule_id, code);
    };
    let mut focused = String::with_capacity(code.len() + 4);
    for (idx, line) in code.split_inclusive('\n').enumerate() {
        if idx + 1 == target_line {
            focused.push_str(">>> ");
        }
        focused.push_str(line);
    }
    format_ast_sast_input(language, rule_id, &focused)
}
