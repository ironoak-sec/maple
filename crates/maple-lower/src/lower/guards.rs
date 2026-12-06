//! Control-flow guard & validator extraction, base-path confinement proofs, and char-escape loop analysis.

use super::*;

/// Extracts the allowed [`MapleCharSet128`] proven by a C `<ctype.h>` char-class validation loop
/// (e.g. `for (int i = 0; s[i]; i++) { if (!isalpha(s[i]) && !isdigit(s[i])) return 0; }`).
/// Returns `(target_string_ident, allowed_charset)` when the loop rejects any char outside the set.
pub(super) fn extract_c_char_validation_loop_ident(
    body_node: NodeRef<'_, '_>,
) -> Option<(String, MapleCharSet128)> {
    // Walk top-level statements inside loop body looking for an early-exit `if (cond) { return/exit; }`
    let mut stack = vec![body_node];
    while let Some(cur) = stack.pop() {
        if is_if_node(cur) {
            let kids: Vec<_> = cur
                .children()
                .filter(|c| !node_text(*c).trim().is_empty())
                .collect();
            let mut cond_opt = None;
            let mut then_opt = None;
            for ch in &kids {
                let t = node_text(*ch).trim();
                if matches!(t, "if" | "(" | ")") {
                    continue;
                }
                if cond_opt.is_none() {
                    cond_opt = Some(*ch);
                } else if then_opt.is_none() {
                    then_opt = Some(*ch);
                    break;
                }
            }
            if let (Some(cond_n), Some(then_n)) = (cond_opt, then_opt) {
                let then_txt = node_text(then_n);
                let is_early_exit = then_txt.contains("return")
                    || then_txt.contains("exit(")
                    || then_txt.contains("abort(");
                if is_early_exit && let Some(res) = parse_c_ctype_reject_cond(node_text(cond_n)) {
                    return Some(res);
                }
            }
            continue;
        }
        push_children_rev(&mut stack, cur);
    }
    None
}

/// Parses a C rejection condition like `!isalpha(s[i]) && !isdigit(s[i]) && s[i] != '_'`
/// into `(base_str_var_name, allowed_charset)`.
fn parse_c_ctype_reject_cond(cond_text: &str) -> Option<(String, MapleCharSet128)> {
    let mut s = cond_text.trim();
    while s.starts_with('(') && s.ends_with(')') {
        s = s[1..s.len() - 1].trim();
    }
    if s.contains("||") {
        // Disjunction in a reject condition does NOT prove all clauses simultaneously hold.
        return None;
    }
    let mut target_ident: Option<String> = None;
    let mut allowed = MapleCharSet128::EMPTY;
    let mut clauses = 0usize;

    for raw_clause in s.split("&&") {
        let mut cl = raw_clause.trim();
        while cl.starts_with('(') && cl.ends_with(')') {
            cl = cl[1..cl.len() - 1].trim();
        }
        if cl.is_empty() {
            return None;
        }
        // Form 1: `!isalpha((unsigned char)s[i])` / `!isalnum(s[i])` / `!isdigit(*p)`
        if let Some(after_bang) = cl.strip_prefix('!') {
            let call = after_bang.trim();
            let lp = call.find('(')?;
            let rp = call.rfind(')')?;
            if rp <= lp {
                return None;
            }
            let fname = call[..lp].trim();
            let cs = match fname {
                "isalpha" => MapleCharSet128::alpha(),
                "isdigit" => MapleCharSet128::digits(),
                "isalnum" => MapleCharSet128::alnum(),
                "isxdigit" => MapleCharSet128::hex(),
                "islower" => MapleCharSet128::from_range(b'a', b'z'),
                "isupper" => MapleCharSet128::from_range(b'A', b'Z'),
                "isspace" => MapleCharSet128::whitespace(),
                _ => return None,
            };
            let arg = call[lp + 1..rp].trim();
            let base = extract_c_indexed_str_ident(arg)?;
            if let Some(ref prev) = target_ident {
                if prev != &base {
                    return None;
                }
            } else {
                target_ident = Some(base);
            }
            allowed = allowed.union(cs);
            clauses += 1;
            continue;
        }
        // Form 2: `s[i] != '_'` / `s[i] != '-'`
        if let Some((lhs, rhs)) = cl.split_once("!=") {
            let lhs = lhs.trim();
            let rhs = rhs.trim();
            let (var_part, lit_part) = if rhs.starts_with('\'') && rhs.ends_with('\'') {
                (lhs, rhs)
            } else if lhs.starts_with('\'') && lhs.ends_with('\'') {
                (rhs, lhs)
            } else {
                return None;
            };
            let base = extract_c_indexed_str_ident(var_part)?;
            let ch_bytes = charset::unescape_literal_bytes(&unquote_string(lit_part));
            if ch_bytes.len() != 1 || ch_bytes[0] >= 128 {
                return None;
            }
            if let Some(ref prev) = target_ident {
                if prev != &base {
                    return None;
                }
            } else {
                target_ident = Some(base);
            }
            allowed = allowed.with_byte(ch_bytes[0]);
            clauses += 1;
            continue;
        }
        return None;
    }

    if clauses > 0 && !allowed.is_empty() {
        Some((target_ident?, allowed))
    } else {
        None
    }
}

/// Extracts the base string identifier from a C char expression like `s[i]`, `(unsigned char)s[i]`,
/// `*p`, or `c`.
fn extract_c_indexed_str_ident(raw: &str) -> Option<String> {
    let mut s = raw.trim();
    // Strip leading C cast `(unsigned char)` / `(int)`
    while s.starts_with('(') {
        if let Some(rp) = s.find(')') {
            let inner = s[1..rp].trim();
            if inner.contains("char") || inner.contains("int") || inner.contains("unsigned") {
                s = s[rp + 1..].trim();
                continue;
            }
        }
        break;
    }
    s = s.trim_start_matches('*').trim();
    if let Some(lb) = s.find('[') {
        let base = s[..lb].trim();
        if is_simple_ident(base) {
            return Some(base.to_string());
        }
    }
    if is_simple_ident(s) {
        return Some(s.to_string());
    }
    None
}

/// Checks if a C validator function `int is_valid(const char *s)` validates `param_name` via a
/// `<ctype.h>` loop returning `0`/`false` on failure and `1`/`true` on success.
pub(super) fn extract_c_validator_fn_charset(
    body: NodeRef<'_, '_>,
    param_name: &str,
) -> Option<MapleCharSet128> {
    let mut stack = vec![body];
    while let Some(cur) = stack.pop() {
        if is_loop_node(cur) {
            if let Some((target, cs)) = extract_c_char_validation_loop_ident(cur)
                && target == param_name
            {
                let body_txt = node_text(body);
                if (body_txt.contains("return 1") || body_txt.contains("return true"))
                    && (body_txt.contains("return 0") || body_txt.contains("return false"))
                {
                    return Some(cs);
                }
            }
            continue;
        }
        push_children_rev(&mut stack, cur);
    }
    None
}

// -----------------------------------------------------------------------------
// Guard Predicate Extraction (`OP_GUARD_SANITIZE` + `OP_CHARSET_GUARD` + `OP_TYPESTATE`)
// -----------------------------------------------------------------------------

pub(super) fn extract_guard_sanitizers(
    fb: &mut FnBuilder<'_>,
    cond: NodeRef<'_, '_>,
) -> Vec<GuardSpec> {
    let mut out = Vec::new();
    extract_guard_sanitizers_rec(fb, cond, false, &mut out, 0);
    if fb.language == "python" {
        try_extract_python_plain_string_literal_guard(fb, cond, &mut out);
    }
    out
}

fn extract_python_quote_char(raw: &str) -> Option<char> {
    let s = raw.trim();
    if matches!(
        s,
        "\"'\"" | "'\\''" | "\"\\'\"" | "'''\\''''" | "\"\"\"'\"\"\""
    ) {
        return Some('\'');
    }
    if matches!(
        s,
        "'\"'" | "\"\\\"\"" | "'\\\"'" | "\"\"\"\\\"\"\"\"" | "'''\"'''"
    ) {
        return Some('"');
    }
    None
}

/// Recognizes the defensive Python plain-string-literal guard enforcing that `x` is strictly
/// delimited by matching quotes `q` (`'` or `"`) with no interior `q` characters:
///   `if not x.startswith(q) or not x.endswith(q) or q in x[1:-1]: return / raise`
/// (and the conjunctive / outer-negated equivalents).
/// Emits `GuardSpec` clearing `HAZ_CODEI` on the validated branch (`on_true = false` for early-exit
/// disjunctions, so `OP_GUARD_SANITIZE(HAZ_CODEI)` holds on the fallthrough path when the body exits).
fn try_extract_python_plain_string_literal_guard(
    fb: &mut FnBuilder<'_>,
    mut cond: NodeRef<'_, '_>,
    out: &mut Vec<GuardSpec>,
) {
    fn unwrap_with_neg<'t, 'g>(mut n: NodeRef<'t, 'g>, mut neg: bool) -> (NodeRef<'t, 'g>, bool) {
        for _ in 0..32 {
            let kids: Vec<_> = n
                .children()
                .filter(|c| !node_text(*c).trim().is_empty())
                .collect();
            if kids.len() == 1 {
                n = kids[0];
                continue;
            }
            if kids.len() == 3
                && node_text(kids[0]).trim() == "("
                && node_text(kids[2]).trim() == ")"
            {
                n = kids[1];
                continue;
            }
            if kids.len() == 2 && node_text(kids[0]).trim() == "not" {
                neg = !neg;
                n = kids[1];
                continue;
            }
            break;
        }
        (n, neg)
    }

    let mut outer_negated = false;
    (cond, outer_negated) = unwrap_with_neg(cond, outer_negated);

    let top_kids: Vec<_> = cond
        .children()
        .filter(|c| !node_text(*c).trim().is_empty())
        .collect();
    if top_kids.len() != 3 {
        return;
    }
    let top_op = node_text(top_kids[1]).trim();
    if !matches!(top_op, "or" | "and") {
        return;
    }
    let is_and = top_op == "and";

    fn flatten_bool_op<'t, 'g>(
        mut node: NodeRef<'t, 'g>,
        op_tok: &str,
        out: &mut Vec<NodeRef<'t, 'g>>,
        depth: u32,
    ) {
        if depth > 32 {
            return;
        }
        for _ in 0..32 {
            let kids: Vec<_> = node
                .children()
                .filter(|c| !node_text(*c).trim().is_empty())
                .collect();
            if kids.len() == 1 {
                node = kids[0];
                continue;
            }
            if kids.len() == 3
                && node_text(kids[0]).trim() == "("
                && node_text(kids[2]).trim() == ")"
            {
                node = kids[1];
                continue;
            }
            break;
        }
        let kids: Vec<_> = node
            .children()
            .filter(|c| !node_text(*c).trim().is_empty())
            .collect();
        if kids.len() == 3 && node_text(kids[1]).trim() == op_tok {
            flatten_bool_op(kids[0], op_tok, out, depth + 1);
            flatten_bool_op(kids[2], op_tok, out, depth + 1);
        } else {
            out.push(node);
        }
    }

    let mut clauses = Vec::new();
    flatten_bool_op(cond, top_op, &mut clauses, 0);
    if clauses.len() < 3 {
        return;
    }

    // Map `(var_id, quote_char)` -> `(bitmask, optional_parent_var)`:
    // bit 0 = startswith(q), bit 1 = endswith(q), bit 2 = q in x[1:-1]
    let mut tracker: HashMap<(u16, char), (u8, Option<u16>)> = HashMap::new();

    for clause in clauses {
        let (inner, clause_neg) = unwrap_with_neg(clause, false);

        // Pattern A: `x.startswith(q)` / `x.endswith(q)`
        if let Some(parts) = decompose_call(inner) {
            let (recv_opt, method) = split_callee(&parts.callee_raw);
            if matches!(method.as_str(), "startswith" | "endswith")
                && parts.args.len() == 1
                && let Some(q) = extract_python_quote_char(node_text(parts.args[0]))
                && clause_neg == !is_and
            {
                let target_opt = parts
                    .receiver_node
                    .and_then(|rn| resolve_guarded_target(fb, rn))
                    .or_else(|| {
                        let r = recv_opt?;
                        let norm = normalize_var_name(fb.language, r.trim());
                        fb.var_ids.get(&norm).map(|&vid| (vid, None, false))
                    });
                if let Some((vid, pvar, _)) = target_opt {
                    let bit = if method == "startswith" { 0b001 } else { 0b010 };
                    let entry = tracker.entry((vid, q)).or_insert((0, pvar));
                    entry.0 |= bit;
                    if entry.1.is_none() {
                        entry.1 = pvar;
                    }
                    continue;
                }
            }
        }

        // Pattern B: `q in x[1:-1]` / `q not in x[1:-1]`
        let ckids: Vec<_> = inner
            .children()
            .filter(|c| !node_text(*c).trim().is_empty())
            .collect();
        let mem_parts: Option<(NodeRef<'_, '_>, NodeRef<'_, '_>, bool)> =
            if ckids.len() == 3 && node_text(ckids[1]).trim() == "in" {
                Some((ckids[0], ckids[2], clause_neg))
            } else if ckids.len() == 4
                && node_text(ckids[1]).trim() == "not"
                && node_text(ckids[2]).trim() == "in"
            {
                Some((ckids[0], ckids[3], !clause_neg))
            } else {
                None
            };
        if let Some((lhs, mut rhs, in_neg)) = mem_parts
            && in_neg == is_and
            && let Some(q) = extract_python_quote_char(node_text(lhs))
        {
            for _ in 0..32 {
                let rkids: Vec<_> = rhs
                    .children()
                    .filter(|c| !node_text(*c).trim().is_empty())
                    .collect();
                if rkids.len() == 1 {
                    rhs = rkids[0];
                    continue;
                }
                if rkids.len() == 3
                    && node_text(rkids[0]).trim() == "("
                    && node_text(rkids[2]).trim() == ")"
                {
                    rhs = rkids[1];
                    continue;
                }
                break;
            }
            let rkids: Vec<_> = rhs
                .children()
                .filter(|c| !node_text(*c).trim().is_empty())
                .collect();
            if rkids.len() == 4
                && node_text(rkids[1]).trim() == "["
                && node_text(rkids[3]).trim() == "]"
            {
                let slice_compact: String = node_text(rkids[2])
                    .chars()
                    .filter(|c| !c.is_whitespace())
                    .collect();
                if slice_compact == "1:-1"
                    && let Some((vid, pvar, _)) = resolve_guarded_target(fb, rkids[0])
                {
                    let entry = tracker.entry((vid, q)).or_insert((0, pvar));
                    entry.0 |= 0b100;
                    if entry.1.is_none() {
                        entry.1 = pvar;
                    }
                }
            }
        }
    }

    let on_true = is_and != outer_negated;
    for ((vid, _q), (bits, pvar)) in tracker {
        if bits == 0b111 {
            out.push(GuardSpec {
                var_id: vid,
                parent_var: pvar,
                clear_mask: HAZ_CODEI,
                charset_mask: None,
                clear_typestate: 0,
                remerge_base_var: None,
                bash_http_scheme_checked: false,
                trailing_only_nl: false,
                on_true,
            });
        }
    }
}

/// Resolves a guarded target expression (`x`, `u.netloc`, `u.Hostname()`, `urlparse(bar).netloc`,
/// `str(p)`, `String(data)`, `parsed.hostname or ''`, `host ?? ""`, Bash `"$x"`) into
/// `(target_var_id, optional_root_parent_var, is_url_component)`.
pub(super) fn resolve_guarded_target(
    fb: &mut FnBuilder<'_>,
    mut expr: NodeRef<'_, '_>,
) -> Option<(u16, Option<u16>, bool)> {
    // Iteratively unwrap single-child wrappers and parentheses
    for _ in 0..64 {
        let kids: Vec<_> = expr
            .children()
            .filter(|c| !node_text(*c).trim().is_empty())
            .collect();
        if kids.len() == 1 {
            expr = kids[0];
            continue;
        }
        if kids.len() == 3 && node_text(kids[0]).trim() == "(" && node_text(kids[2]).trim() == ")" {
            expr = kids[1];
            continue;
        }
        // Unwrap condition-embedded assignment expressions (`(ln = listNext(&li))`,
        // `(p = malloc(n))`, Python walrus `(x := expr)`) to their assigned LHS target!
        if matches!(
            expr.kind(),
            "assignment_expression"
                | "statement_assignment_expression"
                | "parenthesized_assignment_expression"
                | "assigned_operand"
                | "s_assign"
                | "named_expression"
                | "stmt_named_expr"
        ) && kids.len() == 3
            && matches!(node_text(kids[1]).trim(), "=" | ":=")
        {
            expr = kids[0];
            continue;
        }
        // Unwrap empty-string fallback expressions ONLY (`parsed.hostname or ''`, `host ?? ""`,
        // `host || ""`, PHP elvis `parse_url($data, PHP_URL_HOST) ?: ''`) and null-guard ternary
        // (`parsed.getHost() == null ? "" : parsed.getHost()`).
        // SOUNDNESS (Red-Team 3): ONLY unwrap when the fallback constant is literally `""`
        // (NEVER `|| "api.example.com"`, NEVER `isAdmin ? "safe" : cmd`, NEVER `cond ? u1.host : u2.host`)!
        let is_empty_string_lit =
            |raw: &str| is_quoted_string_literal_text(raw) && unquote_string(raw).is_empty();
        if kids.len() == 3
            && matches!(node_text(kids[1]).trim(), "or" | "??" | "||" | "?:")
            && is_empty_string_lit(node_text(kids[2]).trim())
        {
            expr = kids[0];
            continue;
        }
        if kids.len() == 5 && node_text(kids[1]).trim() == "?" && node_text(kids[3]).trim() == ":" {
            let t_txt = node_text(kids[2]).trim();
            let f_txt = node_text(kids[4]).trim();
            if is_empty_string_lit(t_txt) && !is_const_literal_text(f_txt) {
                expr = kids[4];
                continue;
            }
            if is_empty_string_lit(f_txt) && !is_const_literal_text(t_txt) {
                expr = kids[2];
                continue;
            }
        }
        // Unwrap PHP / C / Java / C# 4-child cast expressions: `(string)$data`, `(int)$x`, `(String)v`
        if kids.len() == 4 && node_text(kids[0]).trim() == "(" && node_text(kids[2]).trim() == ")" {
            expr = kids[3];
            continue;
        }
        // Unwrap TS / Rust / C# / Kotlin / Swift `expr as Type` / `expr satisfies Type`
        if kids.len() == 3
            && matches!(node_text(kids[1]).trim(), "as" | "satisfies")
            && !matches!(
                expr.kind(),
                "import_specifier"
                    | "export_specifier"
                    | "aliased_import"
                    | "with_item"
                    | "except_clause"
                    | "import_as_name"
            )
        {
            expr = kids[0];
            continue;
        }
        // Unwrap PHP / C / Java / JS type-cast expressions: `(string)$data`, `(int)$x`, `data as string`
        if matches!(expr.kind(), "cast_expression" | "as_expression") {
            if let Some(&last) = kids.last()
                && node_text(kids[0]).trim() == "("
            {
                expr = last;
                continue;
            }
            if kids.len() >= 2 && node_text(kids[0]).trim().starts_with('(') {
                expr = *kids.last().unwrap();
                continue;
            }
        }
        // Unwrap Rust borrow `&expr` / `&mut expr`
        if fb.language == "rust"
            && !kids.is_empty()
            && node_text(kids[0]).trim() == "&"
            && let Some(&last) = kids.last()
        {
            expr = last;
            continue;
        }
        // Unwrap JS/Python/Java/Rust string/path accessor calls: `String(data)`, `str(data)`,
        // `data.toString()`, `data.trim()`, `canon.getPath()`, `data.as_str()`
        if let Some(parts) = decompose_call(expr) {
            let cl = parts.callee_raw.to_ascii_lowercase();
            let (recv_opt, m) = split_callee(&parts.callee_raw);
            let ml = m.to_ascii_lowercase();
            if matches!(cl.as_str(), "string" | "str" | "tostring") && parts.args.len() == 1 {
                expr = parts.args[0];
                continue;
            }
            if matches!(
                ml.as_str(),
                "tostring"
                    | "to_string"
                    | "to_str"
                    | "to_string_lossy"
                    | "as_str"
                    | "as_ref"
                    | "as_deref"
                    | "trim"
                    | "strip"
                    | "getpath"
                    | "getabsolutepath"
            ) && parts.args.is_empty()
            {
                if let Some(rn) = parts.receiver_node {
                    expr = rn;
                    continue;
                }
                if let Some(r) = recv_opt.as_deref()
                    && is_simple_ident(r.trim_start_matches('$'))
                {
                    let v = fb.get_or_alloc_var(r);
                    let pvar = fb
                        .root_parent_var(v)
                        .or_else(|| fb.copy_alias_parent.get(&v).copied());
                    return Some((v, pvar, fb.url_host_vars.contains(&v)));
                }
            }
        }
        break;
    }

    let t = node_text(expr).trim();
    if fb.language == "bash" {
        let stripped = t
            .strip_prefix('"')
            .and_then(|s| s.strip_suffix('"'))
            .unwrap_or(t)
            .trim();
        if let Some(rest) = stripped.strip_prefix('$') {
            let inner = rest
                .strip_prefix('{')
                .and_then(|s| s.strip_suffix('}'))
                .unwrap_or(rest);
            let name = inner
                .split([':', '-', '+', '=', '?', '/', '#', '%'])
                .next()
                .unwrap_or(inner)
                .trim();
            if is_simple_ident(name) {
                let v = fb.get_or_alloc_var(name);
                return Some((v, fb.root_parent_var(v), fb.url_derived_vars.contains(&v)));
            }
        }
    }
    if is_simple_ident(t.trim_start_matches('$')) {
        let v = fb.get_or_alloc_var(t);
        let pvar = fb
            .root_parent_var(v)
            .or_else(|| fb.copy_alias_parent.get(&v).copied());
        // Track UrlPart::Host vs UrlPart::Scheme: ONLY host/authority components (`url_host_vars`)
        // qualify to clear SSRF/Redirect on the full URL ancestor (NEVER scheme-only!).
        let is_url_host = fb.url_host_vars.contains(&v);
        return Some((v, pvar, is_url_host));
    }
    // C/C++ subscript target (`argv[1]` in `strlen(argv[1]) >= sizeof(buf)`): resolve base array var
    // ONLY for `argv[...]` (command-line argument array) — NEVER resolve single-char subscript
    // `str[i]` in `str[i] == '%'` to the entire string `str`!
    if is_c_or_cpp(fb.language)
        && let Some((obj_node, _)) = decompose_subscript(expr)
    {
        let obj_t = node_text(obj_node).trim();
        if obj_t == "argv" {
            let v = fb.get_or_alloc_var(obj_t);
            let pvar = fb.root_parent_var(v);
            let is_url_host = fb.url_host_vars.contains(&v);
            return Some((v, pvar, is_url_host));
        }
    }
    // Member access `u.netloc` / `u.hostname` / `u.host` / `u.Host` (UrlPart::Host ONLY — NEVER `.scheme`/`.protocol`!)
    if let Some((obj_txt, field_name)) = decompose_field_lhs(t) {
        let fl = field_name.to_ascii_lowercase();
        let is_url_host = matches!(fl.as_str(), "netloc" | "hostname" | "host" | "origin");
        let is_url_scheme = matches!(fl.as_str(), "scheme" | "protocol");
        let obj_v = fb.get_or_alloc_var(&obj_txt);
        if is_url_scheme {
            // Scheme-only check (`u.scheme == "https"`) MUST NOT clear SSRF/Redirect or narrow full URL `u`!
            return None;
        }
        let root_parent = fb.root_parent_var(obj_v).or(Some(obj_v));
        return Some((
            obj_v,
            root_parent,
            is_url_host || fb.url_host_vars.contains(&obj_v),
        ));
    }
    // Zero-arg URL/string accessor call: `u.Hostname()`, `str(p)`, `String(x)`,
    // `urlparse(bar).netloc`, `new URL(String(data)).hostname`, `parse_url($data, PHP_URL_HOST)`
    // (NEVER `.scheme()` / `.getProtocol()` / `PHP_URL_SCHEME`!)
    let tl = t.to_ascii_lowercase();
    if tl.contains(".hostname()")
        || tl.contains(".gethost()")
        || tl.contains(".netloc")
        || tl.contains(".hostname")
        || tl.contains(".host")
        || (tl.starts_with("parse_url(") && tl.contains("php_url_host"))
        || tl.starts_with("str(")
        || tl.starts_with("string(")
    {
        let ids = collect_identifiers_vec(expr);
        for id in ids {
            let norm = normalize_var_name(fb.language, &id);
            if let Some(&v) = fb.var_ids.get(&norm) {
                let root = fb
                    .root_parent_var(v)
                    .or_else(|| fb.copy_alias_parent.get(&v).copied());
                let is_url_host =
                    tl.contains("host") || tl.contains("netloc") || fb.url_host_vars.contains(&v);
                return Some((v, root, is_url_host));
            }
        }
    }
    None
}

/// Helper for exact C `strcmp`/`strcasecmp` and POSIX `regexec(&re, x, ...)`
/// guards. `match_on_true` indicates whether `call == 0` (match/equal) holds on the TRUE branch.
/// SOUNDNESS (Red-Team 8): NEVER include `strncmp`/`strncasecmp` (prefix-only comparison!).
fn try_extract_c_zero_return_guard(
    fb: &mut FnBuilder<'_>,
    call_node: NodeRef<'_, '_>,
    match_on_true: bool,
    guards: &mut Vec<GuardSpec>,
) -> bool {
    let unwrapped = unwrap_transparent_expr(call_node);
    let Some(parts) = decompose_call(unwrapped) else {
        return false;
    };
    let callee_lower = parts.callee_raw.to_ascii_lowercase();
    let args = parts.args;
    if matches!(callee_lower.as_str(), "strcmp" | "strcasecmp") && args.len() >= 2 {
        let a0_t = node_text(args[0]).trim();
        let a1_t = node_text(args[1]).trim();
        let (target_opt, lit_opt) = if is_quoted_string_literal_text(a1_t) {
            (resolve_guarded_target(fb, args[0]), Some(a1_t))
        } else if is_quoted_string_literal_text(a0_t) {
            (resolve_guarded_target(fb, args[1]), Some(a0_t))
        } else {
            (None, None)
        };
        if let (Some((v, pvar, _)), Some(lit_raw)) = (target_opt, lit_opt) {
            let unq = unquote_regex_literal_for_lang(fb.language, lit_raw);
            let cs = MapleCharSet128::from_bytes(unq.as_bytes());
            guards.push(GuardSpec {
                var_id: v,
                parent_var: pvar,
                clear_mask: ALL_INJECTION_HAZ,
                charset_mask: Some(cs),
                clear_typestate: 0,
                remerge_base_var: None,
                bash_http_scheme_checked: false,
                trailing_only_nl: false,
                on_true: match_on_true,
            });
            return true;
        }
    }
    if callee_lower == "strncmp" && args.len() >= 3 {
        // SOUNDNESS (Red-Team 8 / RFC 3986 §3.2):
        // `strncmp(data, prefix, n) == 0` checks ONLY the first `n` bytes — NEVER clear CMDi,
        // SQLi, Path, XSS, LDAPi, XPathi, or Open Redirect!
        // ONLY when `n` equals the exact byte length of a constant `http(s)://host[:port]/`
        // origin literal ending in `/` (authority strictly terminated by `/`), RFC 3986 §3.2
        // proves the outbound URL targets that fixed origin -> clear `HAZ_SSRF` ONLY!
        let a0_t = node_text(args[0]).trim();
        let a1_t = node_text(args[1]).trim();
        let (target_opt, lit_opt) = if is_quoted_string_literal_text(a1_t) {
            (resolve_guarded_target(fb, args[0]), Some(a1_t))
        } else if is_quoted_string_literal_text(a0_t) {
            (resolve_guarded_target(fb, args[1]), Some(a0_t))
        } else {
            (None, None)
        };
        let n_const = eval_c_const_int_expr(fb, node_text(args[2]).trim());
        if let (Some((v, pvar, _)), Some(lit_raw), Some(n_val)) = (target_opt, lit_opt, n_const) {
            let unq = unquote_string(lit_raw);
            let unesc = charset::unescape_literal_bytes(&unq);
            if n_val >= 0
                && !unesc.contains(&0)
                && (n_val as usize) == unesc.len()
                && let Ok(unesc_str) = std::str::from_utf8(&unesc)
                && is_rfc3986_origin_prefix(unesc_str)
            {
                guards.push(GuardSpec {
                    var_id: v,
                    parent_var: pvar,
                    clear_mask: HAZ_SSRF,
                    charset_mask: None,
                    clear_typestate: 0,
                    remerge_base_var: None,
                    bash_http_scheme_checked: false,
                    trailing_only_nl: false,
                    on_true: match_on_true,
                });
                return true;
            }
        }
    }
    if callee_lower == "regexec" && args.len() >= 2 {
        let re_txt = node_text(args[0]).trim();
        let re_cs = extract_out_param_var(re_txt).and_then(|name| fb.lookup_regex_charset(&name));
        if let (Some(cs), Some((v, pvar, is_url))) = (re_cs, resolve_guarded_target(fb, args[1])) {
            let mut clear_mask = charset::hazards_cleared_by_charset(cs);
            if is_url {
                clear_mask |= HAZ_SSRF | HAZ_REDIRECT;
            }
            guards.push(GuardSpec {
                var_id: v,
                parent_var: pvar,
                clear_mask,
                charset_mask: Some(cs),
                clear_typestate: 0,
                remerge_base_var: None,
                bash_http_scheme_checked: false,
                trailing_only_nl: false,
                on_true: match_on_true,
            });
            return true;
        }
    }
    false
}

/// Extracts all constant string literals from a tuple/list/set/array literal expression
/// (e.g., `("a", "b")`, `['google.com']`, `{"status", "info"}`, PHP `array("a", "b")`,
/// Kotlin `setOf("a", "b")`, Java `Set.of("a", "b")` / `List.of("a", "b")`).
pub(super) fn extract_literal_allowlist_strings(node: NodeRef<'_, '_>) -> Option<Vec<String>> {
    let raw = node_text(node).trim();
    let rl = raw.to_ascii_lowercase();
    if !(raw.starts_with('(')
        || raw.starts_with('[')
        || raw.starts_with('{')
        || rl.starts_with("set(")
        || rl.starts_with("frozenset(")
        || rl.starts_with("array(")
        || rl.starts_with("setof(")
        || rl.starts_with("listof(")
        || rl.starts_with("mutablesetof(")
        || rl.starts_with("hashsetof(")
        || rl.starts_with("set.of(")
        || rl.starts_with("list.of(")
        || rl.starts_with("arrays.aslist(")
        || rl.starts_with("java.util.set.of(")
        || rl.starts_with("java.util.list.of(")
        || rl.starts_with("new set(")
        || rl.starts_with("new hashset"))
    {
        return None;
    }
    let mut lits = Vec::new();
    let mut stack = vec![node];
    while let Some(cur) = stack.pop() {
        let k = cur.kind();
        let t = node_text(cur).trim();
        if is_string_kind(k)
            || (cur.children().next().is_none() && is_quoted_string_literal_text(t))
        {
            lits.push(unquote_string(t));
            continue;
        }
        // SOUNDNESS (Red-Team 5): REJECT any non-string literal inside the allowlist container
        // (`0`, `1`, `true`, `false`, `null`, `None`, floats) — NEVER silently skip them!
        if cur.children().next().is_none()
            && (t.bytes().next().is_some_and(|b| b.is_ascii_digit())
                || matches!(
                    t.to_ascii_lowercase().as_str(),
                    "true" | "false" | "null" | "none" | "nil" | "undefined"
                ))
        {
            return None;
        }
        if matches!(
            k,
            "number"
                | "number_literal"
                | "integer"
                | "integer_literal"
                | "decimal_integer_literal"
                | "float"
                | "float_literal"
                | "true"
                | "false"
                | "boolean_literal"
                | "null"
                | "null_literal"
                | "none"
                | "nil"
        ) {
            return None;
        }
        // Reject if container holds dynamic identifiers (except known collection constructor names)
        if is_ident_kind(k)
            && !matches!(
                t.to_ascii_lowercase().as_str(),
                "set"
                    | "frozenset"
                    | "array"
                    | "setof"
                    | "listof"
                    | "mutablesetof"
                    | "hashsetof"
                    | "list"
                    | "arrays"
                    | "of"
                    | "aslist"
                    | "java"
                    | "util"
                    | "new"
                    | "hashset"
                    | "string"
            )
        {
            return None;
        }
        push_children_rev(&mut stack, cur);
    }
    (!lits.is_empty()).then_some(lits)
}

/// Returns the canonical leaf type name (`"File"`, `"Path"`, `"PathBuf"`, `"URL"`, `"Dir"`)
/// if a parameter in a statically typed language is an exact typed directory parameter (NEVER raw
/// `String`/`str`/`CharSequence`/`Object`/`Any`, NEVER arrays/collections, NEVER HTTP-annotated).
pub(super) fn typed_dir_param_leaf_type(
    language: &str,
    param_name: &str,
    raw_ptype: &str,
) -> Option<&'static str> {
    if !matches!(
        language,
        "java" | "kotlin" | "swift" | "rust" | "csharp" | "go"
    ) {
        return None;
    }
    let t = raw_ptype.trim();
    if t.is_empty() {
        return None;
    }
    let tl = t.to_ascii_lowercase();
    if tl.contains("@requestparam")
        || tl.contains("@pathvariable")
        || tl.contains("@queryparam")
        || tl.contains("@requestbody")
        || tl.contains("@requestheader")
        || tl.contains("[fromquery")
        || tl.contains("[fromroute")
        || tl.contains("[frombody")
        || tl.contains("[fromheader")
    {
        return None;
    }
    let before_default = t.split('=').next().unwrap_or(t).trim();
    let ty_tok = if let Some((_, after_colon)) = before_default.split_once(':') {
        after_colon.trim()
    } else {
        let parts: Vec<&str> = before_default
            .split_whitespace()
            .filter(|tok| {
                !tok.starts_with('@')
                    && !tok.starts_with('[')
                    && !matches!(
                        *tok,
                        "final" | "const" | "var" | "val" | "in" | "out" | "ref" | "mut"
                    )
            })
            .collect();
        if parts.len() >= 2 {
            if parts[0] == param_name {
                parts[1]
            } else if *parts.last().unwrap() == param_name {
                parts[parts.len() - 2]
            } else {
                return None;
            }
        } else if parts.len() == 1 && parts[0] != param_name {
            parts[0]
        } else {
            return None;
        }
    };
    if ty_tok.contains(['[', ']', '<', '>', ',', '(', ')']) {
        return None;
    }
    let clean = ty_tok
        .trim_start_matches('&')
        .trim_start_matches("mut ")
        .trim_start_matches('*')
        .trim_end_matches(['?', '!'])
        .trim();
    match clean {
        "File" | "java.io.File" => Some("File"),
        "Path" | "java.nio.file.Path" | "std::path::Path" => Some("Path"),
        "PathBuf" | "std::path::PathBuf" => Some("PathBuf"),
        "URL" | "Foundation.URL" => Some("URL"),
        "Dir" => Some("Dir"),
        _ => None,
    }
}

/// Returns the canonical static path factory kind when a call invokes a static path constructor
/// (`Paths.get`, `java.nio.file.Paths.get`, `Path.of`, `java.nio.file.Path.of`, `File`,
/// `java.io.File`, `Path`, `pathlib.Path`), ensuring receiver expressions are never merged.
pub(super) fn static_path_factory_kind(
    callee_lower: &str,
    recv_str: Option<&str>,
    language: &str,
) -> Option<&'static str> {
    let pf = catalog::canonical_path_factory_callee(callee_lower)?;
    let recv_ok = match pf {
        "paths.get" | "path.of" => true,
        "file" => {
            recv_str.is_none() || recv_str.is_some_and(|r| r.trim().eq_ignore_ascii_case("java.io"))
        }
        "path" => {
            (language == "python" && recv_str.is_none())
                || recv_str.is_some_and(|r| r.trim().eq_ignore_ascii_case("pathlib"))
        }
        _ => false,
    };
    recv_ok.then_some(pf)
}

/// Joins compile-time constant string path segments with `'/'` (preserving root/relative markers
/// untouched so `"/"` / `"C:\\"` / `".."` remain faithfully rejected by `is_non_root_path_bytes`).
pub(super) fn join_const_path_segments(segs: &[Option<String>]) -> Option<String> {
    if segs.is_empty() {
        return None;
    }
    let mut out = String::new();
    for (i, seg_opt) in segs.iter().enumerate() {
        let seg = seg_opt.as_deref()?;
        if i == 0 {
            out.push_str(seg);
        } else if !seg.is_empty() {
            if !out.is_empty() && !out.ends_with(['/', '\\']) && !seg.starts_with(['/', '\\']) {
                out.push('/');
            }
            out.push_str(seg);
        }
    }
    Some(out)
}

/// Returns `true` when variable `v` is an untainted non-root base directory (compile-time non-root
/// constant string, trusted stdlib OS app-sandbox dir, or untainted typed directory parameter).
pub(super) fn is_var_clean_non_root_base(fb: &FnBuilder<'_>, v: u16) -> bool {
    if fb.var_source_mask.get(&v).copied().unwrap_or(0) != 0 {
        return false;
    }
    if fb.typed_dir_param_vars.contains(&v) {
        return true;
    }
    if fb.var_param_origin.contains_key(&v) {
        return false;
    }
    if fb.trusted_non_root_dir_vars.contains(&v) {
        return true;
    }
    fb.var_const_str
        .get(&v)
        .is_some_and(|cs| is_non_root_path_bytes(&charset::unescape_literal_bytes(cs)))
}

/// Returns `true` when an RHS expression of string concatenation is a strict directory separator
/// (`"/"`, `"\\"`, `File.separator`, `os.sep`, `path.sep`, `DIRECTORY_SEPARATOR`, etc.).
pub(super) fn is_dir_sep_rhs_expr(fb: &FnBuilder<'_>, rhs_var: u16, rhs_txt: &str) -> bool {
    if let Some(cs) = fb.var_const_str.get(&rhs_var) {
        let unesc = charset::unescape_literal_bytes(cs);
        if unesc.last().is_some_and(|&b| b == b'/' || b == b'\\') {
            return true;
        }
    }
    let rhs_t = rhs_txt.trim();
    if is_quoted_string_literal_text(rhs_t) {
        let u = unquote_string(rhs_t);
        let unesc = charset::unescape_literal_bytes(&u);
        if unesc.last().is_some_and(|&b| b == b'/' || b == b'\\') {
            return true;
        }
    }
    let rhs_low = rhs_t.to_ascii_lowercase().replace([' ', '\t'], "");
    matches!(
        rhs_low.as_str(),
        "os.sep"
            | "path.sep"
            | "file.separator"
            | "file.separatorchar"
            | "directory_separator"
            | "path.directoryseparatorchar"
            | "string(os.pathseparator)"
            | "string(filepath.separator)"
    )
}

/// Recognizes exact stdlib/OS non-root app-sandbox directory calls (ONLY when receiver & args are
/// untainted):
/// - Android `getFilesDir()`, `getCacheDir()`, `getExternalFilesDir(...)`, `getNoBackupFilesDir()`
/// - Apple Foundation `FileManager.default.urls(for: .documentDirectory | .cachesDirectory |
///   .applicationSupportDirectory | .libraryDirectory, ...)`
/// - .NET `Environment.GetFolderPath(...)`
/// - Go `os.UserHomeDir()`, `os.UserConfigDir()`, `os.UserCacheDir()`
pub(super) fn classify_trusted_os_sandbox_dir_call(
    fb: &FnBuilder<'_>,
    callee_lower: &str,
    method_lower: &str,
    resolved_recv_var: Option<u16>,
    arg_vars: &[u16],
    arg_texts: &[String],
) -> Option<Option<&'static str>> {
    let recv_tainted =
        resolved_recv_var.is_some_and(|rv| fb.var_source_mask.get(&rv).copied().unwrap_or(0) != 0);
    if recv_tainted {
        return None;
    }
    let any_arg_tainted = arg_vars.iter().any(|av| {
        fb.var_source_mask.get(av).copied().unwrap_or(0) != 0
            || fb.var_param_origin.contains_key(av)
    });
    if any_arg_tainted {
        return None;
    }
    // Android `getFilesDir()`, `getCacheDir()`, `getExternalFilesDir(...)`, `getNoBackupFilesDir()`
    if matches!(fb.language, "java" | "kotlin")
        && matches!(
            method_lower,
            "getfilesdir" | "getcachedir" | "getexternalfilesdir" | "getnobackupfilesdir"
        )
    {
        return Some(Some("File"));
    }
    // Apple Foundation `FileManager.default.urls(for: .documentDirectory | ...)`
    if fb.language == "swift"
        && method_lower == "urls"
        && callee_lower.contains("filemanager")
        && arg_texts.first().is_some_and(|a0| {
            let low = a0.to_ascii_lowercase();
            low.contains(".documentdirectory")
                || low.contains(".cachesdirectory")
                || low.contains(".applicationsupportdirectory")
                || low.contains(".librarydirectory")
        })
    {
        return Some(Some("URL"));
    }
    // .NET `Environment.GetFolderPath(...)`
    if fb.language == "csharp"
        && matches!(
            callee_lower,
            "environment.getfolderpath" | "system.environment.getfolderpath"
        )
    {
        return Some(Some("String"));
    }
    // Go `os.UserHomeDir()`, `os.UserConfigDir()`, `os.UserCacheDir()`
    if fb.language == "go"
        && matches!(
            callee_lower,
            "os.userhomedir" | "os.userconfigdir" | "os.usercachedir"
        )
    {
        return Some(None);
    }
    None
}

/// Returns `true` if `bytes` represents a non-root path containing at least one concrete
/// directory/file segment after stripping an optional Windows drive prefix (`[A-Za-z]:`).
///
/// Rejects `"/"`, `"\\"`, `"///"`, `"C:\\"`, `"C:/"`, `"."`, `"./"`, `".."`, `"../"`, and
/// any path containing a `".."` segment.
pub(super) fn is_non_root_path_bytes(bytes: &[u8]) -> bool {
    let rest = if bytes.len() >= 2 && bytes[0].is_ascii_alphabetic() && bytes[1] == b':' {
        &bytes[2..]
    } else {
        bytes
    };
    let mut has_concrete_seg = false;
    for seg in rest.split(|&b| b == b'/' || b == b'\\') {
        let trimmed = seg.trim_ascii();
        if trimmed == b".." {
            return false;
        }
        if !trimmed.is_empty() && trimmed != b"." {
            has_concrete_seg = true;
        }
    }
    has_concrete_seg
}

/// Returns `true` if `s` is a non-root path string ending with a strict directory separator
/// (`/` or `\`), e.g. `"/var/app/uploads/"` or `"C:\\uploads\\"` — rejecting `"/"`, `"\\"`,
/// `"C:\\"`, `"C:/"`, `"./"`, and `"../"`!
fn is_non_root_dir_with_trailing_sep(s: &str) -> bool {
    let unesc = charset::unescape_literal_bytes(s);
    unesc.len() >= 2
        && unesc.last().is_some_and(|&b| b == b'/' || b == b'\\')
        && is_non_root_path_bytes(&unesc[..unesc.len() - 1])
}

/// If a clean base path expression (`base`, `base.canonicalPath`, `base.path + "/"`,
/// `"${base.path}/"`, or a pre-built `basePrefix` variable) derives from an untainted typed
/// directory parameter (`typed_dir_param_vars` with `var_source_mask == 0`), returns that base
/// variable so `emit_guard_spec` preserves inter-procedural taint on the directory parameter.
pub(super) fn resolve_typed_dir_param_base_var(fb: &FnBuilder<'_>, expr_txt: &str) -> Option<u16> {
    let mut t = expr_txt.trim();
    if fb.language == "rust" {
        while let Some(rest) = t.strip_prefix('&') {
            let r = rest.trim_start();
            t = r
                .strip_prefix("mut")
                .filter(|m| m.starts_with(char::is_whitespace))
                .map(str::trim_start)
                .unwrap_or(r);
        }
    }
    if t.is_empty() || is_quoted_string_literal_text(t) {
        return None;
    }
    if is_simple_ident(t.trim_start_matches('$')) {
        let norm = normalize_var_name(fb.language, t);
        if let Some(&bv) = fb.var_ids.get(&norm) {
            if fb.var_source_mask.get(&bv).copied().unwrap_or(0) != 0 {
                return None;
            }
            if fb.typed_dir_param_vars.contains(&bv) {
                return Some(bv);
            }
            if let Some(&base_opt) = fb.trusted_base_prefix_with_sep_vars.get(&bv) {
                return base_opt;
            }
        }
        return None;
    }
    for sep_op in [" + ", "+", " . "] {
        if let Some((lhs, _)) = t.rsplit_once(sep_op)
            && let Some(bv) = resolve_typed_dir_param_base_var(fb, lhs)
        {
            return Some(bv);
        }
    }
    if (t.starts_with("f\"") || t.starts_with("f'") || t.starts_with('`') || t.starts_with('"'))
        && (t.ends_with("/\"") || t.ends_with("/'") || t.ends_with("/`"))
    {
        let inner = t
            .trim_start_matches(['f', '"', '\'', '`'])
            .trim_end_matches(['"', '\'', '`'])
            .trim_end_matches('/');
        if let Some(var_inner) = inner
            .strip_prefix('{')
            .and_then(|s| s.strip_suffix('}'))
            .or_else(|| inner.strip_prefix("${").and_then(|s| s.strip_suffix('}')))
            .or_else(|| inner.strip_prefix("\\(").and_then(|s| s.strip_suffix(')')))
            .or_else(|| inner.strip_prefix('$').filter(|s| is_simple_ident(s)))
        {
            return resolve_typed_dir_param_base_var(fb, var_inner);
        }
    }
    if let Some((recv, member)) = t.rsplit_once('.') {
        let m = member.trim().trim_end_matches("()").to_ascii_lowercase();
        if matches!(
            m.as_str(),
            "canonicalpath"
                | "getcanonicalpath"
                | "canonicalfile"
                | "getcanonicalfile"
                | "absolutepath"
                | "getabsolutepath"
                | "absolutefile"
                | "getabsolutefile"
                | "toabsolutepath"
                | "normalize"
                | "torealpath"
                | "standardizedfileurl"
                | "standardized"
                | "resolvingsymlinksinpath"
                | "path"
                | "topath"
                | "tofile"
                | "resolve"
        ) {
            return resolve_typed_dir_param_base_var(fb, recv);
        }
    }
    if let Some(open) = t.find('(')
        && t.ends_with(')')
    {
        let inner = t[open + 1..t.len() - 1].trim();
        return resolve_typed_dir_param_base_var(fb, inner);
    }
    None
}

/// Returns `true` if `expr_txt` is a clean (untainted, non-parameter — or untainted typed
/// directory parameter) constant/trusted non-root base path expression suitable as the base
/// argument of `Path.is_relative_to(base)`, `Path.startsWith(base)`, or
/// `canonicalized.starts_with(base + sep)`.
pub(super) fn is_clean_base_path_expr(fb: &FnBuilder<'_>, expr_txt: &str) -> bool {
    let mut t = expr_txt.trim();
    if fb.language == "rust" {
        while let Some(rest) = t.strip_prefix('&') {
            let r = rest.trim_start();
            t = r
                .strip_prefix("mut")
                .filter(|m| m.starts_with(char::is_whitespace))
                .map(str::trim_start)
                .unwrap_or(r);
        }
    }
    if t.is_empty() {
        return false;
    }
    if is_quoted_string_literal_text(t) {
        let u = unquote_string(t);
        let unesc = charset::unescape_literal_bytes(&u);
        return is_non_root_path_bytes(&unesc);
    }
    if is_simple_ident(t.trim_start_matches('$')) {
        let norm = normalize_var_name(fb.language, t);
        if let Some(&bv) = fb.var_ids.get(&norm) {
            return is_var_clean_non_root_base(fb, bv);
        }
        // Bare Android Activity/Context property (`filesDir`, `cacheDir`, etc.) when unshadowed
        if matches!(fb.language, "kotlin" | "java")
            && matches!(
                t.to_ascii_lowercase().as_str(),
                "filesdir" | "cachedir" | "externalfilesdir" | "nobackupfilesdir"
            )
        {
            return true;
        }
        if fb.immutable_trusted_dirs.contains(&norm) {
            return true;
        }
        if let Some(cs) = fb.immutable_const_strs.get(&norm) {
            return is_non_root_path_bytes(&charset::unescape_literal_bytes(cs));
        }
        return fb
            .file_ctx
            .module_const_strs
            .get(t.trim_start_matches('$'))
            .is_some_and(|cs| is_non_root_path_bytes(&charset::unescape_literal_bytes(cs)));
    }
    if let Some((recv, member)) = t.rsplit_once('.') {
        let m = member.trim().trim_end_matches("()").to_ascii_lowercase();
        // Android `context.filesDir` / `context.cacheDir` / `context.getFilesDir()` etc.
        if matches!(fb.language, "kotlin" | "java")
            && matches!(
                m.as_str(),
                "filesdir"
                    | "cachedir"
                    | "externalfilesdir"
                    | "nobackupfilesdir"
                    | "getfilesdir"
                    | "getcachedir"
                    | "getexternalfilesdir"
                    | "getnobackupfilesdir"
            )
        {
            let recv_norm = normalize_var_name(fb.language, recv.trim());
            let recv_tainted = fb
                .var_ids
                .get(&recv_norm)
                .is_some_and(|rv| fb.var_source_mask.get(rv).copied().unwrap_or(0) != 0);
            return !recv_tainted;
        }
        // Immutable `this.baseDir` / `self.baseDir` class property
        if matches!(recv.trim(), "this" | "self" | "Self") {
            let mn = normalize_var_name(fb.language, member.trim());
            if fb.immutable_trusted_dirs.contains(&mn) {
                return true;
            }
            if let Some(cs) = fb.immutable_const_strs.get(&mn) {
                return is_non_root_path_bytes(&charset::unescape_literal_bytes(cs));
            }
        }
        if matches!(
            m.as_str(),
            "canonicalpath"
                | "getcanonicalpath"
                | "canonicalfile"
                | "getcanonicalfile"
                | "absolutepath"
                | "getabsolutepath"
                | "absolutefile"
                | "getabsolutefile"
                | "toabsolutepath"
                | "normalize"
                | "torealpath"
                | "standardizedfileurl"
                | "standardized"
                | "resolvingsymlinksinpath"
                | "path"
                | "topath"
                | "tofile"
                | "resolve"
        ) {
            return is_clean_base_path_expr(fb, recv);
        }
    }
    if let Some(open) = t.find('(')
        && t.ends_with(')')
    {
        let callee = t[..open].trim().to_ascii_lowercase();
        let inner = t[open + 1..t.len() - 1].trim();
        if callee == "url" {
            let inner_low = inner.to_ascii_lowercase();
            if inner_low.starts_with("fileurlwithpath:")
                && let Some((_, after_colon)) = inner.split_once(':')
            {
                let first_arg = after_colon.split(',').next().unwrap_or(after_colon).trim();
                return is_clean_base_path_expr(fb, first_arg);
            }
        }
        if matches!(
            callee.as_str(),
            "str"
                | "path"
                | "pathlib.path"
                | "os.path.realpath"
                | "os.path.abspath"
                | "realpath"
                | "path.resolve"
                | "filepath.clean"
                | "filepath.abs"
                | "file"
                | "new file"
                | "java.io.file"
                | "new java.io.file"
                | "paths.get"
                | "java.nio.file.paths.get"
                | "path.of"
                | "java.nio.file.path.of"
        ) {
            return is_clean_base_path_expr(fb, inner);
        }
    }
    false
}

/// Returns `true` if `expr_txt` is a clean constant/trusted non-root base path that strictly ends
/// with a directory separator (`/` or `\` or stdlib separator constant like `File.separator`,
/// `os.sep`, `path.sep`, `DIRECTORY_SEPARATOR`, `os.PathSeparator`), preventing both
/// `/var/app/uploads_secret` sibling-directory and `"/"` root-directory prefix bypasses!
pub(super) fn is_clean_base_path_with_trailing_sep(fb: &FnBuilder<'_>, expr_txt: &str) -> bool {
    let t = expr_txt.trim();
    if t.is_empty() {
        return false;
    }
    if is_quoted_string_literal_text(t) {
        return is_non_root_dir_with_trailing_sep(&unquote_string(t));
    }
    if is_simple_ident(t.trim_start_matches('$')) {
        let norm = normalize_var_name(fb.language, t);
        if let Some(&bv) = fb.var_ids.get(&norm) {
            if fb.var_source_mask.get(&bv).copied().unwrap_or(0) != 0 {
                return false;
            }
            if fb.trusted_base_prefix_with_sep_vars.contains_key(&bv) {
                return true;
            }
            if fb.var_param_origin.contains_key(&bv) {
                return false;
            }
            return fb
                .var_const_str
                .get(&bv)
                .is_some_and(|cs| is_non_root_dir_with_trailing_sep(cs));
        }
        if fb.immutable_trusted_prefixes.contains(&norm) {
            return true;
        }
        if let Some(cs) = fb.immutable_const_strs.get(&norm) {
            return is_non_root_dir_with_trailing_sep(cs);
        }
        return fb
            .file_ctx
            .module_const_strs
            .get(t.trim_start_matches('$'))
            .is_some_and(|cs| is_non_root_dir_with_trailing_sep(cs));
    }
    for sep_op in [" + ", "+", " . "] {
        if let Some((lhs, rhs)) = t.rsplit_once(sep_op) {
            let rhs_t = rhs.trim();
            let rhs_low = rhs_t.to_ascii_lowercase().replace([' ', '\t'], "");
            let is_dir_sep = (is_quoted_string_literal_text(rhs_t) && {
                let u = unquote_string(rhs_t);
                let unesc = charset::unescape_literal_bytes(&u);
                unesc.last().is_some_and(|&b| b == b'/' || b == b'\\')
            }) || matches!(
                rhs_low.as_str(),
                "os.sep"
                    | "path.sep"
                    | "file.separator"
                    | "file.separatorchar"
                    | "directory_separator"
                    | "path.directoryseparatorchar"
                    | "string(os.pathseparator)"
                    | "string(filepath.separator)"
            );
            if is_dir_sep && is_clean_base_path_expr(fb, lhs) {
                return true;
            }
        }
    }
    if (t.starts_with("f\"") || t.starts_with("f'") || t.starts_with('`') || t.starts_with('"'))
        && (t.ends_with("/\"") || t.ends_with("/'") || t.ends_with("/`"))
    {
        let inner = t
            .trim_start_matches(['f', '"', '\'', '`'])
            .trim_end_matches(['"', '\'', '`'])
            .trim_end_matches('/');
        if let Some(var_inner) = inner
            .strip_prefix('{')
            .and_then(|s| s.strip_suffix('}'))
            .or_else(|| inner.strip_prefix("${").and_then(|s| s.strip_suffix('}')))
            .or_else(|| inner.strip_prefix("\\(").and_then(|s| s.strip_suffix(')')))
            .or_else(|| inner.strip_prefix('$').filter(|s| is_simple_ident(s)))
        {
            return is_clean_base_path_expr(fb, var_inner);
        }
    }
    false
}

/// Finds a cryptographic hash / MAC call inside an argument to a constant-time equality check
/// (`hash_equals(wp_hash($x), $sig)`, `hmac.compare_digest(hmac.new(k, x, ...).digest(), sig)`).
fn find_mac_hash_call<'t, 'g>(node: NodeRef<'t, 'g>) -> Option<CallParts<'t, 'g>> {
    let mut stack = vec![node];
    while let Some(cur) = stack.pop() {
        if let Some(parts) = decompose_call(cur) {
            let cl = parts.callee_raw.to_ascii_lowercase();
            let (_, m) = split_callee(&parts.callee_raw);
            let ml = m.to_ascii_lowercase();
            if matches!(
                ml.as_str(),
                "wp_hash"
                    | "hash_hmac"
                    | "hash"
                    | "hmac"
                    | "createhmac"
                    | "sign"
                    | "mac"
                    | "hmac_sha256"
                    | "hmac_sha1"
                    | "sha256"
                    | "sha512"
            ) || cl.contains("hmac")
            {
                if ml == "digest" || ml == "hexdigest" {
                    if let Some(rn) = parts.receiver_node {
                        stack.push(rn);
                    }
                    continue;
                }
                return Some(parts);
            }
            if matches!(ml.as_str(), "digest" | "hexdigest" | "sum" | "dofinal")
                && let Some(rn) = parts.receiver_node
            {
                stack.push(rn);
                continue;
            }
        }
        push_children_rev(&mut stack, cur);
    }
    None
}

fn extract_guard_sanitizers_rec(
    fb: &mut FnBuilder<'_>,
    mut cond: NodeRef<'_, '_>,
    mut negated: bool,
    guards: &mut Vec<GuardSpec>,
    depth: u32,
) {
    if depth > 32 {
        return;
    }
    // Unwrap transparent wrappers (matching `lower_expr`'s 64-level depth for Java!),
    // parentheses, Bash `[[ ... ]]` / `[ ... ]` (ignoring trailing `;` in Bash condition blocks),
    // and leading unary `!` / `not`.
    for _ in 0..64 {
        let kids: Vec<_> = cond
            .children()
            .filter(|c| {
                let t = node_text(*c).trim();
                !t.is_empty() && t != ";"
            })
            .collect();
        if kids.len() == 1 {
            cond = kids[0];
            continue;
        }
        if kids.len() == 3
            && ((node_text(kids[0]).trim() == "(" && node_text(kids[2]).trim() == ")")
                || (node_text(kids[0]).trim() == "[[" && node_text(kids[2]).trim() == "]]")
                || (node_text(kids[0]).trim() == "[" && node_text(kids[2]).trim() == "]"))
        {
            cond = kids[1];
            continue;
        }
        if kids.len() == 2 && matches!(node_text(kids[0]).trim(), "!" | "not") {
            negated = !negated;
            cond = kids[1];
            continue;
        }
        if is_c_or_cpp(fb.language)
            && let Some(parts) = decompose_call(cond)
            && matches!(
                parts.callee_raw.trim(),
                "likely" | "unlikely" | "__builtin_expect"
            )
            && let Some(&inner) = parts.args.first()
        {
            cond = inner;
            continue;
        }
        break;
    }

    let kids: Vec<_> = cond
        .children()
        .filter(|c| !node_text(*c).trim().is_empty())
        .collect();

    // 0. Compound boolean clauses via De Morgan's Law:
    //    - `!negated && (&& | and)`: `A && B` -> guards with `on_true == true` hold on true;
    //      if BOTH sides have exact allowlist guards (`on_true == false`, `ALL_INJECTION_HAZ`) on
    //      the same variable (e.g. `if (strcmp(x, "a") != 0 && strcmp(x, "b") != 0) return;`),
    //      their charset union holds on the false/post-early-return branch!
    //    - `negated && (|| | or)`: `!(A || B) == !A && !B` -> guards with `on_true == true` hold
    //    - `!negated && (|| | or)`: `A || B` -> on FALSE branch `!(A || B) == !A && !B`, so
    //      guards with `on_true == false` hold on the false/post-early-return branch!
    //    - `negated && (&& | and)`: `!(A && B)` -> on FALSE branch `A && B`, so `on_true == false`
    if kids.len() >= 3 {
        let op = node_text(kids[1]).trim();
        if matches!(op, "&&" | "and" | "||" | "or") {
            let is_and = matches!(op, "&&" | "and");
            let keep_on_true = is_and != negated;
            let mut lhs_guards = Vec::new();
            let mut rhs_guards = Vec::new();
            extract_guard_sanitizers_rec(fb, kids[0], negated, &mut lhs_guards, depth + 1);
            extract_guard_sanitizers_rec(fb, kids[2], negated, &mut rhs_guards, depth + 1);
            for g in lhs_guards.iter().chain(rhs_guards.iter()) {
                if g.on_true == keep_on_true {
                    guards.push(g.clone());
                }
            }
            // Disjunction lattice law across ALL 4 De Morgan cases (`!keep_on_true` branch):
            // - `A && B` (`false` = `¬A ∨ ¬B`), `A || B` (`true` = `A ∨ B`),
            // - `!(A && B)` (`true` = `¬A ∨ ¬B`), `!(A || B)` (`false` = `A ∨ B`).
            // On the disjunction branch, a property holds ONLY when proven by BOTH disjuncts on
            // the same variable: intersect `clear_mask` and union `charset_mask`!
            let disj_on_true = !keep_on_true;
            for lg in &lhs_guards {
                if lg.on_true == disj_on_true {
                    for rg in &rhs_guards {
                        if rg.on_true == disj_on_true && rg.var_id == lg.var_id {
                            let combined_cs = match (lg.charset_mask, rg.charset_mask) {
                                (Some(lcs), Some(rcs)) => Some(lcs.union(rcs)),
                                _ => None,
                            };
                            let mut combined_clear = lg.clear_mask & rg.clear_mask;
                            if let Some(cs) = combined_cs
                                && !(lg.clear_mask == ALL_INJECTION_HAZ
                                    && rg.clear_mask == ALL_INJECTION_HAZ)
                            {
                                combined_clear &= charset::hazards_cleared_by_charset(cs);
                            }
                            let combined_base = if lg.remerge_base_var == rg.remerge_base_var {
                                lg.remerge_base_var
                            } else {
                                None
                            };
                            if combined_clear != 0 || combined_cs.is_some() {
                                guards.push(GuardSpec {
                                    var_id: lg.var_id,
                                    parent_var: lg.parent_var.or(rg.parent_var),
                                    clear_mask: combined_clear,
                                    charset_mask: combined_cs,
                                    clear_typestate: lg.clear_typestate & rg.clear_typestate,
                                    remerge_base_var: combined_base,
                                    bash_http_scheme_checked: lg.bash_http_scheme_checked
                                        && rg.bash_http_scheme_checked,
                                    trailing_only_nl: lg.trailing_only_nl && rg.trailing_only_nl,
                                    on_true: disj_on_true,
                                });
                            }
                        }
                    }
                }
            }
            return;
        }
    }

    // 0a. Condition-embedded assignment expression (`while ((ln = listNext(&li)))`,
    //     `if ((p = malloc(n)))`, Python `if (m := re.match(...)):`):
    //     extract guards from BOTH the assigned LHS variable (null/truthiness check)
    //     and the RHS expression (predicate/regex/allowlist check).
    if matches!(
        cond.kind(),
        "assignment_expression"
            | "statement_assignment_expression"
            | "parenthesized_assignment_expression"
            | "assigned_operand"
            | "s_assign"
            | "named_expression"
            | "stmt_named_expr"
    ) && kids.len() == 3
        && matches!(node_text(kids[1]).trim(), "=" | ":=")
    {
        extract_guard_sanitizers_rec(fb, kids[0], negated, guards, depth + 1);
        extract_guard_sanitizers_rec(fb, kids[2], negated, guards, depth + 1);
        return;
    }

    // 0b. Simple identifier: truthiness null-check (`if x:` / `if not x: return`),
    //     Go comma-ok map allowlist check (`_, ok := allowed[x]; if !ok { return }`),
    //     and C# `parsedNum.HasValue` / truthy derived-parse non-null proof!
    let cond_txt = node_text(cond).trim();
    if fb.language == "csharp"
        && let Some(base) = cond_txt.strip_suffix(".HasValue")
        && is_simple_ident(base.trim())
    {
        let norm = normalize_var_name(fb.language, base.trim());
        if let Some(&v) = fb.var_ids.get(&norm)
            && let Some(&(src_v, cs)) = fb.var_parse_proof.get(&v)
        {
            guards.push(GuardSpec {
                var_id: src_v,
                parent_var: fb.root_parent_var(src_v),
                clear_mask: charset::hazards_cleared_by_charset(cs),
                charset_mask: Some(cs),
                clear_typestate: 0,
                remerge_base_var: None,
                bash_http_scheme_checked: false,
                trailing_only_nl: false,
                on_true: !negated,
            });
            return;
        }
    }
    if is_simple_ident(cond_txt.trim_start_matches('$')) {
        let norm = normalize_var_name(fb.language, cond_txt);
        if let Some(&v) = fb.var_ids.get(&norm) {
            if let Some(&(src_v, cs)) = fb.var_parse_proof.get(&v) {
                guards.push(GuardSpec {
                    var_id: src_v,
                    parent_var: fb.root_parent_var(src_v),
                    clear_mask: charset::hazards_cleared_by_charset(cs),
                    charset_mask: Some(cs),
                    clear_typestate: 0,
                    remerge_base_var: None,
                    bash_http_scheme_checked: false,
                    trailing_only_nl: false,
                    on_true: !negated,
                });
            }
            if fb.maybe_null_vars.contains(&v) || is_c_or_cpp(fb.language) {
                guards.push(GuardSpec {
                    var_id: v,
                    parent_var: None,
                    clear_mask: 0,
                    charset_mask: None,
                    clear_typestate: TS_MAYBE_NULL,
                    remerge_base_var: None,
                    bash_http_scheme_checked: false,
                    trailing_only_nl: false,
                    on_true: !negated,
                });
                if is_c_or_cpp(fb.language) {
                    // On the NULL branch (`!p`), allocation failed so `p` holds no heap memory to leak.
                    guards.push(GuardSpec {
                        var_id: v,
                        parent_var: None,
                        clear_mask: 0,
                        charset_mask: None,
                        clear_typestate: TS_ALLOCATED,
                        remerge_base_var: None,
                        bash_http_scheme_checked: false,
                        trailing_only_nl: false,
                        on_true: negated,
                    });
                }
            }
            if let Some(&(map_var, key_var)) = fb.var_map_membership.get(&v) {
                let cs = fb.var_allowlist_charset.get(&map_var).copied().or_else(|| {
                    fb.var_ids.iter().find_map(|(name, &vid)| {
                        (vid == map_var)
                            .then(|| fb.module_allowlists.get(name).copied())
                            .flatten()
                    })
                });
                if let Some(cs) = cs {
                    guards.push(GuardSpec {
                        var_id: key_var,
                        parent_var: fb.root_parent_var(key_var),
                        clear_mask: ALL_INJECTION_HAZ,
                        charset_mask: Some(cs),
                        clear_typestate: 0,
                        remerge_base_var: None,
                        bash_http_scheme_checked: false,
                        trailing_only_nl: false,
                        on_true: !negated,
                    });
                }
            }
        }
        return;
    }

    // 0c. Go/Python/JS map allowlist subscript guard (`if !allowed[x] { return }` / `if allowed[x] { ... }`)
    //     SOUNDNESS (Red-Team 5): require a proven constant allowlist (`cs.is_some()`) — NEVER trust variable names!
    if let Some((map_node, key_node)) = decompose_subscript(cond) {
        let map_txt = node_text(map_node).trim();
        if is_simple_ident(map_txt)
            && let Some((v, pvar, _)) = resolve_guarded_target(fb, key_node)
            && let Some(cs) = fb.lookup_allowlist_charset(map_txt)
        {
            guards.push(GuardSpec {
                var_id: v,
                parent_var: pvar,
                clear_mask: ALL_INJECTION_HAZ,
                charset_mask: Some(cs),
                clear_typestate: 0,
                remerge_base_var: None,
                bash_http_scheme_checked: false,
                trailing_only_nl: false,
                on_true: !negated,
            });
            return;
        }
    }

    // 1. Boolean validator / regex / allowlist / negative-substring call
    if let Some(parts) = decompose_call(cond) {
        // 1-pre. C zero-return guards: `!strcmp(x, "lit")`, `if (strcmp(x, "lit")) return;`,
        //        `!regexec(&re, x, ...)`, `if (regexec(&re, x, ...)) return;`
        if try_extract_c_zero_return_guard(fb, cond, negated, guards) {
            return;
        }

        let callee_raw = parts.callee_raw;
        let callee_lower = callee_raw.to_ascii_lowercase();
        let args = parts.args;
        let (recv_opt, method) = split_callee(&callee_raw);
        let method_lower = method.to_ascii_lowercase();

        // 1a. Regex matching guards (`re.match(pat, x)`, `re.fullmatch(pat, x)`, `x.matches(pat)`,
        //     `regexp.MustCompile(pat).MatchString(x)`, `regexp.MatchString(pat, x)`, `/pat/.test(x)`,
        //     `preg_match(pat, x)`, Rust `re.is_match(x)`, C++ `std::regex_match(x, re)` / `std::regex_search(x, re)`)
        if matches!(
            callee_lower.as_str(),
            "std::regex_match" | "regex_match" | "std::regex_search" | "regex_search"
        ) && args.len() >= 2
            && let Some((v, pvar, is_url)) = resolve_guarded_target(fb, args[0])
        {
            let is_fullmatch = matches!(callee_lower.as_str(), "std::regex_match" | "regex_match");
            let re_txt = node_text(args[1]).trim();
            let re_cs = if is_simple_ident(re_txt) {
                if is_fullmatch {
                    fb.lookup_regex_fullmatch_charset(re_txt)
                } else {
                    fb.lookup_regex_charset(re_txt)
                }
            } else if let Some((pat, flags_ok)) = extract_inline_cpp_regex_arg(fb.language, re_txt)
                && flags_ok
            {
                charset::compile_anchored_regex_charset_for_lang(
                    &pat,
                    fb.language,
                    !is_fullmatch,
                    !is_fullmatch,
                )
            } else {
                None
            };
            if let Some(cs) = re_cs {
                let mut clear_mask = charset::hazards_cleared_by_charset(cs);
                if is_url {
                    clear_mask |= HAZ_SSRF | HAZ_REDIRECT;
                }
                guards.push(GuardSpec {
                    var_id: v,
                    parent_var: pvar,
                    clear_mask,
                    charset_mask: Some(cs),
                    clear_typestate: 0,
                    remerge_base_var: None,
                    bash_http_scheme_checked: false,
                    trailing_only_nl: false,
                    on_true: !negated,
                });
                return;
            }
        }

        // 1a-null. Rust Option nullability guards: `if opt.is_some()` / `if opt.is_none()`
        if fb.language == "rust"
            && matches!(method.as_str(), "is_some" | "is_none")
            && args.is_empty()
        {
            let target_info = parts
                .receiver_node
                .and_then(|rn| resolve_guarded_target(fb, rn))
                .or_else(|| {
                    recv_opt.as_deref().and_then(|r| {
                        is_simple_ident(r).then(|| {
                            let v = fb.get_or_alloc_var(r);
                            (v, fb.root_parent_var(v), false)
                        })
                    })
                });
            if let Some((v, _, _)) = target_info {
                guards.push(GuardSpec {
                    var_id: v,
                    parent_var: None,
                    clear_mask: 0,
                    charset_mask: None,
                    clear_typestate: TS_MAYBE_NULL,
                    remerge_base_var: None,
                    bash_http_scheme_checked: false,
                    trailing_only_nl: false,
                    on_true: (method == "is_some") != negated,
                });
                return;
            }
        }

        // 1a-php. PHP allowlist membership guards: `in_array($x, $allowed, true)` / `array_key_exists($k, $map)`
        //         SOUNDNESS (Challenger 4.5): REJECT PHP loose `in_array` without strict `true`
        //         when allowlist contains numeric/bool literals or is unknown!
        if matches!(callee_lower.as_str(), "in_array" | "array_key_exists")
            && args.len() >= 2
            && let Some((v, pvar, is_url)) = resolve_guarded_target(fb, args[0])
        {
            let hay_txt = node_text(args[1]).trim();
            let is_strict = callee_lower == "array_key_exists"
                || args
                    .get(2)
                    .is_some_and(|a| node_text(*a).trim().eq_ignore_ascii_case("true"));
            let inline_lits = extract_literal_allowlist_strings(args[1]);
            let hay_var = is_simple_ident(hay_txt.trim_start_matches('$'))
                .then(|| {
                    fb.var_ids
                        .get(&normalize_var_name(fb.language, hay_txt))
                        .copied()
                })
                .flatten();
            let has_non_str = hay_var.is_some_and(|hv| fb.var_allowlist_has_non_str.contains(&hv))
                || (inline_lits.is_none()
                    && (hay_txt.starts_with('[')
                        || hay_txt.to_ascii_lowercase().starts_with("array(")));
            let has_empty = inline_lits
                .as_ref()
                .is_some_and(|l| l.iter().any(String::is_empty))
                || hay_var.is_some_and(|hv| fb.var_allowlist_has_empty.contains(&hv));
            let cs = inline_lits
                .as_ref()
                .and_then(|lits| charset::charset_for_literal_allowlist(lits))
                .or_else(|| {
                    is_simple_ident(hay_txt.trim_start_matches('$'))
                        .then(|| fb.lookup_allowlist_charset(hay_txt))
                        .flatten()
                });
            // SOUNDNESS (Red-Team 5):
            // 1. ALWAYS reject PHP loose `in_array` unless explicit 3rd arg `true` is passed!
            // 2. ALWAYS require a proven constant allowlist (`cs.is_some()`) — NEVER clear on
            //    dynamic/untrusted arrays like `in_array($x, $_POST, true)`!
            if callee_lower == "in_array" && !is_strict {
                return;
            }
            if has_non_str {
                return;
            }
            if is_url && has_empty {
                return;
            }
            let Some(cs) = cs else {
                return;
            };
            let clear_mask = if is_url && pvar.is_some() {
                HAZ_SSRF | HAZ_REDIRECT
            } else {
                ALL_INJECTION_HAZ
            };
            guards.push(GuardSpec {
                var_id: v,
                parent_var: pvar,
                clear_mask,
                charset_mask: if is_url && Some(v) == pvar {
                    None
                } else {
                    Some(cs)
                },
                clear_typestate: 0,
                remerge_base_var: None,
                bash_http_scheme_checked: false,
                trailing_only_nl: false,
                on_true: !negated,
            });
            return;
        }

        // 1a-tryparse. C# strict 2-arg `int.TryParse(data, out _)` / `double.TryParse` /
        //              `decimal.TryParse` / `Guid.TryParse`: rejects 4-arg `NumberStyles.Any`!
        if fb.language == "csharp" && args.len() == 2 && method_lower == "tryparse" {
            let try_parse_cs: Option<MapleCharSet128> = match callee_lower.as_str() {
                "int.tryparse" | "int32.tryparse" | "int64.tryparse" | "int16.tryparse"
                | "uint.tryparse" | "uint32.tryparse" | "uint64.tryparse" | "long.tryparse"
                | "short.tryparse" | "byte.tryparse" | "sbyte.tryparse" => {
                    Some(MapleCharSet128::digits().union(MapleCharSet128::from_bytes(b"+- \t\r\n")))
                }
                "double.tryparse" | "float.tryparse" | "single.tryparse" | "decimal.tryparse" => {
                    Some(
                        MapleCharSet128::digits()
                            .union(MapleCharSet128::from_bytes(b"+-.eEiInNfFaAtTyY \t\r\n")),
                    )
                }
                "guid.tryparse" => Some(MapleCharSet128::hex().with_byte(b'-')),
                _ => None,
            };
            if let Some(cs) = try_parse_cs
                && let Some((v, pvar, _)) = resolve_guarded_target(fb, args[0])
            {
                guards.push(GuardSpec {
                    var_id: v,
                    parent_var: pvar,
                    clear_mask: charset::hazards_cleared_by_charset(cs),
                    charset_mask: Some(cs),
                    clear_typestate: 0,
                    remerge_base_var: None,
                    bash_http_scheme_checked: false,
                    trailing_only_nl: false,
                    on_true: !negated,
                });
                return;
            }
        }

        // 1a-py-subset. Python `set(x).issubset(CONST)` (Challenger 4.5):
        //               EXACT direction ONLY (`set(x)` is receiver, immutable literal `CONST` is arg 0;
        //               NEVER `CONST.issubset(set(x))`!).
        if fb.language == "python"
            && method_lower == "issubset"
            && args.len() == 1
            && let Some(rn) = parts.receiver_node
            && let Some(recv_call) = decompose_call(unwrap_transparent_expr(rn))
            && matches!(
                recv_call.callee_raw.trim().to_ascii_lowercase().as_str(),
                "set" | "frozenset"
            )
            && recv_call.args.len() == 1
            && let Some((v, pvar, _)) = resolve_guarded_target(fb, recv_call.args[0])
        {
            let arg_t = node_text(args[0]).trim();
            let allowed_cs = if is_quoted_string_literal_text(arg_t) {
                let unesc = charset::unescape_literal_bytes(&unquote_string(arg_t));
                Some(MapleCharSet128::from_bytes(&unesc))
            } else if let Some(lits) = extract_literal_allowlist_strings(args[0]) {
                let mut cs = MapleCharSet128::EMPTY;
                let mut ok = !lits.is_empty();
                for s in &lits {
                    let b = charset::unescape_literal_bytes(s);
                    if b.len() == 1 {
                        cs = cs.with_byte(b[0]);
                    } else {
                        ok = false;
                        break;
                    }
                }
                ok.then_some(cs)
            } else if is_simple_ident(arg_t) {
                fb.lookup_allowlist_charset(arg_t).or_else(|| {
                    fb.var_ids
                        .get(&normalize_var_name(fb.language, arg_t))
                        .and_then(|av| fb.var_const_str.get(av))
                        .or_else(|| fb.file_ctx.module_const_strs.get(arg_t))
                        .map(|s| MapleCharSet128::from_bytes(s.as_bytes()))
                })
            } else {
                None
            };
            if let Some(cs) = allowed_cs {
                guards.push(GuardSpec {
                    var_id: v,
                    parent_var: pvar,
                    clear_mask: charset::hazards_cleared_by_charset(cs),
                    charset_mask: Some(cs),
                    clear_typestate: 0,
                    remerge_base_var: None,
                    bash_http_scheme_checked: false,
                    trailing_only_nl: false,
                    on_true: !negated,
                });
                return;
            }
        }

        let is_regex_call = matches!(
            callee_lower.as_str(),
            "re.match"
                | "re.fullmatch"
                | "re.search"
                | "pattern.matches"
                | "regexp.matchstring"
                | "preg_match"
        ) || matches!(
            method_lower.as_str(),
            "matches" | "fullmatch" | "matchstring" | "is_match"
        ) || (method_lower == "test"
            && recv_opt.as_deref().is_some_and(|r| {
                r.trim().starts_with('/')
                    || r.to_ascii_lowercase().contains("reg")
                    || r.to_ascii_lowercase().contains("pat")
                    || fb.lookup_regex_charset(r).is_some()
            }))
            || (method_lower == "match"
                && recv_opt
                    .as_deref()
                    .is_some_and(|r| fb.lookup_regex_charset(r).is_some()));
        if is_regex_call {
            let (require_start, require_end) = match method_lower.as_str() {
                "fullmatch" | "matches" => (false, false),
                "match" => (false, true),
                _ => (true, true),
            };
            // Determine `(compiled_charset, is_finite_enum, raw_const_pattern, target_arg_or_recv)`
            let mut regex_cs: Option<MapleCharSet128> = None;
            let mut regex_is_finite_enum = false;
            let mut regex_trailing_only_nl = false;
            let mut const_pat_for_denylist: Option<String> = None;
            let mut target_info: Option<(u16, Option<u16>, bool)> = None;

            // Case A: `re.match(pat, x)` / `Pattern.matches(pat, x)` / `regexp.MatchString(pat, x)` / `preg_match($re, $x)`
            let mut saw_const_regex_pattern = false;
            if args.len() >= 2 {
                let pat_txt = node_text(args[0]).trim();
                if is_quoted_string_literal_text(pat_txt) {
                    saw_const_regex_pattern = true;
                    let pat = unquote_regex_literal_for_lang(fb.language, pat_txt);
                    regex_cs = charset::compile_anchored_regex_charset_for_lang(
                        &pat,
                        fb.language,
                        require_start,
                        require_end,
                    );
                    if regex_cs.is_some() {
                        regex_is_finite_enum = charset::is_finite_literal_enum_regex_for_lang(
                            &pat,
                            fb.language,
                            require_start,
                            require_end,
                        );
                        regex_trailing_only_nl = charset::regex_newline_is_trailing_only_for_lang(
                            &pat,
                            fb.language,
                            require_start,
                            require_end,
                        );
                    } else {
                        const_pat_for_denylist = Some(pat);
                    }
                } else if is_simple_ident(pat_txt.trim_start_matches('$')) {
                    let norm = normalize_var_name(fb.language, pat_txt);
                    let var_pat = fb
                        .var_ids
                        .get(&norm)
                        .and_then(|v| fb.var_const_str.get(v).cloned());
                    if let Some(cs) = fb.lookup_regex_charset(pat_txt) {
                        regex_cs = Some(cs);
                        regex_is_finite_enum = fb
                            .var_ids
                            .get(&norm)
                            .is_some_and(|v| fb.var_regex_finite_enum.contains(v));
                    } else if let Some(pat) = var_pat.as_deref() {
                        saw_const_regex_pattern = true;
                        regex_cs = charset::compile_anchored_regex_charset_for_lang(
                            pat,
                            fb.language,
                            require_start,
                            require_end,
                        );
                        if regex_cs.is_some() {
                            regex_is_finite_enum = charset::is_finite_literal_enum_regex_for_lang(
                                pat,
                                fb.language,
                                require_start,
                                require_end,
                            );
                        }
                    }
                    if regex_cs.is_none() {
                        const_pat_for_denylist = var_pat;
                    }
                }
                target_info = resolve_guarded_target(fb, args[1]);
            }
            // Case B: `x.matches(pat)` (receiver is target, arg 0 is pattern)
            else if args.len() == 1
                && method_lower == "matches"
                && let Some(ref recv) = recv_opt
            {
                let pat_txt = node_text(args[0]).trim();
                if is_quoted_string_literal_text(pat_txt) {
                    saw_const_regex_pattern = true;
                    let pat = unquote_regex_literal_for_lang(fb.language, pat_txt);
                    regex_cs = charset::compile_anchored_regex_charset_for_lang(
                        &pat,
                        fb.language,
                        false,
                        false,
                    );
                    if regex_cs.is_some() {
                        regex_is_finite_enum = charset::is_finite_literal_enum_regex_for_lang(
                            &pat,
                            fb.language,
                            false,
                            false,
                        );
                    }
                } else if is_simple_ident(pat_txt.trim_start_matches('$')) {
                    let norm = normalize_var_name(fb.language, pat_txt);
                    if let Some(cs) = fb.lookup_regex_charset(pat_txt) {
                        regex_cs = Some(cs);
                        regex_is_finite_enum = fb
                            .var_ids
                            .get(&norm)
                            .is_some_and(|v| fb.var_regex_finite_enum.contains(v));
                    } else if let Some(pat) = fb
                        .var_ids
                        .get(&norm)
                        .and_then(|v| fb.var_const_str.get(v))
                        .cloned()
                    {
                        saw_const_regex_pattern = true;
                        regex_cs = charset::compile_anchored_regex_charset_for_lang(
                            &pat,
                            fb.language,
                            false,
                            false,
                        );
                        if regex_cs.is_some() {
                            regex_is_finite_enum = charset::is_finite_literal_enum_regex_for_lang(
                                &pat,
                                fb.language,
                                false,
                                false,
                            );
                        }
                    }
                }
                if let Some(rn) = parts.receiver_node {
                    target_info = resolve_guarded_target(fb, rn);
                } else if is_simple_ident(recv.trim_start_matches('$')) {
                    let v = fb.get_or_alloc_var(recv);
                    target_info =
                        Some((v, fb.root_parent_var(v), fb.url_derived_vars.contains(&v)));
                }
            }
            // Case C: `regexp.MustCompile(pat).MatchString(x)` / `/pat/.test(x)` / `compiled_re.match(x)`
            else if args.len() == 1 {
                if let Some(ref recv) = recv_opt {
                    let rtrim = recv.trim();
                    if rtrim.starts_with('/') {
                        saw_const_regex_pattern = true;
                        regex_cs = charset::compile_anchored_regex_charset_for_lang(
                            rtrim,
                            fb.language,
                            require_start,
                            require_end,
                        );
                        if regex_cs.is_some() {
                            regex_is_finite_enum = charset::is_finite_literal_enum_regex_for_lang(
                                rtrim,
                                fb.language,
                                require_start,
                                require_end,
                            );
                        } else {
                            const_pat_for_denylist = Some(rtrim.to_string());
                        }
                    } else if let Some(pat) = extract_inline_regex_arg(fb.language, rtrim) {
                        saw_const_regex_pattern = true;
                        regex_cs = charset::compile_anchored_regex_charset_for_lang(
                            &pat,
                            fb.language,
                            require_start,
                            require_end,
                        );
                        if regex_cs.is_some() {
                            regex_is_finite_enum = charset::is_finite_literal_enum_regex_for_lang(
                                &pat,
                                fb.language,
                                require_start,
                                require_end,
                            );
                        } else {
                            const_pat_for_denylist = Some(pat);
                        }
                    } else if is_simple_ident(rtrim) {
                        regex_cs = fb.lookup_regex_charset(rtrim);
                        let norm = normalize_var_name(fb.language, rtrim);
                        regex_is_finite_enum = fb
                            .var_ids
                            .get(&norm)
                            .is_some_and(|v| fb.var_regex_finite_enum.contains(v));
                    }
                }
                target_info = resolve_guarded_target(fb, args[0]);
            }
            // Case D: Java `p.matcher(x).matches()` / `Pattern.compile(pat).matcher(x).matches()`
            else if args.is_empty()
                && method_lower == "matches"
                && let Some(rn) = parts.receiver_node
                && let Some(matcher_call) = decompose_call(unwrap_transparent_expr(rn))
                && split_callee(&matcher_call.callee_raw)
                    .1
                    .eq_ignore_ascii_case("matcher")
                && let Some(&target_arg) = matcher_call.args.first()
            {
                let (mrecv, _) = split_callee(&matcher_call.callee_raw);
                if let Some(mr) = mrecv.as_deref() {
                    let mr_trim = mr.trim();
                    if let Some(pat) = extract_inline_regex_arg(fb.language, mr_trim) {
                        saw_const_regex_pattern = true;
                        regex_cs = charset::compile_anchored_regex_charset_for_lang(
                            &pat,
                            fb.language,
                            require_start,
                            require_end,
                        );
                        if regex_cs.is_some() {
                            regex_is_finite_enum = charset::is_finite_literal_enum_regex_for_lang(
                                &pat,
                                fb.language,
                                require_start,
                                require_end,
                            );
                        }
                    } else if is_simple_ident(mr_trim) {
                        regex_cs = fb.lookup_regex_charset(mr_trim);
                        let norm = normalize_var_name(fb.language, mr_trim);
                        regex_is_finite_enum = fb
                            .var_ids
                            .get(&norm)
                            .is_some_and(|v| fb.var_regex_finite_enum.contains(v));
                    }
                }
                target_info = resolve_guarded_target(fb, target_arg);
            }

            if let (Some(cs), Some((v, pvar, is_url))) = (regex_cs, target_info) {
                let mut clear_mask = if regex_is_finite_enum && !is_url {
                    ALL_INJECTION_HAZ
                } else {
                    charset::hazards_cleared_by_charset(cs)
                };
                if is_url {
                    clear_mask |= HAZ_SSRF | HAZ_REDIRECT;
                }
                guards.push(GuardSpec {
                    var_id: v,
                    parent_var: pvar,
                    clear_mask,
                    charset_mask: Some(cs),
                    clear_typestate: 0,
                    remerge_base_var: None,
                    bash_http_scheme_checked: false,
                    trailing_only_nl: regex_trailing_only_nl,
                    on_true: !negated,
                });
                return;
            }
            // Negative single-character-class denylist guard (`if (preg_match('/[\x00-\x20\\]/', $x)) return;`,
            // `if (/[\r\n]/.test(x)) return;`, `if re.search(r"[\r\n]", x): return`):
            // Strictly for unanchored substring-search APIs (`require_start && require_end`),
            // rejecting PHP 5-arg `preg_match($re, $x, $m, $flags, $offset)` (non-zero offset leaves
            // prefix bytes unchecked!), and strictly single character-class patterns without `/x`, `/y`, `/A`!
            // When the regex DOES NOT match (`on_true: negated`), every char in `[...]` is proven absent!
            if require_start
                && require_end
                && !(callee_lower == "preg_match" && args.len() >= 5)
                && let Some(ref pat) = const_pat_for_denylist
                && let Some(remaining_cs) =
                    charset::charset_for_regex_strip_for_lang(pat, fb.language, false)
                && let Some((v, pvar, _)) = target_info
            {
                let clear_mask = charset::hazards_cleared_by_charset(remaining_cs);
                guards.push(GuardSpec {
                    var_id: v,
                    parent_var: pvar,
                    clear_mask,
                    charset_mask: Some(remaining_cs),
                    clear_typestate: 0,
                    remerge_base_var: None,
                    bash_http_scheme_checked: false,
                    trailing_only_nl: false,
                    on_true: negated,
                });
                return;
            }
            // Conservative: if a regex guard call failed `compile_anchored_regex_charset_for_lang`
            // (wildcard `.*`, unanchored, `/m`/`/x`/top-level `|`, or dynamic pattern), NEVER fall
            // through to speculatively clear taint!
            let _ = saw_const_regex_pattern;
            return;
        }

        // 1a-mac. Constant-time cryptographic MAC verification guard:
        //         `if (!hash_equals(wp_hash($x), $sig)) return;`,
        //         `if hmac.compare_digest(hmac.new(k, x, ...).digest(), sig):`,
        //         `crypto.timingSafeEqual(...)`, `hmac.Equal(...)`, `MessageDigest.isEqual(...)`,
        //         `secure_compare(...)` — establishes cryptographic integrity clearing `HAZ_DESER`.
        if matches!(
            method_lower.as_str(),
            "hash_equals" | "compare_digest" | "timingsafeequal" | "secure_compare" | "isequal"
        ) || callee_lower == "hmac.equal"
        {
            for &arg in &args {
                if let Some(inner_call) = find_mac_hash_call(arg) {
                    for &hash_arg in &inner_call.args {
                        if let Some((v, pvar, _)) = resolve_guarded_target(fb, hash_arg) {
                            guards.push(GuardSpec {
                                var_id: v,
                                parent_var: pvar,
                                clear_mask: maple_abi::HAZ_DESER,
                                charset_mask: None,
                                clear_typestate: 0,
                                remerge_base_var: None,
                                bash_http_scheme_checked: false,
                                trailing_only_nl: false,
                                on_true: !negated,
                            });
                        }
                    }
                }
            }
            if !guards.is_empty() {
                return;
            }
        }

        // 1a-py. Python `any(c in bar for c in "'\"\\;")` negative char-denylist guard (safe on FALSE!)
        if fb.language == "python" && callee_lower == "any" && args.len() == 1 {
            let gen_txt = node_text(args[0]).trim();
            if let Some((before_for, after_for)) = gen_txt.split_once(" for ")
                && let Some((_, target_part)) = before_for.split_once(" in ")
                && let Some((_, chars_part)) = after_for.split_once(" in ")
            {
                let target_name = target_part.trim();
                let chars_lit = chars_part.trim();
                if is_simple_ident(target_name) && is_quoted_string_literal_text(chars_lit) {
                    let norm = normalize_var_name(fb.language, target_name);
                    if let Some(&v) = fb.var_ids.get(&norm) {
                        let unesc = charset::unescape_literal_bytes(&unquote_string(chars_lit));
                        let cs = charset::charset_excluding_bytes(&unesc);
                        let clear_mask = charset::hazards_cleared_by_charset(cs);
                        guards.push(GuardSpec {
                            var_id: v,
                            parent_var: fb.root_parent_var(v),
                            clear_mask,
                            charset_mask: Some(cs),
                            clear_typestate: 0,
                            remerge_base_var: None,
                            bash_http_scheme_checked: false,
                            trailing_only_nl: false,
                            on_true: negated,
                        });
                        return;
                    }
                }
            }
        }

        // 1a-c. Verified C/C++ `<ctype.h>` char-class validator functions in current file
        //       (e.g. `if (!is_valid(s)) return;`): emit their EXACT proven charset!
        if is_c_or_cpp(fb.language)
            && let Some(&cs) = fb.file_ctx.c_char_validators.get(&method)
            && let Some(&a0) = args.first()
            && let Some((v, pvar, _)) = resolve_guarded_target(fb, a0)
        {
            let clear_mask = charset::hazards_cleared_by_charset(cs);
            guards.push(GuardSpec {
                var_id: v,
                parent_var: pvar,
                clear_mask,
                charset_mask: Some(cs),
                clear_typestate: 0,
                remerge_base_var: None,
                bash_http_scheme_checked: false,
                trailing_only_nl: false,
                on_true: !negated,
            });
            return;
        }

        // 1b. Go `strings.ContainsAny(x, chars)` / `strings.Contains(x, "..")` -> negative substring guard!
        if callee_lower == "strings.containsany" && args.len() >= 2 {
            let chars_txt = node_text(args[1]).trim();
            if is_quoted_string_literal_text(chars_txt)
                && let Some((v, pvar, _)) = resolve_guarded_target(fb, args[0])
            {
                let unesc = charset::unescape_literal_bytes(&unquote_string(chars_txt));
                let cs = charset::charset_excluding_bytes(&unesc);
                let mut clear_mask = charset::hazards_cleared_by_charset(cs);
                if unesc.contains(&b'\r') || unesc.contains(&b'\n') {
                    clear_mask |= HAZ_HEADER | HAZ_LOGI;
                }
                if unesc.contains(&b'/') || unesc.contains(&b'\\') {
                    clear_mask |= HAZ_PATH;
                }
                // Safe on FALSE (`if strings.ContainsAny(x, ...) { return }`)
                guards.push(GuardSpec {
                    var_id: v,
                    parent_var: pvar,
                    clear_mask,
                    charset_mask: Some(cs),
                    clear_typestate: 0,
                    remerge_base_var: None,
                    bash_http_scheme_checked: false,
                    trailing_only_nl: false,
                    on_true: negated,
                });
                return;
            }
        }
        if callee_lower == "strings.contains" && args.len() >= 2 {
            let sub_txt = node_text(args[1]).trim();
            if is_quoted_string_literal_text(sub_txt)
                && let Some((v, pvar, _)) = resolve_guarded_target(fb, args[0])
            {
                let needle = unquote_string(sub_txt);
                let cs = charset::charset_for_removed_substring(&needle);
                let mut clear_mask = cs.map(charset::hazards_cleared_by_charset).unwrap_or(0);
                // Rejecting `".."` alone does NOT prevent leading `/` or `\` absolute path injection;
                // only single-byte `/` / `\` exclusion (handled via `charset_for_removed_substring`) narrows `HAZ_PATH`.
                if needle.contains('\r') || needle.contains('\n') {
                    clear_mask |= HAZ_HEADER | HAZ_LOGI;
                }
                if cs.is_some() || clear_mask != 0 {
                    guards.push(GuardSpec {
                        var_id: v,
                        parent_var: pvar,
                        clear_mask,
                        charset_mask: cs,
                        clear_typestate: 0,
                        remerge_base_var: None,
                        bash_http_scheme_checked: false,
                        trailing_only_nl: false,
                        on_true: negated,
                    });
                    return;
                }
            }
        }

        // 1c. Distinguish `bar.contains("..")` / `bar.includes("..")` (negative substring guard, safe on FALSE)
        //     from `ALLOWED.contains(bar)` / `set.has(bar)` / `["a","b"].includes(bar)` (allowlist guard, safe on TRUE)!
        if matches!(
            method_lower.as_str(),
            "contains" | "includes" | "has" | "include?"
        ) && args.len() == 1
        {
            let arg_txt = node_text(args[0]).trim();
            if is_quoted_string_literal_text(arg_txt) {
                // Negative substring guard: `if bar.contains("..") { return }` -> safe on FALSE!
                let needle = unquote_string(arg_txt);
                let target_info = parts
                    .receiver_node
                    .and_then(|rn| resolve_guarded_target(fb, rn))
                    .or_else(|| {
                        recv_opt.as_deref().and_then(|r| {
                            is_simple_ident(r.trim_start_matches('$')).then(|| {
                                let v = fb.get_or_alloc_var(r);
                                (v, fb.root_parent_var(v), fb.url_derived_vars.contains(&v))
                            })
                        })
                    });
                if let Some((v, pvar, _)) = target_info {
                    let cs = charset::charset_for_removed_substring(&needle);
                    let mut clear_mask = cs.map(charset::hazards_cleared_by_charset).unwrap_or(0);
                    // Rejecting `".."` alone does NOT prevent leading `/` or `\` absolute path injection.
                    if needle.contains('\r') || needle.contains('\n') {
                        clear_mask |= HAZ_HEADER | HAZ_LOGI;
                    }
                    if cs.is_some() || clear_mask != 0 {
                        guards.push(GuardSpec {
                            var_id: v,
                            parent_var: pvar,
                            clear_mask,
                            charset_mask: cs,
                            clear_typestate: 0,
                            remerge_base_var: None,
                            bash_http_scheme_checked: false,
                            trailing_only_nl: false,
                            on_true: negated,
                        });
                    }
                }
                return;
            }
            // Allowlist membership call: `set.contains(x)` / `set.has(x)` / `["a", "b"].includes(x)`
            if let Some((v, pvar, is_url)) = resolve_guarded_target(fb, args[0]) {
                let inline_lits = parts
                    .receiver_node
                    .and_then(extract_literal_allowlist_strings);
                let recv_var_id = recv_opt.as_deref().and_then(|r| {
                    is_simple_ident(r.trim_start_matches('$'))
                        .then(|| fb.var_ids.get(&normalize_var_name(fb.language, r)).copied())
                        .flatten()
                });
                let has_empty = inline_lits
                    .as_ref()
                    .is_some_and(|l| l.iter().any(String::is_empty))
                    || recv_var_id.is_some_and(|rv| fb.var_allowlist_has_empty.contains(&rv));
                if is_url && has_empty {
                    return;
                }
                let Some(cs) = inline_lits
                    .as_ref()
                    .and_then(|lits| charset::charset_for_literal_allowlist(lits))
                    .or_else(|| {
                        recv_opt
                            .as_deref()
                            .and_then(|r| fb.lookup_allowlist_charset(r))
                    })
                else {
                    // SOUNDNESS (Red-Team 5): require a proven constant allowlist (`cs.is_some()`) —
                    // NEVER clear hazards on dynamic containers like `req.body.includes(x)`!
                    return;
                };
                let clear_mask = if is_url && pvar.is_some() {
                    HAZ_SSRF | HAZ_REDIRECT
                } else {
                    ALL_INJECTION_HAZ
                };
                guards.push(GuardSpec {
                    var_id: v,
                    parent_var: pvar,
                    clear_mask,
                    charset_mask: if is_url && Some(v) == pvar {
                        None
                    } else {
                        Some(cs)
                    },
                    clear_typestate: 0,
                    remerge_base_var: None,
                    bash_http_scheme_checked: false,
                    trailing_only_nl: false,
                    on_true: !negated,
                });
                return;
            }
        }

        // 1d-fn. Built-in free-function numeric/boolean/ctype type-narrowing predicates:
        //        PHP `is_float($x)`, `is_int($x)`, `is_numeric($x)`, `is_bool($x)`, `ctype_digit($x)`,
        //        `ctype_alnum($x)`, `ctype_alpha($x)`; JS `Number.isInteger(x)`, `Number.isFinite(x)`.
        if args.len() == 1
            && let Some(type_cs) = match method_lower.as_str() {
                "is_int" | "is_integer" | "is_long" | "ctype_digit" | "isinteger" => {
                    Some(MapleCharSet128::digits().with_byte(b'-'))
                }
                "is_float" | "is_double" | "is_real" | "is_numeric" | "isfinite" => Some(
                    MapleCharSet128::digits()
                        .with_byte(b'-')
                        .with_byte(b'+')
                        .with_byte(b'.')
                        .with_byte(b'e')
                        .with_byte(b'E'),
                ),
                "is_bool" => Some(MapleCharSet128::alnum()),
                "ctype_alnum" => Some(MapleCharSet128::alnum()),
                "ctype_alpha" => Some(MapleCharSet128::alpha()),
                _ => None,
            }
            && (recv_opt.is_none()
                || matches!(
                    callee_lower.as_str(),
                    "number.isinteger" | "number.isfinite"
                ))
            && let Some((v, pvar, _)) = resolve_guarded_target(fb, args[0])
        {
            guards.push(GuardSpec {
                var_id: v,
                parent_var: pvar,
                clear_mask: ALL_INJECTION_HAZ,
                charset_mask: Some(type_cs),
                clear_typestate: 0,
                remerge_base_var: None,
                bash_http_scheme_checked: false,
                trailing_only_nl: false,
                on_true: !negated,
            });
            return;
        }

        // 1d-fn2. Negative string-type exclusion guard: PHP `if (is_string($x)) throw ...;`
        //         proves `$x` is NOT a raw user string on the FALSE branch (`on_true = negated`).
        if matches!(fb.language, "php" | "php_only")
            && recv_opt.is_none()
            && method_lower == "is_string"
            && args.len() == 1
            && let Some((v, pvar, _)) = resolve_guarded_target(fb, args[0])
        {
            guards.push(GuardSpec {
                var_id: v,
                parent_var: pvar,
                clear_mask: HAZ_SQLI | HAZ_XSS | HAZ_CMDI | HAZ_PATH | HAZ_SSRF | HAZ_REDIRECT,
                charset_mask: None,
                clear_typestate: 0,
                remerge_base_var: None,
                bash_http_scheme_checked: false,
                trailing_only_nl: false,
                on_true: negated,
            });
            return;
        }

        // 1d-path. Sound canonicalized path-containment prefix guards:
        //          - `Path.is_relative_to(base)`: requires canonicalized candidate + clean constant base.
        //          - `cand.startswith(base_sep)` / `cand.starts_with(base_sep)` / `cand.startsWith(base_sep)` /
        //            `str_starts_with(cand, base_sep)` / `strings.HasPrefix(cand, base_sep)`:
        //            requires canonicalized candidate + clean constant base WITH strict trailing directory
        //            separator (`/` / `\` / `File.separator` / `os.sep` / `path.sep` / `DIRECTORY_SEPARATOR`),
        //            OR Java `java.nio.file.Path.startsWith(Path)` (component-wise).
        //          Unverified prefix checks NEVER fall through to clear hazards!
        if matches!(
            method_lower.as_str(),
            "is_relative_to" | "startswith" | "starts_with" | "str_starts_with" | "hasprefix"
        ) {
            let is_rel_to = method_lower == "is_relative_to";
            let (cand_opt, base_txt_opt) =
                if matches!(method_lower.as_str(), "str_starts_with" | "hasprefix")
                    && args.len() >= 2
                {
                    (
                        resolve_guarded_target(fb, args[0]),
                        Some(node_text(args[1]).trim()),
                    )
                } else if args.len() == 1 {
                    let cand = parts
                        .receiver_node
                        .and_then(|rn| resolve_guarded_target(fb, rn))
                        .or_else(|| {
                            recv_opt.as_deref().and_then(|r| {
                                is_simple_ident(r.trim_start_matches('$')).then(|| {
                                    let v = fb.get_or_alloc_var(r);
                                    (v, fb.root_parent_var(v), fb.url_derived_vars.contains(&v))
                                })
                            })
                        });
                    (cand, Some(node_text(args[0]).trim()))
                } else {
                    (None, None)
                };
            if let (Some((v, pvar, is_url)), Some(base_txt)) = (cand_opt, base_txt_opt) {
                let is_canonicalized = fb.canonicalized_path_vars.contains(&v)
                    || pvar.is_some_and(|p| fb.canonicalized_path_vars.contains(&p));
                let is_java_nio_path_starts_with = fb.language == "java"
                    && method_lower == "startswith"
                    && recv_opt.as_deref().is_some_and(|r| {
                        let rl = r.to_ascii_lowercase();
                        !rl.contains(".getpath")
                            && !rl.contains(".getcanonicalpath")
                            && !rl.contains(".getabsolutepath")
                            && !rl.contains(".tostring")
                            && fb
                                .var_resolved_type
                                .get(&v)
                                .cloned()
                                .or_else(|| fb.lookup_var_type(Some(r)))
                                .is_some_and(|ty| ty.eq_ignore_ascii_case("Path"))
                    })
                    && is_clean_base_path_expr(fb, base_txt);
                let is_rust_path_starts_with = fb.language == "rust"
                    && method_lower == "starts_with"
                    && recv_opt.as_deref().is_some_and(|r| {
                        let rl = r.to_ascii_lowercase();
                        !rl.contains(".to_string")
                            && !rl.contains(".to_str")
                            && !rl.contains(".as_str")
                            && !rl.contains(".display")
                            && fb.path_vars.contains(&v)
                            && fb
                                .var_resolved_type
                                .get(&v)
                                .cloned()
                                .or_else(|| fb.lookup_var_type(Some(r)))
                                .is_some_and(|ty| is_exact_rust_path_type(&ty))
                    })
                    && parts.receiver_node.is_none_or(|rn| {
                        let rnl = node_text(rn).to_ascii_lowercase();
                        !rnl.contains(".to_string")
                            && !rnl.contains(".to_str")
                            && !rnl.contains(".as_str")
                            && !rnl.contains(".display")
                    })
                    && is_clean_base_path_expr(fb, base_txt);
                let base_ok =
                    if is_rel_to || is_java_nio_path_starts_with || is_rust_path_starts_with {
                        is_clean_base_path_expr(fb, base_txt)
                    } else {
                        is_clean_base_path_with_trailing_sep(fb, base_txt)
                    };
                if is_canonicalized && !is_url && !fb.url_derived_vars.contains(&v) && base_ok {
                    let remerge_base_var = resolve_typed_dir_param_base_var(fb, base_txt);
                    if remerge_base_var == Some(v) {
                        return;
                    }
                    guards.push(GuardSpec {
                        var_id: v,
                        parent_var: pvar,
                        clear_mask: HAZ_PATH,
                        charset_mask: None,
                        clear_typestate: 0,
                        remerge_base_var,
                        bash_http_scheme_checked: false,
                        trailing_only_nl: false,
                        on_true: !negated,
                    });
                }
            }
            return;
        }

        // 1e. Rust body-driven `#[derive(validator::Validate)]` guard:
        //     `if (Struct { field: &data }).validate().is_err() { return ...; }` or `.validate().is_ok()`.
        //     ONLY fires when the struct's `#[validate(custom(function = "f"))]` validator function `f`
        //     was body-proven in `fb.rust_validator_fn_charsets` (NEVER name-based!).
        if fb.language == "rust"
            && matches!(method_lower.as_str(), "is_err" | "is_ok")
            && args.is_empty()
            && let Some(rn) = parts.receiver_node
            && let Some(val_call) = decompose_call(unwrap_transparent_expr(rn))
            && split_callee(&val_call.callee_raw)
                .1
                .eq_ignore_ascii_case("validate")
        {
            let on_true_valid = if method_lower == "is_ok" {
                !negated
            } else {
                negated
            };
            if let Some(struct_rn) = val_call.receiver_node {
                let struct_unwrapped = unwrap_transparent_expr(struct_rn);
                if struct_unwrapped.kind() == "struct_expression"
                    && let Some(path_n) = child_of_kind(struct_unwrapped, "path")
                {
                    let ty_raw = node_text(path_n).trim();
                    let sname = ty_raw.rsplit("::").next().unwrap_or(ty_raw).trim();
                    let mut fstack = vec![struct_unwrapped];
                    while let Some(cur) = fstack.pop() {
                        if cur.kind() == "struct_expression_field" {
                            let fkids: Vec<_> = cur
                                .children()
                                .filter(|c| !node_text(*c).trim().is_empty())
                                .collect();
                            let (fname_opt, fval_opt) = if let Some(cp) =
                                fkids.iter().position(|c| node_text(*c).trim() == ":")
                            {
                                (
                                    fkids.first().map(|n| node_text(*n).trim()),
                                    fkids.get(cp + 1).copied(),
                                )
                            } else {
                                (
                                    fkids.first().map(|n| node_text(*n).trim()),
                                    fkids.first().copied(),
                                )
                            };
                            if let (Some(fname), Some(fval)) = (fname_opt, fval_opt)
                                && let Some(&cs) = fb
                                    .rust_validate_struct_fields
                                    .get(&(sname.to_string(), fname.to_string()))
                                && let Some((v, pvar, _)) = resolve_guarded_target(fb, fval)
                            {
                                let clear_mask = charset::hazards_cleared_by_charset(cs);
                                guards.push(GuardSpec {
                                    var_id: v,
                                    parent_var: pvar,
                                    clear_mask,
                                    charset_mask: Some(cs),
                                    clear_typestate: 0,
                                    remerge_base_var: None,
                                    bash_http_scheme_checked: false,
                                    trailing_only_nl: false,
                                    on_true: on_true_valid,
                                });
                            }
                            continue;
                        }
                        push_children_rev(&mut fstack, cur);
                    }
                }
            }
            return;
        }

        // 1d. Built-in exact stdlib character-class predicate guards (`x.isalnum()`, `x.isalpha()`,
        //     `x.isdigit()`, `x.isnumeric()`, `x.isdecimal()`, `c.is_ascii_alphanumeric()`, etc.)
        if let Some(cs) = charset::charset_for_builtin_sanitizer(&callee_lower)
            && catalog::classify_guard_predicate(&callee_raw, &method).is_some()
        {
            let target_info = parts
                .receiver_node
                .and_then(|rn| resolve_guarded_target(fb, rn))
                .or_else(|| {
                    recv_opt.as_deref().and_then(|r| {
                        is_simple_ident(r.trim_start_matches('$')).then(|| {
                            let v = fb.get_or_alloc_var(r);
                            (v, fb.root_parent_var(v), fb.url_derived_vars.contains(&v))
                        })
                    })
                })
                .or_else(|| {
                    (args.len() == 1)
                        .then(|| resolve_guarded_target(fb, args[0]))
                        .flatten()
                });
            if let Some((v, pvar, _)) = target_info {
                guards.push(GuardSpec {
                    var_id: v,
                    parent_var: pvar,
                    clear_mask: charset::hazards_cleared_by_charset(cs),
                    charset_mask: Some(cs),
                    clear_typestate: 0,
                    remerge_base_var: None,
                    bash_http_scheme_checked: false,
                    trailing_only_nl: false,
                    on_true: !negated,
                });
                return;
            }
        }

        // 1d-eq. Exact constant-literal string equality methods (`"true".equals(x)`,
        //        `x.equals("true")`, `"true".equalsIgnoreCase(x)`, `string.Equals(x, "true")`):
        //        Strictly requires ONE side to be a quoted string literal and the OTHER to be a
        //        resolved variable, enforcing the exact same Challenger 4.4 / Red-Team 3 laws as `==`.
        if matches!(method_lower.as_str(), "equals" | "equalsignorecase")
            && matches!(args.len(), 1 | 2)
        {
            let fold_case = method_lower == "equalsignorecase";
            let lit_and_target = if args.len() == 1 {
                let a0_t = node_text(args[0]).trim();
                let r_t = recv_opt.as_deref().map(str::trim).unwrap_or("");
                if is_quoted_string_literal_text(r_t) {
                    resolve_guarded_target(fb, args[0]).map(|t| (unquote_string(r_t), t))
                } else if is_quoted_string_literal_text(a0_t) {
                    let recv_target = parts
                        .receiver_node
                        .and_then(|rn| resolve_guarded_target(fb, rn))
                        .or_else(|| {
                            is_simple_ident(r_t.trim_start_matches('$')).then(|| {
                                let v = fb.get_or_alloc_var(r_t);
                                (v, fb.root_parent_var(v), fb.url_derived_vars.contains(&v))
                            })
                        });
                    recv_target.map(|t| (unquote_string(a0_t), t))
                } else {
                    None
                }
            } else {
                // Static 2-arg `String.Equals(x, "lit")` / `Objects.equals("lit", x)`
                let a0_t = node_text(args[0]).trim();
                let a1_t = node_text(args[1]).trim();
                if is_quoted_string_literal_text(a0_t) {
                    resolve_guarded_target(fb, args[1]).map(|t| (unquote_string(a0_t), t))
                } else if is_quoted_string_literal_text(a1_t) {
                    resolve_guarded_target(fb, args[0]).map(|t| (unquote_string(a1_t), t))
                } else {
                    None
                }
            };
            if let Some((lit, (v, pvar, is_url_host))) = lit_and_target {
                let is_empty_str = lit.is_empty();
                let is_scheme = fb.url_scheme_vars.contains(&v);
                let mut cs = MapleCharSet128::from_bytes(lit.as_bytes());
                if fold_case {
                    let mut folded = cs;
                    for b in b'a'..=b'z' {
                        let up = b - 32;
                        if cs.contains_byte(b) || cs.contains_byte(up) {
                            folded = folded.with_byte(b).with_byte(up);
                        }
                    }
                    cs = folded;
                }
                let (eff_pvar, clear_mask, eff_cs) = if is_scheme {
                    (None, 0, Some(cs))
                } else if is_empty_str {
                    (
                        None,
                        if is_url_host { 0 } else { ALL_INJECTION_HAZ },
                        Some(cs),
                    )
                } else if is_url_host && pvar.is_some() {
                    let c = if Some(v) == pvar { None } else { Some(cs) };
                    (pvar, HAZ_SSRF | HAZ_REDIRECT, c)
                } else {
                    (pvar, ALL_INJECTION_HAZ, Some(cs))
                };
                if clear_mask != 0 || eff_cs.is_some() {
                    guards.push(GuardSpec {
                        var_id: v,
                        parent_var: eff_pvar,
                        clear_mask,
                        charset_mask: eff_cs,
                        clear_typestate: 0,
                        remerge_base_var: None,
                        bash_http_scheme_checked: false,
                        trailing_only_nl: false,
                        on_true: !negated,
                    });
                    return;
                }
            }
        }

        // 1e. Exact catalog stdlib character-class guard predicates (never blind names or unverified methods)
        if let Some(clear_mask) = catalog::classify_guard_predicate(&callee_raw, &method) {
            let mut targets: Vec<(u16, Option<u16>, bool)> = Vec::new();
            if let Some(rn) = parts.receiver_node
                && let Some(t) = resolve_guarded_target(fb, rn)
            {
                targets.push(t);
            } else if let Some(ref recv) = recv_opt
                && is_simple_ident(recv.trim_start_matches('$'))
                && !recv.chars().all(|c| c.is_uppercase() || c == '_')
            {
                let v = fb.get_or_alloc_var(recv);
                let is_url = fb.url_derived_vars.contains(&v);
                targets.push((v, fb.root_parent_var(v), is_url));
            }
            for &arg in &args {
                if let Some(t) = resolve_guarded_target(fb, arg)
                    && !targets.iter().any(|(vid, _, _)| *vid == t.0)
                {
                    targets.push(t);
                }
            }
            let guard_cs = charset::charset_for_builtin_sanitizer(&callee_lower);
            for (v, pvar, _) in targets {
                guards.push(GuardSpec {
                    var_id: v,
                    parent_var: pvar,
                    clear_mask,
                    charset_mask: guard_cs,
                    clear_typestate: 0,
                    remerge_base_var: None,
                    bash_http_scheme_checked: false,
                    trailing_only_nl: false,
                    on_true: !negated,
                });
            }
            return;
        }

        // 1f. MNET0002 unseen boolean guard predicates (`is_allowed_origin(target)`,
        //     `host_in_allowlist(host)`, `validator.is_allowed_redirect(target)`, etc.)
        //     Skip if the callee is defined locally in the current file (unverified local helper)
        //     or is a generic substring/prefix/suffix/charset-bypass string method (NEVER promote
        //     `endsWith("example.com")`, `contains(...)`, `isascii()`, or `equals(...)`!).
        if fb.file_ctx.defined_fns.contains(&method)
            || matches!(
                method_lower.as_str(),
                "endswith"
                    | "ends_with"
                    | "hassuffix"
                    | "startswith"
                    | "starts_with"
                    | "hasprefix"
                    | "contains"
                    | "includes"
                    | "indexof"
                    | "find"
                    | "substr"
                    | "substring"
                    | "slice"
                    | "isascii"
                    | "equals"
                    | "equalsignorecase"
            )
        {
            return;
        }
        let recv_type_opt = fb.lookup_var_type(recv_opt.as_deref());
        let lang = if fb.language == "php_only" {
            "php"
        } else {
            fb.language
        };
        let mut has_url_arg = false;
        let mut targets: Vec<(u16, Option<u16>, bool)> = Vec::new();
        if let Some(rn) = parts.receiver_node
            && let Some(t) = resolve_guarded_target(fb, rn)
        {
            has_url_arg |= t.2;
            targets.push(t);
        } else if let Some(ref recv) = recv_opt
            && is_simple_ident(recv.trim_start_matches('$'))
            && !recv.chars().all(|c| c.is_uppercase() || c == '_')
            && !is_static_namespace_receiver(recv)
        {
            let v = fb.get_or_alloc_var(recv);
            let is_url = fb.url_derived_vars.contains(&v);
            has_url_arg |= is_url;
            targets.push((v, fb.root_parent_var(v), is_url));
        }
        let arg_count = args.len();
        for arg in args {
            if let Some(t) = resolve_guarded_target(fb, arg) {
                has_url_arg |= t.2;
                if !targets.iter().any(|(vid, _, _)| *vid == t.0) {
                    targets.push(t);
                }
            }
        }
        if !targets.is_empty() {
            let feat_input = mnet::CallFeatureInput {
                callee_name: &method,
                receiver_raw: recv_opt.as_deref().unwrap_or(""),
                receiver_type: recv_type_opt.as_deref().unwrap_or(""),
                arg_count,
                lang,
                has_url_arg,
                is_in_condition: true,
                ..Default::default()
            };
            if matches!(
                mnet::infer_unseen_api(&feat_input),
                Some(mnet::InferredApiRole::GuardPredicate)
            ) {
                let (clear_mask, guard_cs) =
                    mnet_guard_mask_and_charset(&callee_lower, has_url_arg);
                for (v, pvar, is_url) in targets {
                    let mut mask = clear_mask;
                    if is_url {
                        mask |= HAZ_SSRF | HAZ_REDIRECT;
                    }
                    guards.push(GuardSpec {
                        var_id: v,
                        parent_var: pvar,
                        clear_mask: mask,
                        charset_mask: Some(guard_cs),
                        clear_typestate: 0,
                        remerge_base_var: None,
                        bash_http_scheme_checked: false,
                        trailing_only_nl: false,
                        on_true: !negated,
                    });
                }
            }
        }
        return;
    }

    // 2. Python/C# two-token `not in` (`[lhs, "not", "in", rhs]`) and `is not None` / `is not null`
    if kids.len() == 4 {
        let op1 = node_text(kids[1]).trim();
        let op2 = node_text(kids[2]).trim();
        if op1 == "not" && op2 == "in" {
            extract_in_guard(fb, kids[0], kids[3], !negated, guards);
            return;
        }
        if op1 == "is" && op2 == "not" && matches!(node_text(kids[3]).trim(), "None" | "null") {
            if let Some((v, _, _)) = resolve_guarded_target(fb, kids[0]) {
                if let Some(&(src_v, cs)) = fb.var_parse_proof.get(&v) {
                    guards.push(GuardSpec {
                        var_id: src_v,
                        parent_var: fb.root_parent_var(src_v),
                        clear_mask: charset::hazards_cleared_by_charset(cs),
                        charset_mask: Some(cs),
                        clear_typestate: 0,
                        remerge_base_var: None,
                        bash_http_scheme_checked: false,
                        trailing_only_nl: false,
                        on_true: !negated,
                    });
                }
                guards.push(GuardSpec {
                    var_id: v,
                    parent_var: None,
                    clear_mask: 0,
                    charset_mask: None,
                    clear_typestate: TS_MAYBE_NULL,
                    remerge_base_var: None,
                    bash_http_scheme_checked: false,
                    trailing_only_nl: false,
                    on_true: !negated,
                });
            }
            return;
        }
    }

    // 3. Binary comparisons: Bash `=~` / glob, `in`, `is None`, `==`, `!=`
    if kids.len() >= 3 {
        let op = node_text(kids[1]).trim();
        let lhs_t = node_text(kids[0]).trim();
        let rhs_t = node_text(kids[2]).trim();

        // 3a. Bash `[[ "$x" =~ $re ]]` / `[[ ! "$x" =~ $re ]]`
        //     SOUNDNESS: In Bash, QUOTING the RHS of `=~` (`[[ "$x" =~ "$re" ]]` or `[[ "$x" =~ "^[0-9]+$" ]]`)
        //     disables regex matching and performs an unanchored LITERAL SUBSTRING match!
        //     STRICTLY REJECT quoted RHS expressions and dynamic/tainted pattern variables!
        if fb.language == "bash" && op == "=~" {
            if rhs_t.starts_with('"') || rhs_t.starts_with('\'') {
                return;
            }
            if let Some((v, pvar, is_url)) = resolve_guarded_target(fb, kids[0]) {
                let pat_opt = if let Some(rest) = rhs_t.strip_prefix('$') {
                    let var_n = rest
                        .strip_prefix('{')
                        .and_then(|s| s.strip_suffix('}'))
                        .unwrap_or(rest)
                        .trim();
                    let norm = normalize_var_name(fb.language, var_n);
                    fb.var_ids.get(&norm).and_then(|rv| {
                        let is_untainted = fb.var_source_mask.get(rv).copied().unwrap_or(0) == 0
                            && !fb.var_param_origin.contains_key(rv);
                        is_untainted
                            .then(|| fb.var_const_str.get(rv).cloned())
                            .flatten()
                    })
                } else {
                    Some(rhs_t.to_string())
                };
                if let Some(pat) = pat_opt {
                    let is_http_scheme =
                        charset::is_anchored_http_scheme_regex_for_lang(&pat, fb.language);
                    if let Some(cs) = charset::compile_anchored_regex_charset_for_lang(
                        &pat,
                        fb.language,
                        true,
                        true,
                    ) {
                        let mut clear_mask = charset::hazards_cleared_by_charset(cs);
                        if is_url {
                            clear_mask |= HAZ_SSRF | HAZ_REDIRECT;
                        }
                        guards.push(GuardSpec {
                            var_id: v,
                            parent_var: pvar,
                            clear_mask,
                            charset_mask: Some(cs),
                            clear_typestate: 0,
                            remerge_base_var: None,
                            bash_http_scheme_checked: is_http_scheme,
                            trailing_only_nl: false,
                            on_true: !negated,
                        });
                    } else if is_http_scheme {
                        guards.push(GuardSpec {
                            var_id: v,
                            parent_var: None,
                            clear_mask: 0,
                            charset_mask: None,
                            clear_typestate: 0,
                            remerge_base_var: None,
                            bash_http_scheme_checked: true,
                            trailing_only_nl: false,
                            on_true: !negated,
                        });
                    }
                }
            }
            return;
        }

        // 3b. Bash `[[ "$x" == /var/app/data/* ]]` / `[[ "$x" != *..* ]]` / `[[ "$x" == *@* ]]` / `[[ "$x" == "lit" ]]`
        if fb.language == "bash" && matches!(op, "==" | "=" | "!=") {
            if let Some((v, pvar, _)) = resolve_guarded_target(fb, kids[0]) {
                let is_eq = matches!(op, "==" | "=");
                let rhs_unq = unquote_string(rhs_t);
                // SOUNDNESS: Require UNQUOTED `rhs_t == "*@*"`! In Bash `[[ "$x" == "*@*" ]]`,
                // quotes disable globbing and match the literal 3-char string `"*@*"`, allowing
                // `"evil.com@api.example.com"` to bypass!
                if rhs_t == "*@*" {
                    // Negative userinfo `@` glob (`[[ "$_authority" == *@* ]]` -> `@`-free on false!)
                    let no_at_cs =
                        MapleCharSet128::ALL.difference(MapleCharSet128::from_bytes(b"@"));
                    guards.push(GuardSpec {
                        var_id: v,
                        parent_var: None,
                        clear_mask: 0,
                        charset_mask: Some(no_at_cs),
                        clear_typestate: 0,
                        remerge_base_var: None,
                        bash_http_scheme_checked: false,
                        trailing_only_nl: false,
                        on_true: if is_eq { negated } else { !negated },
                    });
                } else if rhs_unq.contains("..") {
                    // Negative traversal glob (`[[ "$x" == *..* ]]` -> safe on false; `!= *..*` -> safe on true)
                    guards.push(GuardSpec {
                        var_id: v,
                        parent_var: pvar,
                        clear_mask: HAZ_PATH,
                        charset_mask: None,
                        clear_typestate: 0,
                        remerge_base_var: None,
                        bash_http_scheme_checked: false,
                        trailing_only_nl: false,
                        on_true: if is_eq { negated } else { !negated },
                    });
                } else if rhs_unq.ends_with('*') && rhs_unq.starts_with('/') {
                    // Prefix directory glob (`[[ "$x" == /var/app/data/* ]]`)
                    guards.push(GuardSpec {
                        var_id: v,
                        parent_var: pvar,
                        clear_mask: HAZ_PATH,
                        charset_mask: None,
                        clear_typestate: 0,
                        remerge_base_var: None,
                        bash_http_scheme_checked: false,
                        trailing_only_nl: false,
                        on_true: if is_eq { !negated } else { negated },
                    });
                } else if !rhs_unq.contains('*')
                    && !rhs_unq.contains('?')
                    && !rhs_unq.starts_with('$')
                {
                    let cs = MapleCharSet128::from_bytes(rhs_unq.as_bytes());
                    guards.push(GuardSpec {
                        var_id: v,
                        parent_var: pvar,
                        clear_mask: ALL_INJECTION_HAZ,
                        charset_mask: Some(cs),
                        clear_typestate: 0,
                        remerge_base_var: None,
                        bash_http_scheme_checked: false,
                        trailing_only_nl: false,
                        on_true: if is_eq { !negated } else { negated },
                    });
                }
            }
            return;
        }

        if op == "in" {
            extract_in_guard(fb, kids[0], kids[2], negated, guards);
        } else if op == "is" && matches!(rhs_t, "None" | "null") {
            if let Some((v, _, _)) = resolve_guarded_target(fb, kids[0]) {
                if let Some(&(src_v, cs)) = fb.var_parse_proof.get(&v) {
                    guards.push(GuardSpec {
                        var_id: src_v,
                        parent_var: fb.root_parent_var(src_v),
                        clear_mask: charset::hazards_cleared_by_charset(cs),
                        charset_mask: Some(cs),
                        clear_typestate: 0,
                        remerge_base_var: None,
                        bash_http_scheme_checked: false,
                        trailing_only_nl: false,
                        on_true: negated,
                    });
                }
                guards.push(GuardSpec {
                    var_id: v,
                    parent_var: None,
                    clear_mask: 0,
                    charset_mask: None,
                    clear_typestate: TS_MAYBE_NULL,
                    remerge_base_var: None,
                    bash_http_scheme_checked: false,
                    trailing_only_nl: false,
                    on_true: negated,
                });
            }
        } else if matches!(op, "==" | "===" | "!=" | "!==") {
            let is_eq = matches!(op, "==" | "===");
            let effective_on_true = if is_eq { !negated } else { negated };

            // C `strcmp(x, "lit") == 0` / `!= 0` and POSIX `regexec(&re, x, ...) == 0` / `!= 0`
            if rhs_t == "0"
                && try_extract_c_zero_return_guard(fb, kids[0], effective_on_true, guards)
            {
                return;
            }
            if lhs_t == "0"
                && try_extract_c_zero_return_guard(fb, kids[2], effective_on_true, guards)
            {
                return;
            }

            // Boolean/integer-result predicate comparisons:
            // `preg_match($re, $x) == 1` / `=== 1` / `!= 0` / `!== 0` / `== true` (and negated `== 0` / `!== 1` / `== false`)
            let lhs_call = decompose_call(unwrap_transparent_expr(kids[0]));
            let rhs_call = decompose_call(unwrap_transparent_expr(kids[2]));
            if lhs_call.is_some()
                && matches!(rhs_t, "1" | "true" | "True" | "0" | "false" | "False")
            {
                let rhs_truthy = matches!(rhs_t, "1" | "true" | "True");
                let call_negated = if rhs_truthy {
                    !effective_on_true
                } else {
                    effective_on_true
                };
                extract_guard_sanitizers_rec(fb, kids[0], call_negated, guards, depth + 1);
                return;
            }
            if rhs_call.is_some()
                && matches!(lhs_t, "1" | "true" | "True" | "0" | "false" | "False")
            {
                let lhs_truthy = matches!(lhs_t, "1" | "true" | "True");
                let call_negated = if lhs_truthy {
                    !effective_on_true
                } else {
                    effective_on_true
                };
                extract_guard_sanitizers_rec(fb, kids[2], call_negated, guards, depth + 1);
                return;
            }

            // Nullability, derived-parse non-null proof & Go error-validator guard
            // (`parsedNum != null` / `err == nil` / `p == NULL` / `p == nullptr` / `p == 0`)
            if (matches!(
                rhs_t,
                "None" | "null" | "nil" | "undefined" | "NULL" | "nullptr"
            ) || (is_c_or_cpp(fb.language) && rhs_t == "0"))
                && let Some((v, _, _)) = resolve_guarded_target(fb, kids[0])
            {
                if let Some(&(src_v, cs)) = fb.var_parse_proof.get(&v) {
                    guards.push(GuardSpec {
                        var_id: src_v,
                        parent_var: fb.root_parent_var(src_v),
                        clear_mask: charset::hazards_cleared_by_charset(cs),
                        charset_mask: Some(cs),
                        clear_typestate: 0,
                        remerge_base_var: None,
                        bash_http_scheme_checked: false,
                        trailing_only_nl: false,
                        on_true: !effective_on_true,
                    });
                }
                if let Some(&(target_v, pvar, clear_mask, cs_opt)) = fb.var_err_validator.get(&v) {
                    guards.push(GuardSpec {
                        var_id: target_v,
                        parent_var: pvar,
                        clear_mask,
                        charset_mask: cs_opt,
                        clear_typestate: 0,
                        remerge_base_var: None,
                        bash_http_scheme_checked: false,
                        trailing_only_nl: false,
                        on_true: effective_on_true,
                    });
                }
                guards.push(GuardSpec {
                    var_id: v,
                    parent_var: None,
                    clear_mask: 0,
                    charset_mask: None,
                    clear_typestate: TS_MAYBE_NULL,
                    remerge_base_var: None,
                    bash_http_scheme_checked: false,
                    trailing_only_nl: false,
                    on_true: !effective_on_true,
                });
                if is_c_or_cpp(fb.language) {
                    guards.push(GuardSpec {
                        var_id: v,
                        parent_var: None,
                        clear_mask: 0,
                        charset_mask: None,
                        clear_typestate: TS_ALLOCATED,
                        remerge_base_var: None,
                        bash_http_scheme_checked: false,
                        trailing_only_nl: false,
                        on_true: effective_on_true,
                    });
                }
                return;
            }
            if (matches!(
                lhs_t,
                "None" | "null" | "nil" | "undefined" | "NULL" | "nullptr"
            ) || (is_c_or_cpp(fb.language) && lhs_t == "0"))
                && let Some((v, _, _)) = resolve_guarded_target(fb, kids[2])
            {
                if let Some(&(src_v, cs)) = fb.var_parse_proof.get(&v) {
                    guards.push(GuardSpec {
                        var_id: src_v,
                        parent_var: fb.root_parent_var(src_v),
                        clear_mask: charset::hazards_cleared_by_charset(cs),
                        charset_mask: Some(cs),
                        clear_typestate: 0,
                        remerge_base_var: None,
                        bash_http_scheme_checked: false,
                        trailing_only_nl: false,
                        on_true: !effective_on_true,
                    });
                }
                if let Some(&(target_v, pvar, clear_mask, cs_opt)) = fb.var_err_validator.get(&v) {
                    guards.push(GuardSpec {
                        var_id: target_v,
                        parent_var: pvar,
                        clear_mask,
                        charset_mask: cs_opt,
                        clear_typestate: 0,
                        remerge_base_var: None,
                        bash_http_scheme_checked: false,
                        trailing_only_nl: false,
                        on_true: effective_on_true,
                    });
                }
                guards.push(GuardSpec {
                    var_id: v,
                    parent_var: None,
                    clear_mask: 0,
                    charset_mask: None,
                    clear_typestate: TS_MAYBE_NULL,
                    remerge_base_var: None,
                    bash_http_scheme_checked: false,
                    trailing_only_nl: false,
                    on_true: !effective_on_true,
                });
                if is_c_or_cpp(fb.language) {
                    guards.push(GuardSpec {
                        var_id: v,
                        parent_var: None,
                        clear_mask: 0,
                        charset_mask: None,
                        clear_typestate: TS_ALLOCATED,
                        remerge_base_var: None,
                        bash_http_scheme_checked: false,
                        trailing_only_nl: false,
                        on_true: effective_on_true,
                    });
                }
                return;
            }
            // `dirname(p) !== base` / `path.dirname(p) === base` / `os.path.dirname(p) == base`:
            // SOUNDNESS (Red-Team 4):
            // 1. Require RHS `base` to be a proven clean constant path (reject `path.dirname(p) === req.query.dir`!).
            // 2. Require `p` to be canonicalized (`canonicalized_path_vars`, e.g. `path.resolve`/`realpath`),
            //    since `dirname("/var/data/..") === "/var/data"` escapes into `/var` on uncanonicalized paths!
            // 3. Do NOT claim `p` lacks `/` or `\` (clear ONLY `HAZ_PATH` with `charset_mask: None`).
            let dirname_target =
                |fb: &mut FnBuilder<'_>, n: NodeRef<'_, '_>| -> Option<(u16, Option<u16>)> {
                    let call = decompose_call(unwrap_transparent_expr(n))?;
                    let cl = call.callee_raw.to_ascii_lowercase();
                    if matches!(
                        cl.as_str(),
                        "dirname" | "path.dirname" | "os.path.dirname" | "filepath.dir"
                    ) && call.args.len() == 1
                    {
                        let (v, pvar, _) = resolve_guarded_target(fb, call.args[0])?;
                        return Some((v, pvar));
                    }
                    None
                };
            let is_clean_const_path = |fb: &FnBuilder<'_>, n: NodeRef<'_, '_>| -> bool {
                let t = node_text(unwrap_transparent_expr(n)).trim();
                if is_quoted_string_literal_text(t) {
                    return true;
                }
                if is_simple_ident(t.trim_start_matches('$')) {
                    let norm = normalize_var_name(fb.language, t);
                    if let Some(&bv) = fb.var_ids.get(&norm) {
                        return fb.var_const_str.contains_key(&bv)
                            && fb.var_source_mask.get(&bv).copied().unwrap_or(0) == 0
                            && !fb.var_param_origin.contains_key(&bv);
                    }
                }
                false
            };
            let dir_pair = dirname_target(fb, kids[0])
                .map(|t| (t, kids[2]))
                .or_else(|| dirname_target(fb, kids[2]).map(|t| (t, kids[0])));
            if let Some(((v, pvar), base_node)) = dir_pair {
                if is_clean_const_path(fb, base_node) && fb.canonicalized_path_vars.contains(&v) {
                    guards.push(GuardSpec {
                        var_id: v,
                        parent_var: pvar,
                        clear_mask: HAZ_PATH,
                        charset_mask: None,
                        clear_typestate: 0,
                        remerge_base_var: None,
                        bash_http_scheme_checked: false,
                        trailing_only_nl: false,
                        on_true: effective_on_true,
                    });
                }
                return;
            }

            // Constant-literal equality guard (`x == "safe"` or `u.hostname == "api.example.com"`)
            // SOUNDNESS (Challenger 4.4 / Red-Team 3):
            // - NEVER propagate empty-string `""` equality to a derived parent variable `pvar`!
            // - NEVER clear SSRF/Redirect on scheme-only (`url_scheme_vars`, e.g. `parsed.scheme == "https"`)!
            // - NEVER narrow the full URL `u`'s charset when checking a URL host component!
            if is_const_literal_text(rhs_t)
                && let Some((v, pvar, is_url_host)) = resolve_guarded_target(fb, kids[0])
            {
                let unq_opt = is_quoted_string_literal_text(rhs_t).then(|| unquote_string(rhs_t));
                let is_empty_str = unq_opt.as_deref() == Some("");
                let is_scheme = fb.url_scheme_vars.contains(&v);
                let cs = unq_opt
                    .as_deref()
                    .map(|u| MapleCharSet128::from_bytes(u.as_bytes()));
                let (eff_pvar, clear_mask, eff_cs) = if is_scheme {
                    (None, 0, cs)
                } else if is_empty_str {
                    (None, if is_url_host { 0 } else { ALL_INJECTION_HAZ }, cs)
                } else if is_url_host && pvar.is_some() {
                    let c = if Some(v) == pvar { None } else { cs };
                    (pvar, HAZ_SSRF | HAZ_REDIRECT, c)
                } else {
                    (pvar, ALL_INJECTION_HAZ, cs)
                };
                if clear_mask != 0 || eff_cs.is_some() {
                    guards.push(GuardSpec {
                        var_id: v,
                        parent_var: eff_pvar,
                        clear_mask,
                        charset_mask: eff_cs,
                        clear_typestate: 0,
                        remerge_base_var: None,
                        bash_http_scheme_checked: false,
                        trailing_only_nl: false,
                        on_true: effective_on_true,
                    });
                }
            } else if is_const_literal_text(lhs_t)
                && let Some((v, pvar, is_url_host)) = resolve_guarded_target(fb, kids[2])
            {
                let unq_opt = is_quoted_string_literal_text(lhs_t).then(|| unquote_string(lhs_t));
                let is_empty_str = unq_opt.as_deref() == Some("");
                let is_scheme = fb.url_scheme_vars.contains(&v);
                let cs = unq_opt
                    .as_deref()
                    .map(|u| MapleCharSet128::from_bytes(u.as_bytes()));
                let (eff_pvar, clear_mask, eff_cs) = if is_scheme {
                    (None, 0, cs)
                } else if is_empty_str {
                    (None, if is_url_host { 0 } else { ALL_INJECTION_HAZ }, cs)
                } else if is_url_host && pvar.is_some() {
                    let c = if Some(v) == pvar { None } else { cs };
                    (pvar, HAZ_SSRF | HAZ_REDIRECT, c)
                } else {
                    (pvar, ALL_INJECTION_HAZ, cs)
                };
                if clear_mask != 0 || eff_cs.is_some() {
                    guards.push(GuardSpec {
                        var_id: v,
                        parent_var: eff_pvar,
                        clear_mask,
                        charset_mask: eff_cs,
                        clear_typestate: 0,
                        remerge_base_var: None,
                        bash_http_scheme_checked: false,
                        trailing_only_nl: false,
                        on_true: effective_on_true,
                    });
                }
            }
        } else if is_c_or_cpp(fb.language) && matches!(op, "<" | "<=" | ">" | ">=") {
            // C/C++ upper-bounds guards clearing `HAZ_MEM_OOB`:
            // `n < cap`, `n <= cap`, `if (n >= cap) return;`, `if (n > sizeof(buf)) return;`,
            // `if (strlen(s) >= sizeof(buf)) return;`
            let resolve_len_or_var = |fb: &mut FnBuilder<'_>, n: NodeRef<'_, '_>| -> Option<u16> {
                if let Some((v, _, _)) = resolve_guarded_target(fb, n) {
                    return Some(v);
                }
                if let Some(parts) = decompose_call(unwrap_transparent_expr(n))
                    && matches!(
                        parts.callee_raw.to_ascii_lowercase().as_str(),
                        "strlen" | "strnlen" | "std::strlen"
                    )
                    && let Some(&a0) = parts.args.first()
                    && let Some((v, _, _)) = resolve_guarded_target(fb, a0)
                {
                    return Some(v);
                }
                None
            };
            let is_non_pos_literal = |s: &str| {
                let t = s.trim();
                t == "0" || t.starts_with('-')
            };
            let is_pos_bound_expr = |s: &str| {
                let t = s.trim();
                t.starts_with("sizeof")
                    || t.parse::<i64>().is_ok_and(|v| v > 0)
                    || (!is_non_pos_literal(t) && !t.is_empty())
            };
            let lhs_is_bound_const =
                lhs_t.starts_with("sizeof") || lhs_t.parse::<i64>().is_ok_and(|v| v > 0);

            if !lhs_is_bound_const
                && is_pos_bound_expr(rhs_t)
                && let Some(v) = resolve_len_or_var(fb, kids[0])
            {
                // `v < cap` / `v <= cap` -> bounded on TRUE; `v > cap` / `v >= cap` -> bounded on FALSE
                let bounded_on_true = matches!(op, "<" | "<=");
                guards.push(GuardSpec {
                    var_id: v,
                    parent_var: fb.root_parent_var(v),
                    clear_mask: HAZ_MEM_OOB,
                    charset_mask: None,
                    clear_typestate: 0,
                    remerge_base_var: None,
                    bash_http_scheme_checked: false,
                    trailing_only_nl: false,
                    on_true: if bounded_on_true { !negated } else { negated },
                });
            } else if lhs_is_bound_const && let Some(v) = resolve_len_or_var(fb, kids[2]) {
                // `cap > v` / `cap >= v` -> bounded on TRUE; `cap < v` / `cap <= v` -> bounded on FALSE
                let bounded_on_true = matches!(op, ">" | ">=");
                guards.push(GuardSpec {
                    var_id: v,
                    parent_var: fb.root_parent_var(v),
                    clear_mask: HAZ_MEM_OOB,
                    charset_mask: None,
                    clear_typestate: 0,
                    remerge_base_var: None,
                    bash_http_scheme_checked: false,
                    trailing_only_nl: false,
                    on_true: if bounded_on_true { !negated } else { negated },
                });
            }
        }
    }
}

/// Handles both allowlist membership (`x in ("a", "b")`, `u.netloc in ALLOWED`) and
/// negative substring guards (`'../' in bar`, `'\n' in header`).
fn extract_in_guard(
    fb: &mut FnBuilder<'_>,
    lhs: NodeRef<'_, '_>,
    rhs: NodeRef<'_, '_>,
    negated: bool,
    guards: &mut Vec<GuardSpec>,
) {
    let lhs_t = node_text(lhs).trim();
    let rhs_t = node_text(rhs).trim();

    // Case 1: Negative substring guard (`if '../' in bar: return`) -> safe on FALSE!
    if is_quoted_string_literal_text(lhs_t)
        && let Some((v, pvar, _)) = resolve_guarded_target(fb, rhs)
    {
        let needle = unquote_string(lhs_t);
        let cs = charset::charset_for_removed_substring(&needle);
        let clear_mask = cs.map(charset::hazards_cleared_by_charset).unwrap_or(0);
        if cs.is_some() || clear_mask != 0 {
            guards.push(GuardSpec {
                var_id: v,
                parent_var: pvar,
                clear_mask,
                charset_mask: cs,
                clear_typestate: 0,
                remerge_base_var: None,
                bash_http_scheme_checked: false,
                trailing_only_nl: false,
                on_true: negated,
            });
        }
        return;
    }

    // Case 2: Allowlist membership (`if x not in ("a", "b"): return` / `if u.netloc not in ['google.com']: return`
    //         or `if x in CLEAN_COLLECTION:` where `CLEAN_COLLECTION` carries zero attacker taint!)
    let target_opt = resolve_guarded_target(fb, lhs).or_else(|| {
        let unwrapped = unwrap_transparent_expr(lhs);
        if let Some((obj_node, key_node)) = decompose_subscript(unwrapped)
            && extract_static_key_bytes(key_node).is_some()
        {
            resolve_guarded_target(fb, obj_node)
        } else {
            None
        }
    });
    if let Some((v, pvar, is_url)) = target_opt {
        let inline_lits = extract_literal_allowlist_strings(rhs);
        let rhs_var_id = is_simple_ident(rhs_t.trim_start_matches('$'))
            .then(|| {
                fb.var_ids
                    .get(&normalize_var_name(fb.language, rhs_t))
                    .copied()
            })
            .flatten();
        let has_empty = inline_lits
            .as_ref()
            .is_some_and(|l| l.iter().any(String::is_empty))
            || rhs_var_id.is_some_and(|rv| fb.var_allowlist_has_empty.contains(&rv));
        if is_url && has_empty {
            return;
        }
        // SOUNDNESS (Red-Team 5): require a proven constant collection allowlist (`cs.is_some()`)!
        // Rejects `x in self.user_list`, `x in "abc; id"`, and untrusted dynamic containers!
        let Some(cs) = inline_lits
            .as_ref()
            .and_then(|lits| charset::charset_for_literal_allowlist(lits))
            .or_else(|| {
                is_simple_ident(rhs_t)
                    .then(|| fb.lookup_allowlist_charset(rhs_t))
                    .flatten()
            })
        else {
            return;
        };
        let clear_mask = if is_url && pvar.is_some() {
            HAZ_SSRF | HAZ_REDIRECT
        } else {
            ALL_INJECTION_HAZ
        };
        guards.push(GuardSpec {
            var_id: v,
            parent_var: pvar,
            clear_mask,
            charset_mask: if is_url && Some(v) == pvar {
                None
            } else {
                Some(cs)
            },
            clear_typestate: 0,
            remerge_base_var: None,
            bash_http_scheme_checked: false,
            trailing_only_nl: false,
            on_true: !negated,
        });
    }
}

/// Extracts a quoted regex literal from an inline compiled-regex receiver expression such as
/// `regexp.MustCompile("^[a-z]+$")` or `Pattern.compile("^[a-z]+$")`.
fn extract_inline_regex_arg(language: &str, recv_text: &str) -> Option<String> {
    let open = recv_text.find('(')?;
    let close = recv_text.rfind(')')?;
    if close <= open + 1 {
        return None;
    }
    let inner = recv_text[open + 1..close].trim();
    if is_quoted_string_literal_text(inner) {
        Some(unquote_regex_literal_for_lang(language, inner))
    } else {
        None
    }
}

/// Validates C++ `std::regex` flags (ISO C++ §28.13).
/// Strictly permits ONLY ECMAScript / POSIX Extended grammar flags and case/optimization
/// modifiers (`ecmascript`, `extended`, `icase`, `nosubs`, `optimize`, `collate`).
/// Rejects `multiline`, `basic`, `grep`, `egrep`, `awk`, and any unknown/dynamic expressions:
/// - `grep` / `egrep` treat `\n` as alternation `|` (opening unanchored branches),
/// - `basic` / `grep` use POSIX BRE where `+`, `?`, `|`, `(`, `)` are literal characters,
/// - `awk` has non-standard escape/octal semantics.
pub(super) fn is_safe_cpp_regex_flags(flags_opt: Option<&str>) -> bool {
    let Some(raw) = flags_opt else {
        return true;
    };
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return true;
    }
    trimmed.split('|').all(|part| {
        let tok = part
            .trim()
            .trim_matches(['(', ')'])
            .trim()
            .to_ascii_lowercase();
        if tok.contains("multiline") {
            return false;
        }
        let leaf = tok.rsplit("::").next().unwrap_or(&tok).trim();
        matches!(
            leaf,
            "ecmascript" | "extended" | "icase" | "nosubs" | "optimize" | "collate"
        )
    })
}

/// Extracts `(pattern, flags_provably_safe)` from a C++ `std::regex(pat[, flags])` or `(pat[, flags])`
/// text, supporting optional constant flags while strictly rejecting `multiline`, `basic`/`grep`/`egrep`/`awk`,
/// 3-argument overloads, and dynamic flags.
pub(super) fn extract_inline_cpp_regex_arg(language: &str, text: &str) -> Option<(String, bool)> {
    let open = text.find('(')?;
    let close = text.rfind(')')?;
    if close <= open + 1 {
        return None;
    }
    let inner = text[open + 1..close].trim();
    let args = split_top_level_commas(inner);
    let pat_raw = args.first()?.trim();
    if !is_quoted_string_literal_text(pat_raw) {
        return None;
    }
    let pat = unquote_regex_literal_for_lang(language, pat_raw);
    let flags_ok = args.len() <= 2 && is_safe_cpp_regex_flags(args.get(1).copied());
    Some((pat, flags_ok))
}

/// Rejects POSIX BRE patterns containing unescaped ERE metacharacters outside `[...]`.
pub(super) fn is_posix_bre_unambiguous_pattern(pat: &str) -> bool {
    let bytes = pat.as_bytes();
    let mut i = 0usize;
    let mut in_class = false;
    while i < bytes.len() {
        let b = bytes[i];
        if b == b'\\' {
            i += 2;
            continue;
        }
        if in_class {
            if b == b']' {
                in_class = false;
            }
            i += 1;
            continue;
        }
        if b == b'[' {
            in_class = true;
            i += 1;
            continue;
        }
        if matches!(b, b'+' | b'?' | b'|' | b'(' | b')' | b'{' | b'}') {
            return false;
        }
        i += 1;
    }
    true
}

/// RFC 3986 §3.2 exact origin prefix check: `http://host[:port]/` or `https://host[:port]/`
/// where authority has a non-empty host (rejecting userinfo `@`, empty-host `:8080`, and invalid
/// ports) and is strictly terminated by `/` (so any suffix lies in the path/query/fragment of
/// that fixed origin, preventing SSRF host/scheme takeover).
fn is_rfc3986_origin_prefix(s: &str) -> bool {
    let rest = if let Some(r) = s.strip_prefix("https://") {
        r
    } else if let Some(r) = s.strip_prefix("http://") {
        r
    } else {
        return false;
    };
    let Some(slash_pos) = rest.find('/') else {
        return false;
    };
    let authority = &rest[..slash_pos];
    if authority.is_empty() || authority.contains("..") {
        return false;
    }
    let valid_port = |port: &str| {
        !port.is_empty() && port.len() <= 5 && port.bytes().all(|b| b.is_ascii_digit())
    };
    if let Some(after_open) = authority.strip_prefix('[') {
        let Some((ipv6, after_close)) = after_open.split_once(']') else {
            return false;
        };
        if ipv6.is_empty()
            || !ipv6
                .bytes()
                .all(|b| b.is_ascii_hexdigit() || matches!(b, b':' | b'.'))
            || !ipv6.bytes().any(|b| b.is_ascii_hexdigit())
        {
            return false;
        }
        return after_close.is_empty() || after_close.strip_prefix(':').is_some_and(valid_port);
    }
    if authority.contains('[') || authority.contains(']') {
        return false;
    }
    let (host, port_opt) = match authority.split_once(':') {
        Some((h, p)) => (h, Some(p)),
        None => (authority, None),
    };
    if let Some(port) = port_opt
        && !valid_port(port)
    {
        return false;
    }
    !host.is_empty()
        && !host.starts_with('.')
        && !host.ends_with('.')
        && !host.starts_with('-')
        && !host.ends_with('-')
        && host
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'-'))
        && host.bytes().any(|b| b.is_ascii_alphanumeric())
}

/// Collects free identifier names inside `node`, skipping member/field/method names on the RHS
/// of `.` / `->` / `::` (e.g. `_html.data()` yields `_html`, NOT `data`, preventing false lambda
/// capture of an unrelated outer variable named `data`!).
pub(super) fn collect_free_identifiers_vec(node: NodeRef<'_, '_>) -> Vec<String> {
    let mut out = Vec::new();
    let mut stack = vec![node];
    while let Some(cur) = stack.pop() {
        let ck = cur.kind();
        if matches!(ck, "field_expression" | "member_expression" | "attribute") {
            let fkids: Vec<_> = cur
                .children()
                .filter(|c| !node_text(*c).trim().is_empty())
                .collect();
            if fkids.len() >= 3 && matches!(node_text(fkids[1]).trim(), "." | "->" | "::") {
                stack.push(fkids[0]);
                continue;
            }
        }
        if is_ident_kind(ck) {
            let t = node_text(cur).trim();
            if !t.is_empty() {
                out.push(t.to_string());
            }
            continue;
        }
        push_children_rev(&mut stack, cur);
    }
    out
}

/// Checks whether a lowercase CGI header string begins with an HTTP redirect directive
/// (`Location:` or `Refresh: ... url=`).
pub(super) fn is_cgi_redirect_header_text(lower: &str) -> bool {
    let trimmed = lower.trim_start();
    trimmed.starts_with("location:")
        || (trimmed.starts_with("refresh:") && trimmed.contains("url="))
}

/// Returns `true` when a class method body has a `return` statement returning a member field of
/// its enclosing class (e.g. `return v;` or `return this->v;` / `return self.v;` where `v` is a
/// declared class field and not shadowed by a formal parameter or literal).
/// Returns `Some(field)` ONLY when a zero-arg method body contains **EXACTLY ONE** executable
/// statement and that single statement is strictly `return $this->field;` / `return this.field;`
/// (zero assignments, zero calls, zero conditionals/loops, zero extra statements, zero nested fns).
/// Any method with side effects, mutations, or sinks returns `None` so normal `OP_CALL_SUMMARY`
/// executes the full method body!
pub(super) fn extract_direct_returned_this_field(body: NodeRef<'_, '_>) -> Option<String> {
    let mut ret_node: Option<NodeRef<'_, '_>> = None;
    let mut stack = vec![body];
    while let Some(cur) = stack.pop() {
        let txt = node_text(cur).trim();
        if txt.is_empty() || matches!(txt, "{" | "}" | ";") {
            continue;
        }
        let ck = cur.kind();
        if is_return_node(cur) {
            if ret_node.is_some() {
                return None;
            }
            ret_node = Some(cur);
            continue;
        }
        if matches!(
            ck,
            "block"
                | "statement_block"
                | "compound_statement"
                | "statements"
                | "statements_body"
                | "statement"
                | "statement_node"
                | "matched_statement"
                | "simple_statement"
                | "non_if_statement"
                | "method_body"
        ) {
            push_children_rev(&mut stack, cur);
            continue;
        }
        // Any non-return statement (assignment, call, if/while/for/try, nested fn, etc.) disqualifies!
        return None;
    }
    let ret = ret_node?;
    // Ensure the return expression itself contains no nested calls or assignments
    let mut rstack = vec![ret];
    while let Some(rcur) = rstack.pop() {
        if matches!(
            rcur.kind(),
            "call_expression"
                | "function_call_expression"
                | "member_call_expression"
                | "arguments"
                | "argument_list"
                | "assignment_operator"
        ) {
            return None;
        }
        push_children_rev(&mut rstack, rcur);
    }
    let mut expr_txt = node_text(ret).trim();
    if let Some(rest) = expr_txt.strip_prefix("return") {
        expr_txt = rest.trim().trim_end_matches(';').trim();
    }
    let field = expr_txt
        .strip_prefix("$this->")
        .or_else(|| expr_txt.strip_prefix("this->"))
        .or_else(|| expr_txt.strip_prefix("this."))
        .or_else(|| expr_txt.strip_prefix("self."))?
        .trim();
    is_simple_ident(field).then(|| field.to_string())
}

pub(super) fn method_returns_class_field(
    language: &str,
    body: NodeRef<'_, '_>,
    class_fields: &[HashMap<String, String>],
    params: &[(String, String)],
) -> bool {
    let param_set: HashSet<String> = params
        .iter()
        .map(|(p, _)| normalize_var_name(language, p))
        .collect();
    let mut stack = vec![body];
    while let Some(cur) = stack.pop() {
        if is_return_node(cur) {
            let mut expr_txt = node_text(cur).trim();
            if let Some(rest) = expr_txt.strip_prefix("return") {
                expr_txt = rest.trim().trim_end_matches(';').trim();
            }
            if let Some(field) = expr_txt
                .strip_prefix("this->")
                .or_else(|| expr_txt.strip_prefix("this."))
                .or_else(|| expr_txt.strip_prefix("self."))
                .or_else(|| expr_txt.strip_prefix("$this->"))
            {
                let f = field.trim();
                let base_f = f.split('[').next().unwrap_or(f).trim();
                if is_simple_ident(base_f) {
                    return true;
                }
            }
            if !class_fields.is_empty()
                && is_simple_ident(expr_txt)
                && !param_set.contains(&normalize_var_name(language, expr_txt))
            {
                let norm = normalize_var_name(language, expr_txt);
                if class_fields.iter().any(|m| m.contains_key(&norm)) {
                    return true;
                }
            }
            continue;
        }
        push_children_rev(&mut stack, cur);
    }
    false
}

/// Parses a single ASCII character literal (`'&'`, `'<'`, `'\''`, `'\"'`, `'\\'`, `'\n'`, `'\r'`, `'\t'`, `'\0'`).
fn parse_single_ascii_char_literal(raw: &str) -> Option<u8> {
    let t = raw.trim();
    let inner = t.strip_prefix('\'')?.strip_suffix('\'')?;
    let bytes = inner.as_bytes();
    if bytes.len() == 1 && bytes[0] < 128 && bytes[0] != b'\\' {
        return Some(bytes[0]);
    }
    if bytes.len() == 2 && bytes[0] == b'\\' {
        return match bytes[1] {
            b'\'' => Some(b'\''),
            b'"' => Some(b'"'),
            b'\\' => Some(b'\\'),
            b'n' => Some(b'\n'),
            b'r' => Some(b'\r'),
            b't' => Some(b'\t'),
            b'0' => Some(0),
            _ => None,
        };
    }
    None
}

/// Checks if a statement node is strictly an append of a constant string literal to `out_var`:
/// `out += "lit";` or `out.append("lit");`, returning `(out_var_name, unquoted_literal)`.
fn parse_const_append_stmt(stmt: NodeRef<'_, '_>) -> Option<(String, String)> {
    let raw = node_text(stmt)
        .trim()
        .trim_start_matches('{')
        .trim_end_matches('}')
        .trim()
        .trim_end_matches(';')
        .trim();
    if let Some((lhs, rhs)) = raw.split_once("+=") {
        let out_name = lhs.trim();
        let rhs_t = rhs.trim();
        if is_simple_ident(out_name) && is_quoted_string_literal_text(rhs_t) {
            return Some((out_name.to_string(), unquote_string(rhs_t)));
        }
    }
    if let Some((recv, rest)) = raw.split_once(".append(")
        && let Some(arg) = rest.strip_suffix(')')
    {
        let out_name = recv.trim();
        let arg_t = arg.trim();
        if is_simple_ident(out_name) && is_quoted_string_literal_text(arg_t) {
            return Some((out_name.to_string(), unquote_string(arg_t)));
        }
    }
    None
}

/// Checks if a statement node is strictly an append of loop char `char_var` to `out_var`:
/// `out.push_back(c);` or `out += c;`, returning `out_var_name`.
fn parse_char_passthrough_append_stmt(stmt: NodeRef<'_, '_>, char_var: &str) -> Option<String> {
    let raw = node_text(stmt)
        .trim()
        .trim_start_matches('{')
        .trim_end_matches('}')
        .trim()
        .trim_end_matches(';')
        .trim();
    if raw.contains(';') {
        return None;
    }
    if let Some((lhs, rhs)) = raw.split_once("+=") {
        let out_name = lhs.trim();
        if is_simple_ident(out_name) && rhs.trim() == char_var {
            return Some(out_name.to_string());
        }
    }
    if let Some((recv, rest)) = raw.split_once(".push_back(")
        && let Some(arg) = rest.strip_suffix(')')
    {
        let out_name = recv.trim();
        if is_simple_ident(out_name) && arg.trim() == char_var {
            return Some(out_name.to_string());
        }
    }
    None
}

/// Universal Character-Escaping Loop Theorem:
/// Proves the exact output `MapleCharSet128` of a single-pass character-escaping `for (char c : src)`
/// loop targeting a freshly clean/empty string variable `out`:
/// ```cpp
/// for (char _c : data) {
///     if (_c == '&') arg += "&amp;";
///     else if (_c == '<') arg += "&lt;";
///     ...
///     else arg.push_back(_c);
/// }
/// ```
/// Every escaped byte `b` is removed from `AllASCII`, and every byte appearing in any constant
/// replacement literal `repl_i` is unioned back in: `surv = (ALL \ Escaped) ∪ Chars(repl)`.
/// Soundness: if `out` was already tainted, if any branch is dynamic/missing, or if any replacement
/// literal re-introduces a breakout character, returns `false` (or retains that character in `surv`).
pub(super) fn try_lower_char_escape_loop(
    fb: &mut FnBuilder<'_>,
    char_var: &str,
    src_v: u16,
    body_node: NodeRef<'_, '_>,
    span: (u32, u32),
) -> bool {
    if !is_c_or_cpp(fb.language) {
        return false;
    }
    // Unwrap block `{ if (...) ... }` and C++ statement wrappers (`matched_statement`,
    // `non_control_statement`, `statement`, `compound_statement`) down to the concrete `if_statement`.
    fn unwrap_to_concrete_if<'t, 'g>(mut n: NodeRef<'t, 'g>) -> Option<NodeRef<'t, 'g>> {
        for _ in 0..16 {
            if matches!(
                n.kind(),
                "if_statement" | "open_if_statement" | "matched_if_only" | "unmatched_if_statement"
            ) {
                return Some(n);
            }
            let non_empty: Vec<_> = n
                .children()
                .filter(|c| !matches!(node_text(*c).trim(), "" | "{" | "}" | "else"))
                .collect();
            if non_empty.len() == 1 {
                n = non_empty[0];
                continue;
            }
            let stmts = flatten_stmt_wrappers(n);
            if stmts.len() == 1 && stmts[0].kind() != n.kind() {
                n = stmts[0];
                continue;
            }
            break;
        }
        matches!(
            n.kind(),
            "if_statement" | "open_if_statement" | "matched_if_only" | "unmatched_if_statement"
        )
        .then_some(n)
    }
    let Some(mut cur_if) = unwrap_to_concrete_if(body_node) else {
        return false;
    };
    let mut out_name: Option<String> = None;
    let mut escaped_bytes: Vec<u8> = Vec::new();
    let mut repl_cs = MapleCharSet128::EMPTY;
    let mut saw_final_else = false;

    for _ in 0..32 {
        let kids: Vec<_> = cur_if.children().collect();
        let mut cond_node = None;
        let mut then_node = None;
        let mut else_node = None;
        let mut saw_else_kw = false;
        for &ch in &kids {
            let ck = ch.kind();
            let ct = node_text(ch).trim();
            if matches!(ct, "if" | "(" | ")" | "") {
                continue;
            }
            if ct == "else" {
                saw_else_kw = true;
                continue;
            }
            if saw_else_kw || ck.contains("else") {
                else_node = Some(ch);
                break;
            }
            if cond_node.is_none() {
                cond_node = Some(ch);
            } else if then_node.is_none() {
                then_node = Some(ch);
            }
        }
        let (Some(cn), Some(tn)) = (cond_node, then_node) else {
            return false;
        };
        // Condition MUST be strictly `char_var == '<ascii_char>'` or `'<ascii_char>' == char_var`
        let ctxt = node_text(cn)
            .trim()
            .trim_start_matches('(')
            .trim_end_matches(')')
            .trim();
        let Some((lhs, rhs)) = ctxt.split_once("==") else {
            return false;
        };
        if rhs.starts_with('=') {
            return false;
        }
        let escaped_b = if lhs.trim() == char_var {
            parse_single_ascii_char_literal(rhs)
        } else if rhs.trim() == char_var {
            parse_single_ascii_char_literal(lhs)
        } else {
            None
        };
        let Some(eb) = escaped_b else {
            return false;
        };
        // Then-branch MUST strictly append a constant string literal to `out_name`
        let Some((oname, repl_lit)) = parse_const_append_stmt(tn) else {
            return false;
        };
        if let Some(ref existing) = out_name {
            if existing != &oname {
                return false;
            }
        } else {
            out_name = Some(oname);
        }
        escaped_bytes.push(eb);
        let repl_bytes = charset::unescape_literal_bytes(&repl_lit);
        repl_cs = repl_cs.union(MapleCharSet128::from_bytes(&repl_bytes));

        let Some(en) = else_node else {
            return false;
        };
        // Unwrap `else_clause` / `matched_statement` wrappers on the else branch
        if let Some(next_if) = unwrap_to_concrete_if(en) {
            cur_if = next_if;
            continue;
        }
        let mut inner_else = en;
        for _ in 0..8 {
            let ekids: Vec<_> = inner_else
                .children()
                .filter(|c| !matches!(node_text(*c).trim(), "" | "else"))
                .collect();
            if ekids.len() == 1 {
                inner_else = ekids[0];
            } else {
                break;
            }
        }
        let Some(else_out) = parse_char_passthrough_append_stmt(inner_else, char_var) else {
            return false;
        };
        if out_name.as_deref() != Some(else_out.as_str()) {
            return false;
        }
        saw_final_else = true;
        break;
    }

    let (Some(out_var_name), true) = (out_name, saw_final_else) else {
        return false;
    };
    if escaped_bytes.is_empty() {
        return false;
    }
    let out_var = fb.get_or_alloc_var(&out_var_name);
    // Soundness: `out` MUST NOT already carry untrusted source taint, parameter origin,
    // call return value, copy-alias origin, non-empty constant prefix, or any prior
    // non-constant IR write before the escaping loop!
    if fb.var_source_mask.get(&out_var).copied().unwrap_or(0) != 0
        || fb.var_param_origin.contains_key(&out_var)
        || fb.var_from_call.contains_key(&out_var)
        || fb.copy_alias_parent.contains_key(&out_var)
        || fb.block_insts.iter().any(|blk| {
            blk.iter().any(|(inst, _)| {
                inst.dst == out_var && !matches!(inst.op, OP_KILL | OP_NOP | OP_TYPESTATE)
            })
        })
    {
        return false;
    }
    if fb
        .var_const_str
        .get(&out_var)
        .is_some_and(|s| !s.is_empty())
    {
        return false;
    }

    let escaped_cs = MapleCharSet128::from_bytes(&escaped_bytes);
    let surv_cs = MapleCharSet128 {
        lo: MapleCharSet128::ALL.lo & !escaped_cs.lo,
        hi: MapleCharSet128::ALL.hi & !escaped_cs.hi,
    }
    .union(repl_cs);
    let clear_mask = charset::hazards_cleared_by_charset(surv_cs);

    fb.invalidate_copy_aliases(out_var);
    fb.c_uninit_vars.remove(&out_var);
    fb.var_const_str.remove(&out_var);
    let tmp = fb.alloc_tmp();
    fb.emit(
        MapleInst {
            op: OP_COPY,
            aux: 0,
            dst: tmp,
            src1: src_v,
            src2: 0,
            imm: 0,
        },
        span,
    );
    fb.emit_copy_metadata(tmp, src_v);
    let narrowed = if clear_mask != 0 {
        let sv = fb.alloc_tmp();
        fb.emit(
            MapleInst {
                op: OP_SANITIZE,
                aux: 0,
                dst: sv,
                src1: tmp,
                src2: 0,
                imm: clear_mask,
            },
            span,
        );
        sv
    } else {
        tmp
    };
    let mask_idx = fb.intern_charset_mask(surv_cs);
    fb.emit(
        MapleInst {
            op: OP_CHARSET_INTERSECT,
            aux: 0,
            dst: out_var,
            src1: narrowed,
            src2: 0,
            imm: mask_idx,
        },
        span,
    );
    fb.emit_copy_metadata(out_var, tmp);
    let prev_san = fb.var_sanitize_mask.get(&tmp).copied().unwrap_or(0);
    fb.var_sanitize_mask.insert(out_var, prev_san | clear_mask);
    true
}

/// Body-driven proof for a local Rust validator function of the shape:
///   `fn check(v: &str) -> Result<(), E> { static RE = LazyLock::new(|| Regex::new(pat).unwrap()); if RE.is_match(v) { Ok(()) } else { Err(...) } }`
///
/// SOUNDNESS (Anti-Whack-a-Mole Law 2):
/// - NEVER trusts function names; inspects EVERY statement in the CST body!
/// - Rejects ANY early-exit / control-flow / `Ok(` statement in `stmts` (e.g.
///   `if v.starts_with("admin:") { return Ok(()); }` BEFORE `RE.is_match(v)`!).
/// - Compiles `pat` via `charset::compile_anchored_regex_charset_for_lang(pat, "rust", true, true)`
///   (rejecting unanchored patterns, `(?m)`, `(?x)`, top-level `^a|b$`, `.` wildcard!).
/// - Verifies that the function returns `Ok(...)` ONLY in the `RE.is_match(param)` true branch
///   and `Err(...)` in the false branch!
pub(super) fn prove_rust_regex_validator_fn(
    fn_node: NodeRef<'_, '_>,
) -> Option<(String, MapleCharSet128)> {
    let (fn_name, params, body_opt) = extract_function_parts("rust", fn_node)?;
    if params.len() != 1 {
        return None;
    }
    let param_name = params[0].0.trim();
    if param_name.is_empty() {
        return None;
    }
    let body = body_opt?;
    let (stmts, tail) = flatten_rust_block_items(body);

    // Inspect EVERY leading statement: ONLY pure `use`/`type`/`empty` items or pure
    // `static`/`const`/`let` regex declarations with NO control-flow or `Ok`/`return` are allowed!
    let mut local_regexes: HashMap<String, MapleCharSet128> = HashMap::new();
    for &st in &stmts {
        let unwrapped_st = if st.kind() == "statement" {
            st.children()
                .find(|c| !node_text(*c).trim().is_empty())
                .unwrap_or(st)
        } else {
            st
        };
        let sk = unwrapped_st.kind();
        if matches!(
            sk,
            "use_item" | "type_item" | "alias_item" | "empty_statement"
        ) {
            continue;
        }
        if !matches!(sk, "static_item" | "const_item" | "let_statement") {
            // Reject ANY `if`, `match`, loop, `return`, or arbitrary expression statement!
            return None;
        }
        let st_txt = node_text(unwrapped_st);
        if st_txt.contains("return") || st_txt.contains("Ok(") {
            return None;
        }
        // Reject arbitrary `let`/`const`/`static` statements (e.g. `let v = "safe";` shadowing the param!):
        // ONLY pure `Regex::new` / `RegexBuilder::new` declarations are permitted before the branch.
        if !(st_txt.contains("Regex::new") || st_txt.contains("RegexBuilder::new")) {
            return None;
        }
        let pat_str = extract_rust_regex_new_pattern(unwrapped_st)?;
        let cs = charset::compile_anchored_regex_charset_for_lang(&pat_str, "rust", true, true)?;
        let ikids: Vec<_> = unwrapped_st
            .children()
            .filter(|c| !node_text(*c).trim().is_empty())
            .collect();
        let eq_pos = ikids.iter().position(|c| node_text(*c).trim() == "=")?;
        let id_n = ikids[..eq_pos]
            .iter()
            .copied()
            .find_map(|c| find_first(c, |n| n.kind() == "ident_name" || is_ident_kind(n.kind())))?;
        let rname = node_text(id_n).trim().to_string();
        if rname.is_empty() || rname == "_" || rname == param_name {
            return None;
        }
        local_regexes.insert(rname, cs);
    }
    if local_regexes.is_empty() {
        return None;
    }

    // Verify trailing expression is `if RE.is_match(param) { Ok(()) } else { Err(...) }`
    // with NO `else if` chain and strictly `Ok(...)` on the matching arm / `Err(...)` on the other.
    let tail_node = tail?;
    let tail_unwrapped = unwrap_transparent_expr(tail_node);
    if is_if_node(tail_unwrapped) {
        let kids: Vec<_> = tail_unwrapped
            .children()
            .filter(|c| !node_text(*c).trim().is_empty())
            .collect();
        let mut cond_n = None;
        let mut then_n = None;
        let mut else_n = None;
        let mut saw_else = false;
        for &ch in &kids {
            let ct = node_text(ch).trim();
            if matches!(ct, "if" | "(" | ")" | "") {
                continue;
            }
            if ct == "else" {
                saw_else = true;
                continue;
            }
            if saw_else {
                else_n = Some(ch);
                break;
            }
            if cond_n.is_none() {
                cond_n = Some(ch);
            } else if then_n.is_none() {
                then_n = Some(ch);
            }
        }
        let then_node = then_n?;
        let else_node = else_n?;
        // Reject `else if ...` chains!
        if !is_block_container(then_node.kind()) || !is_block_container(else_node.kind()) {
            return None;
        }
        let cond_txt = node_text(cond_n?).trim();
        let then_txt = node_text(then_node).trim();
        let else_txt = node_text(else_node).trim();
        let is_neg = cond_txt.starts_with('!');
        let clean_cond = cond_txt.trim_start_matches('!').trim();
        for (rname, &cs) in &local_regexes {
            let expected_call_a = format!("{rname}.is_match({param_name})");
            let expected_call_b = format!("{rname}.is_match(&{param_name})");
            if clean_cond == expected_call_a || clean_cond == expected_call_b {
                let ok_branch = if is_neg { else_txt } else { then_txt };
                let err_branch = if is_neg { then_txt } else { else_txt };
                if ok_branch.contains("Ok(")
                    && !ok_branch.contains("Err(")
                    && err_branch.contains("Err(")
                    && !err_branch.contains("Ok(")
                {
                    return Some((fn_name, cs));
                }
            }
        }
    }
    None
}

/// Inspects a Rust `struct_item` decorated with `#[derive(...Validate...)]` and records
/// `(StructName, field_name) -> proven_cs` for fields whose `#[validate(custom(function = "f"))]`
/// points to a body-proven validator function `f` in `fb.rust_validator_fn_charsets`.
pub(super) fn record_rust_validate_struct_fields(
    fb: &mut FnBuilder<'_>,
    struct_node: NodeRef<'_, '_>,
) {
    let Some(sname_n) = struct_node
        .children()
        .find(|c| c.kind() == "ident_name" || is_ident_kind(c.kind()))
    else {
        return;
    };
    let sname = node_text(sname_n).trim().to_string();
    if sname.is_empty() {
        return;
    }
    let mut stack = vec![struct_node];
    while let Some(cur) = stack.pop() {
        if cur.kind() == "field" {
            let ftxt = node_text(cur);
            if let Some(fn_idx) = ftxt.find("function") {
                let after = &ftxt[fn_idx + "function".len()..];
                if let Some(eq_idx) = after.find('=') {
                    let rhs = after[eq_idx + 1..].trim_start();
                    if let Some(after_q) = rhs.strip_prefix('"')
                        && let Some(end_q) = after_q.find('"')
                    {
                        let target_fn = after_q[..end_q].trim();
                        if let Some(&cs) = fb.rust_validator_fn_charsets.get(target_fn) {
                            // Extract the struct field identifier (child `member_ident` before `:`)
                            if let Some(mnode) = cur.children().find(|c| c.kind() == "member_ident")
                            {
                                let fname = node_text(mnode).trim().to_string();
                                if !fname.is_empty() {
                                    fb.rust_validate_struct_fields
                                        .insert((sname.clone(), fname), cs);
                                }
                            }
                        }
                    }
                }
            }
            continue;
        }
        push_children_rev(&mut stack, cur);
    }
}
