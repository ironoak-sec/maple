//! Balanced-token-tree lowering for Ironoak's Kotlin, Swift, and Ruby flat grammars.

use super::*;

// -----------------------------------------------------------------------------
// Flat-Item Lowerer for Kotlin, Swift, and Ruby
// -----------------------------------------------------------------------------

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum FlatLang {
    Kotlin,
    Swift,
    Ruby,
}

pub(super) fn lower_flat_file<'t, 'g>(
    file: &mut LoweredFile,
    top: &mut FnBuilder<'_>,
    root: NodeRef<'t, 'g>,
    lang: FlatLang,
) {
    let items = flatten_flat_items(root, lang);
    let mut class_stack = Vec::new();
    let mut class_fields: Vec<HashMap<String, String>> = Vec::new();
    lower_flat_top_items(file, top, &mut class_stack, &mut class_fields, &items, lang);
}

fn flatten_flat_items<'t, 'g>(node: NodeRef<'t, 'g>, lang: FlatLang) -> Vec<NodeRef<'t, 'g>> {
    let mut out = Vec::new();
    let mut stack = vec![node];
    while let Some(cur) = stack.pop() {
        let unwrap = match lang {
            FlatLang::Kotlin | FlatLang::Swift => {
                matches!(
                    cur.kind(),
                    "source_file" | "_items_opt" | "_items" | "_item"
                )
            }
            FlatLang::Ruby => matches!(
                cur.kind(),
                "_body_opt" | "_body_items" | "_body_item" | "program" | "method_parameters"
            ),
        };
        if unwrap {
            push_children_rev(&mut stack, cur);
        } else {
            out.push(cur);
        }
    }
    out
}

fn flat_block_inner<'t, 'g>(node: NodeRef<'t, 'g>, lang: FlatLang) -> Vec<NodeRef<'t, 'g>> {
    match lang {
        FlatLang::Kotlin | FlatLang::Swift => {
            if let Some(opt) = node.children().find(|c| c.kind() == "_items_opt") {
                flatten_flat_items(opt, lang)
            } else {
                Vec::new()
            }
        }
        FlatLang::Ruby => {
            if let Some(opt) = node.children().find(|c| c.kind() == "_body_opt") {
                flatten_flat_items(opt, lang)
            } else if matches!(
                node.kind(),
                "_body_opt" | "_body_items" | "_body_item" | "program" | "method_parameters"
            ) {
                flatten_flat_items(node, lang)
            } else {
                Vec::new()
            }
        }
    }
}

/// For Ruby 3.0 endless methods (`def foo(x) = expr`), Ironoak parses `[kw_def, def_header, endless_eq]`
/// as `method_definition` with no `_body_opt` child, followed by the body expression tokens as siblings
/// on the same line. Returns `(body_end, next_i)` where `next_i` skips any terminating `;`.
fn find_ruby_endless_method_body_end(items: &[NodeRef<'_, '_>], def_idx: usize) -> (usize, usize) {
    let end_row = items[def_idx].end_position().row;
    let mut j = def_idx + 1;
    while j < items.len() {
        if node_text(items[j]).trim() == ";" {
            return (j, j + 1);
        }
        if items[j].start_position().row != end_row {
            return (j, j);
        }
        j += 1;
    }
    (j, j)
}

/// Strictly extracts a constant string-collection allowlist `(charset, has_empty)` from the RHS
/// of an **immutable** Swift `let` or Kotlin `val` property declaration.
///
/// SOUNDNESS:
/// - Swift: ONLY accepts `["a", "b"]` or `Set(["a", "b"])` with ALL static, non-interpolated
///   string literals (Swift `Array`/`Set` are value types so `let` is deeply immutable).
/// - Kotlin: ONLY accepts immutable stdlib factories `setOf("a", "b")`, `listOf("a", "b")`,
///   `Set.of("a", "b")`, `List.of("a", "b")` with ALL static, non-interpolated string literals.
///   STRICTLY REJECTS `mutableSetOf`, `mutableListOf`, `hashSetOf`, `linkedSetOf`, `HashSet`,
///   `LinkedHashSet`, `ArrayList`, `arrayOf`, and any non-string literal or variable!
fn extract_immutable_flat_allowlist_rhs(
    mut rhs: &[NodeRef<'_, '_>],
    lang: FlatLang,
) -> Option<(MapleCharSet128, bool)> {
    while rhs.last().is_some_and(|n| node_text(*n).trim() == ";") {
        rhs = &rhs[..rhs.len() - 1];
    }
    if rhs.is_empty() {
        return None;
    }
    let extract_static_strs = |segs: Vec<&[NodeRef<'_, '_>]>,
                               reject_dollar: bool,
                               reject_swift_interp: bool|
     -> Option<(MapleCharSet128, bool)> {
        if segs.is_empty() {
            return None;
        }
        let mut lits = Vec::with_capacity(segs.len());
        for seg in segs {
            if seg.len() != 1 {
                return None;
            }
            let t = node_text(seg[0]).trim();
            if !is_quoted_string_literal_text(t) {
                return None;
            }
            let unq = unquote_string(t);
            if reject_swift_interp && unq.contains("\\(") {
                return None;
            }
            if reject_dollar && t.starts_with('"') && unq.contains('$') {
                return None;
            }
            lits.push(unq);
        }
        let has_empty = lits.iter().any(String::is_empty);
        charset::charset_for_literal_allowlist(&lits).map(|cs| (cs, has_empty))
    };
    match lang {
        FlatLang::Swift => {
            if rhs.len() == 1 && matches!(rhs[0].kind(), "bracketed" | "array") {
                let inner = flat_block_inner(rhs[0], lang);
                return extract_static_strs(split_flat_args(&inner), false, true);
            }
            if rhs.len() == 2
                && node_text(rhs[0]).trim() == "Set"
                && rhs[1].kind() == "parenthesized"
            {
                let inner = flat_block_inner(rhs[1], lang);
                if inner.len() == 1 && matches!(inner[0].kind(), "bracketed" | "array") {
                    let arr_inner = flat_block_inner(inner[0], lang);
                    return extract_static_strs(split_flat_args(&arr_inner), false, true);
                }
            }
            None
        }
        FlatLang::Kotlin => {
            if rhs.len() >= 2 && rhs.last().is_some_and(|n| n.kind() == "parenthesized") {
                let callee: String = rhs[..rhs.len() - 1]
                    .iter()
                    .map(|n| node_text(*n).trim())
                    .collect();
                if matches!(callee.as_str(), "setOf" | "listOf" | "Set.of" | "List.of") {
                    let inner = flat_block_inner(*rhs.last().unwrap(), lang);
                    return extract_static_strs(split_flat_args(&inner), true, false);
                }
            }
            None
        }
        FlatLang::Ruby => None,
    }
}

/// Extracts `(const_str, resolved_type, is_trusted_non_root_dir)` from a pure static flat RHS
/// expression for immutable Kotlin `val` / Swift `let` properties declared in class/companion-object
/// scope (even when declared after methods that reference them).
fn extract_immutable_flat_const_path_rhs(
    rhs: &[NodeRef<'_, '_>],
    lang: FlatLang,
) -> Option<(Option<String>, Option<&'static str>, bool)> {
    let raw: String = rhs.iter().map(|n| node_text(*n)).collect();
    let t = raw.trim();
    if t.is_empty() {
        return None;
    }
    if is_quoted_string_literal_text(t) {
        return Some((Some(unquote_string(t)), Some("String"), false));
    }
    // Strip pure normalization/canonicalization suffix chains (`.toAbsolutePath()`, `.normalize()`,
    // `.toRealPath()`, `.canonicalFile`, `.getCanonicalFile()`, `.standardizedFileURL`, `.standardized`)
    let mut head = t;
    let mut override_ty: Option<&'static str> = None;
    loop {
        let mut stripped = None;
        for (suffix, ty) in [
            (".toAbsolutePath()", Some("Path")),
            (".normalize()", Some("Path")),
            (".toRealPath()", Some("Path")),
            (".toPath()", Some("Path")),
            (".toFile()", Some("File")),
            (".getCanonicalFile()", Some("File")),
            (".canonicalFile", Some("File")),
            (".getCanonicalPath()", Some("String")),
            (".canonicalPath", Some("String")),
            (".standardizedFileURL", Some("URL")),
            (".standardized", Some("URL")),
            (".resolvingSymlinksInPath()", Some("URL")),
            (".first!", None),
            (".first", None),
            ("[0]", None),
        ] {
            if let Some(rest) = head.strip_suffix(suffix) {
                if override_ty.is_none() {
                    override_ty = ty;
                }
                stripped = Some(rest.trim());
                break;
            }
        }
        if let Some(next) = stripped {
            head = next;
        } else {
            break;
        }
    }
    let head_low = head.to_ascii_lowercase();
    if lang == FlatLang::Swift
        && head_low.contains("filemanager")
        && head_low.contains(".urls(")
        && (head_low.contains(".documentdirectory")
            || head_low.contains(".cachesdirectory")
            || head_low.contains(".applicationsupportdirectory")
            || head_low.contains(".librarydirectory"))
    {
        return Some((None, Some(override_ty.unwrap_or("URL")), true));
    }
    if let Some(open) = head.find('(')
        && head.ends_with(')')
    {
        let callee_low = head[..open].trim().to_ascii_lowercase();
        let inner = head[open + 1..head.len() - 1].trim();
        if lang == FlatLang::Swift && callee_low == "url" {
            let inner_low = inner.to_ascii_lowercase();
            if inner_low.starts_with("fileurlwithpath:")
                && let Some((_, after_colon)) = inner.split_once(':')
            {
                let first_arg = after_colon.split(',').next().unwrap_or(after_colon).trim();
                if is_quoted_string_literal_text(first_arg) {
                    return Some((
                        Some(unquote_string(first_arg)),
                        Some(override_ty.unwrap_or("URL")),
                        false,
                    ));
                }
            }
        }
        if let Some(pf) = catalog::canonical_path_factory_callee(&callee_low) {
            let mut segs: Vec<Option<String>> = Vec::new();
            for part in inner.split(',') {
                let p = part.trim();
                if is_quoted_string_literal_text(p) {
                    segs.push(Some(unquote_string(p)));
                } else {
                    return None;
                }
            }
            if let Some(joined) = join_const_path_segments(&segs) {
                let base_ty = match pf {
                    "paths.get" | "path.of" | "path" => "Path",
                    "file" => "File",
                    _ => "Path",
                };
                return Some((Some(joined), Some(override_ty.unwrap_or(base_ty)), false));
            }
        }
    }
    None
}

/// Pre-scans direct immutable Swift `let` and Kotlin `val` constant string-collection and
/// path-factory properties in the current flat scope (including Kotlin unnamed
/// `companion object { ... }` blocks) so methods declared either before or after the property
/// see them via `fb.module_allowlists` and `fb.immutable_*`.
/// STRICTLY ignores `var` declarations and mutable collection constructors!
fn seed_flat_immutable_allowlists(
    top: &mut FnBuilder<'_>,
    items: &[NodeRef<'_, '_>],
    lang: FlatLang,
) {
    if !matches!(lang, FlatLang::Kotlin | FlatLang::Swift) {
        return;
    }
    let mut i = 0;
    let mut saw_open = false;
    while i < items.len() {
        let txt = node_text(items[i]).trim();
        let kind = items[i].kind();
        // Skip visibility/storage modifiers without consuming the line
        if matches!(
            txt,
            "private"
                | "public"
                | "internal"
                | "fileprivate"
                | "protected"
                | "open"
                | "final"
                | "static"
                | "const"
                | "override"
                | "abstract"
                | "companion"
        ) {
            if matches!(txt, "open" | "abstract") {
                saw_open = true;
            }
            i += 1;
            continue;
        }
        let decl_saw_open = std::mem::take(&mut saw_open);
        // Recurse into Kotlin unnamed `companion object { ... }`
        if lang == FlatLang::Kotlin
            && kind == "object"
            && i + 1 < items.len()
            && items[i + 1].kind() == "block"
        {
            let inner = flat_block_inner(items[i + 1], lang);
            seed_flat_immutable_allowlists(top, &inner, lang);
            i += 2;
            continue;
        }
        // Skip nested type/function bodies during this scope's property pre-scan
        if matches!(
            kind,
            "class"
                | "interface"
                | "object"
                | "struct"
                | "actor"
                | "extension"
                | "protocol"
                | "enum"
                | "fun"
                | "func"
                | "init"
        ) {
            if let Some(bidx) = find_flat_body(items, i + 1) {
                i = bidx + 1;
            } else {
                i = find_flat_stmt_end(items, i);
            }
            continue;
        }
        if matches!(txt, "val" | "var" | "let")
            && i + 1 < items.len()
            && items[i + 1].kind() == "identifier"
        {
            let fname = node_text(items[i + 1]).trim();
            let stmt_end = find_flat_stmt_end(items, i);
            let eq_opt = items[i + 2..stmt_end]
                .iter()
                .position(|n| node_text(*n).trim() == "=");
            let has_mutable_type = eq_opt.is_some_and(|eq_rel| {
                items[i + 2..i + 2 + eq_rel]
                    .iter()
                    .any(|n| node_text(*n).to_ascii_lowercase().contains("mutable"))
            });
            let is_immutable_decl = !decl_saw_open
                && !has_mutable_type
                && ((lang == FlatLang::Swift && txt == "let")
                    || (lang == FlatLang::Kotlin && txt == "val"));
            if is_immutable_decl
                && let Some(eq_rel) = eq_opt
                && let Some((cs, has_empty)) =
                    extract_immutable_flat_allowlist_rhs(&items[i + 2 + eq_rel + 1..stmt_end], lang)
            {
                let fvar = top.get_or_alloc_var(fname);
                top.var_allowlist_charset.insert(fvar, cs);
                if has_empty {
                    top.var_allowlist_has_empty.insert(fvar);
                } else {
                    top.var_allowlist_has_empty.remove(&fvar);
                }
            } else {
                // ANY `val`/`var`/`let` that did not prove an immutable constant string collection
                // (mutable `var`, `open val`, `NSMutableArray`, dynamic or uninitialized `let`/`val`)
                // invalidates any outer allowlist of the same name!
                let norm = normalize_var_name(top.language, fname);
                if let Some(&fvar) = top.var_ids.get(&norm) {
                    top.invalidate_container_immutability(fvar);
                }
                top.module_allowlists.remove(&norm);
                top.module_allowlist_has_empty.remove(&norm);
            }
            if is_immutable_decl
                && let Some(eq_rel) = eq_opt
                && let Some((cs_opt, ty_opt, is_trusted_dir)) =
                    extract_immutable_flat_const_path_rhs(
                        &items[i + 2 + eq_rel + 1..stmt_end],
                        lang,
                    )
            {
                let norm = normalize_var_name(top.language, fname);
                top.clear_immutable_binding(&norm);
                if let Some(cs) = cs_opt {
                    top.immutable_const_strs.insert(norm.clone(), cs);
                }
                if let Some(ty) = ty_opt {
                    top.immutable_var_types.insert(norm.clone(), ty.to_string());
                }
                if is_trusted_dir {
                    top.immutable_trusted_dirs.insert(norm);
                }
            } else {
                top.clear_immutable_binding(fname);
            }
            i = stmt_end;
            continue;
        }
        i += 1;
    }
}

fn lower_flat_top_items<'t, 'g>(
    file: &mut LoweredFile,
    top: &mut FnBuilder<'_>,
    class_stack: &mut Vec<String>,
    class_fields: &mut Vec<HashMap<String, String>>,
    items: &[NodeRef<'t, 'g>],
    lang: FlatLang,
) {
    seed_flat_immutable_allowlists(top, items, lang);
    let mut i = 0;
    let mut pending_decs: Vec<String> = Vec::new();
    let mut saw_open = false;

    while i < items.len() {
        let node = items[i];
        let kind = node.kind();
        let txt = node_text(node).trim();

        // Skip leading Kotlin/Swift visibility & storage modifiers (`private`, `static`, `final`,
        // `const`, `companion`, etc.) while preserving `pending_decs` for the following decl!
        if matches!(lang, FlatLang::Kotlin | FlatLang::Swift)
            && matches!(
                txt,
                "private"
                    | "public"
                    | "internal"
                    | "fileprivate"
                    | "protected"
                    | "open"
                    | "final"
                    | "static"
                    | "const"
                    | "override"
                    | "lazy"
                    | "weak"
                    | "unowned"
                    | "lateinit"
                    | "abstract"
                    | "sealed"
                    | "data"
                    | "companion"
            )
        {
            if matches!(txt, "open" | "abstract") {
                saw_open = true;
            }
            i += 1;
            continue;
        }
        let decl_saw_open = std::mem::take(&mut saw_open);

        // Kotlin unnamed `companion object { ... }` inherits enclosing class scope
        if lang == FlatLang::Kotlin
            && kind == "object"
            && i + 1 < items.len()
            && items[i + 1].kind() == "block"
        {
            let inner = flat_block_inner(items[i + 1], lang);
            lower_flat_top_items(file, top, class_stack, class_fields, &inner, lang);
            i += 2;
            continue;
        }

        // Package declaration (Kotlin)
        if kind == "package" && i + 1 < items.len() {
            let mut j = i + 1;
            let mut pkg = String::new();
            while j < items.len() && (items[j].kind() == "identifier" || items[j].kind() == ".") {
                pkg.push_str(node_text(items[j]).trim());
                j += 1;
            }
            if !pkg.is_empty() {
                file.package_or_module = Some(pkg);
            }
            i = j;
            continue;
        }

        // Annotations in Kotlin/Swift:
        // 3-token `["@", identifier("GetMapping"), parenthesized(...)]`
        // 2-token `["@", identifier("GetMapping")]`
        // or single-token `@GetMapping(...)`
        if txt == "@" && i + 1 < items.len() && items[i + 1].kind() == "identifier" {
            let ann_name = node_text(items[i + 1]).trim();
            if i + 2 < items.len() && items[i + 2].kind() == "parenthesized" {
                let ann_args = node_text(items[i + 2]).trim();
                pending_decs.push(format!("@{ann_name}{ann_args}"));
                i += 3;
            } else {
                pending_decs.push(format!("@{ann_name}"));
                i += 2;
            }
            continue;
        }
        if txt.starts_with('@') {
            pending_decs.push(txt.to_string());
            i += 1;
            continue;
        }

        // Imports (Kotlin / Swift)
        if kind == "import" {
            let mut j = i + 1;
            let mut path = String::new();
            while j < items.len()
                && (items[j].kind() == "identifier"
                    || items[j].kind() == "."
                    || node_text(items[j]).trim() == "*")
            {
                path.push_str(node_text(items[j]).trim());
                j += 1;
            }
            if !path.is_empty() {
                let is_wildcard = path.ends_with(".*");
                let leaf = path
                    .trim_end_matches(".*")
                    .rsplit('.')
                    .next()
                    .unwrap_or(&path)
                    .to_string();
                let span = node_span(node);
                file.imports.push(FileImport {
                    module_path: path.trim_end_matches(".*").to_string(),
                    imported_names: vec![(leaf, None)],
                    is_wildcard,
                    start_byte: span.0,
                    end_byte: span.1,
                });
            }
            i = j;
            continue;
        }

        // Ruby require / require_relative
        if lang == FlatLang::Ruby
            && matches!(txt, "require" | "require_relative")
            && i + 1 < items.len()
        {
            let target = unquote_string(
                node_text(items[i + 1])
                    .trim()
                    .trim_start_matches('(')
                    .trim_end_matches(')'),
            );
            if !target.is_empty() {
                let span = node_span(node);
                file.imports.push(FileImport {
                    module_path: target,
                    imported_names: Vec::new(),
                    is_wildcard: true,
                    start_byte: span.0,
                    end_byte: span.1,
                });
            }
            i += 2;
            continue;
        }

        // Ruby class/module/method
        if lang == FlatLang::Ruby {
            if matches!(kind, "class_definition" | "module_definition") {
                let inner = flat_block_inner(node, lang);
                let cname = inner
                    .first()
                    .map(|n| node_text(*n).trim().to_string())
                    .unwrap_or_default();
                if !cname.is_empty() {
                    if !file.classes.contains(&cname) {
                        file.classes.push(cname.clone());
                    }
                    // Ruby `class Impl < Base`
                    if inner.len() >= 3 && node_text(inner[1]).trim() == "<" {
                        let parent_raw = node_text(inner[2]).trim();
                        if let Some(parent) = normalize_type_name(parent_raw) {
                            let h = TypeHierarchy {
                                child: cname.clone(),
                                parent,
                            };
                            if !file.hierarchies.contains(&h) {
                                file.hierarchies.push(h);
                            }
                        }
                    }
                    class_stack.push(cname);
                    class_fields.push(HashMap::new());
                    lower_flat_top_items(file, top, class_stack, class_fields, &inner[1..], lang);
                    class_fields.pop();
                    class_stack.pop();
                }
                i += 1;
                continue;
            }
            if kind == "method_definition" {
                let name = find_first(node, |n| n.kind() == "_def_target")
                    .map(|t| {
                        let s = node_text(t).trim();
                        s.rsplit('.').next().unwrap_or(s).to_string()
                    })
                    .unwrap_or_default();
                if !name.is_empty() {
                    let mut params = Vec::new();
                    if let Some(pnode) = find_first(node, |n| n.kind() == "method_parameters") {
                        for p in flatten_flat_items(pnode, lang) {
                            if p.kind() == "identifier" {
                                let pn = node_text(p).trim().to_string();
                                if !params.iter().any(|(x, _)| x == &pn) {
                                    params.push((pn, String::new()));
                                }
                            }
                        }
                    }
                    let class_name = class_stack.last().cloned();
                    let qualified_name = match &class_name {
                        Some(c) => format!("{c}.{name}"),
                        None => name.clone(),
                    };
                    let has_route = pending_decs
                        .iter()
                        .any(|d| catalog::is_entrypoint_decorator(d));
                    let is_entry =
                        catalog::is_entrypoint_signature("ruby", &name, &params, &pending_decs);
                    let is_ctor = name == "initialize";
                    let mut fb = FnBuilder::new(
                        "",
                        "ruby",
                        file.file_id,
                        name,
                        qualified_name,
                        class_name,
                        node_span(node),
                        is_entry,
                        std::mem::take(&mut pending_decs),
                        top.file_ctx,
                    );
                    fb.is_constructor = is_ctor;
                    fb.class_field_flows = file.class_fields.clone();
                    fb.module_allowlists = top.collect_named_allowlists();
                    fb.module_allowlist_has_empty = top.collect_named_allowlist_has_empty();
                    fb.module_regexes = top.collect_named_regexes();
                    fb.seed_class_fields(class_fields);
                    fb.seed_inherited_immutable_bindings(top, &params);
                    fb.seed_params(&params, has_route);
                    let is_endless = !node.children().any(|c| c.kind() == "_body_opt");
                    let (body_end, next_i) = if is_endless {
                        find_ruby_endless_method_body_end(items, i)
                    } else {
                        (i + 1, i + 1)
                    };
                    if is_endless {
                        lower_flat_fn_body(&mut fb, &items[i + 1..body_end], lang);
                    } else {
                        let inner = flat_block_inner(node, lang);
                        lower_flat_fn_body(&mut fb, &inner, lang);
                    }
                    if fb.is_constructor && !fb.is_cur_terminated() {
                        let self_var = fb.get_or_alloc_var("self");
                        emit_return_inst(&mut fb, self_var, node_span(node));
                    }
                    let written_fields = std::mem::take(&mut fb.written_class_fields);
                    for (k, flow) in written_fields {
                        merge_field_flow(&mut file.class_fields, k, flow);
                    }
                    let (func, nested, direct) = fb.finish(file.functions.len() as u32);
                    file.direct_findings.extend(direct);
                    file.functions.push(func);
                    file.functions.extend(nested);
                    i = next_i;
                    continue;
                }
                i += 1;
                continue;
            }
        }

        // Kotlin / Swift type containers (Swift also has `extension`, `protocol`, `enum`)
        let is_flat_type_container = match lang {
            FlatLang::Kotlin => {
                matches!(kind, "class" | "interface" | "object" | "struct" | "actor")
            }
            FlatLang::Swift => matches!(
                kind,
                "class"
                    | "interface"
                    | "object"
                    | "struct"
                    | "actor"
                    | "extension"
                    | "protocol"
                    | "enum"
            ),
            FlatLang::Ruby => false,
        };
        if is_flat_type_container && i + 1 < items.len() && items[i + 1].kind() == "identifier" {
            let mut cname = node_text(items[i + 1]).trim().to_string();
            let mut name_end = i + 2;
            if lang == FlatLang::Swift && kind == "extension" {
                while name_end + 1 < items.len()
                    && node_text(items[name_end]).trim() == "."
                    && items[name_end + 1].kind() == "identifier"
                {
                    cname = node_text(items[name_end + 1]).trim().to_string();
                    name_end += 2;
                }
            }
            if let Some(bidx) = find_flat_body(items, name_end) {
                if !file.classes.contains(&cname) {
                    file.classes.push(cname.clone());
                }
                // Extract Kotlin/Swift supertypes after `:` (`class Impl(x: T) : Base(x), Service`)
                if let Some(colon_off) = items[name_end..bidx]
                    .iter()
                    .position(|n| node_text(*n).trim() == ":")
                {
                    let super_slice = &items[name_end + colon_off + 1..bidx];
                    for &sn in super_slice {
                        if sn.kind() == "identifier" {
                            let pt = node_text(sn).trim();
                            if let Some(parent) = normalize_type_name(pt)
                                && parent != cname
                            {
                                let h = TypeHierarchy {
                                    child: cname.clone(),
                                    parent,
                                };
                                if !file.hierarchies.contains(&h) {
                                    file.hierarchies.push(h);
                                }
                            }
                        }
                    }
                }
                class_stack.push(cname.clone());
                let mut fields = HashMap::new();
                let mut primary_ctor_params: Vec<String> = Vec::new();
                // Extract Kotlin primary constructor fields `class Ctrl(private val svc: UserService)`
                if name_end < bidx && items[name_end].kind() == "parenthesized" {
                    for (pidx, (pname, ptype)) in extract_flat_colon_params(items[name_end], lang)
                        .into_iter()
                        .enumerate()
                    {
                        primary_ctor_params.push(pname.clone());
                        if let Some(clean_ty) = normalize_type_name(&ptype) {
                            fields.insert(pname.clone(), clean_ty);
                        }
                        let sm = if catalog::is_request_handle_param(&pname, &ptype) {
                            maple_abi::BIT_HTTP_PARAM | ALL_INJECTION_HAZ
                        } else {
                            0
                        };
                        merge_field_flow(
                            &mut file.class_fields,
                            (cname.clone(), pname),
                            FieldFlow {
                                from_ctor_param: u8::try_from(pidx).ok(),
                                source_mask: sm,
                            },
                        );
                    }
                }
                class_fields.push(fields);
                let saved_allowlists = top.var_allowlist_charset.clone();
                let saved_allowlist_empty = top.var_allowlist_has_empty.clone();
                let saved_mod_allowlists = top.module_allowlists.clone();
                let saved_mod_empty = top.module_allowlist_has_empty.clone();
                let saved_imm_const = top.immutable_const_strs.clone();
                let saved_imm_types = top.immutable_var_types.clone();
                let saved_imm_dirs = top.immutable_trusted_dirs.clone();
                let saved_imm_prefixes = top.immutable_trusted_prefixes.clone();
                // Kotlin primary constructor parameters shadow any outer file-level allowlists & immutable bindings!
                for pname in &primary_ctor_params {
                    let norm = normalize_var_name(top.language, pname);
                    if let Some(&fvar) = top.var_ids.get(&norm) {
                        top.invalidate_container_immutability(fvar);
                    }
                    top.module_allowlists.remove(&norm);
                    top.module_allowlist_has_empty.remove(&norm);
                    top.clear_immutable_binding(&norm);
                }
                let inner = flat_block_inner(items[bidx], lang);
                lower_flat_top_items(file, top, class_stack, class_fields, &inner, lang);
                top.var_allowlist_charset = saved_allowlists;
                top.var_allowlist_has_empty = saved_allowlist_empty;
                top.module_allowlists = saved_mod_allowlists;
                top.module_allowlist_has_empty = saved_mod_empty;
                top.immutable_const_strs = saved_imm_const;
                top.immutable_var_types = saved_imm_types;
                top.immutable_trusted_dirs = saved_imm_dirs;
                top.immutable_trusted_prefixes = saved_imm_prefixes;
                class_fields.pop();
                class_stack.pop();
                pending_decs.clear();
                i = bidx + 1;
                continue;
            }
        }

        // Record and lower Kotlin/Swift type-level & file-level property declarations & initializers
        // (`val x = expr`, `private val svc: UserService = ...`, `private let allowedHosts: Set<String> = [...]`)
        if matches!(lang, FlatLang::Kotlin | FlatLang::Swift)
            && matches!(txt, "val" | "var" | "let")
            && i + 1 < items.len()
            && items[i + 1].kind() == "identifier"
        {
            let fname = node_text(items[i + 1]).trim().to_string();
            let stmt_end = find_flat_stmt_end(items, i);
            if i + 3 < stmt_end
                && node_text(items[i + 2]).trim() == ":"
                && let Some(fields_map) = class_fields.last_mut()
            {
                let ftype = node_text(items[i + 3]).trim();
                if let Some(clean_ty) = normalize_type_name(ftype) {
                    fields_map.insert(fname.clone(), clean_ty);
                }
            }
            if let Some(eq_rel) = items[i + 2..stmt_end]
                .iter()
                .position(|n| node_text(*n).trim() == "=")
            {
                let eq_idx = i + 2 + eq_rel;
                let has_mutable_type = items[i + 2..eq_idx]
                    .iter()
                    .any(|n| node_text(*n).to_ascii_lowercase().contains("mutable"));
                let is_immutable_decl = !decl_saw_open
                    && !has_mutable_type
                    && ((lang == FlatLang::Swift && txt == "let")
                        || (lang == FlatLang::Kotlin && txt == "val"));
                let rhs_slice = &items[eq_idx + 1..stmt_end];
                let field_span = (
                    node_span(items[i]).0,
                    items[stmt_end - 1].byte_range().end as u32,
                );
                let rhs_var = lower_flat_expr(top, rhs_slice, lang, field_span, 0);
                let rhs_raw: String = rhs_slice.iter().map(|n| node_text(*n)).collect();
                check_flat_direct_assign(top, &fname, rhs_var, rhs_raw.trim(), field_span);
                if let Some(inferred_ty) = infer_type_from_rhs_text(rhs_raw.trim())
                    && let Some(fields_map) = class_fields.last_mut()
                {
                    fields_map.entry(fname.clone()).or_insert(inferred_ty);
                }
                let fvar = top.get_or_alloc_var(&fname);
                top.emit(
                    MapleInst {
                        op: OP_COPY,
                        aux: 0,
                        dst: fvar,
                        src1: rhs_var,
                        src2: 0,
                        imm: 0,
                    },
                    field_span,
                );
                top.emit_copy_metadata(fvar, rhs_var);
                // SOUNDNESS: ONLY keep type/file-level allowlist charset when BOTH the declaration
                // is immutable (`let` in Swift, `val` in Kotlin) AND the RHS is a provably immutable
                // constant string collection (NEVER `var`, NEVER `mutableSetOf`/`HashSet`/`ArrayList`)!
                if is_immutable_decl
                    && let Some((cs, has_empty)) =
                        extract_immutable_flat_allowlist_rhs(rhs_slice, lang)
                {
                    top.var_allowlist_charset.insert(fvar, cs);
                    if has_empty {
                        top.var_allowlist_has_empty.insert(fvar);
                    } else {
                        top.var_allowlist_has_empty.remove(&fvar);
                    }
                } else {
                    top.invalidate_container_immutability(fvar);
                }
                if is_immutable_decl {
                    if let Some(ty) = top.var_resolved_type.get(&fvar).cloned() {
                        top.record_var_type(&fname, &ty);
                        if let Some(fields_map) = class_fields.last_mut() {
                            fields_map.entry(fname.clone()).or_insert(ty);
                        }
                    }
                    top.record_immutable_binding_from_var(&fname, fvar);
                } else {
                    top.clear_immutable_binding(&fname);
                }
                if let Some(cls) = class_stack.last().cloned() {
                    let sm = top.var_source_mask.get(&rhs_var).copied().unwrap_or(0);
                    if sm != 0 {
                        merge_field_flow(
                            &mut file.class_fields,
                            (cls, fname),
                            FieldFlow {
                                from_ctor_param: None,
                                source_mask: sm,
                            },
                        );
                    }
                }
                i = stmt_end;
                continue;
            }
        }

        // Kotlin `fun` / Swift `func`
        if (lang == FlatLang::Kotlin && kind == "fun")
            || (lang == FlatLang::Swift && matches!(kind, "func" | "init"))
        {
            let mut k = i + 1;
            let mut fn_name = if kind == "init" {
                Some("init".to_string())
            } else {
                None
            };
            let mut paren_idx = None;
            while k < items.len() && k < i + 16 {
                if items[k].kind() == "parenthesized" {
                    paren_idx = Some(k);
                    break;
                }
                if items[k].kind() == "identifier" {
                    fn_name = Some(node_text(items[k]).trim().to_string());
                }
                if items[k].kind() == "block" {
                    break;
                }
                k += 1;
            }
            if let (Some(name), Some(pidx)) = (fn_name, paren_idx) {
                if let Some(bidx) = find_flat_body(items, pidx + 1) {
                    let params = extract_flat_colon_params(items[pidx], lang);
                    let class_name = class_stack.last().cloned();
                    let qualified_name = match &class_name {
                        Some(c) => format!("{c}.{name}"),
                        None => name.clone(),
                    };
                    let has_route = pending_decs
                        .iter()
                        .any(|d| catalog::is_entrypoint_decorator(d));
                    let is_entry = catalog::is_entrypoint_signature(
                        file.language,
                        &name,
                        &params,
                        &pending_decs,
                    );
                    let is_ctor = matches!(name.as_str(), "init" | "constructor");
                    let fn_span = (node_span(node).0, node_span(items[bidx]).1);
                    let inner = flat_block_inner(items[bidx], lang);
                    // Kotlin TLS bypass (`rule_id = 19`, CWE-295):
                    // - `X509TrustManager` empty `checkServerTrusted(...) {}`
                    // - `HostnameVerifier` `verify(...) { return true }`
                    if lang == FlatLang::Kotlin {
                        let non_punct: Vec<&str> = inner
                            .iter()
                            .map(|n| node_text(*n).trim())
                            .filter(|t| !t.is_empty() && !matches!(*t, ";" | "\n"))
                            .collect();
                        if name == "checkServerTrusted" && non_punct.is_empty() {
                            file.direct_findings.push(DirectFinding {
                                file_id: file.file_id,
                                function_name: qualified_name.clone(),
                                rule_id: 19,
                                start_byte: fn_span.0,
                                end_byte: fn_span.1,
                                message: "Empty `checkServerTrusted` implementation disables TLS certificate validation".to_string(),
                                matched_text: "checkServerTrusted".to_string(),
                            });
                        } else if name == "verify"
                            && params.len() == 2
                            && (non_punct == ["true"] || non_punct == ["return", "true"])
                        {
                            file.direct_findings.push(DirectFinding {
                                file_id: file.file_id,
                                function_name: qualified_name.clone(),
                                rule_id: 19,
                                start_byte: fn_span.0,
                                end_byte: fn_span.1,
                                message: "`HostnameVerifier.verify` unconditionally returns `true`, disabling hostname verification".to_string(),
                                matched_text: "verify".to_string(),
                            });
                        }
                    }
                    let mut fb = FnBuilder::new(
                        "",
                        file.language,
                        file.file_id,
                        name,
                        qualified_name,
                        class_name,
                        fn_span,
                        is_entry,
                        std::mem::take(&mut pending_decs),
                        top.file_ctx,
                    );
                    fb.is_constructor = is_ctor;
                    fb.class_field_flows = file.class_fields.clone();
                    fb.module_allowlists = top.collect_named_allowlists();
                    fb.module_allowlist_has_empty = top.collect_named_allowlist_has_empty();
                    fb.module_regexes = top.collect_named_regexes();
                    fb.seed_class_fields(class_fields);
                    fb.seed_inherited_immutable_bindings(top, &params);
                    fb.seed_params(&params, has_route);
                    lower_flat_fn_body(&mut fb, &inner, lang);
                    if fb.is_constructor && !fb.is_cur_terminated() {
                        let self_name = if lang == FlatLang::Swift {
                            "self"
                        } else {
                            "this"
                        };
                        let this_var = fb.get_or_alloc_var(self_name);
                        emit_return_inst(&mut fb, this_var, node_span(node));
                    }
                    let written_fields = std::mem::take(&mut fb.written_class_fields);
                    for (k, flow) in written_fields {
                        merge_field_flow(&mut file.class_fields, k, flow);
                    }
                    let (func, nested, direct) = fb.finish(file.functions.len() as u32);
                    file.direct_findings.extend(direct);
                    file.functions.push(func);
                    file.functions.extend(nested);
                    i = bidx + 1;
                    continue;
                } else if lang == FlatLang::Kotlin
                    && let Some(eq_idx) = find_flat_expr_body_eq(items, pidx + 1)
                {
                    // Kotlin single-expression function `fun foo(x: String) = bar(x)`
                    let end = find_flat_stmt_end(items, eq_idx);
                    let params = extract_flat_colon_params(items[pidx], lang);
                    let rhs_txt: String = items[eq_idx + 1..end]
                        .iter()
                        .map(|n| node_text(*n))
                        .collect();
                    let end_byte = items
                        .get(end.saturating_sub(1))
                        .map_or(node_span(node).1, |n| node_span(*n).1);
                    let class_name = class_stack.last().cloned();
                    let qualified_name = match &class_name {
                        Some(c) => format!("{c}.{name}"),
                        None => name.clone(),
                    };
                    if name == "verify" && params.len() == 2 && rhs_txt.trim() == "true" {
                        file.direct_findings.push(DirectFinding {
                            file_id: file.file_id,
                            function_name: qualified_name.clone(),
                            rule_id: 19,
                            start_byte: node_span(node).0,
                            end_byte,
                            message: "`HostnameVerifier.verify` unconditionally returns `true`, disabling hostname verification".to_string(),
                            matched_text: "verify".to_string(),
                        });
                    }
                    let has_route = pending_decs
                        .iter()
                        .any(|d| catalog::is_entrypoint_decorator(d));
                    let is_entry = catalog::is_entrypoint_signature(
                        file.language,
                        &name,
                        &params,
                        &pending_decs,
                    );
                    let mut fb = FnBuilder::new(
                        "",
                        file.language,
                        file.file_id,
                        name,
                        qualified_name,
                        class_name,
                        (node_span(node).0, end_byte),
                        is_entry,
                        std::mem::take(&mut pending_decs),
                        top.file_ctx,
                    );
                    fb.class_field_flows = file.class_fields.clone();
                    fb.module_allowlists = top.collect_named_allowlists();
                    fb.module_allowlist_has_empty = top.collect_named_allowlist_has_empty();
                    fb.module_regexes = top.collect_named_regexes();
                    fb.seed_class_fields(class_fields);
                    fb.seed_inherited_immutable_bindings(top, &params);
                    fb.seed_params(&params, has_route);
                    if let Some(ty) = infer_type_from_rhs_text(&rhs_txt) {
                        fb.record_factory_return_type(&ty);
                    }
                    let rv = lower_flat_expr(
                        &mut fb,
                        &items[eq_idx + 1..end],
                        lang,
                        (node_span(node).0, end_byte),
                        0,
                    );
                    emit_return_inst(&mut fb, rv, (node_span(node).0, end_byte));
                    let (func, nested, direct) = fb.finish(file.functions.len() as u32);
                    file.direct_findings.extend(direct);
                    file.functions.push(func);
                    file.functions.extend(nested);
                    i = end;
                    continue;
                }
            }
        }

        // Top-level statement fallback
        let (consumed, _) = lower_flat_one_stmt(top, items, i, lang, 0);
        i += consumed.max(1);
    }
}

/// Lowers a Kotlin/Swift/Ruby function body and emits an implicit `OP_RETURN` for the final
/// tail expression statement if the function did not already terminate with `return`.
fn lower_flat_fn_body(fb: &mut FnBuilder<'_>, items: &[NodeRef<'_, '_>], lang: FlatLang) {
    lower_flat_fn_body_with_depth(fb, items, lang, 0);
}

fn lower_flat_fn_body_with_depth(
    fb: &mut FnBuilder<'_>,
    items: &[NodeRef<'_, '_>],
    lang: FlatLang,
    depth: u32,
) {
    if depth > 64 {
        return;
    }
    let mut i = 0;
    let mut last_expr: Option<(u16, (u32, u32))> = None;
    while i < items.len() && !fb.is_cur_terminated() {
        let span = node_span(items[i]);
        let (consumed, expr_val) = lower_flat_one_stmt(fb, items, i, lang, depth);
        last_expr = expr_val.map(|v| (v, span));
        i += consumed.max(1);
    }
    if !fb.is_cur_terminated()
        && let Some((rv, rspan)) = last_expr
    {
        emit_return_inst(fb, rv, rspan);
    }
}

fn lower_flat_stmts(fb: &mut FnBuilder<'_>, items: &[NodeRef<'_, '_>], lang: FlatLang, depth: u32) {
    if depth > 64 {
        return;
    }
    let mut i = 0;
    while i < items.len() && !fb.is_cur_terminated() {
        let (consumed, _) = lower_flat_one_stmt(fb, items, i, lang, depth);
        i += consumed.max(1);
    }
}

fn lower_flat_one_stmt(
    fb: &mut FnBuilder<'_>,
    items: &[NodeRef<'_, '_>],
    i: usize,
    lang: FlatLang,
    depth: u32,
) -> (usize, Option<u16>) {
    let node = items[i];
    let kind = node.kind();
    let txt = node_text(node).trim();
    let span = node_span(node);

    // Ruby nested `def foo(v) ... end` inside a method or route block:
    // lift into `fb.nested_functions` so Maple's inter-procedural linker summarizes it!
    if lang == FlatLang::Ruby && kind == "method_definition" {
        let name = find_first(node, |n| n.kind() == "_def_target")
            .map(|t| {
                let s = node_text(t).trim();
                s.rsplit('.').next().unwrap_or(s).to_string()
            })
            .unwrap_or_default();
        if !name.is_empty() {
            let mut params = Vec::new();
            if let Some(pnode) = find_first(node, |n| n.kind() == "method_parameters") {
                for p in flatten_flat_items(pnode, lang) {
                    if p.kind() == "identifier" {
                        let pn = node_text(p).trim().to_string();
                        if !params.iter().any(|(x, _)| x == &pn) {
                            params.push((pn, String::new()));
                        }
                    }
                }
            }
            let qualified = format!("{}.{name}", fb.qualified_name);
            let mut child_fb = FnBuilder::new(
                "",
                "ruby",
                fb.file_id,
                name,
                qualified,
                fb.class_name.clone(),
                span,
                false,
                Vec::new(),
                fb.file_ctx,
            );
            child_fb.is_non_public = true;
            child_fb.var_types = fb.var_types.clone();
            child_fb.module_allowlists = fb.collect_named_allowlists();
            child_fb.module_allowlist_has_empty = fb.collect_named_allowlist_has_empty();
            child_fb.module_regexes = fb.collect_named_regexes();
            child_fb.seed_inherited_immutable_bindings(fb, &params);
            child_fb.seed_params(&params, false);
            let is_endless = !node.children().any(|c| c.kind() == "_body_opt");
            let (body_end, next_i) = if is_endless {
                find_ruby_endless_method_body_end(items, i)
            } else {
                (i + 1, i + 1)
            };
            if depth < 64 {
                if is_endless {
                    lower_flat_fn_body_with_depth(
                        &mut child_fb,
                        &items[i + 1..body_end],
                        lang,
                        depth + 1,
                    );
                } else {
                    let inner = flat_block_inner(node, lang);
                    lower_flat_fn_body_with_depth(&mut child_fb, &inner, lang, depth + 1);
                }
            }
            let (func, nested, direct) = child_fb.finish(0);
            fb.direct_findings.extend(direct);
            fb.nested_functions.push(func);
            fb.nested_functions.extend(nested);
            return (next_i.saturating_sub(i).max(1), None);
        }
        let is_endless = !node.children().any(|c| c.kind() == "_body_opt");
        if is_endless {
            let (_, next_i) = find_ruby_endless_method_body_end(items, i);
            return (next_i.saturating_sub(i).max(1), None);
        }
        return (1, None);
    }

    // Ruby `begin ... rescue ... ensure ... end`
    if lang == FlatLang::Ruby && kind == "begin_expression" {
        let inner = flat_block_inner(node, lang);
        let mut cur = 0usize;
        while cur < inner.len() && !fb.is_cur_terminated() {
            let ct = node_text(inner[cur]).trim();
            if matches!(ct, "rescue" | "ensure" | "else") {
                // Skip `rescue [ExceptionClass] [=> err_var]` header line
                cur = find_flat_stmt_end(&inner, cur);
                continue;
            }
            let (c, _) = lower_flat_one_stmt(fb, &inner, cur, lang, depth + 1);
            cur += c.max(1);
        }
        return (1, None);
    }

    // Ruby `while cond ... end` / `until cond ... end`
    if lang == FlatLang::Ruby && matches!(kind, "while_expression" | "until_expression") {
        let inner = flat_block_inner(node, lang);
        if !inner.is_empty() {
            let cond_end = find_flat_stmt_end(&inner, 0);
            let entry_tail = fb.cur_block;
            let hdr_blk = fb.new_block();
            let body_blk = fb.new_block();
            let exit_blk = fb.new_block();
            fb.connect_fallthrough(entry_tail, hdr_blk);
            fb.switch_to(hdr_blk);
            let cond_var = lower_flat_expr(fb, &inner[..cond_end], lang, span, depth + 1);
            fb.emit(
                MapleInst {
                    op: OP_BRANCH_CONST,
                    aux: 0,
                    dst: 0,
                    src1: cond_var,
                    src2: 0,
                    imm: 0,
                },
                span,
            );
            let htail = fb.cur_block;
            fb.set_branch_edges(htail, body_blk, exit_blk);
            fb.switch_to(body_blk);
            lower_flat_stmts(fb, &inner[cond_end..], lang, depth + 1);
            let btail = fb.cur_block;
            fb.connect_fallthrough(btail, hdr_blk);
            fb.switch_to(exit_blk);
        }
        return (1, None);
    }

    // Ruby `case expr when "a", "b" ... else ... end` (with sound constant-literal `when` charset narrowing!)
    if lang == FlatLang::Ruby && kind == "case_expression" {
        let inner = flat_block_inner(node, lang);
        if !inner.is_empty() {
            let scrut_end = find_flat_stmt_end(&inner, 0);
            let scrut_slice = &inner[..scrut_end];
            let scrut_target = resolve_flat_guarded_target(fb, scrut_slice, lang);
            let _ = lower_flat_expr(fb, scrut_slice, lang, span, depth + 1);
            // Locate all top-level `when` / `else` arm starts
            let mut arm_starts: Vec<(usize, bool)> = Vec::new();
            for (idx, n) in inner.iter().enumerate().skip(scrut_end) {
                let nt = node_text(*n).trim();
                if nt == "when" {
                    arm_starts.push((idx, false));
                } else if nt == "else" {
                    arm_starts.push((idx, true));
                }
            }
            if !arm_starts.is_empty() {
                let entry_blk = fb.cur_block;
                let merge_blk = fb.new_block();
                let pre_snap = fb.snapshot_flow_state();
                let mut cur_cond_blk = entry_blk;
                for (ai, &(arm_idx, is_else)) in arm_starts.iter().enumerate() {
                    let arm_end = arm_starts
                        .get(ai + 1)
                        .map_or(inner.len(), |&(next_idx, _)| next_idx);
                    if is_else {
                        fb.restore_flow_state(&pre_snap);
                        let else_blk = fb.new_block();
                        fb.connect_fallthrough(cur_cond_blk, else_blk);
                        fb.switch_to(else_blk);
                        lower_flat_stmts(fb, &inner[arm_idx + 1..arm_end], lang, depth + 1);
                        let tail = fb.cur_block;
                        fb.connect_fallthrough(tail, merge_blk);
                        cur_cond_blk = merge_blk;
                    } else {
                        let pat_end = find_flat_stmt_end(&inner, arm_idx);
                        let pat_slices = split_flat_args(&inner[arm_idx + 1..pat_end]);
                        let mut const_pats: Vec<String> = Vec::new();
                        let mut all_const = !pat_slices.is_empty();
                        for ps in &pat_slices {
                            let pt: String = ps.iter().map(|n| node_text(*n)).collect();
                            let ptt = pt.trim();
                            if is_quoted_string_literal_text(ptt) {
                                const_pats.push(unquote_string(ptt));
                            } else {
                                all_const = false;
                            }
                        }
                        fb.switch_to(cur_cond_blk);
                        let cv = fb.emit_unknown_clean(span);
                        fb.emit(
                            MapleInst {
                                op: OP_BRANCH_CONST,
                                aux: 0,
                                dst: 0,
                                src1: cv,
                                src2: 0,
                                imm: 0,
                            },
                            span,
                        );
                        let arm_blk = fb.new_block();
                        let next_blk = fb.new_block();
                        fb.set_branch_edges(cur_cond_blk, arm_blk, next_blk);

                        fb.restore_flow_state(&pre_snap);
                        fb.switch_to(arm_blk);
                        if all_const
                            && let Some((sv, spvar, _, _)) = scrut_target
                            && let Some(cs) = charset::charset_for_literal_allowlist(&const_pats)
                        {
                            let g = GuardSpec {
                                var_id: sv,
                                parent_var: spvar,
                                clear_mask: charset::hazards_cleared_by_charset(cs),
                                charset_mask: Some(cs),
                                clear_typestate: 0,
                                remerge_base_var: None,
                                bash_http_scheme_checked: false,
                                trailing_only_nl: false,
                                on_true: true,
                            };
                            emit_guard_spec(fb, &g, span);
                        }
                        lower_flat_stmts(fb, &inner[pat_end..arm_end], lang, depth + 1);
                        let tail = fb.cur_block;
                        fb.connect_fallthrough(tail, merge_blk);
                        cur_cond_blk = next_blk;
                    }
                }
                if cur_cond_blk != merge_blk {
                    fb.connect_fallthrough(cur_cond_blk, merge_blk);
                }
                fb.restore_flow_state(&pre_snap);
                fb.switch_to(merge_blk);
            }
        }
        return (1, None);
    }

    // Ruby structured `if_expression` and `unless_expression` (negated conditional!)
    if lang == FlatLang::Ruby && matches!(kind, "if_expression" | "unless_expression") {
        let is_unless = kind == "unless_expression";
        let inner = flat_block_inner(node, lang);
        if inner.is_empty() {
            return (1, None);
        }
        // Split inner into condition (first line), primary branch, optional `else` branch
        let cond_end = find_flat_stmt_end(&inner, 0);
        let cond_slice = &inner[..cond_end];
        let prev_cond = fb.in_condition;
        fb.in_condition = true;
        let cond_var = lower_flat_expr(fb, cond_slice, lang, span, depth + 1);
        fb.in_condition = prev_cond;
        let guards = extract_flat_guard_sanitizers(fb, cond_slice, lang);
        let else_pos = inner[cond_end..]
            .iter()
            .position(|n| node_text(*n).trim() == "else")
            .map(|p| p + cond_end);
        let cblk = fb.cur_block;
        fb.emit(
            MapleInst {
                op: OP_BRANCH_CONST,
                aux: 0,
                dst: 0,
                src1: cond_var,
                src2: 0,
                imm: 0,
            },
            span,
        );
        let tblk = fb.new_block();
        let fblk = fb.new_block();
        let mblk = fb.new_block();
        fb.set_branch_edges(cblk, tblk, fblk);

        // `tblk` = cond is TRUE; `fblk` = cond is FALSE.
        // For `if`: primary body runs on `tblk`, `else` on `fblk`.
        // For `unless`: primary body runs on `fblk` (e.g. `halt 400`), `else`/continuation on `tblk`!
        let then_end = else_pos.unwrap_or(inner.len());
        fb.switch_to(tblk);
        for g in &guards {
            if g.on_true {
                emit_guard_spec(fb, g, span);
            }
        }
        if is_unless {
            if let Some(ep) = else_pos {
                lower_flat_stmts(fb, &inner[ep + 1..], lang, depth + 1);
            }
        } else {
            lower_flat_stmts(fb, &inner[cond_end..then_end], lang, depth + 1);
        }
        let ttail = fb.cur_block;
        fb.connect_fallthrough(ttail, mblk);

        fb.switch_to(fblk);
        for g in &guards {
            if !g.on_true {
                emit_guard_spec(fb, g, span);
            }
        }
        if is_unless {
            lower_flat_stmts(fb, &inner[cond_end..then_end], lang, depth + 1);
        } else if let Some(ep) = else_pos {
            lower_flat_stmts(fb, &inner[ep + 1..], lang, depth + 1);
        }
        let ftail = fb.cur_block;
        fb.connect_fallthrough(ftail, mblk);
        fb.switch_to(mblk);
        return (1, None);
    }

    // Ruby trailing statement modifiers (`return unless cond`, `halt 400 if cond`,
    // `data = pending.shift until pending.empty?`, `arg = "safe" unless ok`):
    // MUST run BEFORE `halt`/`raise`/`return` so conditional early exits branch cleanly!
    if lang == FlatLang::Ruby {
        let mod_stmt_end = find_flat_stmt_end(items, i);
        if mod_stmt_end > i + 2
            && let Some(mod_rel) = items[i + 1..mod_stmt_end].iter().rposition(|n| {
                matches!(
                    n.kind(),
                    "until_mod" | "while_mod" | "if_mod" | "unless_mod"
                )
            })
        {
            let mod_idx = i + 1 + mod_rel;
            let mod_kind = items[mod_idx].kind();
            let body_sl = &items[i..mod_idx];
            let cond_sl = &items[mod_idx + 1..mod_stmt_end];
            if !body_sl.is_empty() && !cond_sl.is_empty() {
                let prev_cond = fb.in_condition;
                fb.in_condition = true;
                let cond_var = lower_flat_expr(fb, cond_sl, lang, span, depth + 1);
                fb.in_condition = prev_cond;
                let guards = extract_flat_guard_sanitizers(fb, cond_sl, lang);
                let is_neg = matches!(mod_kind, "unless_mod" | "until_mod");
                let cblk = fb.cur_block;
                fb.emit(
                    MapleInst {
                        op: OP_BRANCH_CONST,
                        aux: 0,
                        dst: 0,
                        src1: cond_var,
                        src2: 0,
                        imm: 0,
                    },
                    span,
                );
                let tblk = fb.new_block();
                let fblk = fb.new_block();
                let mblk = fb.new_block();
                fb.set_branch_edges(cblk, tblk, fblk);
                let pre_snap = fb.snapshot_flow_state();

                fb.switch_to(tblk);
                for g in &guards {
                    if g.on_true {
                        emit_guard_spec(fb, g, span);
                    }
                }
                if !is_neg {
                    lower_flat_stmts(fb, body_sl, lang, depth + 1);
                }
                let ttail = fb.cur_block;
                let tterm = fb.is_cur_terminated();
                let tsnap = fb.snapshot_flow_state();
                fb.connect_fallthrough(ttail, mblk);

                fb.restore_flow_state(&pre_snap);
                fb.switch_to(fblk);
                for g in &guards {
                    if !g.on_true {
                        emit_guard_spec(fb, g, span);
                    }
                }
                if is_neg {
                    lower_flat_stmts(fb, body_sl, lang, depth + 1);
                }
                let ftail = fb.cur_block;
                let fterm = fb.is_cur_terminated();
                let fsnap = fb.snapshot_flow_state();
                fb.connect_fallthrough(ftail, mblk);

                match (tterm, fterm) {
                    (true, false) => fb.restore_flow_state(&fsnap),
                    (false, true) => fb.restore_flow_state(&tsnap),
                    _ => fb.join_flow_states(&tsnap, &fsnap),
                }
                fb.switch_to(mblk);
                return (mod_stmt_end - i, None);
            }
        }
    }

    // Ruby terminating statements (`halt 400`, `raise ...`, `exit`, `abort`)
    if lang == FlatLang::Ruby && matches!(txt, "halt" | "raise" | "exit" | "abort") {
        let end = find_flat_stmt_end(items, i);
        if i + 1 < end {
            let _ = lower_flat_expr(fb, &items[i + 1..end], lang, span, depth + 1);
        }
        fb.mark_terminated();
        return (end - i, None);
    }

    // Swift `guard <clauses...> else { ... }` (supports `guard let x = expr`, `guard let (a, b) = expr`,
    // `guard cond`, and multi-clause `guard let url = URL(string: s), let host = url.host, allowed.contains(host) else { throw ... }`)
    if lang == FlatLang::Swift && (kind == "guard" || txt == "guard") {
        let mut else_pos = None;
        let mut j = i + 1;
        while j + 1 < items.len() {
            if (items[j].kind() == "else" || node_text(items[j]).trim() == "else")
                && items[j + 1].kind() == "block"
            {
                else_pos = Some(j);
                break;
            }
            j += 1;
        }
        if let Some(ep) = else_pos {
            let clauses_slice = &items[i + 1..ep];
            let else_block_node = items[ep + 1];
            let clauses = split_flat_args(clauses_slice);
            let mut on_true_guards: Vec<GuardSpec> = Vec::new();

            for cl in clauses {
                if cl.is_empty() {
                    continue;
                }
                let first_t = node_text(cl[0]).trim();
                if matches!(first_t, "let" | "var")
                    && let Some(eq_pos) = cl.iter().position(|n| node_text(*n).trim() == "=")
                    && eq_pos >= 2
                {
                    let rhs_slice = &cl[eq_pos + 1..];
                    let rhs_var = lower_flat_expr(fb, rhs_slice, lang, span, depth + 1);
                    let rhs_raw: String = rhs_slice.iter().map(|n| node_text(*n)).collect();
                    if cl[1].kind() == "parenthesized" {
                        let tup_inner = flat_block_inner(cl[1], lang);
                        for seg in split_flat_args(&tup_inner) {
                            if let Some(id_node) = seg.first()
                                && is_ident_node(*id_node)
                            {
                                let bn = node_text(*id_node).trim();
                                if bn != "_" {
                                    let dst = fb.get_or_alloc_var(bn);
                                    fb.emit(
                                        MapleInst {
                                            op: OP_COPY,
                                            aux: 0,
                                            dst,
                                            src1: rhs_var,
                                            src2: 0,
                                            imm: 0,
                                        },
                                        span,
                                    );
                                    fb.emit_copy_metadata(dst, rhs_var);
                                }
                            }
                        }
                    } else {
                        let name = node_text(cl[1]).trim();
                        if eq_pos >= 4 && node_text(cl[2]).trim() == ":" {
                            fb.record_var_type(name, node_text(cl[3]).trim());
                        }
                        if let Some(inferred_ty) = infer_type_from_rhs_text(rhs_raw.trim()) {
                            fb.record_var_type(name, &inferred_ty);
                        }
                        let dst = fb.get_or_alloc_var(name);
                        fb.emit(
                            MapleInst {
                                op: OP_COPY,
                                aux: 0,
                                dst,
                                src1: rhs_var,
                                src2: 0,
                                imm: 0,
                            },
                            span,
                        );
                        fb.emit_copy_metadata(dst, rhs_var);
                        let is_guard_let = node_text(cl[0]).trim() == "let";
                        if is_guard_let {
                            if let Some(resolved_ty) = fb.var_resolved_type.get(&rhs_var).cloned() {
                                fb.record_var_type(name, &resolved_ty);
                            }
                            fb.record_immutable_binding_from_var(name, dst);
                        } else {
                            fb.clear_immutable_binding(name);
                        }
                        if !fb.derived_from.contains_key(&dst) {
                            fb.record_derived_from(dst, rhs_var);
                        }
                    }
                } else {
                    let prev_cond = fb.in_condition;
                    fb.in_condition = true;
                    let _ = lower_flat_expr(fb, cl, lang, span, depth + 1);
                    fb.in_condition = prev_cond;
                    for g in extract_flat_guard_sanitizers(fb, cl, lang) {
                        if g.on_true {
                            on_true_guards.push(g);
                        }
                    }
                }
            }

            // Branch to `cont_blk` (guard passed) vs `else_blk` (must exit in Swift — never joins!)
            let cond_var = fb.emit_unknown_clean(span);
            let cblk = fb.cur_block;
            fb.emit(
                MapleInst {
                    op: OP_BRANCH_CONST,
                    aux: 0,
                    dst: 0,
                    src1: cond_var,
                    src2: 0,
                    imm: 0,
                },
                span,
            );
            let cont_blk = fb.new_block();
            let else_blk = fb.new_block();
            fb.set_branch_edges(cblk, cont_blk, else_blk);

            let snap = fb.snapshot_flow_state();
            fb.switch_to(else_blk);
            let einner = flat_block_inner(else_block_node, lang);
            lower_flat_stmts(fb, &einner, lang, depth + 1);
            fb.mark_terminated();
            fb.restore_flow_state(&snap);

            fb.switch_to(cont_blk);
            for g in &on_true_guards {
                emit_guard_spec(fb, g, span);
            }
            return (ep + 2 - i, None);
        }
    }

    // Kotlin / Swift `if (cond) { ... } else { ... }` (including braceless single-stmt Kotlin `if`)
    if matches!(lang, FlatLang::Kotlin | FlatLang::Swift) && (kind == "if" || txt == "if") {
        // Braceless Kotlin `if (cond) stmt` (e.g. `if (!ok) return@get`)
        if lang == FlatLang::Kotlin
            && i + 2 < items.len()
            && items[i + 1].kind() == "parenthesized"
            && items[i + 2].kind() != "block"
        {
            let cond_inner = flat_block_inner(items[i + 1], lang);
            let prev_cond = fb.in_condition;
            fb.in_condition = true;
            let cond_var = lower_flat_expr(fb, &cond_inner, lang, span, depth + 1);
            fb.in_condition = prev_cond;
            let guards = extract_flat_guard_sanitizers(fb, &cond_inner, lang);
            let then_end = find_flat_stmt_end(items, i + 2);
            let cblk = fb.cur_block;
            fb.emit(
                MapleInst {
                    op: OP_BRANCH_CONST,
                    aux: 0,
                    dst: 0,
                    src1: cond_var,
                    src2: 0,
                    imm: 0,
                },
                span,
            );
            let tblk = fb.new_block();
            let fblk = fb.new_block();
            let mblk = fb.new_block();
            fb.set_branch_edges(cblk, tblk, fblk);

            let pre_snap = fb.snapshot_flow_state();
            fb.switch_to(tblk);
            for g in &guards {
                if g.on_true {
                    emit_guard_spec(fb, g, span);
                }
            }
            lower_flat_stmts(fb, &items[i + 2..then_end], lang, depth + 1);
            let ttail = fb.cur_block;
            let tterm = fb.is_cur_terminated();
            let tsnap = fb.snapshot_flow_state();
            fb.connect_fallthrough(ttail, mblk);

            fb.restore_flow_state(&pre_snap);
            fb.switch_to(fblk);
            for g in &guards {
                if !g.on_true {
                    emit_guard_spec(fb, g, span);
                }
            }
            let ftail = fb.cur_block;
            let fsnap = fb.snapshot_flow_state();
            fb.connect_fallthrough(ftail, mblk);

            if tterm {
                fb.restore_flow_state(&fsnap);
            } else {
                fb.join_flow_states(&tsnap, &fsnap);
            }
            fb.switch_to(mblk);
            return (then_end - i, None);
        }

        let mut j = i + 1;
        let cond_start = j;
        while j < items.len() && items[j].kind() != "block" {
            j += 1;
        }
        if j < items.len() && items[j].kind() == "block" {
            let cond_slice = &items[cond_start..j];
            let unwrapped_cond: Vec<NodeRef<'_, '_>>;
            let cond_eff: &[NodeRef<'_, '_>] =
                if cond_slice.len() == 1 && cond_slice[0].kind() == "parenthesized" {
                    unwrapped_cond = flat_block_inner(cond_slice[0], lang);
                    &unwrapped_cond
                } else {
                    cond_slice
                };
            let prev_cond = fb.in_condition;
            fb.in_condition = true;
            // Swift optional-binding `if let x = expr, ... { ... }` / `if var x = expr { ... }`:
            // split comma-separated clauses so `let`/`var` bindings populate `tblk` cleanly
            // (preserving taint, `var_resolved_type`, `url_derived_vars`, `path_vars`, `derived_from`)
            // while boolean clauses contribute guards!
            let mut swift_if_bindings: Vec<(Vec<String>, u16, Option<String>)> = Vec::new();
            let mut guards: Vec<GuardSpec> = Vec::new();
            let cond_var = if lang == FlatLang::Swift
                && cond_eff
                    .iter()
                    .any(|n| matches!(node_text(*n).trim(), "let" | "var"))
            {
                for cl in split_flat_args(cond_eff) {
                    if cl.is_empty() {
                        continue;
                    }
                    let c0 = node_text(cl[0]).trim();
                    if matches!(c0, "let" | "var")
                        && let Some(eq_pos) = cl.iter().position(|n| node_text(*n).trim() == "=")
                        && eq_pos >= 2
                        && eq_pos + 1 < cl.len()
                    {
                        let mut lhs_names = Vec::new();
                        if cl[1].kind() == "parenthesized" {
                            let inner_t = flat_block_inner(cl[1], lang);
                            for seg in split_flat_args(&inner_t) {
                                if let Some(id_node) = seg.first()
                                    && is_ident_node(*id_node)
                                {
                                    lhs_names.push(node_text(*id_node).trim().to_string());
                                }
                            }
                        } else if is_ident_node(cl[1]) {
                            lhs_names.push(node_text(cl[1]).trim().to_string());
                        }
                        let rhs_slice = &cl[eq_pos + 1..];
                        let rhs_raw: String = rhs_slice.iter().map(|n| node_text(*n)).collect();
                        let rhs_var = lower_flat_expr(fb, rhs_slice, lang, span, depth + 1);
                        let inferred_ty = infer_type_from_rhs_text(rhs_raw.trim())
                            .or_else(|| fb.var_resolved_type.get(&rhs_var).cloned());
                        swift_if_bindings.push((lhs_names, rhs_var, inferred_ty));
                    } else {
                        let _ = lower_flat_expr(fb, cl, lang, span, depth + 1);
                        guards.extend(extract_flat_guard_sanitizers(fb, cl, lang));
                    }
                }
                fb.emit_unknown_clean(span)
            } else {
                let cv = lower_flat_expr(fb, cond_eff, lang, span, depth + 1);
                guards = extract_flat_guard_sanitizers(fb, cond_eff, lang);
                cv
            };
            fb.in_condition = prev_cond;

            let then_block_node = items[j];
            let mut next_i = j + 1;
            let mut else_block_node = None;
            let mut else_if_idx = None;
            if next_i + 1 < items.len()
                && (items[next_i].kind() == "else" || node_text(items[next_i]).trim() == "else")
            {
                if items[next_i + 1].kind() == "block" {
                    else_block_node = Some(items[next_i + 1]);
                    next_i += 2;
                } else if items[next_i + 1].kind() == "if"
                    || node_text(items[next_i + 1]).trim() == "if"
                {
                    else_if_idx = Some(next_i + 1);
                }
            }

            let cblk = fb.cur_block;
            fb.emit(
                MapleInst {
                    op: OP_BRANCH_CONST,
                    aux: 0,
                    dst: 0,
                    src1: cond_var,
                    src2: 0,
                    imm: 0,
                },
                span,
            );
            let tblk = fb.new_block();
            let fblk = fb.new_block();
            let mblk = fb.new_block();
            fb.set_branch_edges(cblk, tblk, fblk);

            let pre_snap = fb.snapshot_flow_state();
            fb.switch_to(tblk);
            for (lhs_names, rhs_var, inferred_ty) in &swift_if_bindings {
                for name in lhs_names {
                    let dst = fb.get_or_alloc_var(name);
                    fb.emit(
                        MapleInst {
                            op: OP_COPY,
                            aux: 0,
                            dst,
                            src1: *rhs_var,
                            src2: 0,
                            imm: 0,
                        },
                        span,
                    );
                    fb.emit_copy_metadata(dst, *rhs_var);
                    if let Some(ty) = inferred_ty {
                        fb.record_var_type(name, ty);
                        fb.var_resolved_type.insert(dst, ty.clone());
                    }
                    if fb.url_derived_vars.contains(rhs_var) {
                        fb.url_derived_vars.insert(dst);
                    }
                    if fb.path_vars.contains(rhs_var) {
                        fb.path_vars.insert(dst);
                    }
                    fb.record_derived_from(dst, *rhs_var);
                }
            }
            for g in &guards {
                if g.on_true {
                    emit_guard_spec(fb, g, span);
                }
            }
            let tinner = flat_block_inner(then_block_node, lang);
            lower_flat_stmts(fb, &tinner, lang, depth + 1);
            let ttail = fb.cur_block;
            let tterm = fb.is_cur_terminated();
            let tsnap = fb.snapshot_flow_state();
            fb.connect_fallthrough(ttail, mblk);

            fb.restore_flow_state(&pre_snap);
            fb.switch_to(fblk);
            for g in &guards {
                if !g.on_true {
                    emit_guard_spec(fb, g, span);
                }
            }
            if let Some(eb) = else_block_node {
                let einner = flat_block_inner(eb, lang);
                lower_flat_stmts(fb, &einner, lang, depth + 1);
            } else if let Some(eif) = else_if_idx {
                let (consumed_eif, _) = lower_flat_one_stmt(fb, items, eif, lang, depth + 1);
                next_i = eif + consumed_eif.max(1);
            }
            let ftail = fb.cur_block;
            let fterm = fb.is_cur_terminated();
            let fsnap = fb.snapshot_flow_state();
            fb.connect_fallthrough(ftail, mblk);

            match (tterm, fterm) {
                (true, false) => fb.restore_flow_state(&fsnap),
                (false, true) => fb.restore_flow_state(&tsnap),
                _ => fb.join_flow_states(&tsnap, &fsnap),
            }
            fb.switch_to(mblk);
            if tterm && fterm {
                fb.mark_terminated();
            }
            return (next_i - i, None);
        }
    }

    // Kotlin / Swift `while` / `for`
    if matches!(lang, FlatLang::Kotlin | FlatLang::Swift) && matches!(txt, "while" | "for") {
        let mut j = i + 1;
        while j < items.len() && items[j].kind() != "block" {
            j += 1;
        }
        if j < items.len() && items[j].kind() == "block" {
            let entry_tail = fb.cur_block;
            let hdr_blk = fb.new_block();
            let body_blk = fb.new_block();
            let exit_blk = fb.new_block();
            fb.connect_fallthrough(entry_tail, hdr_blk);
            fb.switch_to(hdr_blk);
            let cond_var = lower_flat_expr(fb, &items[i + 1..j], lang, span, depth + 1);
            fb.emit(
                MapleInst {
                    op: OP_BRANCH_CONST,
                    aux: 0,
                    dst: 0,
                    src1: cond_var,
                    src2: 0,
                    imm: 0,
                },
                span,
            );
            let htail = fb.cur_block;
            fb.set_branch_edges(htail, body_blk, exit_blk);
            fb.switch_to(body_blk);
            let binner = flat_block_inner(items[j], lang);
            lower_flat_stmts(fb, &binner, lang, depth + 1);
            let btail = fb.cur_block;
            fb.connect_fallthrough(btail, hdr_blk);
            fb.switch_to(exit_blk);
            return ((j + 1) - i, None);
        }
    }

    // Kotlin / Swift terminating `throw expr`
    if matches!(lang, FlatLang::Kotlin | FlatLang::Swift) && (kind == "throw" || txt == "throw") {
        let end = find_flat_stmt_end(items, i);
        if i + 1 < end {
            let _ = lower_flat_expr(fb, &items[i + 1..end], lang, span, depth + 1);
        }
        fb.mark_terminated();
        return (end - i, None);
    }

    // `return expr` and Kotlin labeled `return@get` / `return@post` / `return@...`
    if kind == "return" || txt == "return" || txt.starts_with("return@") {
        let end = find_flat_stmt_end(items, i);
        let mut expr_start = i + 1;
        if lang == FlatLang::Kotlin
            && expr_start + 1 < end
            && node_text(items[expr_start]).trim() == "@"
        {
            expr_start += 2;
        }
        let rv = if expr_start < end {
            lower_flat_expr(fb, &items[expr_start..end], lang, span, depth + 1)
        } else {
            fb.emit_unknown_clean(span)
        };
        emit_return_inst(fb, rv, span);
        return (end - i, None);
    }

    // `val x = expr` / `var x = expr` / `let x = expr` (with optional `: Type` annotation
    // and tuple destructuring `let (data, _) = expr` / `val (a, b) = expr`)
    if matches!(txt, "val" | "var" | "let") && i + 1 < items.len() {
        let end = find_flat_stmt_end(items, i);
        if items[i + 1].kind() == "parenthesized" {
            if let Some(eq_rel) = items[i + 2..end]
                .iter()
                .position(|n| node_text(*n).trim() == "=")
            {
                let rhs_start = i + 2 + eq_rel + 1;
                let rhs_slice = &items[rhs_start..end];
                let rhs_var = lower_flat_expr(fb, rhs_slice, lang, span, depth + 1);
                let tup_inner = flat_block_inner(items[i + 1], lang);
                for seg in split_flat_args(&tup_inner) {
                    if let Some(id_node) = seg.first()
                        && is_ident_node(*id_node)
                    {
                        let bn = node_text(*id_node).trim();
                        if bn != "_" {
                            let dst = fb.get_or_alloc_var(bn);
                            fb.emit(
                                MapleInst {
                                    op: OP_COPY,
                                    aux: 0,
                                    dst,
                                    src1: rhs_var,
                                    src2: 0,
                                    imm: 0,
                                },
                                span,
                            );
                            fb.emit_copy_metadata(dst, rhs_var);
                        }
                    }
                }
            }
            return (end - i, None);
        }
        let name = node_text(items[i + 1]).trim();
        let norm = normalize_var_name(fb.language, name);
        // Any local declaration shadows enclosing/outer immutable bindings & types!
        fb.clear_immutable_binding(&norm);
        fb.module_allowlists.remove(&norm);
        fb.module_allowlist_has_empty.remove(&norm);
        fb.var_types.remove(&norm);
        if i + 3 < end && node_text(items[i + 2]).trim() == ":" {
            fb.record_var_type(name, node_text(items[i + 3]).trim());
        }
        if let Some(eq_rel) = items[i + 2..end]
            .iter()
            .position(|n| node_text(*n).trim() == "=")
        {
            let rhs_start = i + 2 + eq_rel + 1;
            let rhs_slice = &items[rhs_start..end];
            let rhs_var = lower_flat_expr(fb, rhs_slice, lang, span, depth + 1);
            let rhs_raw: String = rhs_slice.iter().map(|n| node_text(*n)).collect();
            check_flat_direct_assign(fb, name, rhs_var, rhs_raw.trim(), span);
            if let Some(inferred_ty) = infer_type_from_rhs_text(rhs_raw.trim()) {
                fb.record_var_type(name, &inferred_ty);
            }
            let dst = fb.get_or_alloc_var(name);
            fb.emit(
                MapleInst {
                    op: OP_COPY,
                    aux: 0,
                    dst,
                    src1: rhs_var,
                    src2: 0,
                    imm: 0,
                },
                span,
            );
            fb.emit_copy_metadata(dst, rhs_var);
            mark_captured_var_mutated(fb, name);
            let rhs_compact = rhs_raw
                .replace(" . ", ".")
                .replace(" .", ".")
                .replace(". ", ".");
            if let Some(inferred_ty) = infer_type_from_rhs_text(&rhs_compact) {
                fb.record_var_type(name, &inferred_ty);
            }
            if let Some(resolved_ty) = fb.var_resolved_type.get(&rhs_var).cloned() {
                fb.record_var_type(name, &resolved_ty);
            }
            if (lang == FlatLang::Kotlin && txt == "val")
                || (lang == FlatLang::Swift && txt == "let")
            {
                fb.record_immutable_binding_from_var(name, dst);
            }
            if let Some(lname) = fb.tmp_lambda_fn.get(&rhs_var).cloned() {
                fb.var_lambda_fn.insert(norm, lname);
            }
        } else {
            // Uninitialized local declaration (`var x: String`) clears any inherited metadata!
            let dst = fb.get_or_alloc_var(name);
            fb.var_const_str.remove(&dst);
            fb.var_resolved_type.remove(&dst);
            fb.trusted_non_root_dir_vars.remove(&dst);
            fb.typed_dir_param_vars.remove(&dst);
            fb.trusted_base_prefix_with_sep_vars.remove(&dst);
        }
        return (end - i, None);
    }

    // Subscript assignment: `d["a"] = x`
    if kind == "identifier"
        && i + 2 < items.len()
        && matches!(items[i + 1].kind(), "bracketed" | "array")
        && node_text(items[i + 2]).trim() == "="
    {
        let end = find_flat_stmt_end(items, i);
        let obj_var = fb.get_or_alloc_var(txt);
        let rhs_var = lower_flat_expr(fb, &items[i + 3..end], lang, span, depth + 1);
        fb.invalidate_container_immutability(obj_var);
        let key_inner = flat_block_inner(items[i + 1], lang);
        if key_inner.len() == 1
            && let Some(sk) = extract_static_key_bytes(key_inner[0])
        {
            if lang == FlatLang::Ruby && txt == "headers" {
                if sk.eq_ignore_ascii_case("location") {
                    emit_sink_inst(fb, 11, HAZ_REDIRECT, None, rhs_var, span);
                }
                emit_sink_inst(fb, 12, HAZ_HEADER, None, rhs_var, span);
            }
            fb.emit(
                MapleInst {
                    op: OP_STORE_KEY,
                    aux: 1,
                    dst: obj_var,
                    src1: 0,
                    src2: rhs_var,
                    imm: fnv1a_56(sk.as_bytes()),
                },
                span,
            );
        } else {
            let kv = lower_flat_expr(fb, &key_inner, lang, span, depth + 1);
            if lang == FlatLang::Ruby && txt == "headers" {
                emit_sink_inst(fb, 12, HAZ_HEADER, None, rhs_var, span);
            }
            fb.emit(
                MapleInst {
                    op: OP_STORE_KEY,
                    aux: 0,
                    dst: obj_var,
                    src1: kv,
                    src2: rhs_var,
                    imm: 0,
                },
                span,
            );
        }
        return (end - i, None);
    }

    // Flat field assignment: `obj.field = expr` (e.g. Swift `proc.arguments = [...]`, `proc.executableURL = ...`)
    let stmt_end = find_flat_stmt_end(items, i);
    if kind == "identifier"
        && let Some(eq_rel) = items[i..stmt_end]
            .iter()
            .position(|n| matches!(node_text(*n).trim(), "=" | "+="))
        && eq_rel >= 3
        && items[i..i + eq_rel].iter().enumerate().all(|(idx, n)| {
            if idx % 2 == 0 {
                is_ident_node(*n) || node_text(*n).trim() == "self"
            } else {
                matches!(node_text(*n).trim(), "." | "?.")
            }
        })
    {
        let op = node_text(items[i + eq_rel]).trim();
        let obj_name = node_text(items[i]).trim();
        let field_name = node_text(items[i + eq_rel - 1]).trim();
        let lhs_full: String = items[i..i + eq_rel]
            .iter()
            .map(|n| node_text(*n).trim())
            .collect();
        let rhs_slice = &items[i + eq_rel + 1..stmt_end];
        let rhs_var = lower_flat_expr(fb, rhs_slice, lang, span, depth + 1);
        let rhs_raw: String = rhs_slice.iter().map(|n| node_text(*n)).collect();
        check_flat_direct_assign(fb, &lhs_full, rhs_var, rhs_raw.trim(), span);

        let obj_var = fb.get_or_alloc_var(obj_name);
        fb.emit(
            MapleInst {
                op: OP_STORE_KEY,
                aux: 1,
                dst: obj_var,
                src1: 0,
                src2: rhs_var,
                imm: fnv1a_56(field_name.as_bytes()),
            },
            span,
        );
        // Merge into receiver object so builder/process objects (`proc.arguments = [...]`,
        // `proc.executableURL = ...`) carry taint when `proc.run()` / `proc.launch()` executes!
        fb.emit(
            MapleInst {
                op: OP_MERGE,
                aux: 0,
                dst: obj_var,
                src1: obj_var,
                src2: rhs_var,
                imm: 0,
            },
            span,
        );
        fb.emit_merge_metadata(obj_var, obj_var, rhs_var);
        if !fb.var_const_str.contains_key(&rhs_var) && !fb.var_const_int.contains_key(&rhs_var) {
            fb.record_derived_from(obj_var, rhs_var);
        }
        // Track Swift `proc.executableURL = URL(fileURLWithPath: "/usr/bin/sips")` / `launchPath`
        if lang == FlatLang::Swift
            && matches!(field_name, "executableURL" | "launchPath")
            && let Some(bin_str) = fb.var_const_str.get(&rhs_var).cloned()
        {
            fb.var_exec_bin.insert(obj_var, bin_str);
        }
        // Track Swift `XMLParser.shouldResolveExternalEntities = true/false`
        if lang == FlatLang::Swift && field_name == "shouldResolveExternalEntities" {
            let rtrim = rhs_raw.trim();
            if rtrim.eq_ignore_ascii_case("true") {
                fb.emit(
                    MapleInst {
                        op: OP_TYPESTATE,
                        aux: TS_OP_SET,
                        dst: obj_var,
                        src1: 0,
                        src2: 0,
                        imm: TS_XML_UNSAFE,
                    },
                    span,
                );
                fb.set_may_unsafe(obj_var, effects::TS_FLAG_XML_PARSER);
                fb.clear_must_safe(obj_var, effects::TS_FLAG_XML_HARDENED);
            } else if rtrim.eq_ignore_ascii_case("false") {
                fb.emit(
                    MapleInst {
                        op: OP_TYPESTATE,
                        aux: TS_OP_CLEAR,
                        dst: obj_var,
                        src1: 0,
                        src2: 0,
                        imm: TS_XML_UNSAFE,
                    },
                    span,
                );
                fb.set_must_safe(obj_var, effects::TS_FLAG_XML_HARDENED);
            }
        }
        // Track Kotlin JEP 290 `ois.objectInputFilter = ObjectInputFilter.Config.createFilter("...;!*")`
        if lang == FlatLang::Kotlin
            && field_name == "objectInputFilter"
            && fb.has_must_safe(rhs_var, effects::TS_FLAG_DESER_FILTER_SAFE)
        {
            fb.emit(
                MapleInst {
                    op: OP_TYPESTATE,
                    aux: TS_OP_SET,
                    dst: obj_var,
                    src1: 0,
                    src2: 0,
                    imm: TS_DESER_SAFE,
                },
                span,
            );
            fb.set_must_safe(obj_var, effects::TS_FLAG_DESER_HARDENED);
        }
        // Track Kotlin `XMLInputFactory` property syntax: `factory.isSupportingExternalEntities = false`
        if lang == FlatLang::Kotlin
            && matches!(
                field_name,
                "isSupportingExternalEntities" | "isExpandEntityReferences"
            )
            && rhs_raw.trim().eq_ignore_ascii_case("false")
        {
            fb.emit(
                MapleInst {
                    op: OP_TYPESTATE,
                    aux: TS_OP_CLEAR,
                    dst: obj_var,
                    src1: 0,
                    src2: 0,
                    imm: TS_XML_UNSAFE,
                },
                span,
            );
            fb.set_must_safe(obj_var, effects::TS_FLAG_XML_HARDENED);
        }
        if op == "+=" || matches!(obj_name, "self" | "this") {
            fb.emit(
                MapleInst {
                    op: OP_STORE_FIELD_SUMMARY,
                    aux: 0,
                    dst: 0,
                    src1: obj_var,
                    src2: rhs_var,
                    imm: 0,
                },
                span,
            );
        }
        return (stmt_end - i, None);
    }

    // Ruby parallel / multiple assignment: `a, b = expr1, expr2` or `a, b = arr`
    if lang == FlatLang::Ruby
        && kind == "identifier"
        && let Some(eq_rel) = items[i..stmt_end]
            .iter()
            .position(|n| node_text(*n).trim() == "=")
        && eq_rel >= 3
        && items[i..i + eq_rel].iter().enumerate().all(|(idx, n)| {
            if idx % 2 == 0 {
                is_ident_node(*n)
            } else {
                node_text(*n).trim() == ","
            }
        })
    {
        let lhs_names: Vec<&str> = items[i..i + eq_rel]
            .iter()
            .step_by(2)
            .map(|n| node_text(*n).trim())
            .collect();
        let rhs_slices = split_flat_args(&items[i + eq_rel + 1..stmt_end]);
        if rhs_slices.len() == 1 && lhs_names.len() > 1 {
            let rv = lower_flat_expr(fb, rhs_slices[0], lang, span, depth + 1);
            let items_opt = fb.var_list_items.get(&rv).cloned();
            for (idx, lname) in lhs_names.iter().enumerate() {
                let dst = fb.get_or_alloc_var(lname);
                let src_v = items_opt
                    .as_ref()
                    .and_then(|v| v.get(idx).copied())
                    .unwrap_or(rv);
                fb.emit(
                    MapleInst {
                        op: OP_COPY,
                        aux: 0,
                        dst,
                        src1: src_v,
                        src2: 0,
                        imm: 0,
                    },
                    span,
                );
                fb.emit_copy_metadata(dst, src_v);
            }
        } else {
            for (idx, lname) in lhs_names.iter().enumerate() {
                let dst = fb.get_or_alloc_var(lname);
                let rv = if let Some(rsl) = rhs_slices.get(idx) {
                    lower_flat_expr(fb, rsl, lang, span, depth + 1)
                } else {
                    fb.emit_unknown_clean(span)
                };
                fb.emit(
                    MapleInst {
                        op: OP_COPY,
                        aux: 0,
                        dst,
                        src1: rv,
                        src2: 0,
                        imm: 0,
                    },
                    span,
                );
                fb.emit_copy_metadata(dst, rv);
            }
        }
        return (stmt_end - i, None);
    }

    // Simple assignment: `x = expr` or `x += expr`
    if kind == "identifier"
        && i + 2 < stmt_end
        && matches!(node_text(items[i + 1]).trim(), "=" | "+=")
    {
        let op = node_text(items[i + 1]).trim();
        let rhs_slice = &items[i + 2..stmt_end];
        let rhs_var = lower_flat_expr(fb, rhs_slice, lang, span, depth + 1);
        let rhs_raw: String = rhs_slice.iter().map(|n| node_text(*n)).collect();
        check_flat_direct_assign(fb, txt, rhs_var, rhs_raw.trim(), span);
        if let Some(inferred_ty) = infer_type_from_rhs_text(rhs_raw.trim()) {
            fb.record_var_type(txt, &inferred_ty);
        }
        let dst = fb.get_or_alloc_var(txt);
        fb.clear_immutable_binding(txt);
        if op == "+=" {
            fb.invalidate_container_immutability(dst);
            fb.invalidate_copy_aliases(dst);
            let is_str_append =
                !fb.var_const_int.contains_key(&dst) && !fb.var_const_int.contains_key(&rhs_var);
            fb.emit(
                MapleInst {
                    op: OP_MERGE,
                    aux: if is_str_append { MERGE_STR_CONCAT } else { 0 },
                    dst,
                    src1: dst,
                    src2: rhs_var,
                    imm: 0,
                },
                span,
            );
            fb.emit_merge_metadata(dst, dst, rhs_var);
        } else {
            fb.emit(
                MapleInst {
                    op: OP_COPY,
                    aux: 0,
                    dst,
                    src1: rhs_var,
                    src2: 0,
                    imm: 0,
                },
                span,
            );
            fb.emit_copy_metadata(dst, rhs_var);
            let norm = normalize_var_name(fb.language, txt);
            fb.module_allowlists.remove(&norm);
            fb.module_allowlist_has_empty.remove(&norm);
            mark_captured_var_mutated(fb, txt);
            let rhs_compact = rhs_raw
                .replace(" . ", ".")
                .replace(" .", ".")
                .replace(". ", ".");
            if let Some(inferred_ty) = infer_type_from_rhs_text(&rhs_compact) {
                fb.record_var_type(txt, &inferred_ty);
            }
            if let Some(resolved_ty) = fb.var_resolved_type.get(&rhs_var).cloned() {
                fb.record_var_type(txt, &resolved_ty);
            }
            if let Some(lname) = fb.tmp_lambda_fn.get(&rhs_var).cloned() {
                let norm = normalize_var_name(fb.language, txt);
                fb.var_lambda_fn.insert(norm, lname);
            } else {
                let norm = normalize_var_name(fb.language, txt);
                fb.var_lambda_fn.remove(&norm);
            }
            // Replay dict-literal key entries onto `dst` so key-sensitive `OP_LOAD_KEY(dst, k)`
            // sees entries stored on the temporary created by `lower_dict_literal`!
            if let Some(entries) = fb.var_dict_entries.get(&rhs_var).cloned() {
                for (k, val_v) in entries {
                    fb.emit(
                        MapleInst {
                            op: OP_STORE_KEY,
                            aux: 1,
                            dst,
                            src1: 0,
                            src2: val_v,
                            imm: fnv1a_56(k.as_bytes()),
                        },
                        span,
                    );
                }
            }
        }
        return (stmt_end - i, None);
    }

    // Expression / call statement spanning the current line
    if stmt_end > i {
        let v = lower_flat_expr(fb, &items[i..stmt_end], lang, span, depth + 1);
        return (stmt_end - i, Some(v));
    }
    (1, None)
}

fn check_flat_direct_assign(
    fb: &mut FnBuilder<'_>,
    lhs_name: &str,
    rhs_var: u16,
    rhs_raw: &str,
    span: (u32, u32),
) {
    let lhs_lower = lhs_name.trim().to_ascii_lowercase();
    let rhs_trim = rhs_raw.trim();
    // Swift `unarchiver.requiresSecureCoding = false` -> Unsafe Deserialization (`rule_id = 6`, CWE-502)
    if (lhs_lower == "requiressecurecoding" || lhs_lower.ends_with(".requiressecurecoding"))
        && rhs_trim.eq_ignore_ascii_case("false")
    {
        fb.push_direct(
            6,
            span,
            format!("`NSKeyedUnarchiver` secure coding disabled via `{lhs_name} = false`"),
            lhs_name,
        );
        return;
    }
    // Kotlin `cookie.apply { secure = false }` / `Cookie(...).apply { isSecure = false }`
    if matches!(
        lhs_lower.as_str(),
        "secure" | "issecure" | "httponly" | "ishttponly"
    ) && rhs_trim.eq_ignore_ascii_case("false")
        && fb
            .apply_recv_var
            .is_some_and(|rv| fb.cookie_vars.contains(&rv))
    {
        fb.push_direct(
            20,
            span,
            format!("Cookie security flag disabled inside `.apply` via `{lhs_name} = false`"),
            lhs_name,
        );
        return;
    }
    if let Some(cs) = fb.var_const_str.get(&rhs_var).cloned() {
        if let Some(m) = catalog::check_direct_assignment(lhs_name, &cs) {
            fb.push_direct(m.rule_id, span, m.message, lhs_name);
        }
    } else if is_quoted_string_literal_text(rhs_raw) {
        let unq = unquote_string(rhs_raw);
        if let Some(m) = catalog::check_direct_assignment(lhs_name, &unq) {
            fb.push_direct(m.rule_id, span, m.message, lhs_name);
        }
    } else if is_bool_or_zero_one_literal(rhs_raw)
        && let Some(m) = catalog::check_direct_assignment(lhs_name, rhs_raw)
        && m.rule_id != 21
    {
        fb.push_direct(m.rule_id, span, m.message, lhs_name);
    }
}

/// Precedence-climbing expression lowerer for flat-item grammars (Kotlin, Swift, Ruby).
fn lower_flat_expr(
    fb: &mut FnBuilder<'_>,
    slice: &[NodeRef<'_, '_>],
    lang: FlatLang,
    span: (u32, u32),
    depth: u32,
) -> u16 {
    if slice.is_empty() || depth > 64 {
        return fb.emit_unknown_clean(span);
    }

    // Strip leading Swift/Kotlin prefix keywords (`try`, `try?`, `try!`, `await`)
    let slice = strip_flat_prefix_keywords(slice);

    // Strip trailing semicolons and Swift force-unwrap `!` (`URL(string: x)!`)
    let mut end = slice.len();
    while end > 0
        && (node_text(slice[end - 1]).trim() == ";"
            || (lang == FlatLang::Swift && node_text(slice[end - 1]).trim() == "!"))
    {
        end -= 1;
    }
    let slice = &slice[..end];
    if slice.is_empty() {
        return fb.emit_unknown_clean(span);
    }

    // Unwrap single parenthesized group
    if slice.len() == 1 && slice[0].kind() == "parenthesized" {
        let inner = flat_block_inner(slice[0], lang);
        return lower_flat_expr(fb, &inner, lang, span, depth + 1);
    }

    // Array literal: `[elem1, elem2, ...]` (e.g., Swift `proc.arguments = ["-c", q]`, Ruby `allowed = ["a", "b"]`)
    if slice.len() == 1 && matches!(slice[0].kind(), "bracketed" | "array") {
        let inner = flat_block_inner(slice[0], lang);
        let elem_slices = split_flat_args(&inner);
        let obj_var = fb.emit_unknown_clean(span);
        let mut elem_vars = Vec::with_capacity(elem_slices.len());
        let mut all_const: Option<Vec<String>> = Some(Vec::new());
        let mut has_empty_elem = false;
        for (idx, esl) in elem_slices.into_iter().enumerate() {
            let ev = lower_flat_expr(fb, esl, lang, span, depth + 1);
            if elem_vars.len() < MAX_LIST_TRACKED_ITEMS {
                elem_vars.push(ev);
            }
            if let Some(ref mut lits) = all_const {
                if let Some(s) = fb.var_const_str.get(&ev) {
                    if s.is_empty() {
                        has_empty_elem = true;
                    }
                    lits.push(s.clone());
                } else {
                    all_const = None;
                }
            }
            fb.emit(
                MapleInst {
                    op: OP_STORE_KEY,
                    aux: 1,
                    dst: obj_var,
                    src1: 0,
                    src2: ev,
                    imm: fnv1a_56(idx.to_string().as_bytes()),
                },
                span,
            );
            fb.emit(
                MapleInst {
                    op: OP_MERGE,
                    aux: 0,
                    dst: obj_var,
                    src1: obj_var,
                    src2: ev,
                    imm: 0,
                },
                span,
            );
            if let Some(&sm) = fb.var_source_mask.get(&ev) {
                *fb.var_source_mask.entry(obj_var).or_insert(0) |= sm;
            }
            if let Some(&pidx) = fb.var_param_origin.get(&ev) {
                fb.var_param_origin.entry(obj_var).or_insert(pidx);
            }
        }
        fb.var_list_items.insert(obj_var, elem_vars);
        if let Some(lits) = all_const
            && let Some(cs) = charset::charset_for_literal_allowlist(&lits)
        {
            fb.var_allowlist_charset.insert(obj_var, cs);
            if has_empty_elem {
                fb.var_allowlist_has_empty.insert(obj_var);
            }
        }
        return obj_var;
    }

    // Ruby hash literal: `{ key: val, :sym => val, "str" => val }`
    if lang == FlatLang::Ruby && slice.len() == 1 && slice[0].kind() == "block" {
        let inner = flat_block_inner(slice[0], lang);
        let entry_slices = split_flat_args(&inner);
        let obj_var = fb.emit_unknown_clean(span);
        let mut dict_entries = Vec::new();
        let mut all_const_vals = !entry_slices.is_empty();
        let mut all_const_keys: Option<Vec<String>> = Some(Vec::new());
        for esl in entry_slices {
            if esl.is_empty() {
                continue;
            }
            let pair = if let Some(arrow_pos) =
                esl.iter().position(|n| node_text(*n).trim() == "=>")
            {
                let ksl = &esl[..arrow_pos];
                let vsl = &esl[arrow_pos + 1..];
                let ktxt: String = ksl.iter().map(|n| node_text(*n).trim()).collect();
                let sk = extract_ruby_static_key_from_text(&ktxt);
                Some((sk, vsl))
            } else if let Some(colon_pos) = esl.iter().position(|n| node_text(*n).trim() == ":") {
                if colon_pos > 0 && colon_pos + 1 < esl.len() {
                    let ktxt: String = esl[..colon_pos]
                        .iter()
                        .map(|n| node_text(*n).trim())
                        .collect();
                    let sk = extract_ruby_static_key_from_text(&ktxt);
                    Some((sk, &esl[colon_pos + 1..]))
                } else {
                    None
                }
            } else if esl.len() >= 2 && node_text(esl[0]).trim().ends_with(':') {
                let ktxt = node_text(esl[0]).trim().trim_end_matches(':');
                let sk = extract_ruby_static_key_from_text(ktxt);
                Some((sk, &esl[1..]))
            } else {
                None
            };
            if let Some((sk_opt, vsl)) = pair {
                let vv = lower_flat_expr(fb, vsl, lang, span, depth + 1);
                if !fb.var_const_str.contains_key(&vv) && !fb.var_const_int.contains_key(&vv) {
                    all_const_vals = false;
                }
                if let Some(sk) = sk_opt {
                    if let Some(ref mut keys) = all_const_keys {
                        keys.push(sk.clone());
                    }
                    fb.emit(
                        MapleInst {
                            op: OP_STORE_KEY,
                            aux: 1,
                            dst: obj_var,
                            src1: 0,
                            src2: vv,
                            imm: fnv1a_56(sk.as_bytes()),
                        },
                        span,
                    );
                    dict_entries.push((sk, vv));
                } else {
                    all_const_keys = None;
                }
                fb.emit(
                    MapleInst {
                        op: OP_MERGE,
                        aux: 0,
                        dst: obj_var,
                        src1: obj_var,
                        src2: vv,
                        imm: 0,
                    },
                    span,
                );
            }
        }
        if !dict_entries.is_empty() {
            fb.var_dict_entries.insert(obj_var, dict_entries);
        }
        if all_const_vals {
            fb.const_value_maps.insert(obj_var);
        }
        if let Some(keys) = all_const_keys
            && let Some(cs) = charset::charset_for_literal_allowlist(&keys)
        {
            fb.var_allowlist_charset.insert(obj_var, cs);
        }
        return obj_var;
    }

    // Kotlin expression-level `if (cond) then_expr else else_expr` with guard extraction
    if lang == FlatLang::Kotlin
        && slice.len() >= 4
        && (slice[0].kind() == "if" || node_text(slice[0]).trim() == "if")
        && slice[1].kind() == "parenthesized"
        && let Some(else_pos) = slice
            .iter()
            .skip(2)
            .position(|n| n.kind() == "else" || node_text(*n).trim() == "else")
            .map(|p| p + 2)
        && else_pos > 2
        && else_pos + 1 < slice.len()
    {
        let cond_inner = flat_block_inner(slice[1], lang);
        let prev_cond = fb.in_condition;
        fb.in_condition = true;
        let cond_var = lower_flat_expr(fb, &cond_inner, lang, span, depth + 1);
        fb.in_condition = prev_cond;
        let guards = extract_flat_guard_sanitizers(fb, &cond_inner, lang);
        let pre_snap = fb.snapshot_flow_state();
        let cond_blk = fb.cur_block;
        fb.emit(
            MapleInst {
                op: OP_BRANCH_CONST,
                aux: 0,
                dst: 0,
                src1: cond_var,
                src2: 0,
                imm: 0,
            },
            span,
        );
        let then_blk = fb.new_block();
        let else_blk = fb.new_block();
        let merge_blk = fb.new_block();
        fb.set_branch_edges(cond_blk, then_blk, else_blk);
        let res_var = fb.alloc_tmp();

        fb.switch_to(then_blk);
        for g in &guards {
            if g.on_true {
                emit_guard_spec(fb, g, span);
            }
        }
        let tv = lower_flat_expr(fb, &slice[2..else_pos], lang, span, depth + 1);
        fb.emit(
            MapleInst {
                op: OP_COPY,
                aux: 0,
                dst: res_var,
                src1: tv,
                src2: 0,
                imm: 0,
            },
            span,
        );
        let then_tail = fb.cur_block;
        let then_snap = fb.snapshot_flow_state();
        fb.connect_fallthrough(then_tail, merge_blk);

        fb.restore_flow_state(&pre_snap);
        fb.switch_to(else_blk);
        for g in &guards {
            if !g.on_true {
                emit_guard_spec(fb, g, span);
            }
        }
        let fv = lower_flat_expr(fb, &slice[else_pos + 1..], lang, span, depth + 1);
        fb.emit(
            MapleInst {
                op: OP_COPY,
                aux: 0,
                dst: res_var,
                src1: fv,
                src2: 0,
                imm: 0,
            },
            span,
        );
        let else_tail = fb.cur_block;
        let else_snap = fb.snapshot_flow_state();
        fb.connect_fallthrough(else_tail, merge_blk);

        fb.join_flow_states(&then_snap, &else_snap);
        fb.switch_to(merge_blk);
        return res_var;
    }

    // Swift / Ruby ternary expression `cond ? then_expr : else_expr` with guard extraction
    if slice.len() >= 5
        && let Some(q_pos) = slice.iter().position(|n| node_text(*n).trim() == "?")
        && q_pos > 0
        && let Some(c_pos) = slice[q_pos + 1..]
            .iter()
            .position(|n| node_text(*n).trim() == ":")
            .map(|p| q_pos + 1 + p)
        && c_pos > q_pos + 1
        && c_pos + 1 < slice.len()
    {
        let cond_sl = &slice[..q_pos];
        let prev_cond = fb.in_condition;
        fb.in_condition = true;
        let cond_var = lower_flat_expr(fb, cond_sl, lang, span, depth + 1);
        fb.in_condition = prev_cond;
        let guards = extract_flat_guard_sanitizers(fb, cond_sl, lang);
        let pre_snap = fb.snapshot_flow_state();
        let cond_blk = fb.cur_block;
        fb.emit(
            MapleInst {
                op: OP_BRANCH_CONST,
                aux: 0,
                dst: 0,
                src1: cond_var,
                src2: 0,
                imm: 0,
            },
            span,
        );
        let then_blk = fb.new_block();
        let else_blk = fb.new_block();
        let merge_blk = fb.new_block();
        fb.set_branch_edges(cond_blk, then_blk, else_blk);
        let res_var = fb.alloc_tmp();

        fb.switch_to(then_blk);
        for g in &guards {
            if g.on_true {
                emit_guard_spec(fb, g, span);
            }
        }
        let tv = lower_flat_expr(fb, &slice[q_pos + 1..c_pos], lang, span, depth + 1);
        fb.emit(
            MapleInst {
                op: OP_COPY,
                aux: 0,
                dst: res_var,
                src1: tv,
                src2: 0,
                imm: 0,
            },
            span,
        );
        let then_tail = fb.cur_block;
        let then_snap = fb.snapshot_flow_state();
        fb.connect_fallthrough(then_tail, merge_blk);

        fb.restore_flow_state(&pre_snap);
        fb.switch_to(else_blk);
        for g in &guards {
            if !g.on_true {
                emit_guard_spec(fb, g, span);
            }
        }
        let fv = lower_flat_expr(fb, &slice[c_pos + 1..], lang, span, depth + 1);
        fb.emit(
            MapleInst {
                op: OP_COPY,
                aux: 0,
                dst: res_var,
                src1: fv,
                src2: 0,
                imm: 0,
            },
            span,
        );
        let else_tail = fb.cur_block;
        let else_snap = fb.snapshot_flow_state();
        fb.connect_fallthrough(else_tail, merge_blk);

        fb.join_flow_states(&then_snap, &else_snap);
        fb.switch_to(merge_blk);
        return res_var;
    }

    // Ruby stabby lambda / proc / lambda `.call(args)`:
    // `->(v) { ... }.call(x)`, `proc { |v| ... }.call(x)`, `lambda { |v| ... }.call(x)`
    if lang == FlatLang::Ruby
        && slice.len() >= 4
        && slice.last().is_some_and(|n| n.kind() == "parenthesized")
        && let Some(call_pos) = slice.iter().rposition(|n| node_text(*n).trim() == "call")
        && call_pos >= 2
        && node_text(slice[call_pos - 1]).trim() == "."
        && slice[call_pos - 2].kind() == "block"
    {
        let blk = slice[call_pos - 2];
        let head = &slice[..call_pos - 2];
        let head_first = head.first().map(|n| node_text(*n).trim()).unwrap_or("");
        if matches!(head_first, "->" | "proc" | "lambda") {
            let arg_inner = flat_block_inner(*slice.last().unwrap(), lang);
            let arg_slices = split_flat_args(&arg_inner);
            let mut arg_vars = Vec::with_capacity(arg_slices.len());
            for asl in arg_slices {
                arg_vars.push(lower_flat_expr(fb, asl, lang, span, depth + 1));
            }
            // Bind block parameter(s) to call args and lower block body inline!
            let mut blk_inner = flat_block_inner(blk, lang);
            let mut params: Vec<String> = Vec::new();
            // Stabby lambda params `->(v) { ... }`
            if head_first == "->"
                && let Some(pnode) = head.iter().find(|n| n.kind() == "parenthesized")
            {
                for pn in flat_block_inner(*pnode, lang) {
                    if is_ident_node(pn) {
                        params.push(node_text(pn).trim().to_string());
                    }
                }
            }
            // Block params `{ |v| ... }`
            if blk_inner
                .first()
                .is_some_and(|n| node_text(*n).trim() == "|")
                && let Some(close_bar) = blk_inner
                    .iter()
                    .skip(1)
                    .take(8)
                    .position(|n| node_text(*n).trim() == "|")
            {
                for &p in &blk_inner[1..=close_bar] {
                    if is_ident_node(p) {
                        params.push(node_text(p).trim().to_string());
                    }
                }
                blk_inner = blk_inner[close_bar + 2..].to_vec();
            }
            for (pidx, pname) in params.iter().enumerate() {
                if let Some(&av) = arg_vars.get(pidx) {
                    let pv = fb.get_or_alloc_var(pname);
                    fb.emit(
                        MapleInst {
                            op: OP_COPY,
                            aux: 0,
                            dst: pv,
                            src1: av,
                            src2: 0,
                            imm: 0,
                        },
                        span,
                    );
                    fb.emit_copy_metadata(pv, av);
                }
            }
            let body_val = lower_flat_expr(fb, &blk_inner, lang, span, depth + 1);
            return body_val;
        }
    }

    // Ruby / Kotlin / Swift standalone closure expressions (Hybrid Lambda Lifting in flat lowerer):
    // - Ruby: `->(x) { body }`, `-> x { body }`, `lambda { |x| body }`, `lambda do |x| ... end`, `proc { |x| body }`
    // - Kotlin / Swift: `{ x -> body }` / `{ (x: T) in body }` / `{ body }`
    if (lang == FlatLang::Ruby
        && slice.len() >= 2
        && slice
            .last()
            .is_some_and(|n| matches!(n.kind(), "block" | "do_block"))
        && matches!(
            slice.first().map(|n| node_text(*n).trim()),
            Some("->" | "lambda" | "proc")
        ))
        || (matches!(lang, FlatLang::Kotlin | FlatLang::Swift)
            && slice.len() == 1
            && slice[0].kind() == "block")
    {
        let lname = lower_flat_lifted_closure(fb, slice, lang, span);
        let tmp = fb.emit_unknown_clean(span);
        fb.tmp_lambda_fn.insert(tmp, lname);
        return tmp;
    }

    // Ruby inline `expr1 rescue expr2` modifier (lowest expression precedence):
    // result is `expr1 ⊔ expr2` so taint in `expr1` is preserved across `rescue fallback`!
    if lang == FlatLang::Ruby
        && let Some(r_idx) = slice.iter().rposition(|n| {
            matches!(n.kind(), "rescue_mod" | "rescue") || node_text(*n).trim() == "rescue"
        })
        && r_idx > 0
        && r_idx + 1 < slice.len()
    {
        let lhs = lower_flat_expr(fb, &slice[..r_idx], lang, span, depth + 1);
        let rhs = lower_flat_expr(fb, &slice[r_idx + 1..], lang, span, depth + 1);
        let dst = fb.alloc_tmp();
        fb.emit(
            MapleInst {
                op: OP_MERGE,
                aux: 0,
                dst,
                src1: lhs,
                src2: rhs,
                imm: 0,
            },
            span,
        );
        fb.emit_merge_metadata(dst, lhs, rhs);
        if fb.derived_from.contains_key(&lhs) || fb.url_derived_vars.contains(&lhs) {
            fb.record_derived_from(dst, lhs);
        }
        if fb.url_derived_vars.contains(&lhs) {
            fb.url_derived_vars.insert(dst);
        }
        if fb.url_host_vars.contains(&lhs) {
            fb.url_host_vars.insert(dst);
        }
        return dst;
    }

    // Trailing lambda / route block (`get("/orders/search") { ... }`, `routing { ... }`, `get '/s' do ... end`)
    // SOUNDNESS: In Ruby, a `{ ... }` (`block`) immediately preceded by an operator (`||`, `&&`,
    // `or`, `and`, `:`, `=>`, `,`, `?`, `=`, `rescue`, etc.) or keyword label (`locals:`) is a
    // Hash literal operand/argument — NEVER a trailing lambda block!
    let ruby_block_is_hash_arg = lang == FlatLang::Ruby
        && slice.len() >= 2
        && slice.last().is_some_and(|n| n.kind() == "block")
        && {
            let pt = node_text(slice[slice.len() - 2]).trim();
            pt.ends_with(':')
                || matches!(
                    pt,
                    ":" | "=>"
                        | ","
                        | "("
                        | "["
                        | "||"
                        | "&&"
                        | "or"
                        | "and"
                        | "="
                        | "+="
                        | "=="
                        | "!="
                        | "?"
                        | "+"
                        | "-"
                        | "*"
                        | "/"
                        | "%"
                        | "<<"
                        | "rescue"
                )
        };
    if slice.len() >= 2
        && !ruby_block_is_hash_arg
        && slice
            .last()
            .is_some_and(|n| matches!(n.kind(), "block" | "do_block"))
    {
        let blk = *slice.last().unwrap();
        let head = &slice[..slice.len() - 1];
        return lower_flat_trailing_lambda(fb, head, blk, lang, span, depth + 1);
    }

    // Kotlin Ktor `call.receive<T>()` / `call.parameters[...]` / `call.request.headers[...]`:
    // MUST run BEFORE `PREC_LEVELS` so `<` and `>` type arguments in `call.receive<ByteArray>()`
    // are NOT mis-parsed as less-than / greater-than comparison operators!
    if lang == FlatLang::Kotlin {
        let joined_kt: String = slice.iter().map(|n| node_text(*n)).collect();
        let joined_kt_compact = joined_kt.replace([' ', '\t'], "").to_ascii_lowercase();
        let ktor_early_mask = if joined_kt_compact.starts_with("call.receive<")
            || joined_kt_compact == "call.receive()"
            || joined_kt_compact == "call.receivetext()"
            || joined_kt_compact == "call.receivechannel()"
        {
            Some(maple_abi::BIT_HTTP_BODY | ALL_INJECTION_HAZ)
        } else {
            None
        };
        if let Some(mask) = ktor_early_mask {
            let dst = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_SOURCE,
                    aux: 0,
                    dst,
                    src1: 0,
                    src2: 0,
                    imm: mask,
                },
                span,
            );
            fb.var_source_mask.insert(dst, mask);
            return dst;
        }
    }

    // Ruby shovel-append mutator (`allowed << x`) & Sinatra streaming output (`out << "<div>" + x`):
    // invalidate container allowlist immutability, emit XSS if streaming HTML, and merge into receiver!
    if lang == FlatLang::Ruby
        && slice.len() >= 3
        && node_text(slice[1]).trim() == "<<"
        && is_ident_node(slice[0])
    {
        let recv_name = node_text(slice[0]).trim();
        let rv = fb.get_or_alloc_var(recv_name);
        let av = lower_flat_expr(fb, &slice[2..], lang, span, depth + 1);
        let av_flags = fb.var_str_flags.get(&av).copied().unwrap_or(0);
        if (fb.ruby_html_content_type || (av_flags & STR_FLAG_HINT_HTML) != 0)
            && matches!(recv_name, "out" | "stream" | "io" | "body" | "response")
        {
            emit_sink_inst(fb, 3, HAZ_XSS, Some("html"), av, span);
        }
        fb.invalidate_container_immutability(rv);
        if let Some(items) = fb.var_list_items.get_mut(&rv)
            && items.len() < MAX_LIST_TRACKED_ITEMS
        {
            items.push(av);
        }
        fb.emit(
            MapleInst {
                op: OP_MERGE,
                aux: 0,
                dst: rv,
                src1: rv,
                src2: av,
                imm: 0,
            },
            span,
        );
        fb.emit_merge_metadata(rv, rv, av);
        return rv;
    }

    // Ruby parenthesis-free calls (`render inline: "<p>" + x + "</p>"`, `system "echo " + x`,
    // `redirect data`, `redirect_to data, allow_other_host: true`, `erb "...", locals: { ... }`,
    // `content_type :html`, `eval data`): per Ruby grammar, `foo a + b` binds looser than binary
    // operators (`foo(a + b)`), so this MUST run BEFORE `PREC_LEVELS` while strictly rejecting
    // operators, `(`, `[`, and Ruby keywords so `a + b`, `f(x) + y`, and `a[i] + y` still split!
    if lang == FlatLang::Ruby
        && slice.len() >= 2
        && is_ident_node(slice[0])
        && !matches!(
            node_text(slice[0]).trim(),
            "not"
                | "and"
                | "or"
                | "if"
                | "unless"
                | "while"
                | "until"
                | "case"
                | "when"
                | "begin"
                | "rescue"
                | "ensure"
                | "end"
                | "def"
                | "class"
                | "module"
                | "do"
                | "then"
                | "else"
                | "elsif"
                | "return"
                | "for"
                | "in"
                | "true"
                | "false"
                | "nil"
                | "self"
        )
    {
        let mut callee_end = 1usize;
        while callee_end + 1 < slice.len()
            && matches!(node_text(slice[callee_end]).trim(), "." | "?." | "::")
            && is_ident_node(slice[callee_end + 1])
        {
            callee_end += 2;
        }
        if callee_end < slice.len() {
            let next_node = slice[callee_end];
            let next_tok = node_text(next_node).trim();
            let next_is_non_arg = matches!(
                next_node.kind(),
                "parenthesized" | "bracketed" | "array" | "do_block"
            ) || matches!(
                next_tok,
                "=" | "+="
                    | "-="
                    | "*="
                    | "/="
                    | "||="
                    | "&&="
                    | "=="
                    | "!="
                    | "==="
                    | "<=>"
                    | "=~"
                    | "!~"
                    | "<"
                    | "<="
                    | ">"
                    | ">="
                    | "+"
                    | "-"
                    | "*"
                    | "/"
                    | "%"
                    | "**"
                    | "&&"
                    | "||"
                    | "and"
                    | "or"
                    | "<<"
                    | ">>"
                    | "&"
                    | "|"
                    | "^"
                    | "."
                    | "?."
                    | "::"
                    | "?"
                    | ":"
                    | "=>"
                    | ","
                    | "rescue"
                    | "if"
                    | "unless"
                    | "while"
                    | "until"
            );
            if !next_is_non_arg {
                let callee_raw: String = slice[..callee_end]
                    .iter()
                    .map(|n| node_text(*n).trim())
                    .collect();
                let arg_slices = split_flat_args(&slice[callee_end..]);
                if !arg_slices.is_empty() {
                    return lower_flat_call(
                        fb,
                        &callee_raw,
                        None,
                        &arg_slices,
                        lang,
                        span,
                        depth + 1,
                    );
                }
            }
        }
    }

    // Precedence levels (lowest to highest, split at rightmost operator of lowest precedence)
    // Includes Kotlin Elvis `?:` and Swift nil-coalescing `??`!
    const PREC_LEVELS: &[&[&str]] = &[
        &["?:", "??"],
        &["||", "or"],
        &["&&", "and"],
        &["==", "!="],
        &["<", "<=", ">", ">="],
        &["+", "-"],
        &["*", "/", "%"],
    ];
    for level in PREC_LEVELS {
        for idx in (1..slice.len().saturating_sub(1)).rev() {
            let t = node_text(slice[idx]).trim();
            if level.contains(&t) {
                // Timing-unsafe `==` / `!=` on secret/token/hmac/signature values in Kotlin/Swift (`rule_id = 16`)
                if matches!(lang, FlatLang::Kotlin | FlatLang::Swift) && matches!(t, "==" | "!=") {
                    let lhs_txt: String = slice[..idx].iter().map(|n| node_text(*n)).collect();
                    let rhs_txt: String = slice[idx + 1..].iter().map(|n| node_text(*n)).collect();
                    let lt = lhs_txt.trim();
                    let rt = rhs_txt.trim();
                    let is_trivial_null_empty = |s: &str| {
                        matches!(s, "null" | "nil" | "\"\"" | "''" | "true" | "false" | "0")
                    };
                    let has_secret_token = |s: &str| {
                        let sl = s.to_ascii_lowercase();
                        sl.contains("secret")
                            || sl.contains("token")
                            || sl.contains("hmac")
                            || sl.contains("signature")
                            || sl.contains("digest")
                            || sl.contains("apikey")
                            || sl.contains("api_key")
                    };
                    if !is_trivial_null_empty(lt)
                        && !is_trivial_null_empty(rt)
                        && (has_secret_token(lt) || has_secret_token(rt))
                    {
                        fb.push_direct(
                            16,
                            span,
                            "Timing-unsafe `==` comparison on secret/HMAC/signature value; use constant-time equality".to_string(),
                            t,
                        );
                    }
                }
                let lhs = lower_flat_expr(fb, &slice[..idx], lang, span, depth + 1);
                let rhs = lower_flat_expr(fb, &slice[idx + 1..], lang, span, depth + 1);
                if t == "+"
                    && fb.var_source_mask.get(&lhs).copied().unwrap_or(0) == 0
                    && !fb.var_param_origin.contains_key(&lhs)
                    && fb.var_source_mask.get(&rhs).copied().unwrap_or(0) == 0
                    && !fb.var_param_origin.contains_key(&rhs)
                    && let (Some(ls), Some(rs)) = (
                        fb.var_const_str.get(&lhs).cloned(),
                        fb.var_const_str.get(&rhs).cloned(),
                    )
                {
                    let joined = format!("{ls}{rs}");
                    return fb.emit_const_str(&joined, span);
                }
                let dst = fb.alloc_tmp();
                let is_str_plus = t == "+"
                    && (fb.var_const_str.contains_key(&lhs)
                        || fb.var_const_str.contains_key(&rhs)
                        || fb.var_str_flags.contains_key(&lhs)
                        || fb.var_str_flags.contains_key(&rhs));
                let is_ruby_str_fmt = lang == FlatLang::Ruby
                    && t == "%"
                    && (fb.var_const_str.contains_key(&lhs) || fb.var_str_flags.contains_key(&lhs));
                let is_ruby_or_fallback =
                    lang == FlatLang::Ruby && matches!(t, "||" | "or") && !fb.in_condition;
                let is_merge_op = matches!(t, "?:" | "??")
                    || is_str_plus
                    || is_ruby_str_fmt
                    || is_ruby_or_fallback;
                if is_merge_op {
                    fb.emit(
                        MapleInst {
                            op: OP_MERGE,
                            aux: if is_str_plus || is_ruby_str_fmt {
                                MERGE_STR_CONCAT
                            } else {
                                0
                            },
                            dst,
                            src1: lhs,
                            src2: rhs,
                            imm: 0,
                        },
                        span,
                    );
                    fb.emit_merge_metadata(dst, lhs, rhs);
                } else if let Some(aux) = map_binary_op(t) {
                    fb.emit(
                        MapleInst {
                            op: OP_CONST_BINOP,
                            aux,
                            dst,
                            src1: lhs,
                            src2: rhs,
                            imm: 0,
                        },
                        span,
                    );
                }
                if t == "+" && is_var_clean_non_root_base(fb, lhs) {
                    let rhs_raw: String = slice[idx + 1..].iter().map(|n| node_text(*n)).collect();
                    if is_dir_sep_rhs_expr(fb, rhs, &rhs_raw) {
                        let base_param_opt = fb.typed_dir_param_vars.contains(&lhs).then_some(lhs);
                        fb.trusted_base_prefix_with_sep_vars
                            .insert(dst, base_param_opt);
                    }
                }
                return dst;
            }
        }
    }

    // Check joined text for source expressions (e.g. `params["id"]`, `call.parameters["q"]`,
    // `call.request.headers["X-User"]`, `call.receive<ByteArray>()`, `req.query["q"]`)
    let joined: String = slice.iter().map(|n| node_text(*n)).collect();
    let joined_compact_lower = joined.replace([' ', '\t'], "").to_ascii_lowercase();
    if lang == FlatLang::Kotlin {
        let ktor_mask = if joined_compact_lower.starts_with("call.request.headers[")
            || joined_compact_lower.starts_with("call.request.header(")
        {
            Some(maple_abi::BIT_HTTP_HEADER | ALL_INJECTION_HAZ)
        } else if joined_compact_lower.starts_with("call.parameters[")
            || joined_compact_lower.starts_with("call.request.queryparameters[")
        {
            Some(maple_abi::BIT_HTTP_PARAM | ALL_INJECTION_HAZ)
        } else if joined_compact_lower.starts_with("call.request.cookies[") {
            Some(maple_abi::BIT_HTTP_COOKIE | ALL_INJECTION_HAZ)
        } else if joined_compact_lower.starts_with("call.receive<")
            || joined_compact_lower == "call.receive()"
            || joined_compact_lower == "call.receivetext()"
            || joined_compact_lower == "call.receivechannel()"
        {
            Some(maple_abi::BIT_HTTP_BODY | ALL_INJECTION_HAZ)
        } else {
            None
        };
        if let Some(mask) = ktor_mask {
            let dst = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_SOURCE,
                    aux: 0,
                    dst,
                    src1: 0,
                    src2: 0,
                    imm: mask,
                },
                span,
            );
            fb.var_source_mask.insert(dst, mask);
            return dst;
        }
    }
    if let Some(mask) = catalog::classify_source_expr(fb.language, &joined)
        && !slice.last().is_some_and(|n| n.kind() == "parenthesized")
    {
        let dst = fb.alloc_tmp();
        fb.emit(
            MapleInst {
                op: OP_SOURCE,
                aux: 0,
                dst,
                src1: 0,
                src2: 0,
                imm: mask,
            },
            span,
        );
        fb.var_source_mask.insert(dst, mask);
        return dst;
    }

    // Call expression: `[recv, ".", ] method, parenthesized` (supports chained calls like `sql.raw(q).all()`!)
    if slice.len() >= 2 && slice.last().is_some_and(|n| n.kind() == "parenthesized") {
        let arg_node = *slice.last().unwrap();
        let callee_slice = &slice[..slice.len() - 1];
        // Ruby parenthesis-free outer call wrapping a parenthesized inner call:
        // e.g. `cast_type.deserialize decrypt(value)` -> `[cast_type, ".", deserialize, decrypt, (value)]`.
        // Split at the boundary between two adjacent identifier tokens (`deserialize` | `decrypt`)
        // instead of concatenating them into `"cast_type.deserializedecrypt"`!
        if lang == FlatLang::Ruby
            && callee_slice.len() >= 2
            && let Some(split_pos) = (1..callee_slice.len()).find(|&idx| {
                is_ident_node(callee_slice[idx - 1]) && is_ident_node(callee_slice[idx])
            })
        {
            let outer_slice = &callee_slice[..split_pos];
            let outer_raw: String = outer_slice.iter().map(|n| node_text(*n).trim()).collect();
            let inner_arg_slice = &slice[split_pos..];
            return lower_flat_call(
                fb,
                &outer_raw,
                None,
                &[inner_arg_slice],
                lang,
                span,
                depth + 1,
            );
        }
        let callee_raw: String = callee_slice.iter().map(|n| node_text(*n).trim()).collect();

        // Check for compound chained receiver before the last `.` / `?.` / `::` (e.g. `sql.raw(q)` in `sql.raw(q).all()`)
        let outer_method_lower = callee_raw
            .rsplit(['.', ':', '?'])
            .next()
            .unwrap_or("")
            .to_ascii_lowercase();
        let is_path_canon_call = matches!(
            outer_method_lower.as_str(),
            "canonicalfile"
                | "canonicalpath"
                | "getcanonicalfile"
                | "getcanonicalpath"
                | "normalize"
                | "torealpath"
                | "toabsolutepath"
                | "standardizedfileurl"
                | "standardized"
        );
        let recv_expr_var = callee_slice
            .iter()
            .rposition(|n| matches!(node_text(*n).trim(), "." | "?." | "::"))
            .and_then(|dot_idx| {
                let recv_sl = &callee_slice[..dot_idx];
                let has_compound = recv_sl
                    .iter()
                    .any(|n| matches!(n.kind(), "parenthesized" | "bracketed" | "array" | "block"));
                if has_compound {
                    let prev_sup = fb.suppress_eager_path_ctor_sink;
                    if is_path_canon_call {
                        fb.suppress_eager_path_ctor_sink = true;
                    }
                    let rv = lower_flat_expr(fb, recv_sl, lang, span, depth + 1);
                    fb.suppress_eager_path_ctor_sink = prev_sup;
                    Some(rv)
                } else {
                    None
                }
            });

        let arg_inner = flat_block_inner(arg_node, lang);
        let arg_slices = split_flat_args(&arg_inner);
        return lower_flat_call(
            fb,
            &callee_raw,
            recv_expr_var,
            &arg_slices,
            lang,
            span,
            depth + 1,
        );
    }

    // Subscript read: `d["b"]`, `a.b["k"]`, `foo(x)[0]`
    if slice.len() >= 2
        && slice
            .last()
            .is_some_and(|n| matches!(n.kind(), "bracketed" | "array"))
    {
        let obj_slice = &slice[..slice.len() - 1];
        let obj_var = if obj_slice.len() == 1 && is_ident_node(obj_slice[0]) {
            fb.get_or_alloc_var(node_text(obj_slice[0]).trim())
        } else {
            lower_flat_expr(fb, obj_slice, lang, span, depth + 1)
        };
        let key_inner = flat_block_inner(*slice.last().unwrap(), lang);
        let dst = fb.alloc_tmp();
        let static_key = if key_inner.len() == 1 {
            extract_static_key_bytes(key_inner[0])
        } else if lang == FlatLang::Ruby
            && key_inner.len() == 2
            && node_text(key_inner[0]).trim() == ":"
        {
            let k = node_text(key_inner[1]).trim();
            is_simple_ident(k).then(|| k.to_string())
        } else {
            None
        };
        if let Some(sk) = static_key {
            fb.emit(
                MapleInst {
                    op: OP_LOAD_KEY,
                    aux: 1,
                    dst,
                    src1: obj_var,
                    src2: 0,
                    imm: fnv1a_56(sk.as_bytes()),
                },
                span,
            );
        } else {
            let kv = lower_flat_expr(fb, &key_inner, lang, span, depth + 1);
            // Ruby Sequel `DB["SELECT * FROM users WHERE id = '" + data + "'"]`:
            // subscripting a SQL database handle with a dynamic SQL query string is an SQLi sink!
            if lang == FlatLang::Ruby {
                let obj_txt: String = obj_slice.iter().map(|n| node_text(*n).trim()).collect();
                let obj_lower = obj_txt.to_ascii_lowercase();
                let obj_ty_lower = fb
                    .var_resolved_type
                    .get(&obj_var)
                    .or_else(|| fb.var_types.get(&normalize_var_name("ruby", &obj_txt)))
                    .map(|s| s.to_ascii_lowercase())
                    .unwrap_or_default();
                let is_db_handle = obj_ty_lower.contains("sequel")
                    || obj_ty_lower.contains("database")
                    || obj_ty_lower.contains("connection")
                    || matches!(obj_lower.as_str(), "db" | "conn" | "connection");
                let kv_flags = fb.var_str_flags.get(&kv).copied().unwrap_or(0);
                if is_db_handle
                    && !fb.var_const_str.contains_key(&kv)
                    && (kv_flags & STR_FLAG_HINT_SQL) != 0
                {
                    emit_sink_inst(fb, 1, HAZ_SQLI, Some("sql"), kv, span);
                }
            }
            fb.emit(
                MapleInst {
                    op: OP_LOAD_KEY,
                    aux: 0,
                    dst,
                    src1: obj_var,
                    src2: kv,
                    imm: 0,
                },
                span,
            );
        }
        // Propagate trusted OS sandbox directory metadata through `[0]` indexing
        // (e.g. Swift `FileManager.default.urls(for: .documentDirectory, in: .userDomainMask)[0]`).
        if fb.trusted_non_root_dir_vars.contains(&obj_var)
            && fb.var_source_mask.get(&obj_var).copied().unwrap_or(0) == 0
            && !fb.var_param_origin.contains_key(&obj_var)
        {
            fb.trusted_non_root_dir_vars.insert(dst);
            fb.path_vars.insert(dst);
            if let Some(ty) = fb.var_resolved_type.get(&obj_var).cloned() {
                fb.var_resolved_type.insert(dst, ty);
            }
        }
        return dst;
    }

    // Single atom (int literal, string literal with Kotlin `$ident`/`${expr}` or Swift `\(expr)`, identifier)
    if slice.len() == 1 {
        let atom = slice[0];
        let at = node_text(atom).trim();
        if let Some(n) = parse_int_or_bool_literal(atom.kind(), at) {
            return fb.emit_const_int(n, span);
        }
        if is_string_kind(atom.kind()) || at.starts_with('"') || at.starts_with('\'') {
            return lower_flat_string_atom(fb, atom, lang, span, depth + 1);
        }
        return fb.get_or_alloc_var(at);
    }

    // Dotted field access: `obj.field` (or chained `File(base, user).canonicalFile`, `url.host`)
    if let Some(dot_idx) = slice
        .iter()
        .rposition(|n| matches!(node_text(*n).trim(), "." | "?."))
        && dot_idx > 0
        && dot_idx + 1 < slice.len()
    {
        let field_name = node_text(slice[dot_idx + 1]).trim();
        let fl = field_name.to_ascii_lowercase();
        let is_path_canon_prop = matches!(
            fl.as_str(),
            "canonicalfile"
                | "canonicalpath"
                | "absolutefile"
                | "absolutepath"
                | "standardizedfileurl"
                | "standardized"
                | "resolvingsymlinksinpath"
        );
        let prev_sup = fb.suppress_eager_path_ctor_sink;
        if is_path_canon_prop {
            fb.suppress_eager_path_ctor_sink = true;
        }
        let obj_var = lower_flat_expr(fb, &slice[..dot_idx], lang, span, depth + 1);
        fb.suppress_eager_path_ctor_sink = prev_sup;
        // Ruby/Kotlin parenthesis-free lambda invocation (`f.call` / `f.invoke`):
        if matches!(field_name, "call" | "invoke")
            && (fb.tmp_lambda_fn.contains_key(&obj_var)
                || (dot_idx == 1
                    && fb.var_lambda_fn.contains_key(&normalize_var_name(
                        fb.language,
                        node_text(slice[0]).trim(),
                    ))))
        {
            let recv_name = node_text(slice[0]).trim();
            let full_callee = format!("{recv_name}.{field_name}");
            return lower_flat_call(fb, &full_callee, Some(obj_var), &[], lang, span, depth + 1);
        }
        // Ruby zero-arg parenthesis-free methods (`data.to_s`, `data.strip`, `Class.new do ... end.new`,
        // `URI.open(x).read`): copy value + full metadata (preserving `derived_from`,
        // (e.g. `var_sanitize_mask`, `var_stripped_chars`, `var_const_str`)!
        if lang == FlatLang::Ruby
            && matches!(
                fl.as_str(),
                "to_s"
                    | "to_str"
                    | "strip"
                    | "lstrip"
                    | "rstrip"
                    | "chomp"
                    | "chop"
                    | "downcase"
                    | "upcase"
                    | "capitalize"
                    | "swapcase"
                    | "squeeze"
                    | "scrub"
                    | "freeze"
                    | "dup"
                    | "clone"
                    | "first"
                    | "last"
                    | "compact"
                    | "flatten"
                    | "new"
                    | "read"
                    | "all"
            )
        {
            let dst = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_COPY,
                    aux: 0,
                    dst,
                    src1: obj_var,
                    src2: 0,
                    imm: 0,
                },
                span,
            );
            fb.emit_copy_metadata(dst, obj_var);
            fb.record_derived_from(dst, obj_var);
            return dst;
        }
        let dst = fb.alloc_tmp();
        fb.emit(
            MapleInst {
                op: OP_LOAD_KEY,
                aux: 1,
                dst,
                src1: obj_var,
                src2: 0,
                imm: fnv1a_56(field_name.as_bytes()),
            },
            span,
        );
        if is_path_canon_prop && !matches!(fl.as_str(), "absolutefile" | "absolutepath") {
            fb.canonicalized_path_vars.insert(dst);
            fb.path_vars.insert(dst);
        }
        // Preserve constant path, trusted OS sandbox dir, typed dir param, canonicalized status,
        // and accurate resolved type through path normalization/projection properties.
        if is_path_canon_prop || fl == "path" {
            let obj_src_mask = fb.var_source_mask.get(&obj_var).copied().unwrap_or(0);
            if obj_src_mask == 0 {
                if !fb.var_param_origin.contains_key(&obj_var) {
                    if let Some(cs) = fb.var_const_str.get(&obj_var).cloned() {
                        fb.var_const_str.insert(dst, cs);
                    }
                    if fb.trusted_non_root_dir_vars.contains(&obj_var) {
                        fb.trusted_non_root_dir_vars.insert(dst);
                    }
                }
                if fb.typed_dir_param_vars.contains(&obj_var) {
                    fb.typed_dir_param_vars.insert(dst);
                    if let Some(&pidx) = fb.var_param_origin.get(&obj_var) {
                        fb.var_param_origin.insert(dst, pidx);
                    }
                }
            }
            if fl == "path" && fb.canonicalized_path_vars.contains(&obj_var) {
                fb.canonicalized_path_vars.insert(dst);
            }
            match fl.as_str() {
                "canonicalpath" | "absolutepath" | "path" => {
                    fb.var_resolved_type.insert(dst, "String".to_string());
                }
                "canonicalfile" | "absolutefile" => {
                    fb.var_resolved_type.insert(dst, "File".to_string());
                }
                "standardizedfileurl" | "standardized" | "resolvingsymlinksinpath" => {
                    fb.var_resolved_type.insert(dst, "URL".to_string());
                }
                _ => {}
            }
        }
        // Android stdlib non-root app-sandbox directory properties (`context.filesDir`,
        // `context.cacheDir`, `context.externalFilesDir`, `context.noBackupFilesDir`).
        if lang == FlatLang::Kotlin
            && matches!(
                fl.as_str(),
                "filesdir" | "cachedir" | "externalfilesdir" | "nobackupfilesdir"
            )
            && fb.var_source_mask.get(&obj_var).copied().unwrap_or(0) == 0
        {
            fb.trusted_non_root_dir_vars.insert(dst);
            fb.path_vars.insert(dst);
            fb.var_resolved_type.insert(dst, "File".to_string());
        }
        // Apple Foundation `FileManager.default.urls(for: .documentDirectory, ...).first`
        if lang == FlatLang::Swift
            && fl == "first"
            && fb.trusted_non_root_dir_vars.contains(&obj_var)
            && fb.var_source_mask.get(&obj_var).copied().unwrap_or(0) == 0
            && !fb.var_param_origin.contains_key(&obj_var)
        {
            fb.trusted_non_root_dir_vars.insert(dst);
            fb.path_vars.insert(dst);
            if let Some(ty) = fb.var_resolved_type.get(&obj_var).cloned() {
                fb.var_resolved_type.insert(dst, ty);
            }
        }
        if is_c_or_cpp(fb.language) {
            fb.loaded_field_vars.insert(dst);
        }
        if dot_idx == 1
            && matches!(node_text(slice[0]).trim(), "self" | "this")
            && !fb.is_constructor
        {
            let has_tainted_field = fb.class_name.as_ref().is_some_and(|cls| {
                fb.class_field_flows
                    .get(&(cls.clone(), field_name.to_string()))
                    .is_some_and(|ff| ff.source_mask != 0)
            });
            if has_tainted_field
                && let Some(ref cls) = fb.class_name
                && let Some(&ff) = fb
                    .class_field_flows
                    .get(&(cls.clone(), field_name.to_string()))
            {
                let seed_mask = ff.source_mask
                    | ALL_INJECTION_HAZ
                    | param_tag_bit(ff.from_ctor_param.unwrap_or(0));
                fb.emit(
                    MapleInst {
                        op: OP_SOURCE,
                        aux: 0,
                        dst,
                        src1: 0,
                        src2: 0,
                        imm: seed_mask,
                    },
                    span,
                );
                fb.var_source_mask.insert(dst, seed_mask);
            } else {
                let fn_norm = normalize_var_name(fb.language, field_name);
                if let Some(cs) = fb.immutable_const_strs.get(&fn_norm).cloned() {
                    fb.var_const_str.insert(dst, cs);
                }
                if let Some(ty) = fb.immutable_var_types.get(&fn_norm).cloned() {
                    fb.var_resolved_type.insert(dst, ty);
                }
                if fb.immutable_trusted_dirs.contains(&fn_norm) {
                    fb.trusted_non_root_dir_vars.insert(dst);
                    fb.path_vars.insert(dst);
                }
                if fb.immutable_trusted_prefixes.contains(&fn_norm) {
                    fb.trusted_base_prefix_with_sep_vars.insert(dst, None);
                    fb.path_vars.insert(dst);
                }
            }
        }
        let is_url_host = matches!(
            fl.as_str(),
            "host" | "hostname" | "netloc" | "origin" | "authority"
        );
        let is_url_scheme = matches!(fl.as_str(), "scheme" | "protocol");
        let is_url_comp =
            is_url_host || is_url_scheme || matches!(fl.as_str(), "port" | "absolutestring");
        let is_path_comp = is_path_canon_prop
            || matches!(
                fl.as_str(),
                "path" | "lastpathcomponent" | "name" | "parent"
            );
        if fb.derived_from.contains_key(&obj_var)
            || fb.url_derived_vars.contains(&obj_var)
            || fb.path_vars.contains(&obj_var)
            || is_url_comp
            || is_path_comp
        {
            fb.record_derived_from(dst, obj_var);
            if is_url_comp || fb.url_derived_vars.contains(&obj_var) {
                fb.url_derived_vars.insert(dst);
                if is_url_host {
                    fb.url_host_vars.insert(dst);
                    fb.url_scheme_vars.remove(&dst);
                } else if is_url_scheme {
                    fb.url_scheme_vars.insert(dst);
                    fb.url_host_vars.remove(&dst);
                }
            }
            if is_path_comp || fb.path_vars.contains(&obj_var) {
                fb.path_vars.insert(dst);
            }
        }
        return dst;
    }

    // Fallback: merge identifiers
    let mut acc = None;
    for &n in slice {
        if is_ident_node(n) {
            let v = fb.get_or_alloc_var(node_text(n).trim());
            acc = Some(match acc {
                None => v,
                Some(prev) => {
                    let tmp = fb.alloc_tmp();
                    fb.emit(
                        MapleInst {
                            op: OP_MERGE,
                            aux: 0,
                            dst: tmp,
                            src1: prev,
                            src2: v,
                            imm: 0,
                        },
                        span,
                    );
                    tmp
                }
            });
        }
    }
    acc.unwrap_or_else(|| fb.emit_unknown_clean(span))
}

fn lower_flat_string_atom(
    fb: &mut FnBuilder<'_>,
    atom: NodeRef<'_, '_>,
    lang: FlatLang,
    span: (u32, u32),
    depth: u32,
) -> u16 {
    // 1. Walk structured CST string parts (`template_identifier` in Kotlin, `interpolation` in Swift)
    let mut parts: Vec<StrPart> = Vec::new();
    let mut has_interp = false;
    collect_flat_string_parts(fb, atom, lang, &mut parts, &mut has_interp, depth);
    if has_interp {
        if !parts.iter().any(|p| matches!(p, StrPart::Var(_))) {
            // All interpolations were safe parameterized binds (e.g. Swift SQLKit `\(bind: x)`).
            let mut tpl = String::new();
            for p in &parts {
                if let StrPart::Const(s) = p {
                    tpl.push_str(s);
                }
            }
            return fb.emit_const_str(&tpl, span);
        }
        let acc = emit_interleaved_str_parts(fb, &parts, span);
        fb.var_const_str.remove(&acc);
        return acc;
    }

    // 2. Fallback for leaf/unstructured template strings (`${x}`, `$ident`, `\(x)`, `#{x}`)
    let at = node_text(atom).trim();
    let unq = unquote_string(at);
    let (open, close) = match lang {
        FlatLang::Kotlin => ("${", "}"),
        FlatLang::Swift => ("\\(", ")"),
        FlatLang::Ruby => ("#{", "}"),
    };
    if unq.contains(open) {
        let raw_parts = extract_braced_interpolations_parts(&unq, open, close);
        if raw_parts
            .iter()
            .any(|p| matches!(p, RawInterpPart::Expr(_)))
        {
            let lowered_parts: Vec<StrPart> = raw_parts
                .into_iter()
                .map(|p| match p {
                    RawInterpPart::Const(s) => StrPart::Const(s),
                    RawInterpPart::Expr(vn) => StrPart::Var(fb.get_or_alloc_var(&vn)),
                })
                .collect();
            let acc = emit_interleaved_str_parts(fb, &lowered_parts, span);
            fb.var_const_str.remove(&acc);
            return acc;
        }
    }
    if lang == FlatLang::Kotlin && unq.contains('$') {
        let raw_parts = extract_php_interpolations_parts(&unq);
        if raw_parts
            .iter()
            .any(|p| matches!(p, RawInterpPart::Expr(_)))
        {
            let lowered_parts: Vec<StrPart> = raw_parts
                .into_iter()
                .map(|p| match p {
                    RawInterpPart::Const(s) => StrPart::Const(s),
                    RawInterpPart::Expr(vn) => StrPart::Var(fb.get_or_alloc_var(&vn)),
                })
                .collect();
            let acc = emit_interleaved_str_parts(fb, &lowered_parts, span);
            fb.var_const_str.remove(&acc);
            return acc;
        }
    }

    fb.emit_const_str(&unq, span)
}

fn collect_flat_string_parts(
    fb: &mut FnBuilder<'_>,
    node: NodeRef<'_, '_>,
    lang: FlatLang,
    parts: &mut Vec<StrPart>,
    has_interp: &mut bool,
    depth: u32,
) {
    if depth > 64 {
        return;
    }
    match node.kind() {
        "str_text" => {
            parts.push(StrPart::Const(node_text(node).to_string()));
            return;
        }
        "template_identifier" => {
            *has_interp = true;
            let raw = node_text(node).trim();
            let ident = raw.trim_start_matches('$');
            if !ident.is_empty() {
                parts.push(StrPart::Var(fb.get_or_alloc_var(ident)));
            }
            return;
        }
        "interpolation" | "template_expression" | "string_interpolation" => {
            *has_interp = true;
            let inner = flat_block_inner(node, lang);
            let expr_slice: Vec<_> = inner
                .into_iter()
                .filter(|n| {
                    !matches!(
                        node_text(*n).trim(),
                        "\\(" | "${" | "#{" | "(" | ")" | "{" | "}" | ""
                    )
                })
                .collect();
            // Swift SQLKit safe parameterized bind `\(bind: email)`: emit `?`, do NOT merge taint!
            if lang == FlatLang::Swift
                && expr_slice.len() >= 2
                && node_text(expr_slice[0]).trim() == "bind"
                && node_text(expr_slice[1]).trim() == ":"
            {
                parts.push(StrPart::Const("?".to_string()));
                return;
            }
            // Strip Swift SQLKit unsafe labels (`\(unsafeRaw: x)`, `\(raw: x)`, `\(ident: x)`)
            let lowered_slice = if lang == FlatLang::Swift
                && expr_slice.len() >= 3
                && node_text(expr_slice[1]).trim() == ":"
            {
                &expr_slice[2..]
            } else {
                &expr_slice[..]
            };
            let v = if !lowered_slice.is_empty() {
                lower_flat_expr(fb, lowered_slice, lang, node_span(node), depth + 1)
            } else {
                fb.emit_unknown_clean(node_span(node))
            };
            parts.push(StrPart::Var(v));
            return;
        }
        "str_open" | "str_close" => return,
        _ => {}
    }
    for ch in node.children() {
        collect_flat_string_parts(fb, ch, lang, parts, has_interp, depth + 1);
    }
}

fn lower_flat_trailing_lambda(
    fb: &mut FnBuilder<'_>,
    head: &[NodeRef<'_, '_>],
    blk: NodeRef<'_, '_>,
    lang: FlatLang,
    span: (u32, u32),
    depth: u32,
) -> u16 {
    let inner = flat_block_inner(blk, lang);
    // Detect HTTP route verb call (`get("/orders/search")`, `post("/...")`, `app.get("/...")`,
    // `get '/search'`, etc.) vs chained trailing method (`ObjectInputStream(...).use`, `ObjectMapper().apply`,
    // `user_input.split(',').each`, `expr.then`, `expr.tap`).
    let route_verb_leaf = head
        .iter()
        .take_while(|n| !matches!(n.kind(), "parenthesized" | "string" | "string_literal"))
        .filter(|n| is_ident_node(**n))
        .last()
        .map(|n| node_text(*n).trim().to_ascii_lowercase())
        .unwrap_or_default();
    let chained_method_leaf: Option<String> = head
        .iter()
        .rposition(|n| matches!(node_text(*n).trim(), "." | "?."))
        .filter(|&dot_idx| dot_idx > 0 && dot_idx + 1 == head.len() - 1)
        .and_then(|_| head.last().filter(|n| is_ident_node(**n)))
        .map(|n| node_text(*n).trim().to_ascii_lowercase());
    let verb_leaf = chained_method_leaf.unwrap_or_else(|| route_verb_leaf.clone());
    let has_trailing_chained_method = head
        .iter()
        .rposition(|n| matches!(node_text(*n).trim(), "." | "?."))
        .is_some_and(|dot_idx| {
            dot_idx > 0
                && dot_idx + 1 == head.len() - 1
                && head[..dot_idx]
                    .iter()
                    .any(|n| matches!(n.kind(), "parenthesized" | "bracketed" | "array" | "block"))
        });
    let is_http_route_verb = !has_trailing_chained_method
        && matches!(
            route_verb_leaf.as_str(),
            "get" | "post" | "put" | "delete" | "patch" | "route" | "head" | "options"
        );

    if is_http_route_verb {
        // Lower route handler trailing block as an independent entrypoint function so its `return`
        // never terminates sibling routes and route params/handles are seeded!
        let idx = fb.nested_functions.len();
        let route_name = format!("__route_{verb_leaf}_{idx}");
        let qualified = format!("{}.{route_name}", fb.qualified_name);
        let mut child_fb = FnBuilder::new(
            "",
            fb.language,
            fb.file_id,
            route_name,
            qualified,
            fb.class_name.clone(),
            node_span(blk),
            true,
            vec![format!("@{verb_leaf}")],
            fb.file_ctx,
        );
        // Parse optional closure header (`req in ...` for Swift, `param -> ...` for Kotlin)
        let mut body_start = 0usize;
        let mut closure_params: Vec<(String, String)> = Vec::new();
        if let Some(in_pos) = inner
            .iter()
            .take(8)
            .position(|n| matches!(node_text(*n).trim(), "in" | "->"))
        {
            for &p in &inner[..in_pos] {
                if is_ident_node(p) {
                    let pn = node_text(p).trim().to_string();
                    closure_params.push((pn, String::new()));
                }
            }
            body_start = in_pos + 1;
        }
        child_fb.var_types = fb.var_types.clone();
        child_fb.module_allowlists = fb.collect_named_allowlists();
        child_fb.module_allowlist_has_empty = fb.collect_named_allowlist_has_empty();
        child_fb.module_regexes = fb.collect_named_regexes();
        child_fb.seed_inherited_immutable_bindings(fb, &closure_params);
        if !closure_params.is_empty() {
            child_fb.seed_params(&closure_params, true);
        }
        lower_flat_fn_body(&mut child_fb, &inner[body_start..], lang);
        let (func, nested, direct) = child_fb.finish(0);
        fb.direct_findings.extend(direct);
        fb.nested_functions.push(func);
        fb.nested_functions.extend(nested);
        return fb.emit_unknown_clean(span);
    }

    let head_text: String = head.iter().map(|n| node_text(*n)).collect();
    let blk_text = node_text(blk).to_ascii_lowercase();

    // Ruby `Nokogiri::XML(data) { |c| c.nonet.nodtdload }` safe configuration block:
    // suppresses XXE when the config block disables network / DTD loading without enabling `noent`.
    if lang == FlatLang::Ruby
        && head_text.to_ascii_lowercase().contains("nokogiri::xml")
        && (blk_text.contains("nonet") || blk_text.contains("nodtdload"))
        && !blk_text.contains("noent")
    {
        return fb.emit_unknown_clean(span);
    }

    // Kotlin `HostnameVerifier { _, _ -> true }` TLS bypass (`rule_id = 19`, CWE-295)
    if lang == FlatLang::Kotlin
        && head_text.to_ascii_lowercase().contains("hostnameverifier")
        && (blk_text.contains("-> true")
            || blk_text.contains("->true")
            || blk_text.trim() == "{ true }")
    {
        fb.push_direct(
            19,
            span,
            "`HostnameVerifier` lambda unconditionally returns `true`, disabling TLS hostname verification".to_string(),
            "HostnameVerifier",
        );
        return fb.emit_unknown_clean(span);
    }

    // Ruby `proc { ... }` / `lambda { ... }` / `->(v) { ... }` assigned to a local variable:
    // propagate any captured tainted variables so `f.call(x)` carries captured + argument taint!
    if lang == FlatLang::Ruby
        && head
            .first()
            .is_some_and(|n| matches!(node_text(*n).trim(), "->" | "proc" | "lambda"))
    {
        let mut acc: Option<u16> = None;
        for id in collect_identifiers_vec(blk) {
            let norm = normalize_var_name(fb.language, &id);
            if let Some(&cv) = fb.var_ids.get(&norm) {
                acc = Some(match acc {
                    None => {
                        let d = fb.alloc_tmp();
                        fb.emit(
                            MapleInst {
                                op: OP_COPY,
                                aux: 0,
                                dst: d,
                                src1: cv,
                                src2: 0,
                                imm: 0,
                            },
                            span,
                        );
                        fb.emit_copy_metadata(d, cv);
                        d
                    }
                    Some(prev) => {
                        let d = fb.alloc_tmp();
                        fb.emit(
                            MapleInst {
                                op: OP_MERGE,
                                aux: 0,
                                dst: d,
                                src1: prev,
                                src2: cv,
                                imm: 0,
                            },
                            span,
                        );
                        fb.emit_merge_metadata(d, prev, cv);
                        d
                    }
                });
            }
        }
        return acc.unwrap_or_else(|| fb.emit_unknown_clean(span));
    }

    // Ruby `|tok|`, Kotlin `st -> ...`, and Swift `x in ...` lambda parameter headers
    let mut body_start = 0usize;
    let mut block_params: Vec<String> = Vec::new();
    if lang == FlatLang::Ruby
        && inner.first().is_some_and(|n| node_text(*n).trim() == "|")
        && let Some(close_bar) = inner
            .iter()
            .skip(1)
            .take(8)
            .position(|n| node_text(*n).trim() == "|")
    {
        for &p in &inner[1..=close_bar] {
            if is_ident_node(p) {
                block_params.push(node_text(p).trim().to_string());
            }
        }
        body_start = close_bar + 2;
    } else if lang == FlatLang::Kotlin
        && let Some(arrow_pos) = inner
            .iter()
            .take(8)
            .position(|n| node_text(*n).trim() == "->")
    {
        for &p in &inner[..arrow_pos] {
            if is_ident_node(p) {
                let pn = node_text(p).trim();
                if pn != "_" {
                    block_params.push(pn.to_string());
                }
            }
        }
        body_start = arrow_pos + 1;
    } else if lang == FlatLang::Swift
        && let Some(in_pos) = inner
            .iter()
            .take(8)
            .position(|n| node_text(*n).trim() == "in")
    {
        for &p in &inner[..in_pos] {
            if is_ident_node(p) {
                let pn = node_text(p).trim();
                if pn != "_" {
                    block_params.push(pn.to_string());
                }
            }
        }
        body_start = in_pos + 1;
    }

    let is_iter_block = matches!(
        verb_leaf.as_str(),
        "each"
            | "each_with_index"
            | "map"
            | "flat_map"
            | "select"
            | "filter"
            | "reject"
            | "collect"
            | "foreach"
            | "then"
            | "yield_self"
            | "tap"
    );
    let is_kotlin_scope = lang == FlatLang::Kotlin
        && matches!(
            verb_leaf.as_str(),
            "use" | "apply" | "also" | "let" | "run" | "with"
        );
    let mut recv_var_opt: Option<u16> = None;
    let mut is_apply_like = false;

    if (is_iter_block || is_kotlin_scope)
        && let Some(dot_idx) = head
            .iter()
            .rposition(|n| matches!(node_text(*n).trim(), "." | "?."))
        && dot_idx > 0
        && head.last().is_some_and(|n| is_ident_node(*n))
    {
        let recv_sl = &head[..dot_idx];
        let recv_raw: String = recv_sl.iter().map(|n| node_text(*n).trim()).collect();
        let recv_var = lower_flat_expr(fb, recv_sl, lang, span, depth + 1);
        recv_var_opt = Some(recv_var);

        // Infer receiver type from `fb.var_resolved_type` first, then fallback to common JVM factories
        let recv_lower = recv_raw.to_ascii_lowercase();
        let inferred_param_type: Option<String> =
            fb.var_resolved_type.get(&recv_var).cloned().or_else(|| {
                if recv_lower.contains("preparestatement") {
                    Some("PreparedStatement".to_string())
                } else if recv_lower.contains("createstatement") {
                    Some("Statement".to_string())
                } else if recv_lower.contains("documentbuilderfactory") {
                    Some("DocumentBuilderFactory".to_string())
                } else if recv_lower.contains("newdocumentbuilder") {
                    Some("DocumentBuilder".to_string())
                } else if recv_lower.contains("objectinputstream") {
                    Some("ObjectInputStream".to_string())
                } else if recv_lower.contains("objectmapper") {
                    Some("ObjectMapper".to_string())
                } else {
                    None
                }
            });

        if lang == FlatLang::Kotlin && matches!(verb_leaf.as_str(), "apply" | "run") {
            is_apply_like = true;
        } else if !block_params.is_empty() {
            for bp in &block_params {
                if let Some(ref ty) = inferred_param_type {
                    fb.record_var_type(bp, ty);
                }
                let dst = fb.get_or_alloc_var(bp);
                fb.emit(
                    MapleInst {
                        op: OP_COPY,
                        aux: 0,
                        dst,
                        src1: recv_var,
                        src2: 0,
                        imm: 0,
                    },
                    span,
                );
                fb.emit_copy_metadata(dst, recv_var);
                if let Some(ref ty) = inferred_param_type {
                    fb.var_resolved_type.insert(dst, ty.clone());
                }
            }
        } else if is_kotlin_scope {
            // Implicit Kotlin `it` parameter when no explicit `x ->` header is given
            if let Some(ref ty) = inferred_param_type {
                fb.record_var_type("it", ty);
            }
            let it_var = fb.get_or_alloc_var("it");
            fb.emit(
                MapleInst {
                    op: OP_COPY,
                    aux: 0,
                    dst: it_var,
                    src1: recv_var,
                    src2: 0,
                    imm: 0,
                },
                span,
            );
            fb.emit_copy_metadata(it_var, recv_var);
            if let Some(ref ty) = inferred_param_type {
                fb.var_resolved_type.insert(it_var, ty.clone());
            }
        }
    } else if lang == FlatLang::Kotlin
        && verb_leaf == "with"
        && head.len() >= 2
        && head.last().is_some_and(|n| n.kind() == "parenthesized")
    {
        let arg_inner = flat_block_inner(*head.last().unwrap(), lang);
        let recv_var = lower_flat_expr(fb, &arg_inner, lang, span, depth + 1);
        recv_var_opt = Some(recv_var);
        is_apply_like = true;
    } else if !head.is_empty() {
        // ALWAYS lower `head` even when `head.last().kind() != "parenthesized"` so receiver call
        // chains and side effects are never dropped!
        let head_var = lower_flat_expr(fb, head, lang, span, depth + 1);
        recv_var_opt = Some(head_var);
        for bp in &block_params {
            let dst = fb.get_or_alloc_var(bp);
            fb.emit(
                MapleInst {
                    op: OP_COPY,
                    aux: 0,
                    dst,
                    src1: head_var,
                    src2: 0,
                    imm: 0,
                },
                span,
            );
            fb.emit_copy_metadata(dst, head_var);
        }
    }

    let prev_apply = if is_apply_like {
        recv_var_opt.and_then(|rv| fb.apply_recv_var.replace(rv))
    } else {
        None
    };
    let saved_term = fb.is_cur_terminated();
    let mut last_body_val: Option<u16> = None;
    let body_slice = &inner[body_start..];
    let mut bi = 0;
    while bi < body_slice.len() && !fb.is_cur_terminated() {
        let (consumed, ev) = lower_flat_one_stmt(fb, body_slice, bi, lang, depth + 1);
        if ev.is_some() {
            last_body_val = ev;
        }
        bi += consumed.max(1);
    }
    if is_apply_like {
        fb.apply_recv_var = prev_apply;
    }
    if !saved_term && let Some(t) = fb.terminated.get_mut(fb.cur_block as usize) {
        *t = false;
    }
    if lang == FlatLang::Kotlin
        && matches!(verb_leaf.as_str(), "apply" | "also")
        && let Some(rv) = recv_var_opt
    {
        return rv;
    }
    if lang == FlatLang::Kotlin
        && matches!(verb_leaf.as_str(), "let" | "run" | "use" | "with")
        && let Some(lv) = last_body_val
    {
        return lv;
    }
    if lang == FlatLang::Ruby
        && matches!(verb_leaf.as_str(), "tap" | "each" | "each_with_index")
        && let Some(rv) = recv_var_opt
    {
        return rv;
    }
    if lang == FlatLang::Ruby
        && matches!(
            verb_leaf.as_str(),
            "then" | "yield_self" | "map" | "collect" | "flat_map" | "select" | "filter" | "reject"
        )
        && let Some(lv) = last_body_val
    {
        return lv;
    }
    fb.emit_unknown_clean(span)
}

/// Resolves a flat-grammar guarded target (`x`, `url.host`, `candidate.path`, `candidate.canonicalPath`)
/// into `(var_id, root_parent_var, is_url_derived, is_path_derived)`.
fn resolve_flat_guarded_target(
    fb: &mut FnBuilder<'_>,
    slice: &[NodeRef<'_, '_>],
    lang: FlatLang,
) -> Option<(u16, Option<u16>, bool, bool)> {
    let mut s = strip_flat_prefix_keywords(slice);
    if s.len() == 1 && s[0].kind() == "parenthesized" {
        let inner = flat_block_inner(s[0], lang);
        if inner.is_empty() {
            return None;
        }
        return resolve_flat_guarded_target(fb, &inner, lang);
    }
    // Strip trailing `()` if this is a 0-arg accessor like `candidate.getCanonicalPath()`
    if s.len() >= 2
        && s.last().is_some_and(|n| n.kind() == "parenthesized")
        && flat_block_inner(*s.last().unwrap(), lang).is_empty()
    {
        s = &s[..s.len() - 1];
    }
    if s.is_empty() {
        return None;
    }
    if s.len() == 1 && is_ident_node(s[0]) {
        let name = node_text(s[0]).trim();
        let v = fb.get_or_alloc_var(name);
        // Track UrlPart::Host vs UrlPart::Scheme (flat-lowerer parity with primary AST lowerer):
        // scheme-only variables MUST NOT propagate guards onto their full URL ancestor or clear SSRF/Redirect!
        if fb.url_scheme_vars.contains(&v) {
            return Some((v, None, false, false));
        }
        return Some((
            v,
            fb.root_parent_var(v),
            fb.url_host_vars.contains(&v),
            fb.path_vars.contains(&v),
        ));
    }
    // Dotted projection (`url.host`, `candidate.path`, `candidate.canonicalFile.path`)
    if let Some(dot_idx) = s
        .iter()
        .rposition(|n| matches!(node_text(*n).trim(), "." | "?."))
        && dot_idx > 0
        && dot_idx + 1 < s.len()
    {
        let field = node_text(s[dot_idx + 1]).trim().to_ascii_lowercase();
        // Scheme/protocol/port-only checks (`uri.scheme == "https"`, `uri.port == 443`) MUST NOT
        // clear SSRF/Redirect or narrow the full URL variable!
        if matches!(
            field.as_str(),
            "scheme" | "protocol" | "getscheme" | "getprotocol" | "port" | "getport"
        ) {
            return None;
        }
        let (base_v, base_p, base_url_host, base_path) =
            resolve_flat_guarded_target(fb, &s[..dot_idx], lang)?;
        let is_url_host = base_url_host
            || matches!(
                field.as_str(),
                "host" | "hostname" | "gethost" | "netloc" | "origin" | "authority"
            );
        let is_path = base_path
            || matches!(
                field.as_str(),
                "path"
                    | "canonicalpath"
                    | "canonicalfile"
                    | "absolutepath"
                    | "absolutefile"
                    | "standardizedfileurl"
                    | "lastpathcomponent"
            );
        let pvar = if is_url_host {
            base_p.or(Some(base_v))
        } else {
            base_p
        };
        return Some((base_v, pvar, is_url_host, is_path));
    }
    None
}

/// Extracts literal allowlist `(charset, has_empty)` from a flat-grammar expression
/// (`ALLOWED`, `%w[a b]`, `setOf("a", "b")`, `listOf("a", "b")`, `["a", "b"]`, `Set(["a", "b"])`).
fn resolve_flat_allowlist_info(
    fb: &FnBuilder<'_>,
    mut slice: &[NodeRef<'_, '_>],
    lang: FlatLang,
) -> Option<(MapleCharSet128, bool)> {
    if slice.is_empty() {
        return None;
    }
    // Strip trailing `.freeze` in Ruby (`["a", "b"].freeze`)
    if lang == FlatLang::Ruby
        && slice.len() >= 3
        && node_text(slice[slice.len() - 2]).trim() == "."
        && node_text(slice[slice.len() - 1]).trim() == "freeze"
    {
        slice = &slice[..slice.len() - 2];
    }
    let raw: String = slice.iter().map(|n| node_text(*n)).collect();
    let trimmed = raw.trim().trim_end_matches('.');
    if let Some(lits) = parse_ruby_percent_words(trimmed) {
        let has_empty = lits.iter().any(String::is_empty);
        return charset::charset_for_literal_allowlist(&lits).map(|cs| (cs, has_empty));
    }
    let lookup_named = |name: &str, property_only: bool| -> Option<(MapleCharSet128, bool)> {
        let norm = normalize_var_name(fb.language, name);
        if property_only {
            let cs = fb.module_allowlists.get(&norm).copied()?;
            let has_empty = fb.module_allowlist_has_empty.contains(&norm);
            return Some((cs, has_empty));
        }
        let cs = fb.lookup_allowlist_charset(name)?;
        let vid = fb.var_ids.get(&norm).copied();
        if vid.is_some_and(|v| fb.var_allowlist_has_non_str.contains(&v)) {
            return None;
        }
        let has_empty = vid.is_some_and(|v| fb.var_allowlist_has_empty.contains(&v))
            || fb.module_allowlist_has_empty.contains(&norm);
        Some((cs, has_empty))
    };
    if is_simple_ident(trimmed) {
        return lookup_named(trimmed, false);
    }
    if slice.len() == 3
        && matches!(node_text(slice[1]).trim(), "." | "::")
        && matches!(node_text(slice[0]).trim(), "self" | "Self" | "this")
        && is_ident_node(slice[2])
    {
        return lookup_named(node_text(slice[2]).trim(), true);
    }
    // Inline `["a", "b"]`
    if slice.len() == 1 && matches!(slice[0].kind(), "bracketed" | "array") {
        let inner = flat_block_inner(slice[0], lang);
        let mut lits = Vec::new();
        for seg in split_flat_args(&inner) {
            if seg.len() == 1 {
                let t = node_text(seg[0]).trim();
                if is_quoted_string_literal_text(t) {
                    lits.push(unquote_string(t));
                    continue;
                }
            }
            return None;
        }
        let has_empty = lits.iter().any(String::is_empty);
        return charset::charset_for_literal_allowlist(&lits).map(|cs| (cs, has_empty));
    }
    // Inline Swift `Set(["a", "b"])` / Ruby `Set.new(["a", "b"])`
    if slice.len() >= 2
        && slice.last().is_some_and(|n| n.kind() == "parenthesized")
        && let Some(first_name) = slice
            .iter()
            .take(slice.len() - 1)
            .rfind(|n| is_ident_node(**n))
            .map(|n| node_text(*n).trim().to_ascii_lowercase())
        && (first_name == "set"
            || (first_name == "new"
                && slice
                    .iter()
                    .take(slice.len() - 1)
                    .any(|n| node_text(*n).trim().eq_ignore_ascii_case("set"))))
    {
        let inner = flat_block_inner(*slice.last().unwrap(), lang);
        if inner.len() == 1 && matches!(inner[0].kind(), "bracketed" | "array") {
            return resolve_flat_allowlist_info(fb, &inner, lang);
        }
    }
    // Inline Kotlin `setOf("a", "b")` / `listOf("a", "b")` / `arrayOf("a", "b")`
    if slice.len() >= 2
        && slice.last().is_some_and(|n| n.kind() == "parenthesized")
        && let Some(first_name) = slice
            .iter()
            .take(slice.len() - 1)
            .rfind(|n| is_ident_node(**n))
            .map(|n| node_text(*n).trim().to_ascii_lowercase())
        && matches!(
            first_name.as_str(),
            "setof" | "listof" | "arrayof" | "mutablesetof" | "hashsetof" | "of"
        )
    {
        let inner = flat_block_inner(*slice.last().unwrap(), lang);
        let mut lits = Vec::new();
        for seg in split_flat_args(&inner) {
            if seg.len() == 1 {
                let t = node_text(seg[0]).trim();
                if is_quoted_string_literal_text(t) {
                    lits.push(unquote_string(t));
                    continue;
                }
            }
            return None;
        }
        let has_empty = lits.iter().any(String::is_empty);
        return charset::charset_for_literal_allowlist(&lits).map(|cs| (cs, has_empty));
    }
    None
}

/// Extracts a regex charset from a flat-grammar expression (`re_var`, `Regex("...")`, `"..."`).
fn resolve_flat_regex_charset(
    fb: &FnBuilder<'_>,
    slice: &[NodeRef<'_, '_>],
    lang: FlatLang,
    require_start: bool,
    require_end: bool,
) -> Option<MapleCharSet128> {
    if slice.is_empty() {
        return None;
    }
    if slice.len() == 1 {
        let t = node_text(slice[0]).trim();
        if is_quoted_string_literal_text(t) {
            let pat = unquote_regex_literal_for_lang(fb.language, t);
            return charset::compile_anchored_regex_charset_for_lang(
                &pat,
                fb.language,
                require_start,
                require_end,
            );
        }
        if is_simple_ident(t) {
            return fb.lookup_regex_charset(t).or_else(|| {
                let norm = normalize_var_name(fb.language, t);
                fb.var_ids
                    .get(&norm)
                    .and_then(|v| fb.var_const_str.get(v))
                    .and_then(|pat| {
                        charset::compile_anchored_regex_charset_for_lang(
                            pat,
                            fb.language,
                            require_start,
                            require_end,
                        )
                    })
            });
        }
    }
    // Inline `Regex("...")` / `Pattern.compile("...")`
    if slice.len() >= 2 && slice.last().is_some_and(|n| n.kind() == "parenthesized") {
        let head_t: String = slice[..slice.len() - 1]
            .iter()
            .map(|n| node_text(*n).trim())
            .collect();
        let hl = head_t.to_ascii_lowercase();
        if matches!(
            hl.as_str(),
            "regex" | "regexp" | "pattern.compile" | "regexp.new"
        ) {
            let inner = flat_block_inner(*slice.last().unwrap(), lang);
            if let Some(first_seg) = split_flat_args(&inner).first()
                && first_seg.len() == 1
            {
                let t = node_text(first_seg[0]).trim();
                if is_quoted_string_literal_text(t) {
                    let pat = unquote_regex_literal_for_lang(fb.language, t);
                    return charset::compile_anchored_regex_charset_for_lang(
                        &pat,
                        fb.language,
                        require_start,
                        require_end,
                    );
                }
            }
        }
    }
    None
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum RelRedirectTerm {
    StartsSingleSlash,
    StartsDoubleSlash,
    ContainsBackslash,
}

/// Splits a top-level conjunction (`&&` / `and`, or negated De Morgan `||` / `or`) into
/// `(term_slice, term_is_negated)` pairs. Returns empty if top-level is a disjunction.
fn split_flat_conjunction_terms<'a, 't, 'g>(
    slice: &'a [NodeRef<'t, 'g>],
    outer_negated: bool,
) -> Vec<(&'a [NodeRef<'t, 'g>], bool)> {
    let split_ops: &[&str] = if outer_negated {
        &["||", "or"]
    } else {
        &["&&", "and"]
    };
    let forbidden_ops: &[&str] = if outer_negated {
        &["&&", "and"]
    } else {
        &["||", "or"]
    };
    if slice
        .iter()
        .any(|n| forbidden_ops.contains(&node_text(*n).trim()))
    {
        return Vec::new();
    }
    let mut terms = Vec::new();
    let mut start = 0usize;
    for (idx, n) in slice.iter().enumerate() {
        if split_ops.contains(&node_text(*n).trim()) {
            if idx > start {
                terms.push(&slice[start..idx]);
            }
            start = idx + 1;
        }
    }
    if start < slice.len() {
        terms.push(&slice[start..]);
    }
    if terms.len() < 2 {
        return Vec::new();
    }
    terms
        .into_iter()
        .map(|mut t| {
            let mut neg = outer_negated;
            while !t.is_empty() && matches!(node_text(t[0]).trim(), "!" | "not") {
                neg = !neg;
                t = &t[1..];
            }
            (t, neg)
        })
        .collect()
}

/// Classifies a single relative-path redirect predicate term (`v.startsWith("/")`,
/// `v.hasPrefix("//")`, `v.contains("\\")`, `v.start_with?("/")`, `v.include?("\\")`).
fn classify_flat_relative_redirect_term(
    fb: &mut FnBuilder<'_>,
    term: &[NodeRef<'_, '_>],
    lang: FlatLang,
) -> Option<(u16, Option<u16>, RelRedirectTerm)> {
    let s = term;
    if s.len() == 1 && s[0].kind() == "parenthesized" {
        let inner = flat_block_inner(s[0], lang);
        return classify_flat_relative_redirect_term(fb, &inner, lang);
    }
    if s.len() < 4 || s.last()?.kind() != "parenthesized" {
        return None;
    }
    let method_idx = s.len() - 2;
    let dot_idx = s.len() - 3;
    if !matches!(node_text(s[dot_idx]).trim(), "." | "?.") {
        return None;
    }
    let mlower = node_text(s[method_idx]).trim().to_ascii_lowercase();
    let arg_inner = flat_block_inner(*s.last()?, lang);
    let args = split_flat_args(&arg_inner);
    if args.len() != 1 {
        return None;
    }
    let arg_txt: String = args[0].iter().map(|n| node_text(*n)).collect();
    let at = arg_txt.trim();
    if !is_quoted_string_literal_text(at) {
        return None;
    }
    let unq = unquote_string(at);
    let bytes = charset::unescape_literal_bytes(&unq);
    let kind = if matches!(mlower.as_str(), "startswith" | "hasprefix" | "start_with?") {
        if bytes == b"/" {
            RelRedirectTerm::StartsSingleSlash
        } else if bytes == b"//" {
            RelRedirectTerm::StartsDoubleSlash
        } else if bytes == b"/\\" {
            RelRedirectTerm::ContainsBackslash
        } else {
            return None;
        }
    } else if matches!(mlower.as_str(), "contains" | "include?") && bytes == b"\\" {
        RelRedirectTerm::ContainsBackslash
    } else {
        return None;
    };
    let (v, pvar, _, _) = resolve_flat_guarded_target(fb, &s[..dot_idx], lang)?;
    Some((v, pvar, kind))
}

/// Extracts guard sanitizers / charset allowlists from flat-grammar conditions (Kotlin `if`/`require`/`check`,
/// Swift `if`/`guard`, Ruby `unless`/`if`), supporting De Morgan `&&`/`||`, regexes, allowlists,
/// path prefix checks, Swift `range(of:options:.regularExpression)`, and Ruby `validator.valid?`.
pub(super) fn extract_flat_guard_sanitizers(
    fb: &mut FnBuilder<'_>,
    cond: &[NodeRef<'_, '_>],
    lang: FlatLang,
) -> Vec<GuardSpec> {
    let mut guards = Vec::new();
    extract_flat_guard_sanitizers_rec(fb, cond, lang, false, &mut guards, 0);
    guards
}

fn extract_flat_guard_sanitizers_rec(
    fb: &mut FnBuilder<'_>,
    cond: &[NodeRef<'_, '_>],
    lang: FlatLang,
    mut negated: bool,
    guards: &mut Vec<GuardSpec>,
    depth: u32,
) {
    if depth > 24 {
        return;
    }
    let mut slice = cond;
    while !slice.is_empty() && matches!(node_text(slice[0]).trim(), "!" | "not") {
        negated = !negated;
        slice = &slice[1..];
    }
    if slice.len() == 1 && slice[0].kind() == "parenthesized" {
        let inner = flat_block_inner(slice[0], lang);
        extract_flat_guard_sanitizers_rec(fb, &inner, lang, negated, guards, depth + 1);
        return;
    }
    if slice.is_empty() {
        return;
    }

    // 0. Compound boolean clauses via De Morgan's Law (`&&`/`and`, `||`/`or`)
    //    First check for a sound 3-part relative-path redirect conjunction on the SAME variable `v`:
    //      `v.startsWith("/") && !v.startsWith("//") && !v.contains("\\")`
    //      (also Swift `hasPrefix("/") && !hasPrefix("//") && !contains("\\")`,
    //       Ruby `start_with?("/") && !start_with?("//") && !include?("\\")`,
    //       or `!startsWith("/\\")` in place of `!contains("\\")`).
    //    SOUNDNESS (WHATWG URL Standard): NEVER clear `HAZ_REDIRECT` when backslash rejection is
    //    absent (e.g. `startsWith("/") && !startsWith("//")` alone is bypassable by `/\evil.com`!).
    {
        let conj_parts = split_flat_conjunction_terms(slice, negated);
        if conj_parts.len() >= 3 {
            let mut has_single_slash: HashMap<u16, Option<u16>> = HashMap::new();
            let mut blocks_double_slash: HashSet<u16> = HashSet::new();
            let mut blocks_backslash: HashSet<u16> = HashSet::new();
            for &(term_sl, term_neg) in &conj_parts {
                if let Some((v, pvar, pred_kind)) =
                    classify_flat_relative_redirect_term(fb, term_sl, lang)
                {
                    match (pred_kind, term_neg) {
                        (RelRedirectTerm::StartsSingleSlash, false) => {
                            has_single_slash.insert(v, pvar);
                        }
                        (RelRedirectTerm::StartsDoubleSlash, true) => {
                            blocks_double_slash.insert(v);
                        }
                        (RelRedirectTerm::ContainsBackslash, true) => {
                            blocks_backslash.insert(v);
                        }
                        _ => {}
                    }
                }
            }
            for (v, pvar) in has_single_slash {
                if blocks_double_slash.contains(&v) && blocks_backslash.contains(&v) {
                    guards.push(GuardSpec {
                        var_id: v,
                        parent_var: pvar,
                        clear_mask: HAZ_REDIRECT,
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
    for (op_set, is_and) in [(&["||", "or"][..], false), (&["&&", "and"][..], true)] {
        if let Some(op_idx) = slice
            .iter()
            .position(|n| op_set.contains(&node_text(*n).trim()))
            && op_idx > 0
            && op_idx + 1 < slice.len()
        {
            let keep_on_true = is_and != negated;
            let mut lhs_g = Vec::new();
            let mut rhs_g = Vec::new();
            extract_flat_guard_sanitizers_rec(
                fb,
                &slice[..op_idx],
                lang,
                negated,
                &mut lhs_g,
                depth + 1,
            );
            extract_flat_guard_sanitizers_rec(
                fb,
                &slice[op_idx + 1..],
                lang,
                negated,
                &mut rhs_g,
                depth + 1,
            );
            for g in lhs_g.iter().chain(rhs_g.iter()) {
                if g.on_true == keep_on_true {
                    guards.push(g.clone());
                }
            }
            return;
        }
    }

    // 1. Swift `x.range(of: pattern, options: .regularExpression) != nil` (or `== nil`)
    if lang == FlatLang::Swift
        && slice.len() >= 4
        && node_text(*slice.last().unwrap()).trim() == "nil"
        && matches!(node_text(slice[slice.len() - 2]).trim(), "!=" | "==")
    {
        let is_not_nil = node_text(slice[slice.len() - 2]).trim() == "!=";
        let lhs_sl = &slice[..slice.len() - 2];
        // Swift `regex.firstMatch(in: x, ...) != nil` / `regex.firstMatch(of: x) != nil`
        if let Some(fm_pos) = lhs_sl
            .iter()
            .rposition(|n| node_text(*n).trim() == "firstMatch")
            && fm_pos >= 2
            && let Some(arg_paren) = lhs_sl.get(fm_pos + 1)
            && arg_paren.kind() == "parenthesized"
        {
            let arg_inner = flat_block_inner(*arg_paren, lang);
            let args = split_flat_args(&arg_inner);
            let target_arg = args.first().map(|a| {
                if a.len() >= 3 && node_text(a[1]).trim() == ":" {
                    &a[2..]
                } else {
                    *a
                }
            });
            if let Some(tsl) = target_arg
                && let Some((v, pvar, is_url_host, _)) = resolve_flat_guarded_target(fb, tsl, lang)
                && let Some(cs) =
                    resolve_flat_regex_charset(fb, &lhs_sl[..fm_pos - 1], lang, true, true)
            {
                let is_inline_url_host_proj = is_url_host && !fb.url_host_vars.contains(&v);
                let clear_mask = if is_url_host && (pvar.is_some() || is_inline_url_host_proj) {
                    HAZ_SSRF | HAZ_REDIRECT
                } else {
                    charset::hazards_cleared_by_charset(cs)
                };
                guards.push(GuardSpec {
                    var_id: v,
                    parent_var: pvar,
                    clear_mask,
                    charset_mask: if is_inline_url_host_proj {
                        None
                    } else {
                        Some(cs)
                    },
                    clear_typestate: 0,
                    remerge_base_var: None,
                    bash_http_scheme_checked: false,
                    trailing_only_nl: false,
                    on_true: if is_not_nil { !negated } else { negated },
                });
                return;
            }
        }
        if let Some(range_pos) = lhs_sl.iter().rposition(|n| node_text(*n).trim() == "range")
            && range_pos >= 2
            && let Some(arg_paren) = lhs_sl.get(range_pos + 1)
            && arg_paren.kind() == "parenthesized"
        {
            let arg_inner = flat_block_inner(*arg_paren, lang);
            let args = split_flat_args(&arg_inner);
            let has_regex_opt = args.iter().any(|seg| {
                let s: String = seg.iter().map(|n| node_text(*n)).collect();
                s.to_ascii_lowercase().contains("regularexpression")
            });
            if has_regex_opt
                && let Some(first_arg) = args.first()
                && let Some((v, pvar, is_url_host, _)) =
                    resolve_flat_guarded_target(fb, &lhs_sl[..range_pos - 1], lang)
            {
                let pat_sl = if first_arg.len() >= 3 && node_text(first_arg[1]).trim() == ":" {
                    &first_arg[2..]
                } else {
                    *first_arg
                };
                if let Some(cs) = resolve_flat_regex_charset(fb, pat_sl, lang, true, true) {
                    let is_inline_url_host_proj = is_url_host && !fb.url_host_vars.contains(&v);
                    let clear_mask = if is_url_host && (pvar.is_some() || is_inline_url_host_proj) {
                        HAZ_SSRF | HAZ_REDIRECT
                    } else {
                        charset::hazards_cleared_by_charset(cs)
                    };
                    guards.push(GuardSpec {
                        var_id: v,
                        parent_var: pvar,
                        clear_mask,
                        charset_mask: if is_inline_url_host_proj {
                            None
                        } else {
                            Some(cs)
                        },
                        clear_typestate: 0,
                        remerge_base_var: None,
                        bash_http_scheme_checked: false,
                        trailing_only_nl: false,
                        on_true: if is_not_nil { !negated } else { negated },
                    });
                    return;
                }
            }
        }
    }

    // 2. Kotlin `regex.matches(x)` / `x.matches(regex)` / `Regex("...").matches(x)`
    if let Some(m_pos) = slice
        .iter()
        .rposition(|n| matches!(node_text(*n).trim(), "matches" | "fullMatch"))
        && m_pos >= 2
        && let Some(arg_paren) = slice.get(m_pos + 1)
        && arg_paren.kind() == "parenthesized"
    {
        let recv_sl = &slice[..m_pos - 1];
        let arg_inner = flat_block_inner(*arg_paren, lang);
        let args = split_flat_args(&arg_inner);
        if let Some(arg0) = args.first() {
            // Case A: `regex.matches(x)` (pattern on receiver, target in arg0)
            if let Some(cs) = resolve_flat_regex_charset(fb, recv_sl, lang, false, false)
                && let Some((v, pvar, is_url_host, _)) = resolve_flat_guarded_target(fb, arg0, lang)
            {
                let is_inline_url_host_proj = is_url_host && !fb.url_host_vars.contains(&v);
                let clear_mask = if is_url_host && (pvar.is_some() || is_inline_url_host_proj) {
                    HAZ_SSRF | HAZ_REDIRECT
                } else {
                    charset::hazards_cleared_by_charset(cs)
                };
                guards.push(GuardSpec {
                    var_id: v,
                    parent_var: pvar,
                    clear_mask,
                    charset_mask: if is_inline_url_host_proj {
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
            // Case B: `x.matches(regex)` (target on receiver, pattern in arg0)
            if let Some(cs) = resolve_flat_regex_charset(fb, arg0, lang, false, false)
                && let Some((v, pvar, is_url_host, _)) =
                    resolve_flat_guarded_target(fb, recv_sl, lang)
            {
                let is_inline_url_host_proj = is_url_host && !fb.url_host_vars.contains(&v);
                let clear_mask = if is_url_host && (pvar.is_some() || is_inline_url_host_proj) {
                    HAZ_SSRF | HAZ_REDIRECT
                } else {
                    charset::hazards_cleared_by_charset(cs)
                };
                guards.push(GuardSpec {
                    var_id: v,
                    parent_var: pvar,
                    clear_mask,
                    charset_mask: if is_inline_url_host_proj {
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
            // Unverified/wildcard regex match must NEVER fall through to speculative guards.
            return;
        }
    }

    // 3. Kotlin `path.startsWith(base)` and Swift `path.hasPrefix(base)`:
    //    SOUNDNESS: clear `HAZ_PATH` ONLY when candidate is canonicalized AND either:
    //    (a) JVM `java.nio.file.Path.startsWith(Path)` (component-wise, receiver type is `Path`,
    //        NOT `.path`/`.toString()`/`String`!) with a clean non-root base, OR
    //    (b) String prefix check with a clean non-root base ending in a strict directory separator
    //        (`/` / `\` / `File.separator`)!
    if let Some(p_pos) = slice
        .iter()
        .rposition(|n| matches!(node_text(*n).trim(), "startsWith" | "hasPrefix"))
        && p_pos >= 2
        && let Some(arg_paren) = slice.get(p_pos + 1)
        && arg_paren.kind() == "parenthesized"
    {
        let recv_sl = &slice[..p_pos - 1];
        if let Some((v, pvar, is_url, _)) = resolve_flat_guarded_target(fb, recv_sl, lang) {
            let arg_inner = flat_block_inner(*arg_paren, lang);
            let base_txt: String = arg_inner.iter().map(|n| node_text(*n)).collect();
            let method_txt = node_text(slice[p_pos]).trim();
            let recv_txt: String = recv_sl.iter().map(|n| node_text(*n)).collect();
            let is_canonicalized = fb.canonicalized_path_vars.contains(&v)
                || pvar.is_some_and(|p| fb.canonicalized_path_vars.contains(&p));
            let is_kotlin_nio_path_starts_with =
                lang == FlatLang::Kotlin && method_txt == "startsWith" && {
                    let rl = recv_txt.trim().to_ascii_lowercase();
                    let is_str_proj = rl.contains(".path")
                        || rl.contains(".getpath")
                        || rl.contains(".canonicalpath")
                        || rl.contains(".getcanonicalpath")
                        || rl.contains(".absolutepath")
                        || rl.contains(".getabsolutepath")
                        || rl.contains(".tostring");
                    !is_str_proj
                        && fb
                            .var_resolved_type
                            .get(&v)
                            .cloned()
                            .or_else(|| fb.lookup_var_type(Some(recv_txt.trim())))
                            .is_some_and(|ty| ty.eq_ignore_ascii_case("Path"))
                };
            let base_ok = if is_kotlin_nio_path_starts_with {
                is_clean_base_path_expr(fb, base_txt.trim())
            } else {
                is_clean_base_path_with_trailing_sep(fb, base_txt.trim())
            };
            if is_canonicalized && !is_url && !fb.url_derived_vars.contains(&v) && base_ok {
                let remerge_base_var = resolve_typed_dir_param_base_var(fb, base_txt.trim());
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

    // 4. Ruby `%w[ls cat].include?(x)` / Kotlin `set.contains(x)` / Swift `allowed.contains(x)`
    // SOUNDNESS (Red-Team Parity): ALWAYS require a proven constant allowlist (`cs.is_some()`) —
    // NEVER clear hazards on unknown, mutated, or tainted collections!
    if let Some(inc_pos) = slice
        .iter()
        .rposition(|n| matches!(node_text(*n).trim(), "include?" | "contains"))
        && inc_pos >= 1
        && let Some(arg_paren) = slice.get(inc_pos + 1)
        && arg_paren.kind() == "parenthesized"
    {
        let arg_inner = flat_block_inner(*arg_paren, lang);
        if let Some((v, pvar, is_url_host, _)) = resolve_flat_guarded_target(fb, &arg_inner, lang) {
            let recv_end =
                if inc_pos >= 1 && matches!(node_text(slice[inc_pos - 1]).trim(), "." | "?.") {
                    inc_pos - 1
                } else {
                    inc_pos
                };
            let Some((cs, has_empty)) = resolve_flat_allowlist_info(fb, &slice[..recv_end], lang)
            else {
                return;
            };
            if is_url_host && has_empty {
                return;
            }
            let is_inline_url_host_proj = is_url_host && !fb.url_host_vars.contains(&v);
            let clear_mask = if is_url_host && (pvar.is_some() || is_inline_url_host_proj) {
                HAZ_SSRF | HAZ_REDIRECT
            } else {
                ALL_INJECTION_HAZ
            };
            guards.push(GuardSpec {
                var_id: v,
                parent_var: pvar,
                clear_mask,
                charset_mask: if is_inline_url_host_proj {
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

    // 5. Kotlin `x in set` / `x !in set`
    // SOUNDNESS (Red-Team Parity): ALWAYS require a proven constant allowlist (`cs.is_some()`)!
    if lang == FlatLang::Kotlin
        && let Some(in_pos) = slice
            .iter()
            .position(|n| matches!(node_text(*n).trim(), "in" | "!in"))
        && in_pos > 0
        && in_pos + 1 < slice.len()
    {
        let mut is_not_in = node_text(slice[in_pos]).trim() == "!in";
        let lhs_end = if !is_not_in && in_pos >= 2 && node_text(slice[in_pos - 1]).trim() == "!" {
            is_not_in = true;
            in_pos - 1
        } else {
            in_pos
        };
        if let Some((v, pvar, is_url_host, _)) =
            resolve_flat_guarded_target(fb, &slice[..lhs_end], lang)
        {
            let Some((cs, has_empty)) = resolve_flat_allowlist_info(fb, &slice[in_pos + 1..], lang)
            else {
                return;
            };
            if is_url_host && has_empty {
                return;
            }
            let is_inline_url_host_proj = is_url_host && !fb.url_host_vars.contains(&v);
            let clear_mask = if is_url_host && (pvar.is_some() || is_inline_url_host_proj) {
                HAZ_SSRF | HAZ_REDIRECT
            } else {
                ALL_INJECTION_HAZ
            };
            guards.push(GuardSpec {
                var_id: v,
                parent_var: pvar,
                clear_mask,
                charset_mask: if is_inline_url_host_proj {
                    None
                } else {
                    Some(cs)
                },
                clear_typestate: 0,
                remerge_base_var: None,
                bash_http_scheme_checked: false,
                trailing_only_nl: false,
                on_true: if is_not_in { negated } else { !negated },
            });
            return;
        }
    }

    // 7. Ruby regex guard `x =~ /\A[a-z0-9_-]+\z/` or `x !~ /.../`
    if let Some(op_idx) = slice
        .iter()
        .position(|n| matches!(node_text(*n).trim(), "=~" | "!~"))
        && op_idx > 0
        && op_idx + 1 < slice.len()
    {
        let is_not_match = node_text(slice[op_idx]).trim() == "!~";
        let rhs_t: String = slice[op_idx + 1..].iter().map(|n| node_text(*n)).collect();
        if let Some((v, pvar, is_url_host, _)) =
            resolve_flat_guarded_target(fb, &slice[..op_idx], lang)
            && let Some(cs) = charset::compile_anchored_regex_charset_for_lang(
                rhs_t.trim(),
                fb.language,
                true,
                true,
            )
        {
            let is_inline_url_host_proj = is_url_host && !fb.url_host_vars.contains(&v);
            // Ruby stdlib `URI.parse` strictly raises `URI::InvalidURIError` on raw `\r`/`\n`;
            // a non-empty anchored host match on `URI.parse(data).host` proves `data` contains
            // neither raw CR/LF nor an untrusted host!
            let clear_mask = if is_url_host && (pvar.is_some() || is_inline_url_host_proj) {
                if lang == FlatLang::Ruby {
                    HAZ_SSRF | HAZ_REDIRECT | HAZ_HEADER
                } else {
                    HAZ_SSRF | HAZ_REDIRECT
                }
            } else {
                charset::hazards_cleared_by_charset(cs)
            };
            guards.push(GuardSpec {
                var_id: v,
                parent_var: pvar,
                clear_mask,
                charset_mask: if is_inline_url_host_proj {
                    None
                } else {
                    Some(cs)
                },
                clear_typestate: 0,
                remerge_base_var: None,
                bash_http_scheme_checked: false,
                trailing_only_nl: false,
                on_true: if is_not_match { negated } else { !negated },
            });
            return;
        }
    }

    // 8. Constant-literal equality guards (`url.host == "api.example.com"`, `host != "api.example.com"`)
    // SOUNDNESS (Red-Team Parity): `url.scheme == "https"` is rejected by `resolve_flat_guarded_target`,
    // and inline `url.host == "..."` clears ONLY `HAZ_SSRF | HAZ_REDIRECT` without narrowing `url`'s charset!
    if let Some(eq_idx) = slice
        .iter()
        .position(|n| matches!(node_text(*n).trim(), "==" | "!="))
        && eq_idx > 0
        && eq_idx + 1 < slice.len()
    {
        let is_eq = node_text(slice[eq_idx]).trim() == "==";
        let lhs_sl = &slice[..eq_idx];
        let rhs_sl = &slice[eq_idx + 1..];
        let lhs_t: String = lhs_sl.iter().map(|n| node_text(*n)).collect();
        let rhs_t: String = rhs_sl.iter().map(|n| node_text(*n)).collect();
        let lhs_trim = lhs_t.trim();
        let rhs_trim = rhs_t.trim();
        let (target_opt, lit_opt) = if is_quoted_string_literal_text(rhs_trim) {
            (
                resolve_flat_guarded_target(fb, lhs_sl, lang),
                Some(rhs_trim),
            )
        } else if is_quoted_string_literal_text(lhs_trim) {
            (
                resolve_flat_guarded_target(fb, rhs_sl, lang),
                Some(lhs_trim),
            )
        } else {
            (None, None)
        };
        if let (Some((v, pvar, is_url_host, _)), Some(lit_trim)) = (target_opt, lit_opt) {
            let unq = unquote_string(lit_trim);
            if is_url_host && unq.is_empty() {
                return;
            }
            let cs = MapleCharSet128::from_bytes(unq.as_bytes());
            let is_inline_url_host_proj = is_url_host && !fb.url_host_vars.contains(&v);
            let clear_mask = if is_url_host && (pvar.is_some() || is_inline_url_host_proj) {
                HAZ_SSRF | HAZ_REDIRECT
            } else {
                ALL_INJECTION_HAZ
            };
            guards.push(GuardSpec {
                var_id: v,
                parent_var: pvar,
                clear_mask,
                charset_mask: if is_inline_url_host_proj {
                    None
                } else {
                    Some(cs)
                },
                clear_typestate: 0,
                remerge_base_var: None,
                bash_http_scheme_checked: false,
                trailing_only_nl: false,
                on_true: if is_eq { !negated } else { negated },
            });
            return;
        }
    }

    // 9. Flat-grammar boolean guard predicate call (`is_safe_redirect_url(target)`,
    //    `verify_allowed_host(host)`, `is_whitelisted_host(host)`) via catalog or MNET0002
    if slice.len() >= 2
        && let Some(arg_paren) = slice.last()
        && arg_paren.kind() == "parenthesized"
    {
        let callee_raw: String = slice[..slice.len() - 1]
            .iter()
            .map(|n| node_text(*n))
            .collect();
        let callee_raw = callee_raw.trim();
        let (recv_opt, method) = split_callee(callee_raw);
        let method_lower = method.to_ascii_lowercase();
        if !method.is_empty()
            && !fb.file_ctx.defined_fns.contains(&method)
            && !matches!(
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
            let arg_inner = flat_block_inner(*arg_paren, lang);
            let mut targets: Vec<(u16, Option<u16>, bool)> = Vec::new();
            let mut has_url_arg = false;
            let mut arg_count = 0usize;
            for seg in split_flat_args(&arg_inner) {
                arg_count += 1;
                if let Some((v, pvar, is_url, _)) = resolve_flat_guarded_target(fb, seg, lang) {
                    has_url_arg |= is_url;
                    if !targets.iter().any(|(vid, _, _)| *vid == v) {
                        targets.push((v, pvar, is_url));
                    }
                }
            }
            if !targets.is_empty() {
                let callee_lower = callee_raw.to_ascii_lowercase();
                let recv_type_opt = fb.lookup_var_type(recv_opt.as_deref());
                let matched_pair = if let Some(clear_mask) =
                    catalog::classify_guard_predicate(callee_raw, &method)
                {
                    Some((
                        clear_mask,
                        charset::charset_for_builtin_sanitizer(&callee_lower),
                    ))
                } else {
                    let feat_input = mnet::CallFeatureInput {
                        callee_name: &method,
                        receiver_raw: recv_opt.as_deref().unwrap_or(""),
                        receiver_type: recv_type_opt.as_deref().unwrap_or(""),
                        arg_count,
                        lang: fb.language,
                        has_url_arg,
                        is_in_condition: true,
                        ..Default::default()
                    };
                    matches!(
                        mnet::infer_unseen_api(&feat_input),
                        Some(mnet::InferredApiRole::GuardPredicate)
                    )
                    .then(|| {
                        let (m, cs) = mnet_guard_mask_and_charset(&callee_lower, has_url_arg);
                        (m, Some(cs))
                    })
                };
                if let Some((clear_mask, guard_cs)) = matched_pair {
                    for (v, pvar, is_url) in targets {
                        let mut mask = clear_mask;
                        if is_url {
                            mask |= HAZ_SSRF | HAZ_REDIRECT;
                        }
                        guards.push(GuardSpec {
                            var_id: v,
                            parent_var: pvar,
                            clear_mask: mask,
                            charset_mask: guard_cs,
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
    }
}

fn parse_ruby_percent_words(s: &str) -> Option<Vec<String>> {
    let trimmed = s.trim();
    for (open, close) in [
        ("%w[", "]"),
        ("%W[", "]"),
        ("%w(", ")"),
        ("%W(", ")"),
        ("%w{", "}"),
        ("%W{", "}"),
    ] {
        if let Some(inner) = trimmed
            .strip_prefix(open)
            .and_then(|rest| rest.strip_suffix(close))
        {
            let words: Vec<String> = inner.split_whitespace().map(ToString::to_string).collect();
            return (!words.is_empty()).then_some(words);
        }
    }
    None
}

fn strip_flat_prefix_keywords<'a, 't, 'g>(
    mut slice: &'a [NodeRef<'t, 'g>],
) -> &'a [NodeRef<'t, 'g>] {
    while !slice.is_empty() {
        let t = node_text(slice[0]).trim();
        if matches!(t, "try" | "try?" | "try!" | "await") {
            slice = &slice[1..];
            // Handle tokenized `try` + `?` / `try` + `!`
            if !slice.is_empty() && matches!(node_text(slice[0]).trim(), "?" | "!") {
                slice = &slice[1..];
            }
            continue;
        }
        break;
    }
    slice
}

fn lower_flat_call(
    fb: &mut FnBuilder<'_>,
    callee_raw: &str,
    recv_expr_var: Option<u16>,
    arg_slices: &[&[NodeRef<'_, '_>]],
    lang: FlatLang,
    span: (u32, u32),
    depth: u32,
) -> u16 {
    let (recv_opt, method) = split_callee(callee_raw);
    let recv_str = recv_opt.as_deref();
    let recv_type_opt = fb
        .lookup_var_type(recv_str)
        .or_else(|| recv_str.and_then(infer_type_from_rhs_text));
    let callee_lower = callee_raw.to_ascii_lowercase();
    let method_lower = method.to_ascii_lowercase();

    // 0. Kotlin inline guards `require(cond)` / `check(cond)`: emit `on_true` guards directly!
    if lang == FlatLang::Kotlin
        && matches!(callee_lower.as_str(), "require" | "check")
        && let Some(&cond_sl) = arg_slices.first()
    {
        let prev_cond = fb.in_condition;
        fb.in_condition = true;
        let _ = lower_flat_expr(fb, cond_sl, lang, span, depth + 1);
        fb.in_condition = prev_cond;
        for g in extract_flat_guard_sanitizers(fb, cond_sl, lang) {
            if g.on_true {
                emit_guard_spec(fb, &g, span);
            }
        }
        return fb.emit_unknown_clean(span);
    }

    let mut arg_vars = Vec::new();
    let mut arg_texts = Vec::new();
    let mut arg_const_strs = Vec::new();
    for sl in arg_slices {
        // Keep full labeled text (`contentsOf: url`, `contentsOfFile: p`, `body: x`, `sql: q`,
        // Ruby `filter: ...`, `locals: { ... }`) in `arg_texts` for catalog matching, while
        // stripping both 2-token `label : expr` and Ruby 1-token `label: expr` for lowering!
        let full_text: String = sl.iter().map(|n| node_text(*n)).collect();
        let expr_sl = if sl.len() >= 3 && node_text(sl[1]).trim() == ":" {
            &sl[2..]
        } else if sl.len() >= 2 && node_text(sl[0]).trim().ends_with(':') {
            &sl[1..]
        } else {
            *sl
        };
        let v = lower_flat_expr(fb, expr_sl, lang, span, depth + 1);
        arg_texts.push(full_text.trim().to_string());
        arg_const_strs.push(fb.var_const_str.get(&v).cloned());
        arg_vars.push(v);
    }

    // Ruby Sinatra `content_type :html` / `content_type "text/html"`: track HTML response mode
    // so subsequent `stream do |out| out << ... end` and tail string returns emit XSS cleanly!
    if lang == FlatLang::Ruby
        && callee_lower == "content_type"
        && arg_texts
            .first()
            .is_some_and(|a| a.to_ascii_lowercase().contains("html"))
    {
        fb.ruby_html_content_type = true;
        return fb.emit_unknown_clean(span);
    }

    let resolved_recv_var = recv_expr_var
        .or_else(|| recv_str.and_then(|r| is_simple_ident(r).then(|| fb.get_or_alloc_var(r))));

    // Kotlin `.apply { append(user) }` / `.run { ... }`: when an unqualified mutator method
    // executes inside an implicit-receiver scope block, propagate argument taint into `apply_recv_var`!
    if lang == FlatLang::Kotlin
        && resolved_recv_var.is_none()
        && let Some(apply_rv) = fb.apply_recv_var
        && matches!(
            method_lower.as_str(),
            "append" | "appendline" | "write" | "add" | "addall" | "put" | "putall" | "set"
        )
        && !arg_vars.is_empty()
    {
        let merge_aux = if matches!(method_lower.as_str(), "append" | "appendline" | "write") {
            MERGE_STR_CONCAT
        } else {
            0
        };
        for &av in &arg_vars {
            fb.emit(
                MapleInst {
                    op: OP_MERGE,
                    aux: merge_aux,
                    dst: apply_rv,
                    src1: apply_rv,
                    src2: av,
                    imm: 0,
                },
                span,
            );
            fb.emit_merge_metadata(apply_rv, apply_rv, av);
        }
        return apply_rv;
    }

    // SOUNDNESS (Red-Team Parity): Any in-place container mutator in Ruby / Kotlin / Swift
    // invalidates constant-allowlist / constant-map immutability on its receiver!
    if let Some(rv) = resolved_recv_var
        && matches!(
            method_lower.as_str(),
            "push"
                | "unshift"
                | "prepend"
                | "fill"
                | "append"
                | "add"
                | "addall"
                | "insert"
                | "put"
                | "putall"
                | "set"
                | "concat"
                | "merge!"
                | "replace"
                | "extend"
                | "update"
                | "store"
                | "clear"
                | "delete"
                | "remove"
                | "pop"
                | "shift"
        )
    {
        fb.invalidate_container_immutability(rv);
    }

    // Swift implicit member initializer `.init(...)` (e.g. `Response(..., body: .init(string: html))`):
    // propagate argument taint + string metadata directly to the return temporary!
    if lang == FlatLang::Swift && method == "init" && recv_opt.is_none() && !arg_vars.is_empty() {
        let dst = fb.alloc_tmp();
        let first = arg_vars[0];
        fb.emit(
            MapleInst {
                op: OP_COPY,
                aux: 0,
                dst,
                src1: first,
                src2: 0,
                imm: 0,
            },
            span,
        );
        fb.emit_copy_metadata(dst, first);
        if !fb.var_const_str.contains_key(&first) && !fb.var_const_int.contains_key(&first) {
            fb.record_derived_from(dst, first);
        }
        for &av in &arg_vars[1..] {
            fb.emit(
                MapleInst {
                    op: OP_MERGE,
                    aux: 0,
                    dst,
                    src1: dst,
                    src2: av,
                    imm: 0,
                },
                span,
            );
            fb.emit_merge_metadata(dst, dst, av);
            if !fb.var_const_str.contains_key(&av) && !fb.var_const_int.contains_key(&av) {
                fb.record_derived_from(dst, av);
            }
        }
        return dst;
    }

    // Swift `Set(["a", "b"])` / Ruby `Set.new(["a", "b"])` / Ruby `arr.freeze`:
    // preserve allowlist charset & container metadata through value-wrapping set/freeze calls!
    if ((lang == FlatLang::Swift && callee_lower == "set")
        || (lang == FlatLang::Ruby && callee_lower == "set.new"))
        && arg_vars.len() == 1
    {
        let a0 = arg_vars[0];
        let dst = fb.alloc_tmp();
        fb.emit(
            MapleInst {
                op: OP_COPY,
                aux: 0,
                dst,
                src1: a0,
                src2: 0,
                imm: 0,
            },
            span,
        );
        fb.emit_copy_metadata(dst, a0);
        return dst;
    }
    if lang == FlatLang::Ruby
        && method == "freeze"
        && arg_vars.is_empty()
        && let Some(rv) = resolved_recv_var
    {
        let dst = fb.alloc_tmp();
        fb.emit(
            MapleInst {
                op: OP_COPY,
                aux: 0,
                dst,
                src1: rv,
                src2: 0,
                imm: 0,
            },
            span,
        );
        fb.emit_copy_metadata(dst, rv);
        return dst;
    }

    if let Some(m) = catalog::check_direct_call(callee_raw, &method, &arg_texts, &arg_const_strs) {
        fb.push_direct(m.rule_id, span, m.message, callee_raw);
    }
    if is_builtin_noreturn_call(fb.language, &callee_lower, &method_lower) {
        fb.noreturn_blocks.insert(fb.cur_block);
        fb.mark_terminated();
    }

    // 1. Unified Typestate Machine (XML parsers & SnakeYAML SafeConstructor)
    if matches!(
        callee_lower.as_str(),
        "documentbuilderfactory.newinstance"
            | "saxparserfactory.newinstance"
            | "xmlinputfactory.newinstance"
            | "transformerfactory.newinstance"
            | "schemafactory.newinstance"
            | "saxbuilder"
            | "saxreader"
    ) || (method_lower == "newinstance"
        && (callee_lower.contains("documentbuilder")
            || callee_lower.contains("saxparser")
            || callee_lower.contains("xmlinput")
            || callee_lower.contains("transformerfactory")))
    {
        let dst = fb.emit_unknown_clean(span);
        fb.emit(
            MapleInst {
                op: OP_TYPESTATE,
                aux: TS_OP_SET,
                dst,
                src1: 0,
                src2: 0,
                imm: TS_XML_UNSAFE,
            },
            span,
        );
        fb.set_may_unsafe(dst, effects::TS_FLAG_XML_PARSER);
        return dst;
    }
    if lang == FlatLang::Swift && method == "XMLParser" {
        // Swift Foundation `XMLParser` defaults `shouldResolveExternalEntities = false` (safe by default)
        let dst = fb.emit_unknown_clean(span);
        fb.set_may_unsafe(dst, effects::TS_FLAG_XML_PARSER);
        fb.set_must_safe(dst, effects::TS_FLAG_XML_HARDENED);
        return dst;
    }
    let flat_effect_recv =
        resolved_recv_var.or_else(|| recv_str.is_none().then_some(fb.apply_recv_var).flatten());
    let flat_effect_call = effects::EffectCall {
        callee_lower: &callee_lower,
        method_name: &method,
        method_lower: &method_lower,
        recv_str,
        recv_type: recv_type_opt.as_deref(),
        resolved_recv_var: flat_effect_recv,
        arg_vars: &arg_vars,
        arg_texts: &arg_texts,
        arg_const_strs: &arg_const_strs,
        span,
    };
    if let Some(dst) = effects::try_apply_declarative_effect(fb, &flat_effect_call) {
        return dst;
    }

    // 1b. Compiled regex tracking (`Regex(pat)`, `NSRegularExpression(pattern: pat)`, `Pattern.compile(pat)`, `Regexp.new(pat)`)
    //     Resolve `pat_opt` from `arg_texts.first()` via `unquote_regex_literal` FIRST (matching
    //     structured `lower_call_expr`) so escaped literals (`"\\."` -> `\.`) are unescaped while
    //     raw triple-quoted literals (`"""\\."""` -> `\\.`) remain raw!
    if matches!(
        callee_lower.as_str(),
        "regex" | "pattern.compile" | "regexp.new" | "regexp" | "nsregularexpression"
    ) {
        let pat_opt = arg_texts
            .first()
            .and_then(|raw| {
                let trimmed = raw.trim();
                let t = if is_quoted_string_literal_text(trimmed) {
                    trimmed
                } else if let Some((lhs, rhs)) = trimmed.split_once(':')
                    && is_simple_ident(lhs.trim())
                {
                    rhs.trim()
                } else {
                    trimmed
                };
                is_quoted_string_literal_text(t)
                    .then(|| unquote_regex_literal_for_lang(fb.language, t))
            })
            .or_else(|| arg_const_strs.first().and_then(|o| o.clone()));
        if let Some(pat) = pat_opt {
            let dst = fb.emit_unknown_clean(span);
            if let Some(cs) =
                charset::compile_anchored_regex_charset_for_lang(&pat, fb.language, true, true)
            {
                fb.var_regex_charset.insert(dst, cs);
            }
            if is_redos_pattern(&pat) {
                fb.redos_regex_vars.insert(dst);
            }
            if fb.language == "python"
                && matches!(callee_lower.as_str(), "re.compile" | "regex.compile")
            {
                fb.var_resolved_type.insert(dst, "re.Pattern".to_string());
            }
            return dst;
        }
    }

    // 1b-2. Kotlin `Cookie(...)` tracking + `JWT.decode(...)` unverified token check (`rule_id = 19`)
    if lang == FlatLang::Kotlin && method == "Cookie" && arg_vars.len() >= 2 {
        let dst = fb.emit_unknown_clean(span);
        fb.cookie_vars.insert(dst);
        return dst;
    }
    if matches!(lang, FlatLang::Kotlin | FlatLang::Swift)
        && (callee_lower == "jwt.decode" || callee_lower.ends_with(".jwt.decode"))
    {
        fb.push_direct(
            19,
            span,
            format!("`{callee_raw}` decodes JWT payload without verifying cryptographic signature"),
            callee_raw,
        );
    }

    // 1b-3. Swift `URL(string: ...)`, `URLRequest(url: ...)`, `req.setValue(val, forHTTPHeaderField: ...)`
    //       and Kotlin cleartext `http://` + `Authorization` header (`rule_id = 36`, CWE-319)
    if lang == FlatLang::Swift && method == "URL" && !arg_vars.is_empty() {
        let first_lbl = arg_texts.first().map(String::as_str).unwrap_or("");
        let is_file_url = first_lbl.trim_start().starts_with("fileURLWithPath:");
        let a0 = arg_vars[0];
        let dst = fb.alloc_tmp();
        fb.emit(
            MapleInst {
                op: OP_COPY,
                aux: 0,
                dst,
                src1: a0,
                src2: 0,
                imm: 0,
            },
            span,
        );
        fb.emit_copy_metadata(dst, a0);
        if !is_file_url {
            fb.url_derived_vars.insert(dst);
            if let Some(u) = fb.var_const_str.get(&a0)
                && is_non_local_cleartext_http(u)
            {
                fb.cleartext_http_vars.insert(dst);
            }
        }
        return dst;
    }
    if lang == FlatLang::Swift
        && method == "URLRequest"
        && let Some(&a0) = arg_vars.first()
    {
        let dst = fb.alloc_tmp();
        fb.emit(
            MapleInst {
                op: OP_COPY,
                aux: 0,
                dst,
                src1: a0,
                src2: 0,
                imm: 0,
            },
            span,
        );
        fb.emit_copy_metadata(dst, a0);
        if fb.cleartext_http_vars.contains(&a0) {
            fb.cleartext_http_vars.insert(dst);
        }
        return dst;
    }
    if lang == FlatLang::Swift
        && matches!(method_lower.as_str(), "setvalue" | "addvalue")
        && arg_texts
            .iter()
            .any(|a| a.to_ascii_lowercase().contains("forhttpheaderfield"))
    {
        // Header value MUST NOT pollute `req`'s `HAZ_SSRF` URL taint!
        // Check for cleartext `http://` request paired with `Authorization` header (`rule_id = 36`).
        let is_auth_hdr = arg_const_strs
            .get(1)
            .and_then(|o| o.as_deref())
            .or_else(|| arg_texts.get(1).map(String::as_str))
            .is_some_and(|h| {
                let hl = h.to_ascii_lowercase();
                hl.contains("authorization") || hl.contains("x-api-key") || hl.contains("cookie")
            });
        if is_auth_hdr && resolved_recv_var.is_some_and(|rv| fb.cleartext_http_vars.contains(&rv)) {
            fb.push_direct(
                36,
                span,
                "Sensitive `Authorization` header attached to cleartext `http://` URLRequest"
                    .to_string(),
                callee_raw,
            );
        }
        return fb.emit_unknown_clean(span);
    }
    if lang == FlatLang::Kotlin
        && matches!(method_lower.as_str(), "url")
        && let Some(Some(u)) = arg_const_strs.first()
        && is_non_local_cleartext_http(u)
    {
        let dst = if let Some(rv) = resolved_recv_var {
            fb.cleartext_http_vars.insert(rv);
            rv
        } else {
            fb.emit_unknown_clean(span)
        };
        fb.cleartext_http_vars.insert(dst);
        return dst;
    }
    if lang == FlatLang::Kotlin
        && matches!(method_lower.as_str(), "header" | "addheader")
        && arg_const_strs
            .first()
            .and_then(|o| o.as_deref())
            .is_some_and(|h| {
                let hl = h.to_ascii_lowercase();
                hl.contains("authorization") || hl.contains("x-api-key")
            })
        && resolved_recv_var.is_some_and(|rv| fb.cleartext_http_vars.contains(&rv))
    {
        fb.push_direct(
            36,
            span,
            "Sensitive `Authorization` header sent over cleartext `http://` URL".to_string(),
            callee_raw,
        );
    }

    // 1b-4. Kotlin/Swift ReDoS (`rule_id = 37`, CWE-1333) when matching a nested-quantifier regex against tainted input
    if matches!(
        method_lower.as_str(),
        "matches" | "containsmatchin" | "find" | "matchentire" | "firstmatch" | "numberofmatches"
    ) && let Some(rv) = resolved_recv_var
        && fb.redos_regex_vars.contains(&rv)
        && let Some(&tv) = arg_vars.first()
    {
        emit_sink_inst(fb, 37, ALL_INJECTION_HAZ, None, tv, span);
    }

    // 1b-5. Parameterized bind short-circuit (`stmt.setString`, `stmt.setInt`, `bindParam`, etc.)
    if matches!(
        method_lower.as_str(),
        "setstring"
            | "setint"
            | "setlong"
            | "setdouble"
            | "setfloat"
            | "setboolean"
            | "setbigdecimal"
            | "setobject"
            | "bindparam"
            | "bindvalue"
            | "addwithvalue"
    ) {
        return fb.emit_unknown_clean(span);
    }

    // 1b-6. Ruby queue `.shift` / `.pop` / `.push` / `.unshift` & `.call(args)` on closure vars
    if lang == FlatLang::Ruby
        && let Some(rv) = resolved_recv_var
    {
        if matches!(method.as_str(), "shift" | "pop") && arg_vars.is_empty() {
            let popped = fb.var_list_items.get_mut(&rv).and_then(|items| {
                if items.is_empty() {
                    None
                } else if method == "shift" {
                    Some(items.remove(0))
                } else {
                    items.pop()
                }
            });
            let src_v = popped.unwrap_or(rv);
            let dst = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_COPY,
                    aux: 0,
                    dst,
                    src1: src_v,
                    src2: 0,
                    imm: 0,
                },
                span,
            );
            fb.emit_copy_metadata(dst, src_v);
            return dst;
        }
        if matches!(method.as_str(), "push" | "unshift") && !arg_vars.is_empty() {
            fb.invalidate_container_immutability(rv);
            for &av in &arg_vars {
                if let Some(items) = fb.var_list_items.get_mut(&rv)
                    && items.len() < MAX_LIST_TRACKED_ITEMS
                {
                    if method == "unshift" {
                        items.insert(0, av);
                    } else {
                        items.push(av);
                    }
                }
                fb.emit(
                    MapleInst {
                        op: OP_MERGE,
                        aux: 0,
                        dst: rv,
                        src1: rv,
                        src2: av,
                        imm: 0,
                    },
                    span,
                );
                fb.emit_merge_metadata(rv, rv, av);
            }
            return rv;
        }
        let recv_is_lifted_lambda = fb.tmp_lambda_fn.contains_key(&rv)
            || recv_opt.as_deref().is_some_and(|r| {
                fb.var_lambda_fn
                    .contains_key(&normalize_var_name(fb.language, r))
            });
        if method == "call" && !recv_is_lifted_lambda {
            let dst = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_COPY,
                    aux: 0,
                    dst,
                    src1: rv,
                    src2: 0,
                    imm: 0,
                },
                span,
            );
            fb.emit_copy_metadata(dst, rv);
            for &av in &arg_vars {
                fb.emit(
                    MapleInst {
                        op: OP_MERGE,
                        aux: 0,
                        dst,
                        src1: dst,
                        src2: av,
                        imm: 0,
                    },
                    span,
                );
                fb.emit_merge_metadata(dst, dst, av);
            }
            return dst;
        }
    }

    // 1c. Kotlin collection constructors `arrayOf(...)`, `listOf(...)`, `mutableListOf(...)`, `setOf(...)`
    if lang == FlatLang::Kotlin
        && matches!(
            method_lower.as_str(),
            "arrayof"
                | "listof"
                | "mutablelistof"
                | "setof"
                | "mutablesetof"
                | "hashsetof"
                | "linkedsetof"
        )
    {
        let dst = fb.emit_unknown_clean(span);
        let mut all_const: Option<Vec<String>> = Some(Vec::new());
        let mut has_empty_elem = false;
        for (idx, &av) in arg_vars.iter().enumerate() {
            if let Some(ref mut lits) = all_const {
                if let Some(s) = fb.var_const_str.get(&av) {
                    if s.is_empty() {
                        has_empty_elem = true;
                    }
                    lits.push(s.clone());
                } else {
                    all_const = None;
                }
            }
            fb.emit(
                MapleInst {
                    op: OP_STORE_KEY,
                    aux: 1,
                    dst,
                    src1: 0,
                    src2: av,
                    imm: fnv1a_56(idx.to_string().as_bytes()),
                },
                span,
            );
            fb.emit(
                MapleInst {
                    op: OP_MERGE,
                    aux: 0,
                    dst,
                    src1: dst,
                    src2: av,
                    imm: 0,
                },
                span,
            );
        }
        fb.var_list_items.insert(
            dst,
            arg_vars
                .iter()
                .copied()
                .take(MAX_LIST_TRACKED_ITEMS)
                .collect(),
        );
        if let Some(lits) = all_const
            && let Some(cs) = charset::charset_for_literal_allowlist(&lits)
        {
            fb.var_allowlist_charset.insert(dst, cs);
            if has_empty_elem {
                fb.var_allowlist_has_empty.insert(dst);
            }
        }
        return dst;
    }

    // 1c-2. Kotlin `mapOf("k" to v, ...)` / `mutableMapOf(...)` / `hashMapOf(...)`
    if lang == FlatLang::Kotlin
        && matches!(
            method_lower.as_str(),
            "mapof" | "mutablemapof" | "hashmapof" | "linkedmapof"
        )
    {
        let dst = fb.emit_unknown_clean(span);
        let mut all_const_vals = !arg_slices.is_empty();
        for sl in arg_slices {
            if let Some(to_pos) = sl.iter().position(|n| node_text(*n).trim() == "to")
                && to_pos > 0
                && to_pos + 1 < sl.len()
            {
                let k_txt: String = sl[..to_pos].iter().map(|n| node_text(*n)).collect();
                let kt = k_txt.trim();
                let vv = lower_flat_expr(fb, &sl[to_pos + 1..], lang, span, depth + 1);
                if !fb.var_const_str.contains_key(&vv) && !fb.var_const_int.contains_key(&vv) {
                    all_const_vals = false;
                }
                if is_quoted_string_literal_text(kt) {
                    let sk = unquote_string(kt);
                    fb.emit(
                        MapleInst {
                            op: OP_STORE_KEY,
                            aux: 1,
                            dst,
                            src1: 0,
                            src2: vv,
                            imm: fnv1a_56(sk.as_bytes()),
                        },
                        span,
                    );
                }
                fb.emit(
                    MapleInst {
                        op: OP_MERGE,
                        aux: 0,
                        dst,
                        src1: dst,
                        src2: vv,
                        imm: 0,
                    },
                    span,
                );
            } else {
                all_const_vals = false;
            }
        }
        if method_lower == "mapof" && all_const_vals {
            fb.const_value_maps.insert(dst);
        }
        return dst;
    }

    // 1d-sandbox. Exact stdlib/OS non-root app-sandbox directory calls (ONLY when untainted!):
    //   - Android `getFilesDir()`, `getCacheDir()`, `getExternalFilesDir(...)`, `getNoBackupFilesDir()`
    //   - Apple Foundation `FileManager.default.urls(for: .documentDirectory | .cachesDirectory | ...)`
    if let Some(dir_ty) = classify_trusted_os_sandbox_dir_call(
        fb,
        &callee_lower,
        &method_lower,
        resolved_recv_var,
        &arg_vars,
        &arg_texts,
    ) {
        let dst = fb.emit_unknown_clean(span);
        fb.trusted_non_root_dir_vars.insert(dst);
        fb.path_vars.insert(dst);
        if let Some(ty) = dir_ty {
            fb.var_resolved_type.insert(dst, ty.to_string());
        }
        return dst;
    }

    // 1d. Relational URL / Path parser projections (`URI.parse(data)`, `URI.create(data)`, `URL(string: s)`,
    //     `URL(fileURLWithPath: p)`, `url.appendingPathComponent(x)`, `.host`, `.canonicalFile`, etc.)
    if (matches!(
        callee_lower.as_str(),
        "uri.parse" | "uri.create" | "uri" | "url"
    ) || matches!(method.as_str(), "URL" | "URI") && recv_str.is_none())
        && let Some(&src_v) = arg_vars.first()
    {
        let is_file_url = arg_texts
            .first()
            .is_some_and(|a| a.to_ascii_lowercase().starts_with("fileurlwithpath"));
        let rel_arg = arg_texts
            .iter()
            .enumerate()
            .skip(1)
            .find(|(_, a)| a.to_ascii_lowercase().starts_with("relativeto:"))
            .and_then(|(idx, _)| arg_vars.get(idx).copied());
        let dst = fb.alloc_tmp();
        if let Some(rel_v) = rel_arg {
            fb.emit(
                MapleInst {
                    op: OP_MERGE,
                    aux: 0,
                    dst,
                    src1: rel_v,
                    src2: src_v,
                    imm: 0,
                },
                span,
            );
            fb.emit_merge_metadata(dst, rel_v, src_v);
            if fb.var_source_mask.get(&rel_v).copied().unwrap_or(0) == 0
                && !fb.var_param_origin.contains_key(&rel_v)
                && fb.var_source_mask.get(&src_v).copied().unwrap_or(0) == 0
                && !fb.var_param_origin.contains_key(&src_v)
                && let Some(sub) = arg_const_strs.first().and_then(|o| o.as_deref())
                && is_non_root_path_bytes(&charset::unescape_literal_bytes(sub))
            {
                if let Some(base_cs) = fb.var_const_str.get(&rel_v).cloned()
                    && let Some(joined) =
                        join_const_path_segments(&[Some(base_cs), Some(sub.to_string())])
                {
                    fb.var_const_str.insert(dst, joined);
                } else if fb.trusted_non_root_dir_vars.contains(&rel_v) {
                    fb.trusted_non_root_dir_vars.insert(dst);
                }
            }
        } else if matches!(
            callee_lower.as_str(),
            "uri" | "url" | "java.net.uri" | "java.net.url"
        ) && arg_vars.len() > 1
        {
            let active: Vec<u16> = arg_vars
                .iter()
                .enumerate()
                .filter(|(i, _)| {
                    arg_texts
                        .get(*i)
                        .is_none_or(|t| !matches!(t.trim(), "null" | "None" | "nil" | "undefined"))
                })
                .map(|(_, &v)| v)
                .collect();
            let elems = if active.is_empty() {
                arg_vars.as_slice()
            } else {
                active.as_slice()
            };
            let mut acc = elems[0];
            for &next in &elems[1..] {
                let merged = fb.alloc_tmp();
                fb.emit(
                    MapleInst {
                        op: OP_MERGE,
                        aux: MERGE_STR_CONCAT,
                        dst: merged,
                        src1: acc,
                        src2: next,
                        imm: 0,
                    },
                    span,
                );
                fb.emit_merge_metadata(merged, acc, next);
                acc = merged;
            }
            fb.emit(
                MapleInst {
                    op: OP_COPY,
                    aux: 0,
                    dst,
                    src1: acc,
                    src2: 0,
                    imm: 0,
                },
                span,
            );
            fb.emit_copy_metadata(dst, acc);
            let non_const: Vec<u16> = elems
                .iter()
                .copied()
                .filter(|v| !fb.var_const_str.contains_key(v) && !fb.var_const_int.contains_key(v))
                .collect();
            if matches!(fb.language, "javascript" | "typescript")
                && arg_vars.len() == 2
                && non_const.len() == 1
                && non_const[0] == arg_vars[0]
            {
                fb.record_derived_from(dst, arg_vars[0]);
            }
        } else {
            fb.emit(
                MapleInst {
                    op: OP_COPY,
                    aux: 0,
                    dst,
                    src1: src_v,
                    src2: 0,
                    imm: 0,
                },
                span,
            );
            fb.emit_copy_metadata(dst, src_v);
            fb.record_derived_from(dst, src_v);
        }
        if rel_arg.is_some() {
            fb.record_derived_from(dst, src_v);
        }
        if is_file_url {
            fb.path_vars.insert(dst);
            fb.var_resolved_type.insert(dst, "URL".to_string());
        } else {
            fb.url_derived_vars.insert(dst);
        }
        return dst;
    }
    if method_lower == "appendingpathcomponent"
        && let Some(&arg0) = arg_vars.first()
    {
        let dst = fb.alloc_tmp();
        if let Some(rv) = resolved_recv_var {
            fb.emit(
                MapleInst {
                    op: OP_MERGE,
                    aux: 0,
                    dst,
                    src1: rv,
                    src2: arg0,
                    imm: 0,
                },
                span,
            );
            fb.emit_merge_metadata(dst, rv, arg0);
            if fb.var_source_mask.get(&rv).copied().unwrap_or(0) == 0
                && !fb.var_param_origin.contains_key(&rv)
                && fb.var_source_mask.get(&arg0).copied().unwrap_or(0) == 0
                && !fb.var_param_origin.contains_key(&arg0)
                && let Some(seg) = arg_const_strs.first().and_then(|o| o.as_deref())
                && is_non_root_path_bytes(&charset::unescape_literal_bytes(seg))
            {
                if let Some(base_cs) = fb.var_const_str.get(&rv).cloned()
                    && let Some(joined) =
                        join_const_path_segments(&[Some(base_cs), Some(seg.to_string())])
                {
                    fb.var_const_str.insert(dst, joined);
                } else if fb.trusted_non_root_dir_vars.contains(&rv) {
                    fb.trusted_non_root_dir_vars.insert(dst);
                }
            }
        } else {
            fb.emit(
                MapleInst {
                    op: OP_COPY,
                    aux: 0,
                    dst,
                    src1: arg0,
                    src2: 0,
                    imm: 0,
                },
                span,
            );
            fb.emit_copy_metadata(dst, arg0);
        }
        fb.path_vars.insert(dst);
        fb.var_resolved_type.insert(dst, "URL".to_string());
        if !fb.var_const_str.contains_key(&arg0) {
            fb.record_derived_from(dst, arg0);
        } else if let Some(rv) = resolved_recv_var {
            fb.record_derived_from(dst, rv);
        }
        return dst;
    }
    if matches!(
        method_lower.as_str(),
        "hostname" | "host" | "gethost" | "scheme" | "getscheme" | "protocol" | "getprotocol"
    ) && arg_vars.is_empty()
        && let Some(rv) = resolved_recv_var
    {
        let dst = fb.alloc_tmp();
        fb.emit(
            MapleInst {
                op: OP_COPY,
                aux: 0,
                dst,
                src1: rv,
                src2: 0,
                imm: 0,
            },
            span,
        );
        fb.emit_copy_metadata(dst, rv);
        fb.record_derived_from(dst, rv);
        fb.url_derived_vars.insert(dst);
        if matches!(method_lower.as_str(), "hostname" | "host" | "gethost") {
            fb.url_host_vars.insert(dst);
            fb.url_scheme_vars.remove(&dst);
        } else {
            fb.url_scheme_vars.insert(dst);
            fb.url_host_vars.remove(&dst);
        }
        return dst;
    }
    if matches!(
        method_lower.as_str(),
        "canonicalfile"
            | "canonicalpath"
            | "getcanonicalfile"
            | "getcanonicalpath"
            | "absolutefile"
            | "absolutepath"
            | "toabsolutepath"
            | "normalize"
            | "torealpath"
            | "standardizedfileurl"
            | "standardized"
            | "lastpathcomponent"
            | "topath"
            | "tofile"
    ) && arg_vars.is_empty()
        && let Some(rv) = resolved_recv_var
    {
        let dst = fb.alloc_tmp();
        fb.emit(
            MapleInst {
                op: OP_COPY,
                aux: 0,
                dst,
                src1: rv,
                src2: 0,
                imm: 0,
            },
            span,
        );
        fb.emit_copy_metadata(dst, rv);
        fb.record_derived_from(dst, rv);
        fb.path_vars.insert(dst);
        if !matches!(
            method_lower.as_str(),
            "absolutefile"
                | "absolutepath"
                | "toabsolutepath"
                | "lastpathcomponent"
                | "topath"
                | "tofile"
        ) {
            fb.canonicalized_path_vars.insert(dst);
        }
        match method_lower.as_str() {
            "canonicalpath" | "getcanonicalpath" | "absolutepath" | "lastpathcomponent" => {
                fb.var_resolved_type.insert(dst, "String".to_string());
            }
            "canonicalfile" | "getcanonicalfile" | "absolutefile" | "tofile" => {
                fb.var_resolved_type.insert(dst, "File".to_string());
            }
            "toabsolutepath" | "normalize" | "torealpath" | "topath" => {
                fb.var_resolved_type.insert(dst, "Path".to_string());
            }
            "standardizedfileurl" | "standardized" => {
                fb.var_resolved_type.insert(dst, "URL".to_string());
            }
            _ => {}
        }
        return dst;
    }

    // Kotlin `File` receiver I/O sinks (`candidate.readText()`, `candidate.readBytes()`, `candidate.delete()`)
    if lang == FlatLang::Kotlin
        && matches!(
            method.as_str(),
            "readText"
                | "readBytes"
                | "writeText"
                | "writeBytes"
                | "readLines"
                | "forEachLine"
                | "delete"
                | "inputStream"
                | "outputStream"
                | "bufferedReader"
        )
        && let Some(rv) = resolved_recv_var
        && fb.path_vars.contains(&rv)
    {
        emit_sink_inst(fb, 4, HAZ_PATH, None, rv, span);
        return fb.emit_unknown_clean(span);
    }
    let is_safe_sysprop = callee_lower == "system.getproperty"
        && arg_const_strs
            .first()
            .and_then(|o| o.as_deref())
            .is_some_and(catalog::is_safe_system_property);
    let is_safe_env_config = (callee_lower.contains("getenv")
        || callee_lower.contains("envor")
        || callee_lower.contains("lookupenv")
        || matches!(method_lower.as_str(), "getenv" | "envor" | "lookupenv"))
        && arg_const_strs
            .first()
            .and_then(|o| o.as_deref())
            .is_some_and(catalog::is_safe_server_config_env_var);
    if is_safe_sysprop || is_safe_env_config {
        return fb.emit_unknown_clean(span);
    }
    if let Some(mask) = catalog::classify_source_call_with_args(
        fb.language,
        callee_raw,
        recv_str,
        recv_type_opt.as_deref(),
        &method,
        &arg_const_strs,
    ) {
        let dst = fb.alloc_tmp();
        fb.emit(
            MapleInst {
                op: OP_SOURCE,
                aux: 0,
                dst,
                src1: 0,
                src2: 0,
                imm: mask,
            },
            span,
        );
        fb.var_source_mask.insert(dst, mask);
        return dst;
    }
    if let Some(clear) = catalog::classify_sanitizer(fb.language, callee_raw, &method, &arg_texts) {
        let inp = arg_vars
            .first()
            .copied()
            .or(recv_expr_var)
            .or_else(|| recv_str.map(|r| fb.get_or_alloc_var(r)))
            .unwrap_or_else(|| fb.emit_unknown_clean(span));
        let san_var = fb.alloc_tmp();
        fb.emit(
            MapleInst {
                op: OP_SANITIZE,
                aux: 0,
                dst: san_var,
                src1: inp,
                src2: 0,
                imm: clear,
            },
            span,
        );
        let pre_encode = fb.encoded_vars.get(&inp).copied().unwrap_or(inp);
        if clear != ALL_INJECTION_HAZ {
            fb.encoded_vars.insert(san_var, pre_encode);
        }
        if let Some(cs) =
            charset::charset_for_builtin_sanitizer_for_lang(&callee_lower, fb.language)
        {
            let mask_idx = fb.intern_charset_mask(cs);
            let dst = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_CHARSET_INTERSECT,
                    aux: 0,
                    dst,
                    src1: san_var,
                    src2: 0,
                    imm: mask_idx,
                },
                span,
            );
            if clear != ALL_INJECTION_HAZ {
                fb.encoded_vars.insert(dst, pre_encode);
            }
            return dst;
        }
        return san_var;
    }
    if let Some(mapped_san) = try_lower_higher_order_map_sanitizer(
        fb,
        &callee_lower,
        &method_lower,
        recv_str.is_some() || recv_expr_var.is_some(),
        resolved_recv_var,
        recv_str,
        &arg_vars,
        &arg_texts,
        span,
    ) {
        return mapped_san;
    }
    // Substring-removal & chained HTML escape (`s.replace("<", "&lt;")`, `s.gsub(...)`)
    if let Some(cs_var) = try_lower_charset_strip_call(
        fb,
        &callee_lower,
        &method_lower,
        resolved_recv_var,
        &arg_vars,
        &arg_texts,
        &arg_const_strs,
        span,
    ) {
        return cs_var;
    }
    let arg0_type_opt = arg_texts.first().and_then(|a0| {
        fb.lookup_var_type(Some(a0.trim())).or_else(|| {
            arg_vars
                .first()
                .and_then(|v| fb.var_resolved_type.get(v).cloned())
        })
    });
    let flat_sink_specs = catalog::classify_sinks_with_types(
        fb.language,
        callee_raw,
        recv_str,
        recv_type_opt.as_deref(),
        arg0_type_opt.as_deref(),
        &method,
        &arg_texts,
        &arg_const_strs,
    );
    if let Some(spec) = flat_sink_specs.first().copied() {
        // Precision override 1b: Swift `Data(contentsOf: url)` / `String(contentsOf: url)` where
        // `url` derives from `URL(string: tainted)` (NOT `URL(fileURLWithPath: ...)`) -> SSRF (rule 5)!
        let spec = if lang == FlatLang::Swift
            && spec.rule_id == 4
            && matches!(method.as_str(), "Data" | "String")
            && arg_texts
                .first()
                .is_some_and(|a| a.trim_start().starts_with("contentsOf:"))
            && arg_vars
                .first()
                .is_some_and(|a0| fb.url_derived_vars.contains(a0))
        {
            catalog::SinkSpec {
                rule_id: 5,
                name: "Server-Side Request Forgery (SSRF)",
                cwe: "CWE-918",
                hazard_mask: HAZ_SSRF,
                secondary_lang: None,
                primary_arg: Some(0),
            }
        } else {
            spec
        };

        if let Some(dst) =
            effects::try_apply_sink_typestate_override(fb, spec.rule_id, &flat_effect_call)
        {
            return dst;
        }

        // Precision override 3: Swift `Process()` with known non-shell `executableURL`
        if spec.rule_id == 2
            && lang == FlatLang::Swift
            && matches!(method.as_str(), "run" | "launch")
            && let Some(rv) = resolved_recv_var
            && let Some(bin) = fb.var_exec_bin.get(&rv)
            && !catalog::is_shell_binary(bin)
        {
            return fb.emit_unknown_clean(span);
        }

        // Precision override 4: Kotlin `Runtime.getRuntime().exec(arrayOf(...))` / `ProcessBuilder(...)`
        // with non-shell first element (still checking `arg 1` `envp` on `Runtime.exec`, ignoring `workingDir`).
        let is_flat_runtime_exec = spec.rule_id == 2
            && method == "exec"
            && (recv_str
                .unwrap_or("")
                .to_ascii_lowercase()
                .contains("runtime")
                || recv_type_opt
                    .as_deref()
                    .unwrap_or("")
                    .to_ascii_lowercase()
                    .contains("runtime"));
        if spec.rule_id == 2
            && matches!(method.as_str(), "ProcessBuilder" | "command")
            && let Some(&a0) = arg_vars.first()
            && is_safe_non_shell_argv(fb, a0)
        {
            return fb.emit_unknown_clean(span);
        }
        if is_flat_runtime_exec {
            if let Some(&a0) = arg_vars.first()
                && !is_safe_non_shell_argv(fb, a0)
            {
                emit_sink_inst(
                    fb,
                    spec.rule_id,
                    spec.hazard_mask,
                    spec.secondary_lang,
                    a0,
                    span,
                );
            }
            if let Some(&a1) = arg_vars.get(1)
                && arg_texts.get(1).is_none_or(|t| t.trim() != "null")
            {
                emit_sink_inst(
                    fb,
                    spec.rule_id,
                    spec.hazard_mask,
                    spec.secondary_lang,
                    a1,
                    span,
                );
            }
            return fb.emit_unknown_clean(span);
        }

        // Precision override 5: Suppress eager `OP_SINK` on Kotlin `File(base, user)` / `Paths.get(base, user)`
        // when immediately chained with `.canonicalFile` / `.canonicalPath` / `.normalize()` / `.toRealPath()`.
        let suppress_path_ctor_sink = spec.rule_id == 4
            && fb.suppress_eager_path_ctor_sink
            && catalog::canonical_path_factory_callee(&callee_lower).is_some();

        if suppress_path_ctor_sink {
            // Skip eager sink emission; propagate taint + `derived_from` below!
        } else if let Some(pidx) = spec.primary_arg {
            if let Some(&v) = arg_vars.get(pidx) {
                emit_sink_inst(
                    fb,
                    spec.rule_id,
                    spec.hazard_mask,
                    spec.secondary_lang,
                    v,
                    span,
                );
            } else if arg_vars.is_empty()
                && let Some(rv) = resolved_recv_var
            {
                emit_sink_inst(
                    fb,
                    spec.rule_id,
                    spec.hazard_mask,
                    spec.secondary_lang,
                    rv,
                    span,
                );
            }
        } else if !arg_vars.is_empty() {
            for &v in &arg_vars {
                emit_sink_inst(
                    fb,
                    spec.rule_id,
                    spec.hazard_mask,
                    spec.secondary_lang,
                    v,
                    span,
                );
            }
        } else if let Some(rv) = resolved_recv_var {
            // 0-arg receiver sink (`proc.run()`, `proc.launch()`, `url.openConnection()`)
            emit_sink_inst(
                fb,
                spec.rule_id,
                spec.hazard_mask,
                spec.secondary_lang,
                rv,
                span,
            );
        }

        for extra_spec in flat_sink_specs.iter().skip(1) {
            if let Some(pidx) = extra_spec.primary_arg {
                if let Some(&v) = arg_vars.get(pidx) {
                    emit_sink_inst(
                        fb,
                        extra_spec.rule_id,
                        extra_spec.hazard_mask,
                        extra_spec.secondary_lang,
                        v,
                        span,
                    );
                }
            } else {
                for &v in &arg_vars {
                    emit_sink_inst(
                        fb,
                        extra_spec.rule_id,
                        extra_spec.hazard_mask,
                        extra_spec.secondary_lang,
                        v,
                        span,
                    );
                }
            }
        }

        if catalog::is_value_returning_sink(&callee_lower, &method_lower) {
            let static_path_factory =
                static_path_factory_kind(&callee_lower, recv_str, fb.language);
            let mut acc_opt = if static_path_factory.is_some() {
                None
            } else {
                recv_expr_var
            };
            for &av in &arg_vars {
                acc_opt = Some(match acc_opt {
                    None => av,
                    Some(prev) => {
                        let tmp = fb.alloc_tmp();
                        fb.emit(
                            MapleInst {
                                op: OP_MERGE,
                                aux: 0,
                                dst: tmp,
                                src1: prev,
                                src2: av,
                                imm: 0,
                            },
                            span,
                        );
                        fb.emit_merge_metadata(tmp, prev, av);
                        tmp
                    }
                });
            }
            if let Some(acc) = acc_opt {
                if let Some(pf) = static_path_factory {
                    fb.path_vars.insert(acc);
                    let all_clean_const = !arg_vars.is_empty()
                        && arg_vars.iter().enumerate().all(|(idx, &av)| {
                            arg_const_strs.get(idx).and_then(|o| o.as_ref()).is_some()
                                && fb.var_source_mask.get(&av).copied().unwrap_or(0) == 0
                                && !fb.var_param_origin.contains_key(&av)
                        });
                    if all_clean_const
                        && let Some(joined) = join_const_path_segments(&arg_const_strs)
                    {
                        fb.var_const_str.insert(acc, joined);
                    } else if arg_vars.len() >= 2
                        && fb.trusted_non_root_dir_vars.contains(&arg_vars[0])
                        && fb.var_source_mask.get(&arg_vars[0]).copied().unwrap_or(0) == 0
                        && !fb.var_param_origin.contains_key(&arg_vars[0])
                        && arg_vars[1..].iter().enumerate().all(|(rel, &av)| {
                            fb.var_source_mask.get(&av).copied().unwrap_or(0) == 0
                                && !fb.var_param_origin.contains_key(&av)
                                && arg_const_strs
                                    .get(rel + 1)
                                    .and_then(|o| o.as_deref())
                                    .is_some_and(|s| {
                                        is_non_root_path_bytes(&charset::unescape_literal_bytes(s))
                                    })
                        })
                    {
                        fb.trusted_non_root_dir_vars.insert(acc);
                    }
                    let factory_ty = match pf {
                        "paths.get" | "path.of" | "path" => "Path",
                        "file" => "File",
                        _ => "Path",
                    };
                    fb.var_resolved_type.insert(acc, factory_ty.to_string());
                    if let Some(&target_arg) = arg_vars
                        .iter()
                        .rev()
                        .find(|av| !fb.var_const_str.contains_key(av))
                        .or_else(|| arg_vars.first())
                    {
                        fb.record_derived_from(acc, target_arg);
                    }
                }
                return acc;
            }
        }
        return fb.emit_unknown_clean(span);
    }

    // Ruby hash `.fetch(:key[, default])` (with optional default arg & dynamic-key container fallback)
    if lang == FlatLang::Ruby
        && method_lower == "fetch"
        && let Some(rv) = resolved_recv_var
        && !arg_vars.is_empty()
    {
        let dst = fb.alloc_tmp();
        let static_key = arg_const_strs.first().and_then(|o| o.clone()).or_else(|| {
            arg_texts
                .first()
                .and_then(|t| extract_ruby_static_key_from_text(t))
        });
        if let Some(sk) = static_key {
            fb.emit(
                MapleInst {
                    op: OP_LOAD_KEY,
                    aux: 1,
                    dst,
                    src1: rv,
                    src2: 0,
                    imm: fnv1a_56(sk.as_bytes()),
                },
                span,
            );
        } else {
            fb.emit(
                MapleInst {
                    op: OP_LOAD_KEY,
                    aux: 0,
                    dst,
                    src1: rv,
                    src2: arg_vars[0],
                    imm: 0,
                },
                span,
            );
        }
        if let Some(&def_v) = arg_vars.get(1) {
            let merged = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_MERGE,
                    aux: 0,
                    dst: merged,
                    src1: dst,
                    src2: def_v,
                    imm: 0,
                },
                span,
            );
            fb.emit_merge_metadata(merged, dst, def_v);
            return merged;
        }
        return dst;
    }

    // Pure taint-preserving transformers & reversible de-sanitizing decoders in Kotlin/Swift/Ruby.
    // SOUNDNESS: Decoders (`Array#pack`, `Base64.decode64`, `CGI.unescape`, etc.) can synthesize
    // arbitrary breakout bytes from restricted-alphabet inputs (e.g. `[hex_validated].pack("H*")`),
    // so they MUST NEVER inherit narrowed charsets or cleared hazards from their input!
    let is_flat_desan_decoder = catalog::is_desanitizing_decoder(&callee_lower, &method_lower)
        || (method_lower == "decode"
            && recv_type_opt
                .as_deref()
                .is_some_and(|t| t.to_ascii_lowercase().contains("base64")));
    if is_flat_desan_decoder {
        let payload_var = if method_lower == "pack" && resolved_recv_var.is_some() {
            resolved_recv_var
        } else {
            arg_vars.first().copied().or(resolved_recv_var)
        };
        if let Some(av) = payload_var {
            let pre_encode_opt = fb.encoded_vars.get(&av).copied().or_else(|| {
                fb.var_list_items
                    .get(&av)
                    .and_then(|items| items.iter().find_map(|iv| fb.encoded_vars.get(iv).copied()))
            });
            if let Some(pre_encode_var) = pre_encode_opt {
                let dst = fb.alloc_tmp();
                fb.emit(
                    MapleInst {
                        op: OP_COPY,
                        aux: 0,
                        dst,
                        src1: pre_encode_var,
                        src2: 0,
                        imm: 0,
                    },
                    span,
                );
                fb.emit_copy_metadata(dst, pre_encode_var);
                return dst;
            }
            // If input (or a list element in `[x].pack("H*")`) originates from an attacker source
            // or parameter (even if previously narrowed by a hex/base64 regex guard!), decoding
            // widens the surviving alphabet back to `MapleCharSet128::ALL` and `ALL_INJECTION_HAZ`!
            let mut src_bits =
                fb.var_source_mask.get(&av).copied().unwrap_or(0) & maple_abi::ALL_SOURCE_BITS;
            let mut param_bits = fb
                .var_param_origin
                .get(&av)
                .map(|&p| param_tag_bit(p))
                .unwrap_or(0);
            if let Some(items) = fb.var_list_items.get(&av) {
                for &iv in items {
                    src_bits |= fb.var_source_mask.get(&iv).copied().unwrap_or(0)
                        & maple_abi::ALL_SOURCE_BITS;
                    if let Some(&p) = fb.var_param_origin.get(&iv) {
                        param_bits |= param_tag_bit(p);
                    }
                }
            }
            if src_bits != 0 || param_bits != 0 {
                let restored_mask = src_bits | param_bits | ALL_INJECTION_HAZ;
                let dst = fb.alloc_tmp();
                fb.emit(
                    MapleInst {
                        op: OP_SOURCE,
                        aux: 0,
                        dst,
                        src1: 0,
                        src2: 0,
                        imm: restored_mask,
                    },
                    span,
                );
                if src_bits != 0 {
                    fb.var_source_mask.insert(dst, src_bits | ALL_INJECTION_HAZ);
                }
                if let Some(&p) = fb.var_param_origin.get(&av) {
                    fb.var_param_origin.insert(dst, p);
                }
                return dst;
            }
        }
    }
    if is_flat_desan_decoder
        || catalog::is_taint_preserving_transformer(&callee_lower, &method_lower)
    {
        let mut res = lower_taint_preserving_transformer(
            fb,
            &method_lower,
            recv_str,
            recv_expr_var,
            &arg_vars,
            &arg_const_strs,
            span,
        );
        if method_lower == "resolve" {
            fb.path_vars.insert(res);
            let recv_is_path = resolved_recv_var.is_some_and(|rv| {
                fb.var_resolved_type
                    .get(&rv)
                    .is_some_and(|t| t.eq_ignore_ascii_case("Path"))
            }) || recv_type_opt
                .as_deref()
                .is_some_and(|t| t.eq_ignore_ascii_case("Path"));
            if recv_is_path {
                fb.var_resolved_type.insert(res, "Path".to_string());
            }
            if arg_vars.is_empty() {
                fb.canonicalized_path_vars.insert(res);
            } else if let Some(rv) = resolved_recv_var
                && fb.var_source_mask.get(&rv).copied().unwrap_or(0) == 0
                && !fb.var_param_origin.contains_key(&rv)
                && arg_vars.len() == 1
                && fb.var_source_mask.get(&arg_vars[0]).copied().unwrap_or(0) == 0
                && !fb.var_param_origin.contains_key(&arg_vars[0])
                && let Some(seg) = arg_const_strs.first().and_then(|o| o.as_deref())
                && is_non_root_path_bytes(&charset::unescape_literal_bytes(seg))
            {
                if let Some(base_cs) = fb.var_const_str.get(&rv).cloned()
                    && let Some(joined) =
                        join_const_path_segments(&[Some(base_cs), Some(seg.to_string())])
                {
                    fb.var_const_str.insert(res, joined);
                } else if fb.trusted_non_root_dir_vars.contains(&rv) {
                    fb.trusted_non_root_dir_vars.insert(res);
                }
            }
            if let Some(&a0) = arg_vars.last()
                && !fb.var_const_str.contains_key(&a0)
            {
                fb.record_derived_from(res, a0);
            } else if let Some(rv) = resolved_recv_var {
                fb.record_derived_from(res, rv);
            }
        }
        if let Some(cs) =
            charset::charset_for_builtin_sanitizer_for_lang(&callee_lower, fb.language)
        {
            let pre_encode = fb.encoded_vars.get(&res).copied().unwrap_or(res);
            let mask_idx = fb.intern_charset_mask(cs);
            let narrowed = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_CHARSET_INTERSECT,
                    aux: 0,
                    dst: narrowed,
                    src1: res,
                    src2: 0,
                    imm: mask_idx,
                },
                span,
            );
            fb.emit_copy_metadata(narrowed, res);
            fb.encoded_vars.insert(narrowed, pre_encode);
            res = narrowed;
        }
        return res;
    }

    if catalog::is_safe_xml_or_deser_call(fb.language, &callee_lower, &arg_texts) {
        let dst = fb.emit_unknown_clean(span);
        fb.emit(
            MapleInst {
                op: OP_TYPESTATE,
                aux: TS_OP_SET,
                dst,
                src1: 0,
                src2: 0,
                imm: TS_DESER_SAFE,
            },
            span,
        );
        fb.set_must_safe(dst, effects::TS_FLAG_DESER_HARDENED);
        return dst;
    }
    if catalog::is_safe_non_sink_call(fb.language, &callee_lower, &method, &arg_texts) {
        return fb.emit_unknown_clean(span);
    }

    // Flat lowerer direct lifted-lambda calls (`f(x)`, `f.call(x)`, `f.invoke(x)`) and escape sites!
    let mut flat_callee_raw = callee_raw.to_string();
    let mut flat_recv_opt = recv_opt.clone();
    let mut flat_method = method;
    if matches!(flat_method.as_str(), "call" | "invoke" | "apply") {
        if let Some(rv) = recv_expr_var
            && let Some(lname) = fb.tmp_lambda_fn.get(&rv).cloned()
        {
            flat_callee_raw = lname.clone();
            flat_recv_opt = None;
            flat_method = lname;
        } else if let Some(ref r) = flat_recv_opt {
            let norm = normalize_var_name(fb.language, r);
            if let Some(lname) = fb.var_lambda_fn.get(&norm).cloned() {
                flat_callee_raw = lname.clone();
                flat_recv_opt = None;
                flat_method = lname;
            }
        }
    } else if flat_recv_opt.is_none() {
        let norm = normalize_var_name(fb.language, &flat_callee_raw);
        if let Some(lname) = fb.var_lambda_fn.get(&norm).cloned() {
            flat_callee_raw = lname.clone();
            flat_method = lname;
        }
    }
    let flat_lifted_info = fb.lifted_lambdas.get(&flat_callee_raw).cloned();
    let flat_eff_args: Vec<u16> = if let Some(info) = flat_lifted_info {
        build_lifted_call_args(fb, &arg_vars, &info, span)
    } else {
        for (idx, &av) in arg_vars.iter().enumerate() {
            let esc_lname = fb.tmp_lambda_fn.get(&av).cloned().or_else(|| {
                arg_texts.get(idx).and_then(|t| {
                    let tn = normalize_var_name(fb.language, t.trim());
                    fb.var_lambda_fn.get(&tn).cloned()
                })
            });
            if let Some(lname) = esc_lname {
                let _ = emit_lifted_lambda_escape_call(fb, &lname, span);
            }
        }
        arg_vars.clone()
    };

    let recv_var = recv_expr_var.or_else(|| {
        flat_recv_opt
            .as_deref()
            .and_then(|r| is_simple_ident(r).then(|| fb.get_or_alloc_var(r)))
    });
    let mut arg_param_map = [MAPLE_ARG_NONE; MAPLE_MAX_PARAMS];
    let mut arg_sanitize_mask = 0u64;
    let capped = flat_eff_args.len().min(MAPLE_MAX_PARAMS);
    for (idx, &av) in flat_eff_args.iter().take(capped).enumerate() {
        fb.emit(
            MapleInst {
                op: OP_ARG,
                aux: idx as u8,
                dst: 0,
                src1: av,
                src2: 0,
                imm: 0,
            },
            span,
        );
        if let Some(&p) = fb.var_param_origin.get(&av) {
            arg_param_map[idx] = p;
        }
        if let Some(&sm) = fb.var_sanitize_mask.get(&av) {
            arg_sanitize_mask |= sm;
        }
    }
    let ret_var = fb.alloc_tmp();
    let (blk, local_off) = fb.emit(
        MapleInst {
            op: OP_CALL_SUMMARY,
            aux: capped as u8,
            dst: ret_var,
            src1: recv_var.unwrap_or(u16::MAX),
            src2: 0,
            imm: u32::MAX as u64,
        },
        span,
    );
    let cs_idx = fb.call_sites.len();
    let is_ctor_call = (flat_recv_opt.is_none()
        && lang != FlatLang::Ruby
        && flat_method
            .chars()
            .next()
            .is_some_and(|c| c.is_ascii_uppercase()))
        || (lang == FlatLang::Swift && flat_method == "init")
        || (flat_method == "new"
            && flat_recv_opt
                .as_deref()
                .is_some_and(|r| r.chars().next().is_some_and(|c| c.is_ascii_uppercase())));
    let callee_raw = flat_callee_raw.as_str();
    let recv_opt = flat_recv_opt;
    let method = flat_method;
    if is_ctor_call {
        let ctor_ty = if matches!(method.as_str(), "new" | "init") {
            recv_opt.clone()
        } else {
            Some(method.clone())
        };
        if let Some(ty) = ctor_ty {
            fb.var_resolved_type.entry(ret_var).or_insert(ty);
        }
    }
    if is_ctor_call && !arg_vars.is_empty() {
        for (idx, &av) in arg_vars.iter().enumerate() {
            // For Ruby keyword args (`OpenStruct.new(payload: x)`, `Data.define(:payload).new(payload: x)`),
            // also emit key-sensitive `OP_STORE_KEY` so `.payload` reads `x`'s taint accurately!
            if lang == FlatLang::Ruby
                && let Some(atxt) = arg_texts.get(idx)
                && let Some((k_raw, _)) = atxt.split_once(':')
            {
                let kt = k_raw.trim();
                if is_simple_ident(kt) {
                    fb.emit(
                        MapleInst {
                            op: OP_STORE_KEY,
                            aux: 1,
                            dst: ret_var,
                            src1: 0,
                            src2: av,
                            imm: fnv1a_56(kt.as_bytes()),
                        },
                        span,
                    );
                }
            }
            fb.emit(
                MapleInst {
                    op: OP_MERGE,
                    aux: 0,
                    dst: ret_var,
                    src1: ret_var,
                    src2: av,
                    imm: 0,
                },
                span,
            );
            fb.emit_merge_metadata(ret_var, ret_var, av);
            if !fb.var_const_str.contains_key(&av) && !fb.var_const_int.contains_key(&av) {
                fb.record_derived_from(ret_var, av);
            }
        }
    }
    let mnet_role = if !is_ctor_call {
        apply_mnet_speculative_inference(
            fb,
            cs_idx,
            &method,
            recv_str,
            recv_type_opt.as_deref(),
            recv_var,
            &arg_vars,
            &arg_texts,
            &arg_const_strs,
            ret_var,
            span,
        )
    } else {
        None
    };
    let mnet_handled_ret = matches!(
        mnet_role,
        Some(
            mnet::InferredApiRole::Sanitize { .. }
                | mnet::InferredApiRole::GuardPredicate
                | mnet::InferredApiRole::SafeDeserXml
                | mnet::InferredApiRole::SourceHttp
                | mnet::InferredApiRole::SourceEnvFile
                | mnet::InferredApiRole::Propagator
        )
    );
    if !is_ctor_call
        && !mnet_handled_ret
        && !is_excluded_receiver_chain_method(&method, &method_lower)
        && let Some(rv) = recv_var
        && recv_str.is_none_or(|r| !is_static_namespace_receiver(r))
    {
        let (sblk, slocal) = fb.emit(
            MapleInst {
                op: OP_COPY,
                aux: 0,
                dst: ret_var,
                src1: rv,
                src2: 0,
                imm: 0,
            },
            span,
        );
        if let Some(&flags) = fb.var_str_flags.get(&rv) {
            fb.var_str_flags.insert(ret_var, flags);
        }
        fb.speculative_sink_locs.push((cs_idx, sblk, slocal));
    }
    let receiver_source_call = recv_var.and_then(|rv| fb.var_from_call.get(&rv).copied());
    fb.call_sites.push(PendingCallSite {
        inst_idx: 0,
        block_idx: blk as u16,
        callee_raw: callee_raw.to_string(),
        receiver_name: recv_opt,
        receiver_type: recv_type_opt,
        method_name: method,
        receiver_var: recv_var,
        arg_vars,
        arg_kw_names: Vec::new(),
        ret_var,
        arg_param_map,
        arg_sanitize_mask,
        ret_reaches_caller_ret: false,
        start_byte: span.0,
        end_byte: span.1,
        resolved_targets: Vec::new(),
        receiver_source_call,
        speculative_sink_insts: Vec::new(),
    });
    fb.call_locs.push((cs_idx, blk, local_off));
    fb.var_from_call.insert(ret_var, cs_idx);
    ret_var
}

fn find_flat_body(items: &[NodeRef<'_, '_>], start: usize) -> Option<usize> {
    let limit = (start + 32).min(items.len());
    for (off, item) in items[start..limit].iter().enumerate() {
        match item.kind() {
            "block" => return Some(start + off),
            ";" | "class" | "fun" | "func" | "import" => return None,
            _ => {}
        }
    }
    None
}

fn find_flat_expr_body_eq(items: &[NodeRef<'_, '_>], start: usize) -> Option<usize> {
    let limit = (start + 16).min(items.len());
    for (off, item) in items[start..limit].iter().enumerate() {
        let t = node_text(*item).trim();
        if t == "=" {
            return Some(start + off);
        }
        if matches!(
            item.kind(),
            "block" | ";" | "class" | "fun" | "func" | "import"
        ) {
            return None;
        }
    }
    None
}

fn extract_flat_colon_params(paren: NodeRef<'_, '_>, lang: FlatLang) -> Vec<(String, String)> {
    let inner = flat_block_inner(paren, lang);
    let mut out = Vec::new();
    let mut pending_ann = String::new();
    let mut idx = 0usize;
    while idx < inner.len() {
        let item = inner[idx];
        let t = node_text(item).trim();
        if t == "," {
            pending_ann.clear();
            idx += 1;
            continue;
        }
        // Collect Kotlin parameter annotations (`@RequestParam`, `@PathVariable`, `@RequestBody`, `@RequestHeader`)
        if t == "@" && idx + 1 < inner.len() && inner[idx + 1].kind() == "identifier" {
            let ann = node_text(inner[idx + 1]).trim();
            if !pending_ann.is_empty() {
                pending_ann.push(' ');
            }
            pending_ann.push('@');
            pending_ann.push_str(ann);
            if idx + 2 < inner.len() && inner[idx + 2].kind() == "parenthesized" {
                pending_ann.push_str(node_text(inner[idx + 2]).trim());
                idx += 3;
            } else {
                idx += 2;
            }
            continue;
        }
        if t.starts_with('@') {
            if !pending_ann.is_empty() {
                pending_ann.push(' ');
            }
            pending_ann.push_str(t);
            idx += 1;
            continue;
        }
        if item.kind() == "identifier"
            && idx + 1 < inner.len()
            && node_text(inner[idx + 1]).trim() == ":"
        {
            let pname = t.to_string();
            // Collect full type expression (including dotted qualified paths like `java.util.UUID` /
            // `Foundation.UUID`, nullable `?`, and generic `<...>`) up to `,` or `=`!
            let mut ty_end = idx + 2;
            let mut angle_depth = 0usize;
            let mut raw_ty = String::new();
            while ty_end < inner.len() {
                let tok = node_text(inner[ty_end]).trim();
                if angle_depth == 0 && matches!(tok, "," | "=") {
                    break;
                }
                if tok == "<" {
                    angle_depth += 1;
                } else if tok == ">" {
                    angle_depth = angle_depth.saturating_sub(1);
                }
                if !raw_ty.is_empty()
                    && !matches!(tok, "." | "?" | "!" | "<" | ">" | "[" | "]")
                    && !raw_ty.ends_with(['.', '<', '['])
                {
                    raw_ty.push(' ');
                }
                raw_ty.push_str(tok);
                ty_end += 1;
            }
            let ptype = if pending_ann.is_empty() {
                raw_ty
            } else {
                format!("{pending_ann} {raw_ty}")
            };
            pending_ann.clear();
            if !pname.is_empty() && !out.iter().any(|(n, _)| n == &pname) {
                out.push((pname, ptype));
            }
            idx = ty_end.max(idx + 3);
            continue;
        }
        idx += 1;
    }
    out
}

fn find_flat_stmt_end(items: &[NodeRef<'_, '_>], start: usize) -> usize {
    let start_pos = items[start].start_position().row;
    let mut j = start + 1;
    while j < items.len() {
        if node_text(items[j]).trim() == ";" {
            return j + 1;
        }
        if items[j].start_position().row != start_pos {
            return j;
        }
        j += 1;
    }
    j
}

fn split_flat_args<'a, 't, 'g>(items: &'a [NodeRef<'t, 'g>]) -> Vec<&'a [NodeRef<'t, 'g>]> {
    let mut out = Vec::new();
    let mut start = 0;
    for (idx, &it) in items.iter().enumerate() {
        if node_text(it).trim() == "," {
            if idx > start {
                out.push(&items[start..idx]);
            }
            start = idx + 1;
        }
    }
    if start < items.len() {
        out.push(&items[start..]);
    }
    out
}

/// Lowers a Ruby/Kotlin/Swift standalone closure expression using Hybrid Lambda Lifting.
fn lower_flat_lifted_closure(
    parent_fb: &mut FnBuilder<'_>,
    slice: &[NodeRef<'_, '_>],
    lang: FlatLang,
    span: (u32, u32),
) -> String {
    let idx = parent_fb.nested_functions.len();
    let lambda_name = format!("__lambda_{}_{idx}", parent_fb.name);
    let qualified_name = format!("{}.{lambda_name}", parent_fb.qualified_name);
    let blk = *slice.last().unwrap();
    let mut blk_inner = flat_block_inner(blk, lang);
    let mut params: Vec<(String, String)> = Vec::new();
    match lang {
        FlatLang::Ruby => {
            if let Some(pnode) = slice[..slice.len() - 1]
                .iter()
                .find(|n| n.kind() == "parenthesized")
            {
                for pn in flat_block_inner(*pnode, lang) {
                    if is_ident_node(pn) {
                        let pn_s = node_text(pn).trim().to_string();
                        if !params.iter().any(|(n, _)| n == &pn_s) {
                            params.push((pn_s, String::new()));
                        }
                    }
                }
            } else if slice.first().is_some_and(|n| node_text(*n).trim() == "->")
                && slice.len() >= 3
            {
                // Bare-param stabby lambda: `-> v { ... }` or `-> a, b { ... }`
                for &pn in &slice[1..slice.len() - 1] {
                    if is_ident_node(pn) {
                        let pn_s = node_text(pn).trim().to_string();
                        if !params.iter().any(|(n, _)| n == &pn_s) {
                            params.push((pn_s, String::new()));
                        }
                    }
                }
            }
            if blk_inner
                .first()
                .is_some_and(|n| node_text(*n).trim() == "|")
                && let Some(close_bar) = blk_inner
                    .iter()
                    .skip(1)
                    .take(12)
                    .position(|n| node_text(*n).trim() == "|")
            {
                for &p in &blk_inner[1..=close_bar] {
                    if is_ident_node(p) {
                        let pn_s = node_text(p).trim().to_string();
                        if !params.iter().any(|(n, _)| n == &pn_s) {
                            params.push((pn_s, String::new()));
                        }
                    }
                }
                blk_inner = blk_inner[close_bar + 2..].to_vec();
            }
        }
        FlatLang::Kotlin => {
            if let Some(arrow_pos) = blk_inner
                .iter()
                .take(16)
                .position(|n| node_text(*n).trim() == "->")
            {
                for &p in &blk_inner[..arrow_pos] {
                    if is_ident_node(p) {
                        let pn_s = node_text(p).trim().to_string();
                        if !params.iter().any(|(n, _)| n == &pn_s) {
                            params.push((pn_s, String::new()));
                        }
                    }
                }
                blk_inner = blk_inner[arrow_pos + 1..].to_vec();
            }
        }
        FlatLang::Swift => {
            if let Some(in_pos) = blk_inner
                .iter()
                .take(16)
                .position(|n| node_text(*n).trim() == "in")
            {
                for &p in &blk_inner[..in_pos] {
                    if p.kind() == "parenthesized" {
                        for (pn, pt) in extract_flat_colon_params(p, lang) {
                            if !params.iter().any(|(n, _)| n == &pn) {
                                params.push((pn, pt));
                            }
                        }
                    } else if is_ident_node(p) {
                        let pn_s = node_text(p).trim().to_string();
                        if !params.iter().any(|(n, _)| n == &pn_s) {
                            params.push((pn_s, String::new()));
                        }
                    }
                }
                blk_inner = blk_inner[in_pos + 1..].to_vec();
            }
        }
    }

    let param_set: HashSet<String> = params
        .iter()
        .map(|(p, _)| normalize_var_name(parent_fb.language, p))
        .collect();
    let mut captured_names: Vec<String> = Vec::new();
    for &n in &blk_inner {
        for id in collect_identifiers_vec(n) {
            let norm = normalize_var_name(parent_fb.language, &id);
            if !param_set.contains(&norm)
                && parent_fb.var_ids.contains_key(&norm)
                && !captured_names.contains(&norm)
            {
                captured_names.push(norm);
            }
        }
    }

    let mut child_fb = FnBuilder::new(
        "",
        parent_fb.language,
        parent_fb.file_id,
        lambda_name.clone(),
        qualified_name,
        parent_fb.class_name.clone(),
        span,
        false,
        Vec::new(),
        parent_fb.file_ctx,
    );
    child_fb.is_non_public = true;
    child_fb.var_types = parent_fb.var_types.clone();
    for (k, v) in &parent_fb.var_lambda_fn {
        if !param_set.contains(k) {
            child_fb.var_lambda_fn.insert(k.clone(), v.clone());
        }
    }
    child_fb.module_allowlists = parent_fb.collect_named_allowlists();
    child_fb.module_regexes = parent_fb.collect_named_regexes();
    child_fb.seed_params(&params, false);
    if !captured_names.is_empty() {
        seed_lifted_captures(&mut child_fb, params.len(), &captured_names, span);
        parent_fb.lifted_lambdas.insert(
            lambda_name.clone(),
            LiftedLambdaInfo {
                callee_name: lambda_name.clone(),
                explicit_params: params.len(),
                captured_names,
                escaped: false,
                mutated_after_escape: false,
            },
        );
    }
    lower_flat_stmts(&mut child_fb, &blk_inner, lang, 0);
    if !child_fb.is_cur_terminated() && !blk_inner.is_empty() {
        let last_stmt_start = blk_inner
            .iter()
            .rposition(|n| node_text(*n).trim() == ";")
            .map(|p| p + 1)
            .unwrap_or(0);
        if last_stmt_start < blk_inner.len() {
            let tail = &blk_inner[last_stmt_start..];
            if !tail.iter().any(|n| node_text(*n).trim() == "=") {
                let rv = lower_flat_expr(&mut child_fb, tail, lang, span, 0);
                emit_return_inst(&mut child_fb, rv, span);
            }
        }
    }
    let (func, nested, direct) = child_fb.finish(0);
    parent_fb.direct_findings.extend(direct);
    parent_fb.nested_functions.push(func);
    parent_fb.nested_functions.extend(nested);
    lambda_name
}
