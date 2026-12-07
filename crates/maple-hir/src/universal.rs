//! Single Universal Cross-Language Ironoak CST -> HIR Lowering Engine.
//!
//! Pure compiler frontend covering all 11 CST-parsed languages (12 modes:
//! Python, JS, TS, Java, C#, PHP, PHP-only, Go, Rust, C, C++, Bash) through
//! one structural engine driven by [`crate::roles::SyntaxRole`]. Zero security,
//! taint, sink, sanitizer, or library logic lives in this crate.

use ironoak::{NodeRef, Tree};

use crate::ir::{
    AssignOp, BinOp, HirArg, HirCatch, HirClass, HirExpr, HirField, HirFile, HirFn, HirImport,
    HirLiteral, HirParam, HirStmt, HirSwitchArm, HirTarget, HirTemplatePart, Span, UnaryOp,
};
use crate::roles::{SyntaxRole, classify_role, in_words};
use crate::unescape::{parse_regex_literal, unescape_string};

pub(crate) const MAX_DEPTH: usize = 128;
type N<'t, 'g> = NodeRef<'t, 'g>;

const PHP_SG: &str = "$_GET $_POST $_REQUEST $_COOKIE $_SERVER $_FILES $_ENV $_SESSION $GLOBALS";
const MODS: &str = "async export public private protected static const final readonly abstract override virtual sealed extern unsafe pub inline default partial volatile synchronized";
const TRIVIA: &str = "NEWLINE INDENT DEDENT newline_semicolon optional_asi statement_end member_end preprocessor_newline php_tag_whitespace php_open_tag php_close_tag optional_close_tag empty_statement";
const BASH_TRIVIA: &str = "linebreak spacing optional_spacing horizontal_space newline separator";
const SKIP_SCOPE_K: &str =
    "package_clause package_declaration module_declaration preproc_pragma access_specifier";
const STMT_WRAP: &str = "statement matched_statement closed_statement open_statement simple_statement statement_node non_if_statement non_control_statement jump_statement control_statement control_matched_statement unmatched_statement matched_if_statement short_echo_statement";
const EXPR_STMT: &str = "expression_statement statement_expression top_level_expression_statement coroutine_expression_statement stmt_star_exprs starred_expressions expression top_expression bare_match_expression";
const STMT_KW: &str = "if for foreach while do try switch match return throw raise break continue import from echo assert del pass defer go using with yield lock fixed global nonlocal print exec <?=";
const FN_SIG_FLAT: &str = "function_tail fn_sig_tail fn_method_tail scoped_function_definition function_header function_declarator parenthesized_function_declarator parenthesized_definition_header parenthesized_function_header old_style_function_header";
const FN_SKIP_KW: &str = "def fn func function void async static public private protected final override virtual inline const extern pub get set";
const PARAM_LIST_FLAT: &str = "parameters parameter_list parameter_items runtime_parameter_list parameter_declaration_list positional_parameter_suffix variadic_parameter_suffix keyword_only_parameter_suffix post_slash_parameter_suffix trailing_parameter_list trailing_runtime_parameter_list opt_params opt_primary_params closure_parameters lambda_parameters typed_arrow_parameters";
const PARAM_FLAT: &str = "parameter_core parameter_ref_variable parameter_variable named_parameter_declarator declarator pattern binding_pattern parameter_ending optional_initializer optional_type";
const PARAM_TY_K: &str =
    "non_bracket_type non_tuple_type non_tuple_base_type unqualified_parameter_type type_atom";
const ID_K: &str = "name ident stmt_ident ident_name declarator_name variable_name identifier_name contextual_identifier identifier identifier_token member_name path";
const CLS_BODY_K: &str = "class_body class_members class_members_body type_body field_declaration_list field_declarations fields trait_members suite strict_suite block struct_type interface_type enum_body";
const CLS_BASE_K: &str = "class_extends class_expression_extends opt_extends_ty opt_extends_list opt_implements implements_list base_list optional_base_class_clause base_class_clause";
const CLS_SKIP_KW: &str = "class struct interface record enum trait union type public private protected abstract final sealed partial static export default pub";
const VAR_FLAT: &str = "variable_declarators var_decls init_declarator_list field_declarator_list constant_specs variable_specs const_declaration_list property_declarations static_variables using_declarators";
const DECL_FLAT: &str =
    "optional_initializer var_init initializer_value local_initializer optional_type";
const BIND_K: &str =
    "binding_pattern object_binding_pattern array_binding_pattern let_pattern pattern";
const DESTR_K: &str = "object_binding_pattern array_binding_pattern tuple_pattern noncandidate_object_binding_pattern noncandidate_array_binding_pattern";
const FOR_FLAT: &str = "for_header for_intro for_after_space for_initializer opt_for_init opt_for_update for_update foreach_head for_expression_list condition_top";
const TRY_FLAT: &str = "catches catch_clauses except_clauses catch_handler_list with_items paren_with_items try_resources resources";
const ARG_FLAT: &str = "arguments argument_list argument_items arguments_inner trailing_argument_list new_args new_arg_items macro_argument_list";
const LIST_FLAT: &str = "array_elements array_element_tail array_entries array_entry array_init_vals coll_items coll_item tuple_expression_elements tuple_expression_tail tuple_element tuple_items tuple_suffix items list_item set_items initializer_items initializer_item initializer_value_list literal_elements literal_element candidate_array_elements candidate_array_tail noncandidate_array_elements";
const COMP_K: &str =
    "comprehension_clause list_comprehension_clause comprehension_tail list_comprehension_tail";
const MAP_FLAT: &str = "object_properties object_property_tail candidate_object_properties candidate_object_property_tail noncandidate_object_properties dict_items array_entries struct_expression_fields struct_expression_field_list literal_elements literal_value";
const MAP_ENTRY_K: &str = "object_property nonshorthand_property dict_entry array_entry struct_expression_field literal_element pair initializer_pair";
const TPL_TEXT_K: &str = "fstring_double_text fstring_single_text fstring_triple_double_text fstring_triple_single_text template_text";
const PHP_TPL_SKIP: &str = "double_quote_open double_quote_close nowdoc_open heredoc_delimiter heredoc_close double_string_interp_start punct_}";
const SHELL_CMD_FLAT: &str = "simple_command command_prefixes command_prefix command_suffixes command_after_space command_suffix";
const SHELL_WORD_FLAT: &str =
    "word word_first word_parts word_part test_word test_word_parts test_operand";
const UNWRAP_EXCL: &str = "tuple_expression parameter_list parameters arguments argument_list";
const CTOR_K: &str =
    "constructor_declaration constructor_definition qualified_constructor_definition";
const ANN_K: &str = "decorator annotation attribute outer_attribute inner_attribute";
const IF_PFX_K: &str = "condition_simple_statement optional_condition_simple_statement if_prefix";
const NEW_INIT_K: &str =
    "struct_expression_fields literal_value array_initializer initializer_list";

/// Lightweight lowering context shared by `universal` and `flat` frontends.
#[derive(Copy, Clone)]
pub(crate) struct Ctx<'a> {
    pub lang: &'static str,
    pub src: &'a str,
    d: usize,
}

impl<'a> Ctx<'a> {
    pub fn new(lang: &'static str, src: &'a str) -> Self {
        Self { lang, src, d: 0 }
    }
    fn dn(self) -> Self {
        Self {
            d: self.d + 1,
            ..self
        }
    }
    pub fn text(self, n: N<'_, '_>) -> &'a str {
        let r = n.byte_range();
        self.src.get(r.start..r.end).unwrap_or("")
    }
    pub fn trim(self, n: N<'_, '_>) -> &'a str {
        self.text(n).trim()
    }
    pub fn span(self, n: N<'_, '_>) -> Span {
        let r = n.byte_range();
        Span::new(r.start as u32, r.end as u32)
    }
    pub fn role(self, n: N<'_, '_>) -> SyntaxRole {
        classify_role(self.lang, n.kind())
    }
    pub fn kids<'t, 'g>(self, n: N<'t, 'g>) -> Vec<N<'t, 'g>> {
        n.children().collect()
    }
    pub fn ne<'t, 'g>(self, n: N<'t, 'g>) -> Vec<N<'t, 'g>> {
        let mut out = Vec::new();
        for c in n.children() {
            if !is_trivia(self.lang, c.kind()) && !self.trim(c).is_empty() {
                out.push(c);
            }
        }
        out
    }
    pub fn child<'t, 'g>(self, n: N<'t, 'g>, k: &str) -> Option<N<'t, 'g>> {
        n.children().find(|c| c.kind() == k)
    }
    pub fn lit_or_id(self, n: N<'_, '_>) -> HirExpr {
        lit_or_id(self.lang, self.trim(n), self.span(n))
    }
    fn is_php(self) -> bool {
        matches!(self.lang, "php" | "php_only")
    }
    fn first_not<'t, 'g>(self, n: N<'t, 'g>, skip: &str) -> Option<N<'t, 'g>> {
        self.ne(n)
            .into_iter()
            .find(|c| !in_words(skip, self.trim(*c)))
    }
    fn pos(self, ks: &[N<'_, '_>], tok: &str) -> Option<usize> {
        ks.iter().position(|x| self.trim(*x) == tok)
    }
    fn pos_w(self, ks: &[N<'_, '_>], toks: &str) -> Option<usize> {
        ks.iter().position(|x| in_words(toks, self.trim(*x)))
    }
    fn unwrap<'t, 'g>(self, mut n: N<'t, 'g>) -> N<'t, 'g> {
        use SyntaxRole::*;
        for _ in 0..96 {
            let r = self.role(n);
            if !matches!(
                r,
                Transparent | Assign | Binary | Unary | Ternary | Postfix | Cast
            ) {
                break;
            }
            let k = self.ne(n);
            let single = k.len() == 1 && !matches!(n.kind(), "variable_name" | "identifier");
            let semi = k.len() == 2 && self.trim(k[1]) == ";" && r == Transparent;
            let paren = k.len() == 3
                && self.trim(k[0]) == "("
                && self.trim(k[2]) == ")"
                && !in_words(UNWRAP_EXCL, n.kind());
            if single || semi {
                n = k[0];
            } else if paren {
                n = k[1];
            } else {
                break;
            }
        }
        n
    }
    fn flat<'t, 'g>(self, nodes: Vec<N<'t, 'g>>, w: &str) -> Vec<N<'t, 'g>> {
        let (mut out, mut st) = (Vec::new(), rev(nodes));
        while let Some(c) = st.pop() {
            if in_words(w, c.kind()) {
                st.extend(rev(self.ne(c)));
            } else {
                out.push(c);
            }
        }
        out
    }
    fn child_stmts(self, n: N<'_, '_>, skip: &str) -> Vec<HirStmt> {
        let mut out = Vec::new();
        for s in self.ne(n) {
            if !in_words(skip, self.trim(s)) {
                out.extend(stmt(self, s));
            }
        }
        out
    }
}

fn is_trivia(lang: &str, k: &str) -> bool {
    in_words(TRIVIA, k) || (lang == "bash" && in_words(BASH_TRIVIA, k))
}

/// Lowers any of the 11 Ironoak CST languages into [`HirFile`].
pub fn lower(language: &'static str, tree: &Tree<'_>, source: &str) -> HirFile {
    let mut file = HirFile::new(language);
    walk_scope(
        Ctx::new(language, source),
        tree.root(),
        &mut Scope::Top(&mut file),
    );
    file
}

/// Minimal fallback lowering for non-code grammars (e.g., JSON).
pub fn fallback_lower(language: &'static str, tree: &Tree<'_>, source: &str) -> HirFile {
    let (mut file, cx) = (HirFile::new(language), Ctx::new(language, source));
    let t = cx.trim(tree.root());
    if !t.is_empty() {
        file.top_stmts
            .push(expr_stmt(raw_e(t, cx.span(tree.root()))));
    }
    file
}

// =============================================================================
// 1. Unified Scope Walker & Statement Dispatcher
// =============================================================================

enum Scope<'a> {
    Top(&'a mut HirFile),
    Class(&'a str, &'a mut Vec<HirField>, &'a mut Vec<HirFn>),
    Block(&'a mut Vec<HirStmt>),
}

fn walk_scope(cx: Ctx<'_>, root: N<'_, '_>, sc: &mut Scope<'_>) {
    if cx.d >= MAX_DEPTH {
        return;
    }
    let c = cx.dn();
    let (mut work, mut anns, mut mods) = (rev(cx.ne(root)), Vec::new(), Vec::new());
    while let Some(n) = work.pop() {
        let (k, t, r) = (n.kind(), cx.trim(n), cx.role(n));
        if t.is_empty()
            || is_trivia(cx.lang, k)
            || in_words("; { } : do done then fi struct", t)
            || in_words(SKIP_SCOPE_K, k)
        {
            continue;
        }
        if in_words(MODS, t) && n.children().next().is_none() {
            mods.push(t.into());
            continue;
        }
        if r == SyntaxRole::Decorator {
            anns_mods(cx, n, &mut anns, &mut mods);
            continue;
        }
        if in_words("namespace_declaration namespace_definition module_item", k) {
            work.extend(rev(cx.ne(n)));
            anns.clear();
            mods.clear();
            continue;
        }
        if let Scope::Class(cls, flds, meths) = sc
            && cls_mem(c, n, cls, flds, meths, &mut anns, &mut mods)
        {
            continue;
        }
        let descend = (r == SyntaxRole::ShellPipeline && !has_direct_pipe(cx, n))
            || (r == SyntaxRole::Binary && cx.ne(n).len() == 1)
            || (r == SyntaxRole::Block && matches!(sc, Scope::Class(..)))
            || (r == SyntaxRole::Transparent
                && k != "short_echo_statement"
                && !in_words(EXPR_STMT, k)
                && !(in_words(STMT_WRAP, k) && leading_kw(cx, n).is_some())
                && !(k == "and_or" && cx.lang == "bash" && cx.ne(n).len() > 1));
        if descend {
            work.extend(rev(cx.ne(n)));
            continue;
        }
        let (a, m) = (std::mem::take(&mut anns), std::mem::take(&mut mods));
        match r {
            SyntaxRole::Import => {
                if let Scope::Top(f) = sc {
                    import(cx, n, &mut f.imports);
                }
            }
            SyntaxRole::FnDecl => match sc {
                Scope::Top(f) => f.functions.push(fn_decl(c, n, None, a, m)),
                Scope::Class(cl, _, ms) => ms.push(fn_decl(c, n, Some(cl), a, m)),
                Scope::Block(b) => b.push(HirStmt::LocalFn(fn_decl(c, n, None, a, m))),
            },
            SyntaxRole::ClassDecl => match sc {
                Scope::Top(f) if k == "impl_item" => rust_impl(c, n, f),
                Scope::Top(f) => f.classes.push(class_decl(c, n, a)),
                Scope::Block(b) => {
                    for m in class_decl(c, n, a).methods {
                        b.push(HirStmt::LocalFn(m));
                    }
                }
                Scope::Class(..) => {}
            },
            SyntaxRole::VarDecl => match sc {
                Scope::Top(f) => f.top_stmts.extend(var_decl(c, n, &m, Some(&mut f.consts))),
                Scope::Class(_, flds, _) => add_fields(var_decl(c, n, &m, None), flds),
                Scope::Block(b) => b.extend(var_decl(c, n, &m, None)),
            },
            _ => {
                if let Scope::Top(f) = sc {
                    if in_words(STMT_WRAP, k)
                        && matches!(leading_kw(cx, n), Some("import" | "from"))
                    {
                        import(cx, n, &mut f.imports);
                        continue;
                    }
                    if r == SyntaxRole::ShellCommand && shell_source(cx, n, &mut f.imports) {
                        continue;
                    }
                }
                let stmts = stmt(c, n);
                match sc {
                    Scope::Top(f) => {
                        for s in &stmts {
                            if let HirStmt::Assign {
                                target: HirTarget::Ident(nm),
                                op: AssignOp::Assign,
                                value: HirExpr::Lit { value, .. },
                                ..
                            } = s
                                && nm.chars().all(|ch| !ch.is_ascii_lowercase())
                                && nm.chars().any(|ch| ch.is_ascii_uppercase())
                            {
                                f.consts.push((nm.clone(), value.clone()));
                            }
                        }
                        f.top_stmts.extend(stmts);
                    }
                    Scope::Block(b) => b.extend(stmts),
                    Scope::Class(..) => {}
                }
            }
        }
    }
}

fn cls_mem(
    cx: Ctx<'_>,
    n: N<'_, '_>,
    cls: &str,
    flds: &mut Vec<HirField>,
    meths: &mut Vec<HirFn>,
    anns: &mut Vec<String>,
    mods: &mut Vec<String>,
) -> bool {
    match n.kind() {
        "class_member" if matches!(cx.lang, "javascript" | "typescript") => {
            let (a, m) = (std::mem::take(anns), std::mem::take(mods));
            if find_first(n, |x| {
                matches!(cx.role(x), SyntaxRole::Block | SyntaxRole::ParamList)
            })
            .is_some()
            {
                meths.push(fn_decl(cx, n, Some(cls), a, m));
            } else {
                add_fields(var_decl(cx, n, &m, None), flds);
            }
            true
        }
        "field_declaration" => {
            let Some(fn_n) = cx
                .ne(n)
                .into_iter()
                .find(|c| cx.role(*c) == SyntaxRole::FnDecl)
            else {
                return false;
            };
            meths.push(fn_decl(
                cx,
                fn_n,
                Some(cls),
                std::mem::take(anns),
                std::mem::take(mods),
            ));
            true
        }
        "field" => {
            let ks = cx.ne(n);
            if let Some(nm) = ks
                .iter()
                .find(|c| matches!(c.kind(), "ident_name" | "identifier"))
            {
                let ty = ks
                    .iter()
                    .find(|c| cx.role(**c) == SyntaxRole::TypeNode)
                    .map(|c| cx.trim(*c).into());
                flds.push(field_new(cx.trim(*nm).into(), ty, None, false, cx.span(n)));
            }
            anns.clear();
            mods.clear();
            true
        }
        _ => false,
    }
}

fn rust_impl(cx: Ctx<'_>, n: N<'_, '_>, f: &mut HirFile) {
    let mut cls = String::new();
    for c in cx.ne(n) {
        if matches!(cx.trim(c), "{" | "where") {
            break;
        }
        if cx.role(c) == SyntaxRole::TypeNode
            || matches!(c.kind(), "unqualified_type" | "type_path")
        {
            let leaf = cx
                .trim(c)
                .split('<')
                .next()
                .unwrap_or("")
                .rsplit("::")
                .next()
                .unwrap_or("")
                .trim();
            if is_ident_text(leaf) {
                cls = leaf.into();
            }
        }
    }
    let (mut flds, mut meths) = (Vec::new(), Vec::new());
    walk_scope(cx.dn(), n, &mut Scope::Class(&cls, &mut flds, &mut meths));
    for mut m in meths {
        m.is_method = true;
        f.functions.push(m);
    }
}

fn block(cx: Ctx<'_>, n: N<'_, '_>) -> Vec<HirStmt> {
    let mut out = Vec::new();
    walk_scope(cx, n, &mut Scope::Block(&mut out));
    out
}

fn leading_kw<'a>(cx: Ctx<'a>, n: N<'_, '_>) -> Option<&'a str> {
    let t = cx.trim(cx.ne(n).into_iter().next()?);
    in_words(STMT_KW, t).then_some(t)
}

fn stmt(cx: Ctx<'_>, n: N<'_, '_>) -> Vec<HirStmt> {
    let (sp, k, t, c) = (cx.span(n), n.kind(), cx.trim(n), cx.dn());
    if cx.d >= MAX_DEPTH || t.is_empty() || matches!(t, ";" | "pass") || is_trivia(cx.lang, k) {
        return Vec::new();
    }
    if k == "and_or" && cx.lang == "bash" {
        let ks = cx.ne(n);
        if ks.len() == 3 && matches!(cx.trim(ks[1]), "&&" | "||") {
            let op = if cx.trim(ks[1]) == "&&" {
                BinOp::And
            } else {
                BinOp::Or
            };
            return vec![expr_stmt(bin_e(op, expr(c, ks[0]), expr(c, ks[2]), sp))];
        }
        return ks.into_iter().flat_map(|x| stmt(c, x)).collect();
    }
    let kw = in_words(STMT_WRAP, k).then(|| leading_kw(cx, n)).flatten();
    if let Some(w) = kw {
        match w {
            "echo" | "<?=" | "assert" | "print" | "exec" => {
                return vec![kw_call(c, n, if w == "<?=" { "echo" } else { w })];
            }
            "defer" | "go" | "yield" => {
                return cx
                    .first_not(n, "defer go yield ;")
                    .map(|x| vec![expr_stmt(expr(c, x))])
                    .unwrap_or_default();
            }
            "pass" | "del" | "global" | "nonlocal" | "import" | "from" => return Vec::new(),
            _ => {}
        }
    }
    let role = match kw {
        Some("if") => SyntaxRole::If,
        Some("for" | "foreach" | "while" | "do") => SyntaxRole::Loop,
        Some("try" | "with" | "using" | "lock" | "fixed") => SyntaxRole::Try,
        Some("switch" | "match") => SyntaxRole::Switch,
        Some("return") => SyntaxRole::Return,
        Some("throw" | "raise") => SyntaxRole::Throw,
        Some("break") => SyntaxRole::Break,
        Some("continue") => SyntaxRole::Continue,
        _ => cx.role(n),
    };
    match role {
        SyntaxRole::Block => block(c, n),
        SyntaxRole::If => vec![if_stmt(c, n)],
        SyntaxRole::Switch => vec![switch_stmt(c, n)],
        SyntaxRole::Loop => vec![loop_stmt(c, n)],
        SyntaxRole::Try => vec![try_stmt(c, n)],
        SyntaxRole::Return | SyntaxRole::Throw => {
            let value = cx
                .first_not(n, "return co_return throw raise ;")
                .map(|x| expr(c, x));
            vec![if role == SyntaxRole::Return {
                HirStmt::Return { value, span: sp }
            } else {
                HirStmt::Throw { value, span: sp }
            }]
        }
        SyntaxRole::Break | SyntaxRole::Continue => {
            let label = cx
                .first_not(n, "break continue ;")
                .map(|x| cx.trim(x).into());
            vec![if role == SyntaxRole::Break {
                HirStmt::Break { label, span: sp }
            } else {
                HirStmt::Continue { label, span: sp }
            }]
        }
        SyntaxRole::VarDecl => var_decl(c, n, &[], None),
        SyntaxRole::FnDecl => vec![HirStmt::LocalFn(fn_decl(
            c,
            n,
            None,
            Vec::new(),
            Vec::new(),
        ))],
        SyntaxRole::ShellCommand => shell_cmd(c, n),
        SyntaxRole::ShellPipeline => vec![expr_stmt(shell_pipe(c, n))],
        SyntaxRole::ShellTest => vec![expr_stmt(shell_test(c, n))],
        SyntaxRole::Transparent => {
            if k == "short_echo_statement" {
                return vec![kw_call(c, n, "echo")];
            }
            if matches!(k, "defer_statement" | "go_statement") {
                return cx
                    .first_not(n, "defer go ;")
                    .map(|x| vec![expr_stmt(expr(c, x))])
                    .unwrap_or_default();
            }
            if matches!(k, "labeled_statement" | "unmatched_labeled_statement") {
                let ks = cx.ne(n);
                if let Some(&inn) = cx.pos(&ks, ":").and_then(|i| ks.get(i + 1)) {
                    return stmt(c, inn);
                }
            }
            let u = cx.unwrap(n);
            if in_words(EXPR_STMT, k) {
                if matches!(
                    cx.role(u),
                    SyntaxRole::Switch | SyntaxRole::If | SyntaxRole::Loop
                ) {
                    return stmt(c, u);
                }
                return vec![assign_or_expr(expr(c, n))];
            }
            if u.byte_range() != n.byte_range() || u.kind() != k {
                stmt(c, u)
            } else {
                vec![assign_or_expr(expr(c, n))]
            }
        }
        _ => vec![assign_or_expr(expr(c, n))],
    }
}

fn kw_call(cx: Ctx<'_>, n: N<'_, '_>, name: &str) -> HirStmt {
    let (sp, c, mut args) = (cx.span(n), cx.dn(), Vec::new());
    for x in cx.flat(cx.ne(n), "expression_list") {
        if !in_words("echo <?= assert print exec ; , ?> ( )", cx.trim(x)) {
            args.push(pos_arg(expr(c, x)));
        }
    }
    expr_stmt(call_e(id_e(name, sp), args, false, false, sp))
}

// =============================================================================
// 2. Declarations (Fn, Param, Class, Var, Import)
// =============================================================================

fn anns_mods(cx: Ctx<'_>, n: N<'_, '_>, anns: &mut Vec<String>, mods: &mut Vec<String>) {
    let mut st = vec![n];
    while let Some(c) = st.pop() {
        let (k, t) = (c.kind(), cx.trim(c));
        if t.is_empty() {
            continue;
        }
        if in_words(ANN_K, k) {
            let s = if t.starts_with(['@', '#', '[']) {
                t.into()
            } else if k == "attribute" {
                format!("[{t}]")
            } else {
                format!("@{t}")
            };
            anns.push(s);
        } else if k == "attribute_section" && t.starts_with('[') {
            for p in t.trim_matches(|ch| ch == '[' || ch == ']').split(',') {
                if !p.trim().is_empty() {
                    anns.push(format!("[{}]", p.trim()));
                }
            }
        } else if in_words(MODS, t) && c.children().next().is_none() {
            mods.push(t.into());
        } else {
            st.extend(rev(cx.ne(c)));
        }
    }
}

fn fn_decl(
    cx: Ctx<'_>,
    n: N<'_, '_>,
    cls: Option<&str>,
    mut anns: Vec<String>,
    mut mods: Vec<String>,
) -> HirFn {
    let (sp, c) = (cx.span(n), cx.dn());
    if cx.lang == "bash" {
        let (mut nm, mut body) = (String::new(), Vec::new());
        for x in cx.ne(n) {
            match x.kind() {
                "function_definition_open" => {
                    nm = cx.trim(x).trim_end_matches(['(', ')']).trim().into()
                }
                "function_definition_name" | "identifier" if nm.is_empty() => {
                    nm = cx.trim(x).into()
                }
                "function_end" => body = block(c, x),
                _ if cx.role(x) == SyntaxRole::Block => body = block(c, x),
                _ => {}
            }
        }
        let mut f = fn_new(nm, None, sp);
        f.body = body;
        return f;
    }
    let mut is_async = mods.iter().any(|m| m == "async");
    let mut is_ctor = in_words(CTOR_K, n.kind());
    let (mut recv, mut name, mut params) = (cls.map(str::to_string), String::new(), Vec::new());
    let (mut ret_ty, mut prev_ty, mut body, mut saw_p, mut exp_ret) =
        (None, None, Vec::new(), false, false);
    for x in cx.flat(cx.ne(n), FN_SIG_FLAT) {
        let (k, t, r) = (x.kind(), cx.trim(x), cx.role(x));
        match (k, t, r) {
            ("receiver", _, _) => {
                if let Some(rc) = collect_matching(x, |y| y.kind() == "identifier").last() {
                    recv = Some(cx.trim(*rc).into());
                }
            }
            (_, _, SyntaxRole::Decorator) => {
                anns_mods(cx, x, &mut anns, &mut mods);
                is_async |= mods.iter().any(|m| m == "async");
            }
            (_, "async", _) => is_async = true,
            (_, "->" | ":", _) if saw_p && body.is_empty() => exp_ret = true,
            (_, _, SyntaxRole::ParamList) if !saw_p => {
                params = params_list(c, x);
                saw_p = true;
            }
            (_, _, SyntaxRole::Block) => body = block(c, x),
            ("optional_return_type" | "return_type" | "trailing_return_type", _, _) => {
                let rt = t.trim_start_matches("->").trim_start_matches(':').trim();
                if !rt.is_empty() {
                    ret_ty = Some(rt.into());
                }
                exp_ret = false;
            }
            _ if exp_ret => {
                ret_ty = Some(t.into());
                exp_ret = false;
            }
            (_, _, SyntaxRole::TypeNode) if !saw_p => prev_ty = Some(t.into()),
            _ if !saw_p && !in_words(FN_SKIP_KW, t) => {
                let clean = t.rsplit("::").next().unwrap_or(t).trim();
                if is_ident_text(clean) {
                    name = clean.into();
                }
            }
            ("expression" | "arrow_body", _, _) if saw_p && body.is_empty() => {
                body.push(HirStmt::Return {
                    value: Some(expr(c, x)),
                    span: cx.span(x),
                });
            }
            _ => {}
        }
    }
    is_ctor |= matches!(name.as_str(), "constructor" | "__init__" | "__construct")
        || recv.as_deref() == Some(name.as_str());
    let mut f = fn_new(name, recv.as_deref(), sp);
    f.params = params;
    f.return_ty = ret_ty.or_else(|| (!is_ctor).then_some(prev_ty).flatten());
    f.is_constructor = is_ctor;
    f.is_async = is_async;
    f.is_test = is_test_fn(cx.lang, &anns, &f.params);
    f.annotations = anns;
    f.body = body;
    f
}

fn params_list(cx: Ctx<'_>, n: N<'_, '_>) -> Vec<HirParam> {
    let (mut out, c) = (Vec::new(), cx.dn());
    for x in cx.flat(cx.ne(n), PARAM_LIST_FLAT) {
        let t = cx.trim(x);
        if cx.role(x) == SyntaxRole::Param {
            out.extend(param(c, x));
        } else if !in_words("( ) , / * |", t) && (is_ident_text(t) || t.starts_with('$')) {
            out.push(param_new(norm_id(cx.lang, t), None, None, cx.span(x)));
        }
    }
    out
}

fn param(cx: Ctx<'_>, n: N<'_, '_>) -> Option<HirParam> {
    let (sp, t, c) = (cx.span(n), cx.trim(n), cx.dn());
    if t.is_empty() || matches!(t, "..." | "void") {
        return None;
    }
    if matches!(t, "self" | "&self" | "&mut self" | "mut self") {
        return Some(param_new("self".into(), None, None, sp));
    }
    let (mut name, mut ty, mut def, mut anns, mut eq, mut col) =
        (String::new(), None, None, Vec::new(), false, false);
    for x in cx.flat(cx.ne(n), PARAM_FLAT) {
        let (ck, ct, cr) = (x.kind(), cx.trim(x), cx.role(x));
        if ct.is_empty()
            || in_words(", ... & * ** mut ref out in params final $", ct)
            || ck == "dollar"
        {
            continue;
        }
        match (ct, cr) {
            (_, SyntaxRole::Decorator) => anns_mods(cx, x, &mut anns, &mut Vec::new()),
            ("=", _) => {
                eq = true;
                col = false;
            }
            (":", _) => col = true,
            _ if eq => {
                def = Some(expr(c, x));
                eq = false;
            }
            _ if col => {
                ty = Some(ct.into());
                col = false;
            }
            (_, SyntaxRole::TypeNode) => ty = Some(ct.into()),
            _ if in_words(PARAM_TY_K, ck) => ty = Some(ct.into()),
            _ if in_words(ID_K, ck) => {
                if name.is_empty() {
                    name = norm_id(cx.lang, ct);
                } else if ty.is_none() {
                    ty = Some(ct.into());
                }
            }
            _ => {}
        }
    }
    if name.is_empty() {
        let raw = t.split('=').next().unwrap_or(t).trim();
        name = norm_id(
            cx.lang,
            raw.split_whitespace()
                .last()
                .unwrap_or(raw)
                .trim_start_matches(['*', '&']),
        );
    }
    (!name.is_empty()).then(|| {
        let mut p = param_new(name, ty, def, sp);
        p.annotations = anns;
        p
    })
}

fn class_decl(cx: Ctx<'_>, n: N<'_, '_>, mut anns: Vec<String>) -> HirClass {
    let (sp, c, root) = (
        cx.span(n),
        cx.dn(),
        cx.child(n, "inline_struct_specifier").unwrap_or(n),
    );
    let (mut name, mut bases, mut flds, mut meths, mut body, mut after_base) = (
        String::new(),
        Vec::new(),
        Vec::new(),
        Vec::new(),
        None,
        false,
    );
    for x in cx.ne(root) {
        let (k, t, r) = (x.kind(), cx.trim(x), cx.role(x));
        match r {
            SyntaxRole::Decorator => anns_mods(cx, x, &mut anns, &mut Vec::new()),
            SyntaxRole::ParamList => {
                for p in params_list(c, x) {
                    flds.push(field_new(p.name, p.ty, p.default, true, p.span));
                }
            }
            SyntaxRole::ArgList if !name.is_empty() => {
                for a in args_list(c, x) {
                    if let HirExpr::Ident { name: b, .. } | HirExpr::Field { field: b, .. } =
                        a.value
                    {
                        bases.push(b);
                    }
                }
            }
            _ if in_words(CLS_BODY_K, k)
                || (k == "type" && cx.child(x, "struct_type").is_some()) =>
            {
                body = Some(x)
            }
            _ if in_words(CLS_BASE_K, k) || after_base => {
                for id in collect_matching(x, |y| {
                    matches!(
                        y.kind(),
                        "identifier" | "identifier_token" | "type_identifier"
                    )
                }) {
                    let b = cx.trim(id);
                    if is_ident_text(b)
                        && !in_words("extends implements public private protected", b)
                        && !bases.iter().any(|y| y == b)
                    {
                        bases.push(b.into());
                    }
                }
            }
            _ if matches!(t, "extends" | "implements" | ":") => after_base = true,
            _ if name.is_empty() && !in_words(CLS_SKIP_KW, t) && is_ident_text(t) => {
                name = t.into()
            }
            _ => {}
        }
    }
    if let Some(b) = body {
        walk_scope(c, b, &mut Scope::Class(&name, &mut flds, &mut meths));
    }
    class_new(name, bases, anns, flds, meths, sp)
}

fn var_decl(
    cx: Ctx<'_>,
    n: N<'_, '_>,
    outer_mods: &[String],
    consts: Option<&mut Vec<(String, HirLiteral)>>,
) -> Vec<HirStmt> {
    let (sp, k, kids, c) = (cx.span(n), n.kind(), cx.ne(n), cx.dn());
    if matches!(k, "preproc_def" | "preprocessor_definition") {
        if let Some(out) = consts
            && let Some(id) = kids
                .iter()
                .find(|x| matches!(x.kind(), "preprocessor_identifier" | "identifier"))
            && let Some(v) = kids
                .iter()
                .find(|x| x.kind() == "preprocessor_replacement")
                .and_then(|x| parse_literal(cx.lang, cx.trim(*x)))
        {
            out.push((cx.trim(*id).into(), v));
        }
        return Vec::new();
    }
    if matches!(
        k,
        "short_var_declaration" | "condition_short_var_declaration"
    ) {
        let Some(eq) = cx.pos(&kids, ":=") else {
            return Vec::new();
        };
        let lhs: Vec<_> = cx
            .flat(kids[..eq].to_vec(), "unary_list condition_unary_list")
            .into_iter()
            .filter(|x| cx.trim(*x) != ",")
            .map(|x| expr_to_target(expr(c, x)))
            .collect();
        let rhs: Vec<_> = cx
            .flat(
                kids[eq + 1..].to_vec(),
                "expression_list condition_expression_list",
            )
            .into_iter()
            .filter(|x| cx.trim(*x) != ",")
            .map(|x| expr(c, x))
            .collect();
        let (target, init) = if lhs.len() > 1 {
            let i = if rhs.len() > 1 {
                Some(HirExpr::List {
                    elements: rhs,
                    span: sp,
                })
            } else {
                rhs.into_iter().next()
            };
            (HirTarget::Destructure(lhs), i)
        } else {
            (
                lhs.into_iter().next().unwrap_or(HirTarget::Wildcard),
                rhs.into_iter().next(),
            )
        };
        return vec![var_stmt(target, None, init, false, sp)];
    }
    let mut is_c = matches!(k, "const_declaration" | "const_item" | "static_item")
        || outer_mods
            .iter()
            .any(|m| in_words("const final readonly", m));
    let (mut base_ty, mut decls) = (None, Vec::new());
    for x in cx.flat(kids, VAR_FLAT) {
        if in_words("const final readonly", cx.trim(x)) {
            is_c = true;
        } else if cx.role(x) == SyntaxRole::VarDeclarator {
            decls.push(x);
        } else if base_ty.is_none()
            && (cx.role(x) == SyntaxRole::TypeNode
                || in_words("non_tuple_type non_tuple_base_type member_type", x.kind()))
        {
            base_ty = Some(cx.trim(x).to_string());
        }
    }
    let stmts: Vec<_> = if decls.is_empty() {
        decl_item(c, n, base_ty.as_deref(), is_c)
    } else {
        decls
            .into_iter()
            .flat_map(|dn| decl_item(c, dn, base_ty.as_deref(), is_c))
            .collect()
    };
    if let Some(out) = consts {
        for s in &stmts {
            if let HirStmt::VarDecl {
                target: HirTarget::Ident(nm),
                init: Some(HirExpr::Lit { value, .. }),
                is_const: true,
                ..
            } = s
            {
                out.push((nm.clone(), value.clone()));
            }
        }
    }
    stmts
}

fn decl_item(cx: Ctx<'_>, n: N<'_, '_>, base_ty: Option<&str>, is_c: bool) -> Vec<HirStmt> {
    let (sp, kids, c) = (cx.span(n), cx.ne(n), cx.dn());
    if matches!(n.kind(), "constant_spec" | "variable_spec") {
        let ty = kids
            .iter()
            .find(|x| cx.role(**x) == SyntaxRole::TypeNode)
            .map(|x| cx.trim(*x).into())
            .or_else(|| base_ty.map(str::to_string));
        let mut exs = Vec::new();
        if let Some(&el) = kids.iter().find(|x| x.kind() == "expression_list") {
            for y in cx.flat(vec![el], "expression_list") {
                if cx.trim(y) != "," {
                    exs.push(expr(c, y));
                }
            }
        }
        let Some(&il) = kids.iter().find(|x| x.kind() == "identifier_list") else {
            return Vec::new();
        };
        return collect_matching(il, |y| y.kind() == "identifier")
            .into_iter()
            .enumerate()
            .map(|(i, y)| {
                var_stmt(
                    HirTarget::Ident(cx.trim(y).into()),
                    ty.clone(),
                    exs.get(i).cloned(),
                    is_c,
                    sp,
                )
            })
            .collect();
    }
    let (mut tgt, mut ty, mut init, mut eq, mut col) =
        (None, base_ty.map(str::to_string), None, false, false);
    for x in cx.flat(kids, DECL_FLAT) {
        let (ck, ct, cr) = (x.kind(), cx.trim(x), cx.role(x));
        if in_words("let const static pub mut ;", ct) {
            continue;
        }
        match (ck, ct, cr) {
            (_, "=", _) => {
                eq = true;
                col = false;
            }
            (_, ":", _) => col = true,
            _ if eq => {
                init = Some(expr(c, x));
                eq = false;
            }
            _ if col => {
                ty = Some(ct.into());
                col = false;
            }
            ("ordinary_declarator" | "declarator", _, _) => {
                let (mut nm, mut ptrs, mut arr, mut st) =
                    (String::new(), 0usize, String::new(), vec![x]);
                while let Some(y) = st.pop() {
                    let (xk, xt) = (y.kind(), cx.trim(y));
                    if matches!(xk, "pointer_indirection" | "pointer_qualifier_list") {
                        ptrs += xt.bytes().filter(|&b| b == b'*').count();
                    } else if matches!(
                        xk,
                        "optional_array_declarator" | "unresolved_array_declarator"
                    ) && xt.starts_with('[')
                    {
                        arr.push_str(&xt.replace(' ', ""));
                    } else if nm.is_empty() && in_words(ID_K, xk) {
                        nm = xt.into();
                    } else {
                        st.extend(rev(cx.ne(y)));
                    }
                }
                if !nm.is_empty() {
                    tgt = Some(HirTarget::Ident(nm));
                }
                if let Some(bt) = base_ty {
                    ty = Some(format!("{bt}{}{arr}", "*".repeat(ptrs)));
                }
            }
            _ if in_words(BIND_K, ck) => tgt = Some(binding_target(cx, x)),
            (_, _, SyntaxRole::TypeNode) if ty.is_none() => ty = Some(ct.into()),
            _ if tgt.is_none() && in_words(ID_K, ck) => {
                tgt = Some(HirTarget::Ident(norm_id(cx.lang, ct)))
            }
            _ => {}
        }
    }
    tgt.map(|t| vec![var_stmt(t, ty, init, is_c, sp)])
        .unwrap_or_default()
}

fn binding_target(cx: Ctx<'_>, n: N<'_, '_>) -> HirTarget {
    let u = cx.unwrap(n);
    if in_words(DESTR_K, u.kind()) {
        let items = collect_matching(u, |x| matches!(x.kind(), "identifier" | "identifier_token"));
        return HirTarget::Destructure(
            items
                .into_iter()
                .map(|x| id_or_wild(norm_id(cx.lang, cx.trim(x))))
                .collect(),
        );
    }
    id_or_wild(norm_id(cx.lang, cx.trim(u)))
}

fn import(cx: Ctx<'_>, n: N<'_, '_>, out: &mut Vec<HirImport>) {
    let sp = cx.span(n);
    let split_as = |s: &str| {
        let mut it = s.split(" as ");
        (
            it.next().unwrap_or("").trim().to_string(),
            it.next().map(|a| a.trim().to_string()),
        )
    };
    let mut add = |module: String, names, span| {
        if !module.is_empty() {
            out.push(HirImport {
                module,
                names,
                span,
            });
        }
    };
    if cx.lang == "go" {
        for spec in collect_matching(n, |x| x.kind() == "import_spec") {
            let ks = cx.ne(spec);
            let m = ks
                .iter()
                .find_map(|c| unescape_string("go", cx.trim(*c)))
                .unwrap_or_default();
            let al = ks
                .iter()
                .find(|c| is_ident_text(cx.trim(**c)))
                .map(|c| vec![(m.clone(), Some(cx.trim(*c).into()))])
                .unwrap_or_default();
            add(m, al, cx.span(spec));
        }
    } else if matches!(n.kind(), "preproc_include" | "preprocessor_include") {
        let m = cx
            .trim(n)
            .trim_start_matches("#include")
            .trim()
            .trim_matches(|c| matches!(c, '<' | '>' | '"'));
        add(m.into(), Vec::new(), sp);
    } else if cx.lang == "python" {
        let als = collect_matching(n, |x| x.kind() == "import_alias");
        if let Some(m) = cx.child(n, "import_module").map(|c| cx.trim(c).to_string()) {
            add(
                m,
                als.into_iter().map(|a| split_as(cx.trim(a))).collect(),
                sp,
            );
        } else {
            for a in als {
                let (m, al) = split_as(cx.trim(a));
                add(
                    m.clone(),
                    al.map(|x| vec![(m, Some(x))]).unwrap_or_default(),
                    cx.span(a),
                );
            }
        }
    } else if matches!(cx.lang, "javascript" | "typescript") {
        let m = collect_matching(n, |x| cx.role(x) == SyntaxRole::StrLit)
            .into_iter()
            .find_map(|s| unescape_string(cx.lang, cx.trim(s)))
            .unwrap_or_default();
        let ns = collect_matching(n, |x| x.kind() == "import_name")
            .into_iter()
            .map(|x| split_as(cx.trim(x)))
            .collect();
        add(m, ns, sp);
    } else {
        let mut raw = cx.trim(n).trim_end_matches(';');
        for pfx in ["pub", "import", "using", "use", "extern crate", "static"] {
            raw = raw.trim().trim_start_matches(pfx);
        }
        let (m, al) = split_as(raw.trim());
        add(
            m.clone(),
            al.map(|a| vec![(m, Some(a))]).unwrap_or_default(),
            sp,
        );
    }
}

// =============================================================================
// 3. Control Flow (If, Switch, Loop, Try)
// =============================================================================

fn if_stmt(cx: Ctx<'_>, n: N<'_, '_>) -> HirStmt {
    let (sp, kids, c) = (cx.span(n), cx.ne(n), cx.dn());
    if cx.lang == "bash" {
        let (mut cs, mut tb, mut eb, mut ph) = (Vec::new(), Vec::new(), Vec::new(), 0usize);
        for x in kids {
            match cx.trim(x) {
                "if" | "elif" | "fi" | ";" => {}
                "then" => ph = 1,
                "else" => ph = 2,
                _ if x.kind() == "if_tail" => {
                    let tk = cx.ne(x);
                    if tk.first().is_some_and(|y| cx.trim(*y) == "elif") {
                        eb = vec![if_stmt(c, x)];
                    } else {
                        for s in tk {
                            if !matches!(cx.trim(s), "else" | "fi") {
                                eb.extend(block(c, s));
                            }
                        }
                    }
                }
                _ => [(&mut cs), (&mut tb), (&mut eb)][ph.min(2)].extend(block(c, x)),
            }
        }
        let cond = cs
            .into_iter()
            .find_map(|s| match s {
                HirStmt::Expr { expr, .. } => Some(expr),
                _ => None,
            })
            .unwrap_or_else(|| lit_e(HirLiteral::Bool(true), sp));
        return HirStmt::If {
            cond,
            then_body: tb,
            else_body: eb,
            span: sp,
        };
    }
    let (mut cond, mut tb, mut eb, mut elifs) = (None, Vec::new(), Vec::new(), Vec::new());
    let (mut in_else, mut in_p, mut had_p) = (false, false, false);
    for x in kids {
        let (k, t, r) = (x.kind(), cx.trim(x), cx.role(x));
        match (t, r) {
            ("if" | "elif" | "elseif" | ":" | ";", _) => {}
            ("(", _) if cond.is_none() && !had_p => in_p = true,
            (")", _) if in_p => {
                in_p = false;
                had_p = true;
            }
            ("else", _) => in_else = true,
            (_, SyntaxRole::Else) => match k {
                "elif_clauses" | "elseif_clauses" | "alt_elseif_clauses" => {
                    elifs.extend(collect_matching(x, |y| {
                        in_words("elif_clauses elseif_clause alt_elseif_clause", y.kind())
                            && y.children()
                                .any(|z| matches!(cx.trim(z), "elif" | "elseif"))
                    }));
                }
                "else_if_statement" => elifs.push(x),
                _ => eb.extend(c.child_stmts(x, "else :")),
            },
            _ if in_else => eb.extend(stmt(c, x)),
            _ if cond.is_none() && (in_p || r != SyntaxRole::Block) => {
                if !in_words(IF_PFX_K, k) {
                    cond = Some(expr(c, x));
                }
            }
            _ if tb.is_empty() => tb = stmt(c, x),
            _ => {}
        }
    }
    for el in elifs.into_iter().rev() {
        let mut nested = if_stmt(c, el);
        if let HirStmt::If {
            else_body: ref mut neb,
            ..
        } = nested
            && neb.is_empty()
        {
            *neb = std::mem::take(&mut eb);
        }
        eb = vec![nested];
    }
    HirStmt::If {
        cond: cond.unwrap_or_else(|| lit_e(HirLiteral::Bool(true), sp)),
        then_body: tb,
        else_body: eb,
        span: sp,
    }
}

fn switch_stmt(cx: Ctx<'_>, n: N<'_, '_>) -> HirStmt {
    let (sp, c, mut scrut) = (cx.span(n), cx.dn(), None);
    for x in cx.ne(n) {
        let t = cx.trim(x);
        if in_words(") { : in", t) {
            break;
        }
        if !in_words("switch match case select (", t)
            && scrut.is_none()
            && !matches!(cx.role(x), SyntaxRole::Block | SyntaxRole::SwitchArm)
        {
            scrut = Some(expr(c, x));
        }
    }
    let ft = in_words("c cpp java javascript typescript php php_only", cx.lang);
    let (mut arms, mut default) = (Vec::new(), Vec::new());
    for arm in collect_matching(n, |x| cx.role(x) == SyntaxRole::SwitchArm) {
        let at = cx.trim(arm);
        let is_def = at.starts_with("default")
            || at.starts_with("case _")
            || at.starts_with("_ =>")
            || at.starts_with("*)");
        let (mut pats, mut body, mut sep) = (Vec::new(), Vec::new(), false);
        for x in cx.ne(arm) {
            let (ck, ct) = (x.kind(), cx.trim(x));
            match (ck, ct) {
                (_, "case" | "default" | ";;" | ";" | ",") => {}
                (_, ":" | "=>" | ")") if !sep => sep = true,
                ("switch_label" | "match_arm_head" | "case_pattern", _) => {
                    let pt = ct.trim_start_matches("case").trim_end_matches(':').trim();
                    if !pt.is_empty() && !matches!(pt, "default" | "_" | "*") {
                        pats.push(lit_or_id(cx.lang, pt, cx.span(x)));
                    }
                    sep |= ct.ends_with(':');
                }
                _ if !sep => {
                    if !matches!(ct, "_" | "*") {
                        pats.push(expr(c, x));
                    }
                }
                _ => body.extend(stmt(c, x)),
            }
        }
        if is_def {
            default.extend(body);
        } else {
            arms.push(HirSwitchArm {
                patterns: pats,
                body,
                falls_through: ft,
                span: cx.span(arm),
            });
        }
    }
    HirStmt::Switch {
        scrutinee: scrut.unwrap_or_else(|| lit_e(HirLiteral::Null, sp)),
        arms,
        default,
        span: sp,
    }
}

fn loop_stmt(cx: Ctx<'_>, n: N<'_, '_>) -> HirStmt {
    let (sp, kids, c) = (cx.span(n), cx.ne(n), cx.dn());
    let first = kids.first().map(|x| cx.trim(*x)).unwrap_or("");
    let is_do = n.kind() == "do_statement" || first == "do";
    let bi = kids
        .iter()
        .rposition(|x| cx.role(*x) == SyntaxRole::Block)
        .or_else(|| {
            if is_do {
                kids.iter().position(|x| cx.trim(*x) != "do")
            } else {
                kids.len().checked_sub(1)
            }
        });
    let body = bi.map(|i| stmt(c, kids[i])).unwrap_or_default();
    let mut hdr = Vec::new();
    for (i, &x) in kids.iter().enumerate() {
        if Some(i) != bi
            && !in_words(
                "for foreach while do loop until async ( ) : done",
                cx.trim(x),
            )
        {
            hdr.push(x);
        }
    }
    let (mut init, mut cond, mut upd, mut iv, mut ie) = (None, None, None, None, None);
    if matches!(first, "while" | "until") || is_do {
        cond = hdr
            .into_iter()
            .find(|x| cx.trim(*x) != ";")
            .map(|x| expr(c, x));
    } else if matches!(first, "for" | "foreach") {
        let flat: Vec<_> = cx
            .flat(hdr, FOR_FLAT)
            .into_iter()
            .filter(|x| !in_words("( ) const let var", cx.trim(*x)))
            .collect();
        if let Some(s) = cx.pos_w(&flat, "in of as :") {
            if s > 0 {
                iv = Some(binding_target(cx, flat[s - 1]));
            }
            ie = flat.get(s + 1).map(|&it| expr(c, it));
        } else {
            let mut ps: Vec<Vec<N<'_, '_>>> = vec![Vec::new()];
            for x in flat {
                if cx.trim(x) == ";" {
                    ps.push(Vec::new());
                } else {
                    ps.last_mut().unwrap().push(x);
                }
            }
            init = ps
                .first()
                .and_then(|v| v.first())
                .and_then(|&p| stmt(c, p).into_iter().next())
                .map(Box::new);
            cond = ps.get(1).and_then(|v| v.first()).map(|&p| expr(c, p));
            upd = ps
                .get(2)
                .and_then(|v| v.first())
                .map(|&p| Box::new(assign_or_expr(expr(c, p))));
        }
    }
    HirStmt::Loop {
        init,
        cond,
        update: upd,
        iter_var: iv,
        iter_expr: ie,
        body,
        is_do_while: is_do,
        span: sp,
    }
}

fn try_stmt(cx: Ctx<'_>, n: N<'_, '_>) -> HirStmt {
    let (sp, c, mut body, mut catches, mut fin, mut in_fin) = (
        cx.span(n),
        cx.dn(),
        Vec::new(),
        Vec::new(),
        Vec::new(),
        false,
    );
    for x in cx.flat(cx.ne(n), TRY_FLAT) {
        let (k, t, r) = (x.kind(), cx.trim(x), cx.role(x));
        match (k, t, r) {
            (_, s, _) if in_words("try with using lock fixed : ( )", s) => {}
            (_, "finally", _) => in_fin = true,
            ("with_item" | "resource" | "using_resource", _, _) => {
                let wk = cx.ne(x);
                if let Some(i) = cx.pos(&wk, "as")
                    && i > 0
                    && let Some(&tg) = wk.get(i + 1)
                {
                    body.push(var_stmt(
                        binding_target(cx, tg),
                        None,
                        Some(expr(c, wk[0])),
                        false,
                        cx.span(x),
                    ));
                } else {
                    body.extend(stmt(c, x));
                }
            }
            (_, _, SyntaxRole::Catch) => {
                let (mut vn, mut ty, mut cb, mut after_as) = (None, None, Vec::new(), false);
                for y in cx.ne(x) {
                    let (xk, xt, xr) = (y.kind(), cx.trim(y), cx.role(y));
                    match (xt, xr) {
                        (s, _) if in_words("catch except ( ) : ...", s) => {}
                        ("as", _) => after_as = true,
                        (_, SyntaxRole::Block) => cb = block(c, y),
                        _ if after_as => {
                            vn = Some(norm_id(cx.lang, xt));
                            after_as = false;
                        }
                        (_, SyntaxRole::Param) => {
                            if let Some(p) = param(c, y) {
                                (vn, ty) = (Some(p.name), p.ty);
                            }
                        }
                        (_, SyntaxRole::TypeNode) => ty = Some(xt.into()),
                        _ if matches!(xk, "catch_types" | "type")
                            || (cx.lang == "python" && ty.is_none()) =>
                        {
                            ty = Some(xt.into())
                        }
                        _ if in_words(ID_K, xk) || xt.starts_with('$') => {
                            vn = Some(norm_id(cx.lang, xt))
                        }
                        _ => {}
                    }
                }
                catches.push(HirCatch {
                    var_name: vn,
                    ty,
                    body: cb,
                    span: cx.span(x),
                });
            }
            (_, _, SyntaxRole::Finally) => fin.extend(c.child_stmts(x, "finally :")),
            _ if in_fin => {
                fin.extend(stmt(c, x));
                in_fin = false;
            }
            (_, _, SyntaxRole::Block) => body.extend(block(c, x)),
            ("else_clause", _, _) => body.extend(c.child_stmts(x, "else :")),
            _ => {}
        }
    }
    HirStmt::Try {
        body,
        catches,
        finally: fin,
        span: sp,
    }
}

// =============================================================================
// 4. Universal Expression Lowerer
// =============================================================================

fn expr(cx: Ctx<'_>, raw: N<'_, '_>) -> HirExpr {
    if cx.d >= MAX_DEPTH {
        return raw_e(cx.trim(raw), cx.span(raw));
    }
    let n = cx.unwrap(raw);
    let (sp, k, t, c) = (cx.span(n), n.kind(), cx.trim(n), cx.dn());
    if t.is_empty() {
        return lit_e(HirLiteral::Null, sp);
    }
    if cx.lang == "bash" && in_words("word test_word word_parts word_part", k) {
        return shell_word(c, n);
    }
    match cx.role(n) {
        SyntaxRole::StrLit => {
            if cx.lang == "csharp"
                && (t.starts_with("$\"") || t.starts_with("$@\"") || t.starts_with("@$\""))
            {
                return csharp_interp(cx.lang, t, sp);
            }
            let s = unescape_string(cx.lang, t).unwrap_or_else(|| {
                if cx.lang == "bash" && k == "single_quoted_string" {
                    t.trim_matches('\'').into()
                } else {
                    t.into()
                }
            });
            lit_e(HirLiteral::Str(s), sp)
        }
        SyntaxRole::IntLit | SyntaxRole::FloatLit | SyntaxRole::BoolLit | SyntaxRole::NullLit => {
            parse_literal(cx.lang, t)
                .map(|v| lit_e(v, sp))
                .unwrap_or_else(|| raw_e(t, sp))
        }
        SyntaxRole::RegexLit => {
            let (pattern, flags) =
                parse_regex_literal(cx.lang, t).unwrap_or_else(|| (t.into(), String::new()));
            lit_e(HirLiteral::Regex { pattern, flags }, sp)
        }
        SyntaxRole::Ident => {
            if cx.lang == "bash"
                && in_words(
                    "variable_expansion parameter_expansion heredoc_parameter_expansion",
                    k,
                )
            {
                bash_var(cx, n)
            } else {
                id_e(norm_id(cx.lang, t), sp)
            }
        }
        SyntaxRole::Template => template(c, n),
        SyntaxRole::Postfix => postfix(c, n),
        SyntaxRole::NewExpr => new_expr(c, n),
        SyntaxRole::Closure => closure(c, n),
        SyntaxRole::List => list_expr(c, n),
        SyntaxRole::Map => map_expr(c, n),
        SyntaxRole::ShellCommand => {
            let ws = collect_matching(n, |x| x.kind() == "word");
            let Some(&w0) = ws.first() else {
                return lit_e(HirLiteral::Null, sp);
            };
            let args = ws[1..].iter().map(|x| pos_arg(shell_word(c, *x))).collect();
            call_e(id_e(cx.trim(w0), cx.span(w0)), args, false, false, sp)
        }
        SyntaxRole::ShellPipeline => shell_pipe(c, n),
        SyntaxRole::ShellTest => shell_test(c, n),
        SyntaxRole::Block => {
            let stmts = block(c, n);
            if stmts.len() == 1
                && let HirStmt::Expr { expr: e, .. } = &stmts[0]
            {
                return e.clone();
            }
            HirExpr::Closure {
                params: Vec::new(),
                body: stmts,
                is_async: k == "async_block_expression",
                span: sp,
            }
        }
        _ => compound_expr(c, n),
    }
}

fn inc_dec(target: HirExpr, op: &str, sp: Span) -> HirExpr {
    let a = if op == "++" {
        AssignOp::AddAssign
    } else {
        AssignOp::SubAssign
    };
    assign_e(expr_to_target(target), a, lit_e(HirLiteral::Int(1), sp), sp)
}

fn compound_expr(cx: Ctx<'_>, n: N<'_, '_>) -> HirExpr {
    let (sp, text, ks, c) = (cx.span(n), cx.trim(n), cx.ne(n), cx.dn());
    if cx.lang == "bash" && n.kind() == "assignment" {
        let open = ks.first().map(|x| cx.trim(*x)).unwrap_or("");
        let (op, var) = open
            .strip_suffix("+=")
            .map_or((AssignOp::Assign, open.trim_end_matches('=')), |v| {
                (AssignOp::AddAssign, v)
            });
        let val = ks
            .get(1)
            .map(|x| shell_word(c, *x))
            .unwrap_or_else(|| lit_e(HirLiteral::Str(String::new()), sp));
        return assign_e(HirTarget::Ident(var.trim().into()), op, val, sp);
    }
    if ks.is_empty() {
        return lit_or_id(cx.lang, text, sp);
    }
    let (k0, kl) = (cx.trim(ks[0]), cx.trim(*ks.last().unwrap()));
    if ks.len() == 2 && k0 == "$" {
        return id_e(norm_id(cx.lang, &format!("${}", cx.trim(ks[1]))), sp);
    }
    if matches!(n.kind(), "sizeof_expression" | "delete_expression")
        || matches!(k0, "sizeof" | "delete")
    {
        let nm = if n.kind() == "sizeof_expression" || k0 == "sizeof" {
            "sizeof"
        } else {
            "delete"
        };
        let args = ks[1..]
            .iter()
            .filter(|x| !in_words("( ) [ ]", cx.trim(**x)))
            .map(|x| pos_arg(expr(c, *x)))
            .collect();
        return call_e(id_e(nm, sp), args, false, false, sp);
    }
    if cx.lang == "rust" && ks.len() >= 3 && cx.trim(ks[1]) == "!" {
        let mut callee = expr(c, ks[0]);
        match &mut callee {
            HirExpr::Ident { name, .. } => name.push('!'),
            HirExpr::Field { field, .. } => field.push('!'),
            _ => {}
        }
        return call_e(callee, rust_macro_args(c, ks[2]), false, false, sp);
    }
    if in_words("static_cast dynamic_cast reinterpret_cast const_cast", k0) && ks.len() >= 5 {
        let ty = ks
            .iter()
            .find(|x| cx.role(**x) == SyntaxRole::TypeNode)
            .map(|x| cx.trim(*x).into())
            .unwrap_or_default();
        let inn = ks
            .iter()
            .rposition(|x| cx.trim(*x) == "(")
            .and_then(|i| ks.get(i + 1))
            .map(|x| expr(c, *x))
            .unwrap_or_else(|| raw_e(text, sp));
        return cast_e(inn, ty, sp);
    }
    if ks.len() == 4 {
        match (cx.trim(ks[1]), cx.trim(ks[2])) {
            ("not", "in") => return bin_e(BinOp::NotIn, expr(c, ks[0]), expr(c, ks[3]), sp),
            ("is", "not") => return bin_e(BinOp::IsNot, expr(c, ks[0]), expr(c, ks[3]), sp),
            _ => {}
        }
    }
    if ks.len() >= 5
        && let (Some(q), Some(col)) = (cx.pos(&ks, "?"), cx.pos(&ks, ":"))
        && q > 0
        && col > q + 1
        && col + 1 < ks.len()
    {
        return tern_e(expr(c, ks[0]), expr(c, ks[q + 1]), expr(c, ks[col + 1]), sp);
    }
    if let (Some(ip), Some(ep)) = (cx.pos(&ks, "if"), cx.pos(&ks, "else"))
        && ip > 0
        && ep > ip + 1
        && ep + 1 < ks.len()
    {
        return tern_e(expr(c, ks[ip + 1]), expr(c, ks[0]), expr(c, ks[ep + 1]), sp);
    }
    if let Some(i) = cx.pos_w(&ks, "as satisfies")
        && i > 0
        && i + 1 < ks.len()
    {
        return cast_e(expr(c, ks[0]), cx.trim(ks[i + 1]).into(), sp);
    }
    match (k0, kl) {
        ("[", "]") => return list_expr(c, n),
        ("{", "}") => {
            return if text.contains(':') || text.contains("=>") {
                map_expr(c, n)
            } else {
                list_expr(c, n)
            };
        }
        ("(", ")") => {
            return match ks.len() {
                2 => HirExpr::List {
                    elements: Vec::new(),
                    span: sp,
                },
                3 => expr(c, ks[1]),
                _ => list_expr(c, n),
            };
        }
        ("list", _) if ks.len() >= 3 => {
            let elements =
                collect_matching(n, |x| matches!(x.kind(), "variable_name" | "identifier"))
                    .into_iter()
                    .filter(|x| cx.trim(*x) != "list")
                    .map(|x| id_e(norm_id(cx.lang, cx.trim(x)), cx.span(x)))
                    .collect();
            return HirExpr::List { elements, span: sp };
        }
        ("await", _) if ks.len() >= 2 => return expr(c, ks[1]),
        ("new", _) => return new_expr(c, n),
        _ => {}
    }
    if ks.len() >= 4
        && k0 == "("
        && let Some(rp) = cx.pos(&ks, ")")
        && rp > 1
        && rp + 1 < ks.len()
    {
        let ty = ks[1..rp]
            .iter()
            .map(|x| cx.trim(*x))
            .collect::<Vec<_>>()
            .join(" ");
        return cast_e(expr(c, ks[rp + 1]), ty, sp);
    }
    if ks.len() >= 2 {
        let last = *ks.last().unwrap();
        if ks.len() == 2 && matches!(kl, "++" | "--") {
            return inc_dec(expr(c, ks[0]), kl, sp);
        }
        if ks.len() == 2 || cx.role(n) == SyntaxRole::Unary {
            if let Some(u) = parse_unary_op(k0) {
                return un_e(u, expr(c, last), sp);
            }
            match k0 {
                "&" => {
                    return HirExpr::AddressOf {
                        expr: Box::new(expr(c, last)),
                        span: sp,
                    };
                }
                "*" => {
                    return HirExpr::Deref {
                        expr: Box::new(expr(c, last)),
                        span: sp,
                    };
                }
                "await" | "co_await" | "yield" | "clone" => return expr(c, last),
                "typeof" => {
                    return call_e(
                        id_e("typeof", sp),
                        vec![pos_arg(expr(c, last))],
                        false,
                        false,
                        sp,
                    );
                }
                "++" | "--" => return inc_dec(expr(c, last), k0, sp),
                _ => {}
            }
        }
    }
    if let Some(i) = ks
        .iter()
        .position(|x| parse_assign_op(cx.trim(*x)).is_some())
        && i > 0
        && i + 1 < ks.len()
    {
        return assign_e(
            expr_to_target(expr(c, ks[i - 1])),
            parse_assign_op(cx.trim(ks[i])).unwrap(),
            expr(c, ks[i + 1]),
            sp,
        );
    }
    if ks.len() >= 3 {
        let bop = |s: &str| {
            if cx.is_php() && s.trim() == "." {
                Some(BinOp::Concat)
            } else {
                parse_bin_op(s)
            }
        };
        if let Some(mut op) = bop(cx.trim(ks[1])) {
            let (mut acc, mut i) = (expr(c, ks[0]), 1);
            while i + 1 < ks.len() {
                acc = bin_e(op, acc, expr(c, ks[i + 1]), sp);
                i += 2;
                if i + 1 < ks.len() {
                    let Some(next_op) = bop(cx.trim(ks[i])) else {
                        break;
                    };
                    op = next_op;
                }
            }
            return acc;
        }
    }
    let live: Vec<_> = ks
        .into_iter()
        .filter(|x| !in_words("( ) ; ,", cx.trim(*x)))
        .collect();
    if live.len() == 1 {
        expr(c, live[0])
    } else {
        lit_or_id(cx.lang, text, sp)
    }
}

fn csharp_interp(lang: &str, text: &str, sp: Span) -> HirExpr {
    let inn = text
        .trim_start_matches("$@")
        .trim_start_matches("@$")
        .trim_start_matches('$')
        .trim_matches('"');
    let (mut parts, mut buf, mut chars, mut has_e) =
        (Vec::new(), String::new(), inn.chars().peekable(), false);
    while let Some(ch) = chars.next() {
        if ch == '{' && chars.peek() != Some(&'{') {
            if !buf.is_empty() {
                parts.push(HirTemplatePart::Literal(std::mem::take(&mut buf)));
            }
            let (mut ex, mut dp) = (String::new(), 1usize);
            for ec in chars.by_ref() {
                if ec == '{' {
                    dp += 1;
                } else if ec == '}' {
                    dp -= 1;
                    if dp == 0 {
                        break;
                    }
                }
                ex.push(ec);
            }
            let es = ex.split(':').next().unwrap_or(&ex).trim();
            if !es.is_empty() {
                has_e = true;
                parts.push(HirTemplatePart::Expr(parse_mini_expr(lang, es, sp)));
            }
        } else if matches!((ch, chars.peek()), ('{', Some('{')) | ('}', Some('}'))) {
            chars.next();
            buf.push(ch);
        } else {
            buf.push(ch);
        }
    }
    if !buf.is_empty() {
        parts.push(HirTemplatePart::Literal(buf));
    }
    finish_tpl(parts, has_e, sp)
}

fn template(cx: Ctx<'_>, n: N<'_, '_>) -> HirExpr {
    let (sp, k, c) = (cx.span(n), n.kind(), cx.dn());
    if matches!(
        k,
        "adjacent_text_strings" | "adjacent_bytes_strings" | "concatenated_string"
    ) {
        let (mut parts, mut has_e) = (Vec::new(), false);
        for x in cx.ne(n) {
            append_tpl(expr(c, x), &mut parts, &mut has_e);
        }
        return finish_tpl(parts, has_e, sp);
    }
    if matches!(k, "command_substitution" | "heredoc_command_substitution") {
        return block(c, n)
            .into_iter()
            .find_map(|s| match s {
                HirStmt::Expr { expr: e, .. } => Some(e),
                _ => None,
            })
            .unwrap_or_else(|| lit_e(HirLiteral::Str(String::new()), sp));
    }
    if cx.is_php() {
        return php_tpl(c, n);
    }
    if cx.lang == "bash" && k == "double_quoted_string" {
        return bash_dq(c, n);
    }
    let (mut parts, mut has_e, mut st) = (Vec::new(), false, rev(cx.kids(n)));
    while let Some(x) = st.pop() {
        match x.kind() {
            "formatted_string_parts" | "formatted_string_part" | "template_parts" => {
                st.extend(rev(cx.kids(x)))
            }
            "formatted_field" | "template_substitution" => {
                if let Some(inn) = cx.first_not(x, "{ } ${ ! :") {
                    let inn = if inn.kind() == "formatted_field_expression" {
                        cx.ne(inn).into_iter().next().unwrap_or(inn)
                    } else {
                        inn
                    };
                    has_e = true;
                    parts.push(HirTemplatePart::Expr(expr(c, inn)));
                }
            }
            tk if in_words(TPL_TEXT_K, tk) && !cx.text(x).is_empty() => {
                push_lit(&mut parts, cx.text(x).into())
            }
            _ => {}
        }
    }
    finish_tpl(parts, has_e, sp)
}

fn php_tpl(cx: Ctx<'_>, n: N<'_, '_>) -> HirExpr {
    let (sp, c) = (cx.span(n), cx.dn());
    if n.kind() == "nowdoc" {
        return lit_e(
            HirLiteral::Str(
                cx.child(n, "nowdoc_body")
                    .map(|b| cx.text(b).into())
                    .unwrap_or_default(),
            ),
            sp,
        );
    }
    let (mut leaves, mut st) = (Vec::new(), rev(cx.kids(n)));
    while let Some(x) = st.pop() {
        if in_words(
            "double_string_body double_string_part heredoc_body heredoc_part",
            x.kind(),
        ) {
            st.extend(rev(cx.kids(x)));
        } else if !in_words(PHP_TPL_SKIP, x.kind()) {
            leaves.push(x);
        }
    }
    let (mut parts, mut has_e, mut i) = (Vec::new(), false, 0);
    while i < leaves.len() {
        let cur = leaves[i];
        match cur.kind() {
            "double_string_dollar" => {
                if let Some(&nxt) = leaves.get(i + 1)
                    && nxt.kind() == "double_string_text"
                {
                    let nt = cx.text(nxt);
                    let len = nt
                        .bytes()
                        .take_while(|b| b.is_ascii_alphanumeric() || *b == b'_')
                        .count();
                    if len > 0
                        && (nt.as_bytes()[0].is_ascii_alphabetic() || nt.as_bytes()[0] == b'_')
                    {
                        has_e = true;
                        let id = norm_id(cx.lang, &format!("${}", &nt[..len]));
                        parts.push(HirTemplatePart::Expr(id_e(
                            id,
                            cx.span(cur).merge(cx.span(nxt)),
                        )));
                        if len < nt.len() {
                            push_lit(&mut parts, nt[len..].into());
                        }
                        i += 2;
                        continue;
                    }
                }
                push_lit(&mut parts, "$".into());
            }
            "heredoc_simple_variable" => {
                has_e = true;
                parts.push(HirTemplatePart::Expr(id_e(
                    norm_id(cx.lang, cx.trim(cur)),
                    cx.span(cur),
                )));
            }
            "heredoc_postfix_expression" | "heredoc_interpolation" => {
                has_e = true;
                parts.push(HirTemplatePart::Expr(expr(c, cur)));
            }
            "double_string_text" | "heredoc_text" | "nowdoc_newline"
                if !cx.text(cur).is_empty() =>
            {
                push_lit(&mut parts, cx.text(cur).into())
            }
            _ => {}
        }
        i += 1;
    }
    if !has_e && let Some(u) = unescape_string(cx.lang, cx.trim(n)) {
        return lit_e(HirLiteral::Str(u), sp);
    }
    finish_tpl(parts, has_e, sp)
}

fn postfix(cx: Ctx<'_>, n: N<'_, '_>) -> HirExpr {
    let (sp, ks, c) = (cx.span(n), cx.ne(n), cx.dn());
    if ks.is_empty() {
        return lit_e(HirLiteral::Null, sp);
    }
    if cx.is_php() && cx.trim(ks[0]) == "\\" && ks.len() >= 2 {
        let mut acc = id_e(norm_id(cx.lang, cx.trim(ks[1])), cx.span(ks[1]));
        for &x in &ks[2..] {
            if !matches!(cx.trim(x), "\\" | "") {
                acc = fld_e(acc, cx.trim(x).into(), false, sp);
            }
        }
        return acc;
    }
    let (mut acc, mut i, mut opt) = (expr(c, ks[0]), 1, false);
    while i < ks.len() {
        let (cur, ck, ct, cr) = (ks[i], ks[i].kind(), cx.trim(ks[i]), cx.role(ks[i]));
        match (ck, ct, cr) {
            (_, "?", _) if i + 1 < ks.len() => {
                opt = true;
                i += 1;
            }
            (_, "?." | "?->", _) => {
                opt = true;
                if let Some(&r) = ks.get(i + 1)
                    && !matches!(cx.trim(r), "[" | "(")
                    && cx.role(r) != SyntaxRole::ArgList
                {
                    acc = fld_e(acc, cx.trim(r).into(), true, sp);
                    opt = false;
                    i += 2;
                } else {
                    i += 1;
                }
            }
            (_, "." | "->" | "::" | "\\", _) => {
                if let Some(&r) = ks.get(i + 1) {
                    if r.kind() == "type_arguments" {
                        i += 2;
                    } else if cx.trim(r) == "(" && i + 3 < ks.len() && cx.trim(ks[i + 3]) == ")" {
                        acc = cast_e(acc, cx.trim(ks[i + 2]).into(), sp);
                        opt = false;
                        i += 4;
                    } else {
                        acc = fld_e(acc, cx.trim(r).trim_start_matches('$').into(), opt, sp);
                        opt = false;
                        i += 2;
                    }
                } else {
                    i += 1;
                }
            }
            ("nullsafe_member_access", _, _) => {
                let f = cx
                    .first_not(cur, "?->")
                    .map(|x| cx.trim(x).into())
                    .unwrap_or_default();
                acc = fld_e(acc, f, true, sp);
                i += 1;
            }
            (_, _, SyntaxRole::ArgList) => {
                acc = call_e(acc, args_list(c, cur), false, opt, sp);
                opt = false;
                i += 1;
            }
            (_, "(", _) => {
                let (a, nxt) = paren_args(c, &ks, i);
                acc = call_e(acc, a, false, opt, sp);
                opt = false;
                i = nxt;
            }
            (_, "[", _) => {
                let cl = match_delim(cx, &ks, i, "[", "]");
                let ix = if cl > i + 1 {
                    expr(c, ks[i + 1])
                } else {
                    lit_e(HirLiteral::Null, sp)
                };
                acc = idx_e(acc, ix, opt, sp);
                opt = false;
                i = cl + 1;
            }
            (_, _, SyntaxRole::Template) => {
                acc = call_e(acc, vec![pos_arg(template(c, cur))], false, opt, sp);
                opt = false;
                i += 1;
            }
            (_, "++" | "--", _) => {
                acc = inc_dec(acc, ct, sp);
                i += 1;
            }
            ("qualified_tail", _, _) => {
                if let Some(id) = cx.first_not(cur, ".") {
                    acc = fld_e(acc, cx.trim(id).into(), opt, sp);
                    opt = false;
                }
                i += 1;
            }
            _ => i += 1,
        }
    }
    acc
}

fn match_delim(cx: Ctx<'_>, ks: &[N<'_, '_>], st: usize, op: &str, cl: &str) -> usize {
    let mut dp = 0usize;
    for (j, &c) in ks.iter().enumerate().skip(st) {
        if cx.trim(c) == op {
            dp += 1;
        } else if cx.trim(c) == cl {
            dp = dp.saturating_sub(1);
            if dp == 0 {
                return j;
            }
        }
    }
    ks.len().saturating_sub(1)
}

fn paren_args(cx: Ctx<'_>, ks: &[N<'_, '_>], i: usize) -> (Vec<HirArg>, usize) {
    let cl = match_delim(cx, ks, i, "(", ")");
    let mut out = Vec::new();
    for &x in &ks[i + 1..cl] {
        if cx.role(x) == SyntaxRole::ArgList {
            out.extend(args_list(cx, x));
        } else if cx.trim(x) != "," {
            out.push(arg(cx, x));
        }
    }
    (out, cl + 1)
}

fn args_list(cx: Ctx<'_>, n: N<'_, '_>) -> Vec<HirArg> {
    let (mut out, c) = (Vec::new(), cx.dn());
    for x in cx.flat(cx.ne(n), ARG_FLAT) {
        if !in_words("( ) ,", cx.trim(x)) {
            out.push(arg(c, x));
        }
    }
    out
}

fn arg(cx: Ctx<'_>, n: N<'_, '_>) -> HirArg {
    let (ks, c) = (cx.ne(n), cx.dn());
    if (ks.len() >= 2 && matches!(cx.trim(ks[0]), "*" | "**" | "..."))
        || matches!(n.kind(), "spread_element" | "starred_expression")
    {
        let inn = cx.first_not(n, "* ** ...").unwrap_or(n);
        return HirArg {
            name: None,
            value: expr(c, inn),
            is_spread: true,
        };
    }
    if ks.len() == 3 && matches!(cx.trim(ks[1]), "=" | ":") && is_ident_text(cx.trim(ks[0])) {
        return HirArg {
            name: Some(cx.trim(ks[0]).into()),
            value: expr(c, ks[2]),
            is_spread: false,
        };
    }
    pos_arg(expr(c, n))
}

fn rust_macro_args(cx: Ctx<'_>, grp: N<'_, '_>) -> Vec<HirArg> {
    let (mut args, mut ch, c) = (Vec::new(), Vec::new(), cx.dn());
    let flush = |ch: &mut Vec<N<'_, '_>>, args: &mut Vec<HirArg>| {
        if ch.len() == 1 {
            args.push(pos_arg(expr(c, ch[0])));
        } else if !ch.is_empty() {
            let sp = cx.span(ch[0]).merge(cx.span(*ch.last().unwrap()));
            let raw = cx
                .src
                .get(sp.start as usize..sp.end as usize)
                .unwrap_or("")
                .trim();
            args.push(pos_arg(parse_mini_expr(cx.lang, raw, sp)));
        }
        ch.clear();
    };
    for t in collect_matching(grp, |x| x.kind() == "macro_token_tree") {
        if cx.trim(t) == "," {
            flush(&mut ch, &mut args);
        } else {
            ch.push(t);
        }
    }
    flush(&mut ch, &mut args);
    args
}

fn new_expr(cx: Ctx<'_>, n: N<'_, '_>) -> HirExpr {
    let (sp, ks, c, mut callee, mut args, mut i) =
        (cx.span(n), cx.ne(n), cx.dn(), None, Vec::new(), 0);
    while i < ks.len() {
        let (x, ct, cr) = (ks[i], cx.trim(ks[i]), cx.role(ks[i]));
        match (ct, cr) {
            ("new" | "new_expression_prefix", _) => i += 1,
            (_, SyntaxRole::ArgList) => {
                args.extend(args_list(c, x));
                i += 1;
            }
            ("(", _) => {
                let (a, nxt) = paren_args(c, &ks, i);
                args.extend(a);
                i = nxt;
            }
            _ if callee.is_none()
                && !in_words("{ } [ ]", ct)
                && !in_words(
                    "opt_anon_body struct_expression_fields literal_value",
                    x.kind(),
                ) =>
            {
                callee = Some(if cr == SyntaxRole::TypeNode || x.kind() == "new_type_id" {
                    parse_mini_expr(
                        cx.lang,
                        ct.split('<').next().unwrap_or(ct).trim(),
                        cx.span(x),
                    )
                } else {
                    expr(c, x)
                });
                i += 1;
            }
            _ => {
                if in_words(NEW_INIT_K, x.kind()) {
                    args.push(pos_arg(if ct.contains(':') {
                        map_expr(c, x)
                    } else {
                        list_expr(c, x)
                    }));
                }
                i += 1;
            }
        }
    }
    call_e(
        callee.unwrap_or_else(|| id_e("Object", sp)),
        args,
        true,
        false,
        sp,
    )
}

fn closure(cx: Ctx<'_>, n: N<'_, '_>) -> HirExpr {
    let (sp, c, mut params, mut body) = (cx.span(n), cx.dn(), Vec::new(), Vec::new());
    let (mut is_async, mut after, mut pipes) = (false, false, false);
    for x in cx.ne(n) {
        let (ck, ct, cr) = (x.kind(), cx.trim(x), cx.role(x));
        match (ct, cr) {
            ("async", _) => is_async = true,
            (s, _) if in_words("lambda fn function func move", s) => {}
            ("|", _) if cx.lang == "rust" => {
                pipes = !pipes;
                after |= !pipes;
            }
            ("||", _) if cx.lang == "rust" => after = true,
            ("=>" | "->", _) => after = true,
            (":", _) if cx.lang == "python" => after = true,
            (_, SyntaxRole::ParamList) if !after => params.extend(params_list(c, x)),
            _ if !after && ck == "closure_parameters" => params.extend(params_list(c, x)),
            _ if !after
                && (cr == SyntaxRole::Param || in_words(ID_K, ck) || in_words(BIND_K, ck)) =>
            {
                params.extend(param(c, x))
            }
            (_, SyntaxRole::Block) if !after => body = block(c, x),
            _ if after => {
                let inn = if matches!(ck, "arrow_body" | "lambda_body") {
                    cx.ne(x).into_iter().next().unwrap_or(x)
                } else {
                    x
                };
                if cx.role(inn) == SyntaxRole::Block {
                    body = block(c, inn);
                } else {
                    body.push(HirStmt::Return {
                        value: Some(expr(c, inn)),
                        span: cx.span(inn),
                    });
                }
                break;
            }
            _ => {}
        }
    }
    HirExpr::Closure {
        params,
        body,
        is_async,
        span: sp,
    }
}

fn list_expr(cx: Ctx<'_>, n: N<'_, '_>) -> HirExpr {
    let c = cx.dn();
    if n.kind() == "array_literal" && find_first(n, |x| cx.trim(x) == "=>").is_some() {
        return map_expr(c, n);
    }
    let mut elements = Vec::new();
    for x in cx.flat(cx.ne(n), LIST_FLAT) {
        if in_words("[ ] ( ) { } , array", cx.trim(x)) {
            continue;
        }
        if in_words(COMP_K, x.kind()) {
            if let Some(it) = find_first(x, |y| y.kind() == "comprehension_iterable") {
                elements.push(expr(c, it));
            }
        } else {
            elements.push(expr(c, x));
        }
    }
    HirExpr::List {
        elements,
        span: cx.span(n),
    }
}

fn map_expr(cx: Ctx<'_>, n: N<'_, '_>) -> HirExpr {
    let (mut entries, c) = (Vec::new(), cx.dn());
    for x in cx.flat(cx.ne(n), MAP_FLAT) {
        let (ck, ct) = (x.kind(), cx.trim(x));
        if in_words("{ } [ ] , array ( )", ct) {
            continue;
        }
        if in_words(MAP_ENTRY_K, ck) {
            let pk = cx.ne(x);
            if let Some(s) = cx.pos_w(&pk, ": =>")
                && s > 0
                && s + 1 < pk.len()
            {
                entries.push((Some(expr(c, pk[0])), expr(c, pk[s + 1])));
            } else if let Some(&o) = pk.first() {
                entries.push((
                    Some(lit_e(HirLiteral::Str(cx.trim(o).into()), cx.span(o))),
                    expr(c, o),
                ));
            }
        } else if ck == "shorthand_property" {
            let k = norm_id(cx.lang, ct);
            entries.push((
                Some(lit_e(HirLiteral::Str(k.clone()), cx.span(x))),
                id_e(k, cx.span(x)),
            ));
        } else if ck == "spread_property" || ct.starts_with("...") {
            entries.push((None, expr(c, cx.first_not(x, "...").unwrap_or(x))));
        } else {
            entries.push((None, expr(c, x)));
        }
    }
    HirExpr::Map {
        entries,
        span: cx.span(n),
    }
}

// =============================================================================
// 5. Compact Bash Shell Lowerer
// =============================================================================

fn shell_source(cx: Ctx<'_>, n: N<'_, '_>, out: &mut Vec<HirImport>) -> bool {
    let ws = collect_matching(n, |x| x.kind() == "word");
    if ws.len() >= 2 && matches!(cx.trim(ws[0]), "source" | ".") {
        let module = cx
            .trim(ws[1])
            .trim_matches(|c| matches!(c, '"' | '\''))
            .into();
        out.push(HirImport {
            module,
            names: Vec::new(),
            span: cx.span(n),
        });
        return true;
    }
    false
}

fn shell_cmd(cx: Ctx<'_>, n: N<'_, '_>) -> Vec<HirStmt> {
    let (mut assigns, mut ws, c) = (Vec::new(), Vec::new(), cx.dn());
    for x in cx.flat(cx.ne(n), SHELL_CMD_FLAT) {
        if x.kind() == "assignment" {
            assigns.push(x);
        } else if x.kind() == "word" {
            ws.push(x);
        }
    }
    let is_decl = ws
        .first()
        .is_some_and(|w| in_words("local export declare typeset readonly", cx.trim(*w)));
    let is_ro = ws.first().is_some_and(|w| cx.trim(*w) == "readonly");
    let mut out = Vec::new();
    for a in assigns {
        let ae = compound_expr(c, a);
        if is_decl
            && let HirExpr::AssignExpr {
                target,
                value,
                span,
                ..
            } = ae
        {
            out.push(var_stmt(target, None, Some(*value), is_ro, span));
        } else {
            out.push(assign_or_expr(ae));
        }
    }
    if is_decl || ws.is_empty() {
        return out;
    }
    if cx.trim(ws[0]) == "return" {
        out.push(HirStmt::Return {
            value: ws.get(1).map(|w| shell_word(c, *w)),
            span: cx.span(n),
        });
    } else {
        let args = ws[1..].iter().map(|w| pos_arg(shell_word(c, *w))).collect();
        out.push(expr_stmt(call_e(
            id_e(cx.trim(ws[0]), cx.span(ws[0])),
            args,
            false,
            false,
            cx.span(n),
        )));
    }
    out
}

fn has_direct_pipe(cx: Ctx<'_>, n: N<'_, '_>) -> bool {
    let mut st = vec![n];
    while let Some(c) = st.pop() {
        if matches!(c.kind(), "pipeline" | "pipeline_stages") {
            for s in c.children() {
                if cx.trim(s) == "|" && s.children().next().is_none() {
                    return true;
                }
                if s.kind() == "pipeline_stages" {
                    st.push(s);
                }
            }
        }
    }
    false
}

fn shell_pipe(cx: Ctx<'_>, n: N<'_, '_>) -> HirExpr {
    let (sp, c) = (cx.span(n), cx.dn());
    let mut it = collect_matching(n, |x| {
        matches!(
            x.kind(),
            "simple_command" | "extended_test" | "compound_command"
        )
    })
    .into_iter()
    .map(|s| expr(c, s));
    let Some(mut acc) = it.next() else {
        return lit_e(HirLiteral::Null, sp);
    };
    for s in it {
        acc = bin_e(BinOp::Pipeline, acc, s, sp);
    }
    acc
}

fn shell_test(cx: Ctx<'_>, n: N<'_, '_>) -> HirExpr {
    let (sp, c) = (cx.span(n), cx.dn());
    if n.kind() == "extended_test"
        && let Some(e) = cx.child(n, "test_expression")
    {
        return expr(c, e);
    }
    let ks = cx.ne(n);
    if ks.len() == 3 {
        let op = match cx.trim(ks[1]) {
            "=" | "-eq" => Some(BinOp::Eq),
            "-ne" => Some(BinOp::Ne),
            "-lt" => Some(BinOp::Lt),
            "-le" => Some(BinOp::Le),
            "-gt" => Some(BinOp::Gt),
            "-ge" => Some(BinOp::Ge),
            s => parse_bin_op(s),
        };
        if let Some(op) = op {
            return bin_e(op, expr(c, ks[0]), expr(c, ks[2]), sp);
        }
    }
    if ks.len() == 2 {
        return call_e(
            id_e(cx.trim(ks[0]), cx.span(ks[0])),
            vec![pos_arg(expr(c, ks[1]))],
            false,
            false,
            sp,
        );
    }
    ks.first()
        .map(|&f| expr(c, f))
        .unwrap_or_else(|| lit_e(HirLiteral::Bool(true), sp))
}

fn shell_word(cx: Ctx<'_>, n: N<'_, '_>) -> HirExpr {
    let (sp, c) = (cx.span(n), cx.dn());
    let pcs = cx.flat(vec![n], SHELL_WORD_FLAT);
    if pcs.len() == 1 {
        let p = pcs[0];
        return match p.kind() {
            "double_quoted_string" => bash_dq(c, p),
            "single_quoted_string" => {
                lit_e(HirLiteral::Str(cx.trim(p).trim_matches('\'').into()), sp)
            }
            "variable_expansion" | "parameter_expansion" => bash_var(cx, p),
            "command_substitution" => template(c, p),
            _ => lit_e(HirLiteral::Str(cx.trim(p).into()), sp),
        };
    }
    if pcs.is_empty() {
        return lit_e(HirLiteral::Str(cx.trim(n).into()), sp);
    }
    let (mut parts, mut has_e) = (Vec::new(), false);
    for p in pcs {
        append_tpl(shell_word(c, p), &mut parts, &mut has_e);
    }
    finish_tpl(parts, has_e, sp)
}

fn bash_dq(cx: Ctx<'_>, n: N<'_, '_>) -> HirExpr {
    let (sp, c, mut parts, mut ec, mut lc, mut st) = (
        cx.span(n),
        cx.dn(),
        Vec::new(),
        0usize,
        0usize,
        rev(cx.kids(n)),
    );
    while let Some(x) = st.pop() {
        match x.kind() {
            "double_quote_parts" => st.extend(rev(cx.kids(x))),
            "double_quote_text" if !cx.text(x).is_empty() => {
                lc += 1;
                push_lit(&mut parts, cx.text(x).into());
            }
            "variable_expansion" | "parameter_expansion" => {
                ec += 1;
                parts.push(HirTemplatePart::Expr(bash_var(cx, x)));
            }
            "command_substitution" => {
                ec += 1;
                parts.push(HirTemplatePart::Expr(template(c, x)));
            }
            _ => {}
        }
    }
    if ec == 1
        && lc == 0
        && let Some(HirTemplatePart::Expr(e)) = parts.pop()
    {
        return e;
    }
    finish_tpl(parts, ec > 0, sp)
}

fn bash_var(cx: Ctx<'_>, n: N<'_, '_>) -> HirExpr {
    let t = cx.trim(n);
    let inn = t
        .strip_prefix("${")
        .and_then(|s| s.strip_suffix('}'))
        .map(|s| {
            s.split([':', '-', '+', '=', '?', '/', '#', '%'])
                .next()
                .unwrap_or(s)
        })
        .unwrap_or_else(|| t.trim_start_matches('$'));
    let nm = if inn.chars().all(|c| c.is_ascii_digit()) || matches!(inn, "@" | "*") {
        format!("${inn}")
    } else {
        inn.into()
    };
    id_e(nm, cx.span(n))
}

// =============================================================================
// 6. Shared Pure-Syntax Helpers & Constructors (used by `universal` & `flat`)
// =============================================================================

fn rev<T>(mut v: Vec<T>) -> Vec<T> {
    v.reverse();
    v
}

fn id_or_wild(s: String) -> HirTarget {
    if s == "_" {
        HirTarget::Wildcard
    } else {
        HirTarget::Ident(s)
    }
}

fn add_fields(stmts: Vec<HirStmt>, out: &mut Vec<HirField>) {
    for s in stmts {
        if let HirStmt::VarDecl {
            target: HirTarget::Ident(n),
            ty,
            init,
            is_const,
            span,
        } = s
        {
            out.push(field_new(n, ty, init, is_const, span));
        }
    }
}

fn push_lit(parts: &mut Vec<HirTemplatePart>, s: String) {
    if let Some(HirTemplatePart::Literal(p)) = parts.last_mut() {
        p.push_str(&s);
    } else {
        parts.push(HirTemplatePart::Literal(s));
    }
}

fn append_tpl(e: HirExpr, parts: &mut Vec<HirTemplatePart>, has_e: &mut bool) {
    match e {
        HirExpr::Lit {
            value: HirLiteral::Str(s),
            ..
        } => push_lit(parts, s),
        HirExpr::Template { parts: tp, .. } => {
            for p in tp {
                match p {
                    HirTemplatePart::Literal(s) => push_lit(parts, s),
                    HirTemplatePart::Expr(x) => {
                        *has_e = true;
                        parts.push(HirTemplatePart::Expr(x));
                    }
                }
            }
        }
        other => {
            *has_e = true;
            parts.push(HirTemplatePart::Expr(other));
        }
    }
}

fn finish_tpl(parts: Vec<HirTemplatePart>, has_e: bool, sp: Span) -> HirExpr {
    if has_e {
        HirExpr::Template { parts, span: sp }
    } else {
        let s: String = parts
            .into_iter()
            .filter_map(|p| match p {
                HirTemplatePart::Literal(s) => Some(s),
                _ => None,
            })
            .collect();
        lit_e(HirLiteral::Str(s), sp)
    }
}

fn norm_id(lang: &str, raw: &str) -> String {
    let t = raw.trim();
    if matches!(lang, "php" | "php_only") {
        let t = t.strip_prefix('\\').unwrap_or(t);
        return if t.starts_with('$') && !in_words(PHP_SG, t) {
            t.trim_start_matches('$').into()
        } else {
            t.into()
        };
    }
    t.into()
}

fn lit_or_id(lang: &str, t: &str, sp: Span) -> HirExpr {
    parse_literal(lang, t)
        .map(|v| lit_e(v, sp))
        .unwrap_or_else(|| id_e(norm_id(lang, t), sp))
}

fn parse_mini_expr(lang: &str, t: &str, sp: Span) -> HirExpr {
    let t = t.trim();
    if let Some(v) = parse_literal(lang, t) {
        return lit_e(v, sp);
    }
    if let Some((b, f)) = t.rsplit_once('.') {
        return fld_e(parse_mini_expr(lang, b, sp), f.trim().into(), false, sp);
    }
    id_e(norm_id(lang, t), sp)
}

pub(crate) fn is_test_annotation(ann: &str) -> bool {
    let l = ann.trim().to_ascii_lowercase();
    "@test @pytest.mark. @parameterizedtest @repeatedtest @theory #[test #[tokio::test #[async_std::test #[actix_rt::test #[actix_web::test #[wasm_bindgen_test #[bench [fact [theory [test] [test( [testmethod [testcase [datarow"
        .split_ascii_whitespace().any(|p| l.starts_with(p))
}

fn is_test_fn(lang: &str, anns: &[String], params: &[HirParam]) -> bool {
    anns.iter().any(|a| is_test_annotation(a))
        || (lang == "go"
            && params.iter().any(|p| {
                p.ty.as_deref().is_some_and(|t| {
                    t.contains("testing.T") || t.contains("testing.B") || t.contains("testing.F")
                })
            }))
}

pub(crate) fn find_first<'t, 'g>(
    n: N<'t, 'g>,
    pred: impl Fn(N<'t, 'g>) -> bool,
) -> Option<N<'t, 'g>> {
    let mut st = vec![n];
    while let Some(c) = st.pop() {
        if pred(c) {
            return Some(c);
        }
        st.extend(rev(c.children().collect()));
    }
    None
}

pub(crate) fn collect_matching<'t, 'g>(
    root: N<'t, 'g>,
    pred: impl Fn(N<'t, 'g>) -> bool,
) -> Vec<N<'t, 'g>> {
    let (mut out, mut st) = (Vec::new(), vec![root]);
    while let Some(c) = st.pop() {
        if pred(c) {
            out.push(c);
        } else {
            st.extend(rev(c.children().collect()));
        }
    }
    out
}

pub(crate) fn flatten_kinds<'t, 'g>(root: N<'t, 'g>, kinds: &[&str]) -> Vec<N<'t, 'g>> {
    collect_matching(root, |c| !kinds.contains(&c.kind()))
}

pub(crate) fn parse_int_lit(raw: &str) -> Option<i64> {
    let s = raw.trim().replace('_', "");
    let mut t = s.as_str();
    for sfx in "i128 u128 isize usize i64 u64 i32 u32 i16 u16 i8 u8 ull ULL llu LLU ll LL ul UL lu LU u U l L n".split_ascii_whitespace() {
        if let Some(h) = t.strip_suffix(sfx) && !h.is_empty() { t = h; break; }
    }
    if let Some(h) = t.strip_prefix("0x").or_else(|| t.strip_prefix("0X")) {
        return i64::from_str_radix(h, 16).ok();
    }
    if let Some(b) = t.strip_prefix("0b").or_else(|| t.strip_prefix("0B")) {
        return i64::from_str_radix(b, 2).ok();
    }
    if let Some(o) = t.strip_prefix("0o").or_else(|| t.strip_prefix("0O")) {
        return i64::from_str_radix(o, 8).ok();
    }
    t.parse::<i64>().ok()
}

pub(crate) fn parse_literal(lang: &str, raw: &str) -> Option<HirLiteral> {
    let t = raw.trim();
    match t {
        "" => return None,
        "true" | "True" | "TRUE" => return Some(HirLiteral::Bool(true)),
        "false" | "False" | "FALSE" => return Some(HirLiteral::Bool(false)),
        "null" | "None" | "nil" | "NULL" | "nullptr" | "undefined" => {
            return Some(HirLiteral::Null);
        }
        _ => {}
    }
    if let Some(s) = unescape_string(lang, t) {
        return Some(HirLiteral::Str(s));
    }
    if let Some((pattern, flags)) = parse_regex_literal(lang, t) {
        return Some(HirLiteral::Regex { pattern, flags });
    }
    if let Some(i) = parse_int_lit(t) {
        return Some(HirLiteral::Int(i));
    }
    let f = t.replace('_', "");
    let f = f
        .strip_suffix("f64")
        .or_else(|| f.strip_suffix("f32"))
        .or_else(|| f.strip_suffix(['f', 'F', 'd', 'D', 'm', 'M']))
        .unwrap_or(&f);
    (f.contains('.') || f.contains('e') || f.contains('E'))
        .then(|| f.parse::<f64>().ok())
        .flatten()
        .map(HirLiteral::Float)
}

pub(crate) fn parse_assign_op(op: &str) -> Option<AssignOp> {
    Some(match op.trim() {
        "=" | ":=" => AssignOp::Assign,
        "+=" => AssignOp::AddAssign,
        "-=" => AssignOp::SubAssign,
        "*=" => AssignOp::MulAssign,
        "/=" | "//=" => AssignOp::DivAssign,
        "%=" => AssignOp::ModAssign,
        ".=" => AssignOp::ConcatAssign,
        "|=" | "||=" => AssignOp::BitOrAssign,
        "&=" | "&&=" => AssignOp::BitAndAssign,
        "??=" => AssignOp::NullCoalesceAssign,
        _ => return None,
    })
}

pub(crate) fn parse_bin_op(op: &str) -> Option<BinOp> {
    Some(match op.trim() {
        "+" => BinOp::Add,
        "-" => BinOp::Sub,
        "*" | "**" => BinOp::Mul,
        "/" | "//" => BinOp::Div,
        "%" => BinOp::Mod,
        "==" | "===" => BinOp::Eq,
        "!=" | "!==" | "<>" => BinOp::Ne,
        "<" => BinOp::Lt,
        "<=" => BinOp::Le,
        ">" => BinOp::Gt,
        ">=" => BinOp::Ge,
        "&&" | "and" => BinOp::And,
        "||" | "or" => BinOp::Or,
        "&" => BinOp::BitAnd,
        "|" => BinOp::BitOr,
        "^" => BinOp::BitXor,
        "<<" => BinOp::Shl,
        ">>" | ">>>" => BinOp::Shr,
        "in" => BinOp::In,
        "not in" => BinOp::NotIn,
        "is" | "instanceof" => BinOp::Is,
        "is not" => BinOp::IsNot,
        "=~" => BinOp::RegexMatch,
        "!~" => BinOp::RegexNotMatch,
        "??" | "?:" => BinOp::NullCoalesce,
        "|>" => BinOp::Pipeline,
        _ => return None,
    })
}

pub(crate) fn parse_unary_op(op: &str) -> Option<UnaryOp> {
    Some(match op.trim() {
        "-" => UnaryOp::Neg,
        "!" | "not" => UnaryOp::Not,
        "~" => UnaryOp::BitNot,
        "+" => UnaryOp::Plus,
        _ => return None,
    })
}

pub(crate) fn expr_to_target(expr: HirExpr) -> HirTarget {
    match expr {
        HirExpr::Ident { name, .. } => id_or_wild(name),
        HirExpr::Field { base, field, .. } => HirTarget::Field { base, field },
        HirExpr::Index { base, index, .. } => HirTarget::Index { base, index },
        HirExpr::List { elements, .. } => {
            HirTarget::Destructure(elements.into_iter().map(expr_to_target).collect())
        }
        HirExpr::Deref { expr, .. } => expr_to_target(*expr),
        HirExpr::Raw { text, .. } => id_or_wild(text.trim().into()),
        _ => HirTarget::Wildcard,
    }
}

pub(crate) fn is_ident_text(s: &str) -> bool {
    let mut c = s.chars();
    c.next()
        .is_some_and(|x| x.is_alphabetic() || x == '_' || x == '$')
        && c.all(|x| x.is_alphanumeric() || x == '_' || x == '$')
}

fn assign_e(target: HirTarget, op: AssignOp, v: HirExpr, span: Span) -> HirExpr {
    HirExpr::AssignExpr {
        target,
        op,
        value: Box::new(v),
        span,
    }
}
fn var_stmt(
    target: HirTarget,
    ty: Option<String>,
    init: Option<HirExpr>,
    is_const: bool,
    span: Span,
) -> HirStmt {
    HirStmt::VarDecl {
        target,
        ty,
        init,
        is_const,
        span,
    }
}
fn cast_e(e: HirExpr, ty: String, span: Span) -> HirExpr {
    HirExpr::Cast {
        expr: Box::new(e),
        ty,
        span,
    }
}
fn tern_e(c: HirExpr, t: HirExpr, e: HirExpr, span: Span) -> HirExpr {
    HirExpr::Ternary {
        cond: Box::new(c),
        then_expr: Box::new(t),
        else_expr: Box::new(e),
        span,
    }
}
pub(crate) fn lit_e(value: HirLiteral, span: Span) -> HirExpr {
    HirExpr::Lit { value, span }
}
pub(crate) fn id_e(name: impl Into<String>, span: Span) -> HirExpr {
    HirExpr::Ident {
        name: name.into(),
        span,
    }
}
pub(crate) fn raw_e(text: impl Into<String>, span: Span) -> HirExpr {
    HirExpr::Raw {
        text: text.into(),
        span,
    }
}
pub(crate) fn fld_e(b: HirExpr, field: String, optional: bool, span: Span) -> HirExpr {
    HirExpr::Field {
        base: Box::new(b),
        field,
        optional,
        span,
    }
}
pub(crate) fn idx_e(b: HirExpr, i: HirExpr, optional: bool, span: Span) -> HirExpr {
    HirExpr::Index {
        base: Box::new(b),
        index: Box::new(i),
        optional,
        span,
    }
}
pub(crate) fn call_e(
    c: HirExpr,
    args: Vec<HirArg>,
    is_new: bool,
    optional: bool,
    span: Span,
) -> HirExpr {
    HirExpr::Call {
        callee: Box::new(c),
        args,
        is_new,
        optional,
        span,
    }
}
pub(crate) fn bin_e(op: BinOp, l: HirExpr, r: HirExpr, span: Span) -> HirExpr {
    HirExpr::Binary {
        op,
        left: Box::new(l),
        right: Box::new(r),
        span,
    }
}
pub(crate) fn un_e(op: UnaryOp, o: HirExpr, span: Span) -> HirExpr {
    HirExpr::Unary {
        op,
        operand: Box::new(o),
        span,
    }
}
pub(crate) fn pos_arg(value: HirExpr) -> HirArg {
    HirArg {
        name: None,
        value,
        is_spread: false,
    }
}
pub(crate) fn expr_stmt(expr: HirExpr) -> HirStmt {
    let span = expr.span();
    HirStmt::Expr { expr, span }
}
pub(crate) fn assign_or_expr(expr: HirExpr) -> HirStmt {
    match expr {
        HirExpr::AssignExpr {
            target,
            op,
            value,
            span,
        } => HirStmt::Assign {
            target,
            op,
            value: *value,
            span,
        },
        o => expr_stmt(o),
    }
}
pub(crate) fn param_new(
    name: String,
    ty: Option<String>,
    default: Option<HirExpr>,
    span: Span,
) -> HirParam {
    HirParam {
        name,
        ty,
        annotations: Vec::new(),
        default,
        span,
    }
}
pub(crate) fn field_new(
    name: String,
    ty: Option<String>,
    init: Option<HirExpr>,
    is_const: bool,
    span: Span,
) -> HirField {
    HirField {
        name,
        ty,
        init,
        is_const,
        span,
    }
}
pub(crate) fn class_new(
    name: String,
    bases: Vec<String>,
    annotations: Vec<String>,
    fields: Vec<HirField>,
    methods: Vec<HirFn>,
    span: Span,
) -> HirClass {
    HirClass {
        name,
        bases,
        annotations,
        fields,
        methods,
        span,
    }
}
pub(crate) fn fn_new(name: String, cls: Option<&str>, span: Span) -> HirFn {
    HirFn {
        name,
        class_name: cls.map(str::to_string),
        params: Vec::new(),
        return_ty: None,
        annotations: Vec::new(),
        is_method: cls.is_some(),
        is_constructor: false,
        is_async: false,
        is_test: false,
        body: Vec::new(),
        span,
    }
}
pub(crate) fn loop_new(
    cond: Option<HirExpr>,
    iter_var: Option<HirTarget>,
    iter_expr: Option<HirExpr>,
    body: Vec<HirStmt>,
    is_do_while: bool,
    span: Span,
) -> HirStmt {
    HirStmt::Loop {
        init: None,
        cond,
        update: None,
        iter_var,
        iter_expr,
        body,
        is_do_while,
        span,
    }
}
