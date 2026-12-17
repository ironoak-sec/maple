//! Pure syntactic C/C++ inline local function-pointer declarator recovery & lowering.
//!
//! Handles ISO C/C++ inline function-pointer declarations of the form
//! `RetType (*name)(ParamTypes...) [= init];`:
//! - In C, `ironoak-hir` drops `declaration` nodes using `ordinary_function_pointer_declarator`,
//!   so we recover them from the function's C CST (fast-pathed when the function contains no `(*`)
//!   with exact `compound_statement` scoping and source-order interleaving.
//! - In C++, `ironoak-hir` lowers `void (*fp)(char *) = fn;` as `Assign { target: Wildcard, .. }`
//!   and uninitialized `void (*fp)(char *);` as `Expr(Call { .. })`, both of which carry the exact
//!   declaration span in `source`.

use ironoak::NodeRef;
use ironoak_hir::{HirExpr, Span};

use crate::ir::{MirInstKind, MirType, Operand, Place, Rvalue};

use super::preproc::{is_ident_continue, is_simple_ident, strip_outer_parens};
use super::stmt::LocalDecl;
use super::switch::with_cached_parser;
use super::{FnBuilder, slice_span, span_tuple};

#[derive(Clone, Debug)]
pub(super) struct PendingFnPtrDecl {
    pub(super) span: (u32, u32),
    pub(super) enclosing_block: (u32, u32),
    pub(super) is_outer_block: bool,
    pub(super) name: String,
    pub(super) init_rhs: Option<String>,
    pub(super) emitted: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct ParsedFnPtrDecl {
    pub(super) name: String,
    pub(super) init_rhs: Option<String>,
}

/// Scans a C function's CST for inline local function-pointer declarations
/// (`ordinary_function_pointer_declarator` inside `declaration`) that `ironoak-hir` dropped.
pub(super) fn extract_c_fn_ptr_decls(source: &str, fn_span: (u32, u32)) -> Vec<PendingFnPtrDecl> {
    let start = (fn_span.0 as usize).min(source.len());
    let end = (fn_span.1 as usize).min(source.len());
    if start >= end || !source.is_char_boundary(start) || !source.is_char_boundary(end) {
        return Vec::new();
    }
    let fn_text = &source[start..end];
    // Fast path: 99%+ of functions contain no function-pointer declarator.
    if !fn_text.contains('(') || !fn_text.contains('*') {
        return Vec::new();
    }

    with_cached_parser("c", |parser| {
        let Ok(tree) = parser.parse(fn_text) else {
            return Vec::new();
        };
        let mut out = Vec::new();
        walk_c_decls(tree.root(), fn_text, start, None, 0, &mut out);
        out
    })
    .unwrap_or_default()
}

fn walk_c_decls(
    node: NodeRef<'_, '_>,
    fn_text: &str,
    orig_base: usize,
    cur_block: Option<(u32, u32)>,
    block_depth: usize,
    out: &mut Vec<PendingFnPtrDecl>,
) {
    let kind = node.kind();
    if kind == "compound_statement" {
        let r = node.byte_range();
        let next_block = Some(((orig_base + r.start) as u32, (orig_base + r.end) as u32));
        for ch in node.children() {
            walk_c_decls(ch, fn_text, orig_base, next_block, block_depth + 1, out);
        }
        return;
    }

    if kind == "declaration"
        && let Some(block_span) = cur_block
        && has_direct_fn_ptr_declarator(node)
    {
        let r = node.byte_range();
        if r.start < r.end && r.end <= fn_text.len() {
            let decl_text = &fn_text[r.start..r.end];
            if let Some(parsed) = parse_c_fn_ptr_decl(decl_text) {
                out.push(PendingFnPtrDecl {
                    span: ((orig_base + r.start) as u32, (orig_base + r.end) as u32),
                    enclosing_block: block_span,
                    is_outer_block: block_depth == 1,
                    name: parsed.name,
                    init_rhs: parsed.init_rhs,
                    emitted: false,
                });
            }
        }
        return;
    }

    for ch in node.children() {
        walk_c_decls(ch, fn_text, orig_base, cur_block, block_depth, out);
    }
}

fn has_direct_fn_ptr_declarator(decl_node: NodeRef<'_, '_>) -> bool {
    for ch in decl_node.children() {
        match ch.kind() {
            "ordinary_function_pointer_declarator" => return true,
            "compound_statement" | "type_definition" => {}
            _ => {
                if has_direct_fn_ptr_declarator(ch) {
                    return true;
                }
            }
        }
    }
    false
}

/// Pure syntactic parser for C/C++ inline function-pointer declarators:
/// `<ret_type_specs> (* [qualifiers] <name>) (<param_list>) [= <init_expr>][;]`
pub(super) fn parse_c_fn_ptr_decl(slice: &str) -> Option<ParsedFnPtrDecl> {
    let s = slice.trim().trim_end_matches(';').trim();
    if s.is_empty() {
        return None;
    }

    // Reject typedefs and control-flow/jump statements.
    for kw in [
        "typedef", "return", "if", "while", "for", "switch", "case", "else", "do", "goto", "delete",
    ] {
        if starts_with_word(s, kw) {
            return None;
        }
    }

    let lp = s.find('(')?;
    let before = s[..lp].trim();
    // Must have a non-empty return-type specifier prefix (excludes calls like `(*fp)(x)`
    // and casts like `(void (*)(int))x`).
    if before.is_empty() || !is_valid_type_prefix(before) {
        return None;
    }

    let rp = find_matching_paren(s, lp)?;
    let inner = s[lp + 1..rp].trim();
    let name = extract_fn_ptr_name(inner)?;

    // Immediately after `(*name)` must be the parameter list `(...)`.
    let after_name = &s[rp + 1..];
    let ws_len = after_name.len() - after_name.trim_start().len();
    let param_lp = rp + 1 + ws_len;
    if !s[param_lp..].starts_with('(') {
        return None;
    }
    let param_rp = find_matching_paren(s, param_lp)?;

    let mut tail = s[param_rp + 1..].trim();
    // Allow trailing C++ `noexcept` specifier before `=` or end.
    if starts_with_word(tail, "noexcept") {
        tail = tail["noexcept".len()..].trim();
    }

    let init_rhs = if tail.is_empty() {
        None
    } else {
        let rest = tail.strip_prefix('=')?;
        if rest.starts_with('=') {
            return None;
        }
        let rhs = rest.trim();
        (!rhs.is_empty()).then(|| rhs.to_string())
    };

    Some(ParsedFnPtrDecl { name, init_rhs })
}

fn starts_with_word(s: &str, word: &str) -> bool {
    s.strip_prefix(word).is_some_and(|rest| {
        !rest
            .as_bytes()
            .first()
            .copied()
            .is_some_and(is_ident_continue)
    })
}

fn is_valid_type_prefix(prefix: &str) -> bool {
    let mut has_ident = false;
    for b in prefix.bytes() {
        if is_ident_continue(b) {
            has_ident = true;
        } else if !matches!(
            b,
            b' ' | b'\t' | b'\n' | b'\r' | b'*' | b'&' | b':' | b'<' | b'>'
        ) {
            return false;
        }
    }
    has_ident
}

fn find_matching_paren(s: &str, open_idx: usize) -> Option<usize> {
    let bytes = s.as_bytes();
    if bytes.get(open_idx) != Some(&b'(') {
        return None;
    }
    let mut depth = 0usize;
    let mut i = open_idx;
    while i < bytes.len() {
        match bytes[i] {
            b'(' => depth += 1,
            b')' => {
                depth -= 1;
                if depth == 0 {
                    return Some(i);
                }
            }
            b'"' | b'\'' => {
                let quote = bytes[i];
                i += 1;
                while i < bytes.len() {
                    if bytes[i] == b'\\' {
                        i += 1;
                    } else if bytes[i] == quote {
                        break;
                    }
                    i += 1;
                }
            }
            _ => {}
        }
        i += 1;
    }
    None
}

fn extract_fn_ptr_name(inner: &str) -> Option<String> {
    let mut rest = inner.trim();
    if !rest.starts_with('*') {
        return None;
    }
    while let Some(after) = rest.strip_prefix('*') {
        rest = after.trim_start();
    }
    // Strip optional pointer qualifiers / calling-convention tokens preceding the name.
    loop {
        let mut stripped = false;
        for qual in [
            "const",
            "volatile",
            "restrict",
            "__restrict",
            "__restrict__",
            "__cdecl",
            "__stdcall",
            "__fastcall",
            "WINAPI",
            "CALLBACK",
        ] {
            if starts_with_word(rest, qual) {
                rest = rest[qual.len()..].trim_start();
                stripped = true;
                break;
            }
        }
        if !stripped {
            break;
        }
    }
    is_simple_ident(rest).then(|| rest.to_string())
}

impl<'m, 'a> FnBuilder<'m, 'a> {
    /// Emits any pending C inline function-pointer declarations that belong to the same
    /// enclosing block and precede `stmt_span` in source order.
    pub(super) fn emit_pending_c_fn_ptr_decls_before(&mut self, stmt_span: Span) {
        if self.pending_c_fn_ptr_decls.is_empty() || stmt_span.start == 0 && stmt_span.end == 0 {
            return;
        }
        let len = self.pending_c_fn_ptr_decls.len();
        for idx in 0..len {
            let matches = {
                let d = &self.pending_c_fn_ptr_decls[idx];
                !d.emitted
                    && d.enclosing_block.0 <= stmt_span.start
                    && stmt_span.end <= d.enclosing_block.1
                    && d.span.0 < stmt_span.start
            };
            if matches {
                self.pending_c_fn_ptr_decls[idx].emitted = true;
                let (name, init_rhs, sp) = {
                    let d = &self.pending_c_fn_ptr_decls[idx];
                    (d.name.clone(), d.init_rhs.clone(), d.span)
                };
                self.emit_fn_ptr_local(name, init_rhs.as_deref(), None, sp);
            }
        }
    }

    /// Flushes any unemitted C inline function-pointer declarations belonging to `block_span`
    /// (e.g. a block whose last statement is an inline function-pointer declaration).
    pub(super) fn flush_pending_c_fn_ptr_decls_in_block(&mut self, block_span: (u32, u32)) {
        if self.pending_c_fn_ptr_decls.is_empty() || self.terminated {
            return;
        }
        let len = self.pending_c_fn_ptr_decls.len();
        for idx in 0..len {
            let matches = {
                let d = &self.pending_c_fn_ptr_decls[idx];
                !d.emitted && d.enclosing_block == block_span
            };
            if matches {
                self.pending_c_fn_ptr_decls[idx].emitted = true;
                let (name, init_rhs, sp) = {
                    let d = &self.pending_c_fn_ptr_decls[idx];
                    (d.name.clone(), d.init_rhs.clone(), d.span)
                };
                self.emit_fn_ptr_local(name, init_rhs.as_deref(), None, sp);
            }
        }
    }

    /// Flushes any unemitted outer-block C inline function-pointer declarations at function exit.
    pub(super) fn flush_outer_c_fn_ptr_decls(&mut self) {
        if self.pending_c_fn_ptr_decls.is_empty() || self.terminated {
            return;
        }
        let len = self.pending_c_fn_ptr_decls.len();
        for idx in 0..len {
            let matches = {
                let d = &self.pending_c_fn_ptr_decls[idx];
                !d.emitted && d.is_outer_block
            };
            if matches {
                self.pending_c_fn_ptr_decls[idx].emitted = true;
                let (name, init_rhs, sp) = {
                    let d = &self.pending_c_fn_ptr_decls[idx];
                    (d.name.clone(), d.init_rhs.clone(), d.span)
                };
                self.emit_fn_ptr_local(name, init_rhs.as_deref(), None, sp);
            }
        }
    }

    /// Attempts to lower a C/C++ inline function-pointer declaration that arrived as
    /// `HirStmt::Assign { target: Wildcard, .. }` or `HirStmt::Expr { .. }`.
    pub(super) fn try_lower_inline_fn_ptr_stmt(
        &mut self,
        span: Span,
        rhs_expr: Option<&HirExpr>,
        raw_text_fallback: Option<&str>,
    ) -> bool {
        if !matches!(self.mctx.lang, "c" | "cpp") {
            return false;
        }
        let slice = slice_span(self.mctx.source, span);
        let parsed =
            parse_c_fn_ptr_decl(slice).or_else(|| raw_text_fallback.and_then(parse_c_fn_ptr_decl));
        let Some(parsed) = parsed else {
            return false;
        };
        let sp = span_tuple(span);
        self.emit_fn_ptr_local(parsed.name, parsed.init_rhs.as_deref(), rhs_expr, sp);
        true
    }

    /// Lowers a function-pointer RHS expression or initializer text into an [`Operand`],
    /// resolving bare/address-of function identifiers cleanly to [`Operand::FnRef`].
    pub(super) fn lower_fn_ptr_rhs(
        &mut self,
        rhs_expr: Option<&HirExpr>,
        rhs_text: Option<&str>,
        sp: (u32, u32),
    ) -> Option<Operand> {
        if let Some(expr) = rhs_expr {
            match expr {
                HirExpr::Ident { name, .. } => {
                    return Some(self.resolve_fn_ptr_ident(name, sp));
                }
                HirExpr::AddressOf { expr: inner, .. } => {
                    if let HirExpr::Ident { name, .. } = inner.as_ref() {
                        return Some(self.resolve_fn_ptr_ident(name, sp));
                    }
                }
                _ => {}
            }
            return Some(self.lower_expr(expr));
        }

        let raw = rhs_text?.trim();
        if raw.is_empty() {
            return None;
        }
        let clean = strip_outer_parens(raw)
            .trim()
            .trim_start_matches('&')
            .trim();
        let clean = strip_outer_parens(clean).trim();
        if matches!(clean, "NULL" | "nullptr" | "0") {
            return Some(Operand::ConstNull);
        }
        if is_simple_ident(clean) {
            return Some(self.resolve_fn_ptr_ident(clean, sp));
        }
        if clean.contains("::")
            && clean
                .split("::")
                .all(|seg| seg.is_empty() || is_simple_ident(seg))
        {
            return Some(Operand::FnRef(clean.to_string()));
        }
        self.lower_c_expr_text(clean, sp, 0)
    }

    fn emit_fn_ptr_local(
        &mut self,
        name: String,
        init_rhs_text: Option<&str>,
        init_rhs_expr: Option<&HirExpr>,
        sp: (u32, u32),
    ) {
        let id = self.alloc_local(LocalDecl {
            name: name.clone(),
            ty: MirType::Ptr { elem_bits: None },
            type_name: None,
            is_param: false,
            is_ref_param: false,
            is_const: false,
            is_union: false,
            stack_array_len: None,
            span: sp,
        });
        self.callable_locals.insert(id);
        if let Some(op) = self.lower_fn_ptr_rhs(init_rhs_expr, init_rhs_text, sp) {
            self.emit(
                MirInstKind::Assign {
                    dest: id,
                    rvalue: Rvalue::Use(op),
                },
                sp,
            );
        }
        self.bind_name(&name, id);
    }

    fn resolve_fn_ptr_ident(&mut self, name: &str, sp: (u32, u32)) -> Operand {
        self.resolve_fn_ptr_ident_inner(name, sp, 0)
    }

    fn resolve_fn_ptr_ident_inner(&mut self, name: &str, sp: (u32, u32), depth: usize) -> Operand {
        if matches!(name, "NULL" | "nullptr" | "0") {
            return Operand::ConstNull;
        }
        if let Some(loc) = self.lookup_local(name) {
            return Operand::Copy(self.local_place(loc));
        }
        if let Some(place) = self.resolve_enclosing_class_field(name) {
            return Operand::Copy(place);
        }
        if depth < 8
            && let Some(raw) = self.mctx.defines.get(name).cloned()
        {
            let clean = strip_outer_parens(raw.trim()).trim();
            if is_simple_ident(clean) {
                return self.resolve_fn_ptr_ident_inner(clean, sp, depth + 1);
            }
            if let Some(op) = self.lower_define_value(name, sp, 0) {
                return op;
            }
        }
        if !self.mctx.known_fn_names.contains(name)
            && let Some(&gid) = self.mctx.global_by_name.get(name)
        {
            return Operand::Copy(Place::Global(gid));
        }
        Operand::FnRef(name.to_string())
    }
}

#[cfg(test)]
mod frontend_fidelity_tests {
    use ironoak::{Language, Parser};
    use ironoak_hir::lower_to_hir;

    use crate::ir::{AllocKind, Callee, MirInstKind, MirModule, MirType, Operand, Place, Rvalue};
    use crate::lower::lower_hir_to_mir;

    fn lower(lang: &'static str, src: &str) -> MirModule {
        let language = Language::by_name(lang).expect("valid language");
        let mut parser = Parser::new(language);
        let tree = parser.parse(src).expect("parse succeeds");
        let hir = lower_to_hir(lang, &tree, src);
        lower_hir_to_mir(0, "unit_test", &hir, src)
    }

    #[test]
    fn ts_route_closure_recovers_typed_params_promotes_route_and_preserves_short_circuit_value() {
        let src = r#"app.get("/greet", (req: Request, res: Response) => {
    res.send("<h1>" + String(req.query.name || "") + "</h1>");
});"#;
        let m = lower("typescript", src);
        let cb = m
            .functions
            .iter()
            .find(|f| f.name.starts_with("<closure#"))
            .expect("route closure lowered");
        assert!(
            cb.annotations.iter().any(|a| a == "@route"),
            "route closure must carry @route annotation; got {:?}",
            cb.annotations
        );
        assert_eq!(cb.params.len(), 2, "expected req and res params");
        let p0 = &cb.locals[cb.params[0].index()];
        let p1 = &cb.locals[cb.params[1].index()];
        assert_eq!(p0.name, "req");
        assert_eq!(p0.type_name.as_deref(), Some("Request"));
        assert_eq!(p1.name, "res");
        assert_eq!(p1.type_name.as_deref(), Some("Response"));

        // Value-returning `||` temp must NOT be forced to MirType::Bool!
        let or_dest = cb.blocks[0]
            .insts
            .iter()
            .find_map(|i| match &i.kind {
                MirInstKind::Assign {
                    dest,
                    rvalue: Rvalue::Use(Operand::Copy(Place::Field { field, .. })),
                } if field == "name" => Some(*dest),
                _ => None,
            })
            .expect("short-circuit LHS assignment");
        assert_eq!(
            cb.locals[or_dest.index()].ty,
            MirType::Str,
            "JS/TS `req.query.name || \"\"` must preserve Str value type"
        );

        let saw_string_call = cb.blocks.iter().any(|bb| {
            bb.insts.iter().any(|i| {
                matches!(
                    &i.kind,
                    MirInstKind::Call {
                        dest: Some(d),
                        callee: Callee::Direct(n),
                        ..
                    } if n == "String" && cb.locals[d.index()].ty == MirType::Str
                )
            })
        });
        assert!(saw_string_call, "String(x) should return MirType::Str");
    }

    #[test]
    fn js_and_go_route_callbacks_and_named_handlers_promote_to_route_entrypoints() {
        let js = r#"
function handlePut(req, res) { res.send(req.body.v ?? ""); }
app.get("/a", (req, res) => { res.send(req.query.x || ""); });
app.post("/b", async (req, res) => { res.send(req.body.y ?? ""); });
app.put("/c", handlePut);
http.createServer((req, res) => { res.end(req.url); });
"#;
        let m = lower("javascript", js);
        let put_fn = m
            .functions
            .iter()
            .find(|f| f.name == "handlePut")
            .expect("handlePut");
        assert!(put_fn.annotations.iter().any(|a| a == "@route"));

        let closures: Vec<_> = m
            .functions
            .iter()
            .filter(|f| f.name.starts_with("<closure#"))
            .collect();
        assert_eq!(closures.len(), 3);
        for c in closures {
            assert!(
                c.annotations.iter().any(|a| a == "@route"),
                "closure {} missing @route",
                c.qualified_name
            );
            assert_eq!(
                c.params.len(),
                2,
                "closure {} lost params",
                c.qualified_name
            );
        }

        let go_src = r#"package main
import "net/http"
func main() {
    http.HandleFunc("/hi", func(w http.ResponseWriter, r *http.Request) {
        w.Write([]byte(r.URL.Query().Get("x")))
    })
}
"#;
        let gm = lower("go", go_src);
        let go_cb = gm
            .functions
            .iter()
            .find(|f| f.name.starts_with("<closure#"))
            .expect("go closure");
        assert!(go_cb.annotations.iter().any(|a| a == "@route"));
        assert_eq!(go_cb.params.len(), 2);
    }

    #[test]
    fn ruby_controller_entrypoints_percent_format_and_symbol_keys() {
        let src = r#"
class UsersController < ActionController::Base
  def initialize
    @ready = true
  end

  def show
    q = "SELECT * FROM users WHERE name = '%s'" % params[:name]
    ActiveRecord::Base.connection.execute(q)
    render html: cookies[:note]
  end

  private

  def internal_helper
    "ok"
  end
end
"#;
        let m = lower("ruby", src);
        let cls = m
            .classes
            .iter()
            .find(|c| c.name == "UsersController")
            .expect("UsersController class");
        assert_eq!(cls.bases, vec!["ActionController::Base".to_string()]);

        let show = m
            .functions
            .iter()
            .find(|f| f.name == "show")
            .expect("show method");
        assert!(show.annotations.iter().any(|a| a == "@controller"));
        assert!(show.locals.iter().any(|l| l.name == "params" && l.is_param));
        assert!(
            show.locals
                .iter()
                .any(|l| l.name == "cookies" && l.is_param)
        );

        let init = m
            .functions
            .iter()
            .find(|f| f.name == "initialize")
            .expect("initialize");
        assert!(!init.annotations.iter().any(|a| a == "@controller"));

        let helper = m
            .functions
            .iter()
            .find(|f| f.name == "internal_helper")
            .expect("internal_helper");
        assert!(!helper.annotations.iter().any(|a| a == "@controller"));

        let saw_format = show.blocks.iter().any(|bb| {
            bb.insts.iter().any(|i| {
                matches!(
                    &i.kind,
                    MirInstKind::Assign {
                        rvalue: Rvalue::Format {
                            fmt: Operand::ConstStr(s),
                            args,
                        },
                        ..
                    } if s.contains("%s") && args.len() == 1
                )
            })
        });
        assert!(saw_format, "Ruby `str % arg` must lower to Rvalue::Format");

        let saw_render_kw = show.blocks.iter().any(|bb| {
            bb.insts.iter().any(|i| {
                matches!(
                    &i.kind,
                    MirInstKind::Call {
                        callee: Callee::Direct(n),
                        arg_names,
                        ..
                    } if n == "render" && arg_names.first().and_then(|o| o.as_deref()) == Some("html")
                )
            })
        });
        assert!(
            saw_render_kw,
            "Ruby `render html: cookies[:note]` must unwrap kw arg"
        );
    }

    #[test]
    fn bash_cgi_env_vars_and_parameter_expansions_preserve_dataflow() {
        let src = r#"handle_req() {
  user_input="$HTTP_HOST"
  data="${user_input//$'\x00'/}"
  lower="${user_input,,}"
  upper="${user_input^^}"
  len="${#user_input}"
  lit='${user_input}'
  curl -s --max-time 10 -- "$data"
}"#;
        let m = lower("bash", src);
        let f = m
            .functions
            .iter()
            .find(|f| f.name == "handle_req")
            .expect("handle_req");

        let saw_getenv = f.blocks.iter().any(|bb| {
            bb.insts.iter().any(|i| {
                matches!(
                    &i.kind,
                    MirInstKind::Call {
                        callee: Callee::Direct(n),
                        args,
                        ..
                    } if n == "getenv" && matches!(args.first(), Some(Operand::ConstStr(s)) if s == "HTTP_HOST")
                )
            })
        });
        assert!(
            saw_getenv,
            "Bash `$HTTP_HOST` must emit getenv(\"HTTP_HOST\")"
        );

        let user_id = f
            .locals
            .iter()
            .find(|l| l.name == "user_input")
            .expect("user_input local")
            .id;
        for target_name in ["data", "lower", "upper"] {
            let tid = f
                .locals
                .iter()
                .find(|l| l.name == target_name)
                .expect("target local")
                .id;
            let reads_user = f.blocks.iter().any(|bb| {
                bb.insts.iter().any(|i| {
                    matches!(
                        &i.kind,
                        MirInstKind::Store {
                            place: Place::Local(d),
                            value: Operand::Copy(Place::Local(src_id)),
                        } if *d == tid && *src_id == user_id
                    )
                })
            });
            assert!(
                reads_user,
                "Bash parameter expansion into `{target_name}` must copy `user_input`"
            );
        }

        let lit_id = f.locals.iter().find(|l| l.name == "lit").unwrap().id;
        let lit_is_const = f.blocks.iter().any(|bb| {
            bb.insts.iter().any(|i| {
                matches!(
                    &i.kind,
                    MirInstKind::Store {
                        place: Place::Local(d),
                        value: Operand::ConstStr(s),
                    } if *d == lit_id && s == "${user_input}"
                )
            })
        });
        assert!(lit_is_const, "Single-quoted bash literal must NOT expand");
    }

    #[test]
    fn exact_primitive_widths_and_sizeof_across_c_java_csharp() {
        let c_src = r#"void widths() {
    char c;
    signed char sc;
    unsigned char uc;
    short s;
    unsigned short us;
    int i;
    unsigned int ui;
    long l;
    long long ll;
    float fl;
    double db;
    wchar_t w;
    wchar_t dataBuffer[100];
    int *data = (int *)ALLOCA(10);
    int *p;
    char r1 = c + 1;
    char r2 = 1 + c;
    float narrowed = (float)db;
    int z_wchar = sizeof(wchar_t);
    int z_int = sizeof(int);
    int z_char = sizeof(char);
    int z_short = sizeof(short);
    int z_long = sizeof(long);
    int z_double = sizeof(double);
    int z_ptr = sizeof(int *);
    int z_cptr = sizeof(const char *);
}"#;
        let cm = lower("c", c_src);
        let cf = cm.functions.iter().find(|f| f.name == "widths").unwrap();
        let ty_of = |name: &str| {
            cf.locals
                .iter()
                .find(|l| l.name == name)
                .unwrap_or_else(|| panic!("missing local {name}"))
                .ty
                .clone()
        };
        assert_eq!(
            ty_of("c"),
            MirType::Int {
                bits: 8,
                signed: true
            }
        );
        assert_eq!(
            ty_of("sc"),
            MirType::Int {
                bits: 8,
                signed: true
            }
        );
        assert_eq!(
            ty_of("uc"),
            MirType::Int {
                bits: 8,
                signed: false
            }
        );
        assert_eq!(
            ty_of("s"),
            MirType::Int {
                bits: 16,
                signed: true
            }
        );
        assert_eq!(
            ty_of("us"),
            MirType::Int {
                bits: 16,
                signed: false
            }
        );
        assert_eq!(
            ty_of("i"),
            MirType::Int {
                bits: 32,
                signed: true
            }
        );
        assert_eq!(
            ty_of("ui"),
            MirType::Int {
                bits: 32,
                signed: false
            }
        );
        assert_eq!(
            ty_of("l"),
            MirType::Int {
                bits: 64,
                signed: true
            }
        );
        assert_eq!(
            ty_of("ll"),
            MirType::Int {
                bits: 64,
                signed: true
            }
        );
        assert_eq!(ty_of("fl"), MirType::Float { bits: 32 });
        assert_eq!(ty_of("db"), MirType::Float { bits: 64 });
        assert_eq!(
            ty_of("w"),
            MirType::Int {
                bits: 32,
                signed: true
            }
        );
        assert_eq!(
            ty_of("dataBuffer"),
            MirType::Ptr {
                elem_bits: Some(32)
            }
        );
        assert_eq!(
            ty_of("data"),
            MirType::Ptr {
                elem_bits: Some(32)
            }
        );
        assert_eq!(
            ty_of("p"),
            MirType::Ptr {
                elem_bits: Some(32)
            }
        );

        // Stack alloc for wchar_t dataBuffer[100] has elem_bytes == 4.
        let saw_wchar_alloc = cf.blocks[0].insts.iter().any(|i| {
            matches!(
                &i.kind,
                MirInstKind::Assign {
                    rvalue: Rvalue::Alloc {
                        kind: AllocKind::Stack,
                        elem_bytes: 4,
                        ..
                    },
                    ..
                }
            )
        });
        assert!(saw_wchar_alloc, "wchar_t[100] must allocate elem_bytes=4");

        // Both `c + 1` and `1 + c` preserve I8 on BinaryOp.
        let i8_adds = cf.blocks[0]
            .insts
            .iter()
            .filter(|i| {
                matches!(
                    &i.kind,
                    MirInstKind::Assign {
                        rvalue: Rvalue::BinaryOp {
                            ty: MirType::Int {
                                bits: 8,
                                signed: true
                            },
                            ..
                        },
                        ..
                    }
                )
            })
            .count();
        assert_eq!(i8_adds, 2, "both `c + 1` and `1 + c` must preserve I8");

        // All sizeof(T) instructions carry exact byte_width (4, 4, 1, 2, 8, 8, 8, 8).
        let sizeof_widths: Vec<u32> = cf.blocks[0]
            .insts
            .iter()
            .filter_map(|i| match &i.kind {
                MirInstKind::Assign {
                    rvalue: Rvalue::SizeOf(ty),
                    ..
                } => ty.byte_width(),
                _ => None,
            })
            .collect();
        assert_eq!(sizeof_widths, vec![4, 4, 1, 2, 8, 8, 8, 8]);

        // Java primitive widths
        let java_src = r#"class P {
    void m(byte b, short s, char c, int i, long l, float f, double d) {
        java.lang.Byte jb = 1;
        java.lang.Character jc = 'a';
    }
}"#;
        let jm = lower("java", java_src);
        let jf = jm.functions.iter().find(|f| f.name == "m").unwrap();
        let jty = |n: &str| jf.locals.iter().find(|l| l.name == n).unwrap().ty.clone();
        assert_eq!(
            jty("b"),
            MirType::Int {
                bits: 8,
                signed: true
            }
        );
        assert_eq!(
            jty("jb"),
            MirType::Int {
                bits: 8,
                signed: true
            }
        );
        assert_eq!(
            jty("s"),
            MirType::Int {
                bits: 16,
                signed: true
            }
        );
        assert_eq!(
            jty("c"),
            MirType::Int {
                bits: 16,
                signed: false
            }
        );
        assert_eq!(
            jty("jc"),
            MirType::Int {
                bits: 16,
                signed: false
            }
        );
        assert_eq!(
            jty("i"),
            MirType::Int {
                bits: 32,
                signed: true
            }
        );
        assert_eq!(
            jty("l"),
            MirType::Int {
                bits: 64,
                signed: true
            }
        );
        assert_eq!(jty("f"), MirType::Float { bits: 32 });
        assert_eq!(jty("d"), MirType::Float { bits: 64 });

        // C# primitive widths
        let cs_src = r#"class P {
    void m(sbyte sb, byte b, short s, ushort us, int i, uint ui, long l, ulong ul, float f, double d) {
        Int16 a1 = 1;
        UInt16 a2 = 1;
        Int32 a3 = 1;
        UInt32 a4 = 1;
        Int64 a5 = 1;
        UInt64 a6 = 1;
        Single a7 = 1.0f;
        Double a8 = 1.0;
        System.Int16 b1 = 1;
        System.Char b2 = 'x';
    }
}"#;
        let csm = lower("csharp", cs_src);
        let csf = csm.functions.iter().find(|f| f.name == "m").unwrap();
        let csty = |n: &str| csf.locals.iter().find(|l| l.name == n).unwrap().ty.clone();
        assert_eq!(
            csty("sb"),
            MirType::Int {
                bits: 8,
                signed: true
            }
        );
        assert_eq!(
            csty("b"),
            MirType::Int {
                bits: 8,
                signed: false
            }
        );
        assert_eq!(
            csty("s"),
            MirType::Int {
                bits: 16,
                signed: true
            }
        );
        assert_eq!(
            csty("a1"),
            MirType::Int {
                bits: 16,
                signed: true
            }
        );
        assert_eq!(
            csty("b1"),
            MirType::Int {
                bits: 16,
                signed: true
            }
        );
        assert_eq!(
            csty("us"),
            MirType::Int {
                bits: 16,
                signed: false
            }
        );
        assert_eq!(
            csty("a2"),
            MirType::Int {
                bits: 16,
                signed: false
            }
        );
        assert_eq!(
            csty("b2"),
            MirType::Int {
                bits: 16,
                signed: false
            }
        );
        assert_eq!(
            csty("i"),
            MirType::Int {
                bits: 32,
                signed: true
            }
        );
        assert_eq!(
            csty("a3"),
            MirType::Int {
                bits: 32,
                signed: true
            }
        );
        assert_eq!(
            csty("ui"),
            MirType::Int {
                bits: 32,
                signed: false
            }
        );
        assert_eq!(
            csty("a4"),
            MirType::Int {
                bits: 32,
                signed: false
            }
        );
        assert_eq!(
            csty("l"),
            MirType::Int {
                bits: 64,
                signed: true
            }
        );
        assert_eq!(
            csty("a5"),
            MirType::Int {
                bits: 64,
                signed: true
            }
        );
        assert_eq!(
            csty("ul"),
            MirType::Int {
                bits: 64,
                signed: false
            }
        );
        assert_eq!(
            csty("a6"),
            MirType::Int {
                bits: 64,
                signed: false
            }
        );
        assert_eq!(csty("f"), MirType::Float { bits: 32 });
        assert_eq!(csty("a7"), MirType::Float { bits: 32 });
        assert_eq!(csty("d"), MirType::Float { bits: 64 });
        assert_eq!(csty("a8"), MirType::Float { bits: 64 });
    }
}
